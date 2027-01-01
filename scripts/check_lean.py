#!/usr/bin/env python3
"""Clean, dependency-ordered checks using the pinned Lean compiler."""
import argparse
import graphlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

LEAN = ("elan", "run", "leanprover/lean4:v4.36.0", "lean")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class CheckError(Exception):
    pass


def log_line(log, line):
    print(line, flush=True)
    if log is not None:
        with log.open("a", encoding="utf-8") as stream:
            stream.write(line + "\n")


def command(args, env, log=None):
    proc = subprocess.run([*LEAN, *map(str, args)], env=env,
                          text=True, capture_output=True, check=False)
    if log is not None or proc.returncode:
        log_line(log, "$ " + shlex.join([*LEAN, *map(str, args)]))
        if proc.stdout:
            log_line(log, proc.stdout.rstrip())
        if proc.stderr:
            log_line(log, proc.stderr.rstrip())
    if proc.returncode:
        raise CheckError(f"Lean exited {proc.returncode}: {proc.stdout}{proc.stderr}")
    return proc.stdout, proc.stderr


def module_parts(module):
    if type(module) is not str or not all(IDENT.fullmatch(p) for p in module.split(".")):
        raise CheckError(f"invalid module name: {module!r}")
    return module.split(".")


def artifact(root, module):
    return root.joinpath(*module_parts(module)).with_suffix(".olean")


def discover(root, libdir):
    modules = {}
    for directory, dirs, files in os.walk(root, followlinks=False):
        directory = Path(directory)
        for name in [*dirs, *files]:
            if (directory / name).is_symlink():
                raise CheckError(f"symlink in proof tree: {directory / name}")
        for name in files:
            path = directory / name
            if path.suffix != ".lean":
                continue
            rel = path.relative_to(root).with_suffix("")
            if not all(IDENT.fullmatch(p) for p in rel.parts) or not path.is_file():
                raise CheckError(f"invalid module path: {path}")
            module = ".".join(rel.parts)
            if module in modules or path.resolve() != path:
                raise CheckError(f"duplicate or aliased module: {path}")
            package = rel.parts[0]
            if (libdir / package).exists() or (libdir / f"{package}.olean").exists():
                raise CheckError(f"local module shadows pinned package: {module}")
            modules[module] = path
    if not modules:
        raise CheckError("empty proof root")
    return dict(sorted(modules.items()))


def imports(path, env):
    stdout, stderr = command(["--deps-json", path], env)
    try:
        data = json.loads(stdout)
        if set(data) != {"imports"} or len(data["imports"]) != 1:
            raise ValueError("wrong result shape/count")
        entry = data["imports"][0]
        # Lean's deriving ToJson strips the trailing '?' of optional fields.
        if set(entry) != {"result", "errors"} or entry["errors"] != []:
            raise ValueError(f"header errors or missing result: {entry}")
        header = entry["result"]
        if (set(header) != {"imports", "isModule"}
                or type(header["isModule"]) is not bool
                or type(header["imports"]) is not list):
            raise ValueError("malformed module header")
        names = set()
        for imp in header["imports"]:
            flags = {"importAll", "isExported", "isMeta"}
            if set(imp) != {"module", *flags} or any(type(imp[k]) is not bool for k in flags):
                raise ValueError("malformed import")
            module_parts(imp["module"])
            names.add(imp["module"])
        if stderr.strip():
            raise ValueError(f"unexpected parser diagnostics: {stderr}")
        return names
    except (TypeError, KeyError, ValueError) as exc:
        raise CheckError(f"import header parse failed: {path}: {exc}") from exc


def source_code(text):
    """Mask nested comments and ordinary strings for conservative token checks.

    Not a full Lean parser, and not a substitute for a declaration-environment
    audit. Review macros, unusual literal syntax and metaprograms separately.
    """
    out = []
    i = 0
    while i < len(text):
        if text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            out.append("\n")
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise CheckError("unterminated block comment")
            out.append(" ")
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            else:
                raise CheckError("unterminated string literal")
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def source_guard(path):
    code = source_code(path.read_text(encoding="utf-8"))
    match = re.search(r"\b(axiom|sorry|admit|sorryAx|native_decide|ofReduceBool|warningAsError)\b", code)
    if match:
        raise CheckError(f"forbidden proof token {match[0]}: {path}")


def audit_log(output):
    if re.search(r"sorryAx|^axiom ", output, re.MULTILINE):
        raise CheckError("forbidden axiom/sorry diagnostic")
    for line in output.splitlines():
        if "depends on axioms:" not in line:
            continue
        match = re.search(r"depends on axioms:\s*\[([^\]]*)\]\s*$", line)
        if match is None:
            raise CheckError(f"unrecognized axiom report: {line}")
        actual = {a.strip() for a in match[1].split(",") if a.strip()}
        if actual - AXIOMS:
            raise CheckError(f"unapproved reported axioms: {sorted(actual - AXIOMS)}")


def check(root, log=None):
    if root.resolve() != root.absolute() or not root.is_dir():
        raise CheckError(f"invalid or aliased proof root: {root}")
    root = root.resolve()
    with tempfile.TemporaryDirectory(prefix="sanguine-lean-") as temp:
        output = Path(temp)
        env = dict(os.environ, LEAN_PATH=str(output))
        stdout, _ = command(["--print-libdir"], env)
        libdir = Path(stdout.strip()).resolve(strict=True)
        if not libdir.is_dir():
            raise CheckError(f"invalid pinned Lean libdir: {libdir}")
        modules = discover(root, libdir)
        dag = {}
        for module, path in modules.items():
            deps = imports(path, env)
            for dep in deps - modules.keys():
                if not artifact(libdir, dep).is_file():
                    raise CheckError(f"missing import {dep} in {module}")
            dag[module] = sorted(deps & modules.keys())
            source_guard(path)
        try:
            order = list(graphlib.TopologicalSorter(dag).static_order())
        except graphlib.CycleError as exc:
            raise CheckError(f"cyclic project imports: {exc}") from exc
        for module in order:
            path = artifact(output, module)
            path.parent.mkdir(parents=True, exist_ok=True)
            log_line(log, f"Checking {module} ({modules[module]})")
            stdout, stderr = command(
                ["-R", root, "-DwarningAsError=true", "-o", path, modules[module]], env, log)
            if log is None and stdout:
                log_line(None, stdout.rstrip())
            audit_log(stdout + "\n" + stderr)
            if not path.is_file():
                raise CheckError(f"missing freshly built artifact: {path}")
        if set(order) != set(modules) or len(order) != len(modules):
            raise CheckError("incomplete proof build")
        log_line(log, f"Kernel-checked {len(order)} modules in dependency order.")
        log_line(log, "Audit scope: source token guards and printed axiom reports only; "
                 "not an exhaustive environment/private declaration audit.")
        return order


def self_test():
    """Real compiler integration controls; isolated fixture trees and logs."""
    def fixture(files, expected_error=None):
        with tempfile.TemporaryDirectory(prefix="sanguine-lean-fixture-") as tmp:
            root = Path(tmp)
            for name, body in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(body, encoding="utf-8")
            try:
                result = check(root)
            except CheckError as exc:
                if expected_error is None or expected_error not in str(exc):
                    raise
                print(f"Expected rejection: {expected_error}")
                return
            if expected_error is not None:
                raise CheckError(f"negative fixture unexpectedly passed: {expected_error}")
            return result

    positive = fixture({
        "A.lean": "import Z\nimport Nest.Middle\ntheorem a : True := by exact z\n#print axioms a\n",
        "Z.lean": "theorem z : True := by trivial\n",
        "Nest/Middle.lean": "import Z\ntheorem middle : True := z\n",
        "Orphan.lean": "theorem orphan : True := by trivial\n",
    })
    if set(positive) != {"A", "Z", "Nest.Middle", "Orphan"} or not (
            positive.index("Z") < positive.index("Nest.Middle") < positive.index("A")):
        raise CheckError(f"wrong fixture dependency order: {positive}")
    fixture({"A.lean": "import Z\n", "Z.lean": "theorem impossible : False := by exact True.intro\n"},
            "Lean exited")
    fixture({"A.lean": "import SanguineMissing\n"}, "missing import")
    fixture({"A.lean": "import B\n", "B.lean": "import A\n"}, "cyclic project imports")
    fixture({"A.lean": "import\n"}, "import header parse failed")
    fixture({}, "empty proof root")
    fixture({"A.bad.lean": "theorem a : True := by trivial\n"}, "invalid module path")
    fixture({"Std/Custom.lean": "theorem a : True := by trivial\n"}, "shadows pinned package")
    fixture({"A.lean": "theorem bad : False := by sorry\n"}, "forbidden proof token sorry")
    fixture({"A.lean": "set_option warningAsError false\ntheorem bad : False := by sorry\n"},
            "forbidden proof token warningAsError")
    for declaration in (
        "axiom bad : False\n",
        "axiom bad : False\ntheorem useBad : False := bad\n",
        "module\nprivate axiom bad : False\n",
        "axiom bad : False\n#print axioms bad\n",
    ):
        fixture({"A.lean": declaration}, "forbidden proof token axiom")
    fixture({"A.lean": "theorem test : True := by native_decide\n"}, "forbidden proof token native_decide")

    # Produce a genuine .olean, then remove its source. Neither an inherited
    # LEAN_PATH nor an adjacent stale artifact may satisfy the import.
    with tempfile.TemporaryDirectory(prefix="sanguine-lean-stale-") as tmp:
        root = Path(tmp)
        stale = root / "SanguineMissing.lean"
        stale.write_text("theorem stale : True := by trivial\n", encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=str(root))
        command(["-R", root, "-DwarningAsError=true",
                 "-o", root / "SanguineMissing.olean", stale], env)
        stale.unlink()
        previous = os.environ.get("LEAN_PATH")
        os.environ["LEAN_PATH"] = str(root)
        try:
            (root / "A.lean").write_text("import SanguineMissing\n", encoding="utf-8")
            try:
                check(root)
            except CheckError as exc:
                if "missing import SanguineMissing" not in str(exc):
                    raise
                print("Expected rejection: stale artifact/inherited LEAN_PATH")
            else:
                raise CheckError("stale artifact fixture unexpectedly passed")
        finally:
            if previous is None:
                os.environ.pop("LEAN_PATH", None)
            else:
                os.environ["LEAN_PATH"] = previous
        (root / "Alias.lean").symlink_to(root / "A.lean")
        try:
            check(root)
        except CheckError as exc:
            if "symlink in proof tree" not in str(exc):
                raise
            print("Expected rejection: symlink")
        else:
            raise CheckError("symlink fixture unexpectedly passed")
    print("Pinned compiler integration controls passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-root", type=Path, default=Path("proofs"))
    parser.add_argument("--log", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    try:
        if args.self_test:
            self_test()
        else:
            if args.log is not None:
                args.log.write_text("", encoding="utf-8")
            check(args.proof_root, args.log)
    except (CheckError, OSError) as exc:
        print(f"Lean check failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
