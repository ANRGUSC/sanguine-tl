#!/usr/bin/env python3
"""Clean, dependency-ordered checks using the pinned Lean compiler."""
import argparse
import graphlib
import hashlib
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


# Baseline fc6cce4f, pinned Lean 4.36.0, job 164347465582. Inspired by
# stateright-tl@5b822db verification/check.sh, lean/Proofs/Audit.lean and
# lean/audit.expected. Bind the complete baseline sources (including the
# statements and underlying definitions) and exact #print outputs. Review
# intentional changes to these pins alongside the corresponding proof diff.
BASELINE = {'Bounded': ('0aa09d45157e0db78049948ce87b69f6a043a2939e24a98d8f9de290ae07c226',
             ["'Bounded.closedSafe' depends on axioms: [propext, Quot.sound]",
              "'Bounded.replayRefutes' does not depend on any axioms",
              "'Bounded.restrictedProbe' does not depend on any axioms"]),
 'CTL': ('88bb6412b654cf5935866673d2bb5de7a5a00cfe0bc7559bee4ff92799a3de6c',
         ["'SanguineCTL.eval_spec' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.checkUntil_sound' depends on axioms: [propext, Quot.sound]",
          "'SanguineCTL.checkUntil_complete' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.checkLabels_sound' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.checkLabels_complete' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.eu_path' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.au_path' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.eg_path' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.ag_path' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.discovery_checked' depends on axioms: [propext, Quot.sound]",
          "'SanguineCTL.Worklist.reverse_ok' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.Worklist.solve_eq_approx' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.Worklist.tick_ok' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.Worklist.finishes' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.Worklist.solve_checked' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.Worklist.solve_correct' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.Worklist.solveOn_finishes' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.Worklist.solveOn_correct' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.Worklist.solveOn_eq_approx' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.completeGraph_total' depends on axioms: [propext, Quot.sound]",
          "'SanguineCTL.reverseNext_spec' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.queueEval_eq_eval' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.queueEval_spec' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.verifyRoots_spec' depends on axioms: [propext, Classical.choice, Quot.sound]",
          "'SanguineCTL.completedQueue_spec' depends on axioms: [propext, Classical.choice, Quot.sound]"]),
 'Fair': ('a9c89552c67f99a494e688c14ffca16d8bf3a4f6bc166464f12c068b056d14c9',
          ["'SanguineFair.legal_iff_row' depends on axioms: [propext, Quot.sound]",
           "'SanguineFair.assemble' depends on axioms: [propext, Quot.sound]",
           "'SanguineFair.component_witness' depends on axioms: [propext, Quot.sound]",
           "'SanguineFair.follow_correct' depends on axioms: [propext]",
           "'SanguineFair.walk_append' does not depend on any axioms",
           "'SanguineFair.walk_repeat' does not depend on any axioms",
           "'SanguineFair.replay_unroll' depends on axioms: [propext, Quot.sound]",
           "'SanguineFair.acceptance_correct' depends on axioms: [propext, Quot.sound]",
           "'SanguineFair.replay_correct' depends on axioms: [propext, Quot.sound]",
           "'SanguineFair.recurs_iff_hit' depends on axioms: [propext, Classical.choice, Quot.sound]",
           "'SanguineFair.cycle_fair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]",
           "'SanguineFair.replay_sound' depends on axioms: [propext, Classical.choice, Quot.sound]",
           "'SanguineFair.weak_row_correct' depends on axioms: [propext, Classical.choice, Quot.sound]",
           "'SanguineFair.prune_safe' depends on axioms: [propext, Classical.choice, Quot.sound]",
           "'SanguineFair.missing_required' does not depend on any axioms"]),
 'Graph': ('bd6541e525dd20ed6a61fb1665c13243e2c41ba475a8eb2f3c06bc3675310d55',
           ["'SanguineGraph.exactReachability' depends on axioms: [propext, Quot.sound]",
            "'SanguineGraph.shortest' depends on axioms: [propext, Quot.sound]",
            "'SanguineGraph.invariantCorrect' depends on axioms: [propext, Quot.sound]",
            "'SanguineGraph.targetCorrect' depends on axioms: [propext, Quot.sound]",
            "'SanguineGraph.partialGuard' does not depend on any axioms"]),
 'Planner': ('c173731ce3062dabeafd786ca12004ff2c2a65be5138c015fe9350a3928993fe',
             ["'Planner.stateOnly' depends on axioms: [propext]",
              "'Planner.extendEdge' depends on axioms: [propext, Classical.choice, Quot.sound]",
              "'Planner.scanCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]",
              "'Planner.lassoRefutation' depends on axioms: [propext, Classical.choice, Quot.sound]",
              "'Planner.fairGuard' depends on axioms: [propext, Classical.choice, Quot.sound]",
              "'Planner.dispatchSound' depends on axioms: [propext, Classical.choice, Quot.sound]",
              "'Planner.noFairRun' does not depend on any axioms",
              "'Planner.fairnessCounterexample' depends on axioms: [propext]"]),
 'StarCompose': ('80ea96707422a6da14c6fbbfcec1d090f31dd8f23a6cd031faa71a4309877cc4',
                 ["'StarCompose.flattenCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]",
                  "'StarCompose.stateOnlyCorrect' depends on axioms: [propext, Quot.sound]"]),
 'Temporal': ('509b2c79ae92fd4ae751253e1cf9af9bb294ecbd7caac016fdf488891a359fa8',
              ["'SanguineTemporal.muCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]",
               "'SanguineTemporal.untilLocal' depends on axioms: [propext, Classical.choice, Quot.sound]",
               "'SanguineTemporal.untilJustice' depends on axioms: [propext, Classical.choice, Quot.sound]",
               "'SanguineTemporal.nuCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]",
               "'SanguineTemporal.weakUntilCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]",
               "'SanguineTemporal.eventuallyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]",
               "'SanguineTemporal.globallyCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]",
               "'SanguineTemporal.addBasinInvariant' does not depend on any axioms",
               "'SanguineTemporal.freshCycle' does not depend on any axioms",
               "'SanguineTemporal.cycleUniform' does not depend on any axioms",
               "'SanguineTemporal.basinsCorrect' depends on axioms: [propext, Classical.choice, Quot.sound]",
               "'SanguineTemporal.quantifierPolarity' depends on axioms: [propext, Classical.choice, Quot.sound]"])}


def audit_log(output, expected=None, requests=None):
    if re.search(r"sorryAx|^axiom ", output, re.MULTILINE):
        raise CheckError("forbidden axiom/sorry diagnostic")
    reports = []
    names = []
    for line in output.splitlines():
        if "depends on axioms:" not in line and "does not depend on any axioms" not in line:
            continue
        match = re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
        if match is None:
            raise CheckError(f"unrecognized axiom report: {line}")
        actual = set(match[2].split(", ")) if match[2] else set()
        if actual - AXIOMS:
            raise CheckError(f"unapproved reported axioms: {sorted(actual - AXIOMS)}")
        names.append(match[1])
        reports.append(line)
    # A fixture or helper module may explicitly request zero printed reports.
    # Every constant still undergoes the independent environment check below.
    if not reports and requests != []:
        raise CheckError("missing axiom reports")
    if requests is not None and (len(names) != len(requests) or any(
            name != req and not name.endswith("." + req)
            for name, req in zip(names, requests))):
        raise CheckError("printed report count or target differs from source")
    if expected is not None and reports != expected:
        raise CheckError("printed axiom reports differ from reviewed baseline")


def check_baseline(modules):
    for module, (digest, reports) in BASELINE.items():
        if module not in modules or not reports:
            raise CheckError(f"missing baseline module or reports: {module}")
        if hashlib.sha256(modules[module].read_bytes()).hexdigest() != digest:
            raise CheckError(f"review changed Lean statements/source and update baseline: {module}")


# This inspector lives outside the project, so proof files cannot omit it by
# deleting a #print. Use the full imported environment (ordinary non-module
# file) and the module's actual constants, not namespace or visibility guesses.
INSPECT = r"""
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let wanted : List String := __MODULES__
  for modName in wanted do
    let some idx := env.header.moduleNames.findIdx? (fun n => n.toString == modName)
      | throwError "missing imported proof module {modName}"
    let mut total := 0
    let mut hiddenCount := 0
    for info in env.header.moduleData[idx]!.constants do
      total := total + 1
      if isPrivateName info.name then
        hiddenCount := hiddenCount + 1
      if let .axiomInfo _ := info then
        throwError "project axiom {info.name}"
      for ax in (← collectAxioms info.name) do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unapproved dependency {ax} in {info.name}"
    IO.println s!"ENV-AUDIT {modName} {total} {hiddenCount}"
"""


def audit_environment(output, order, env, log, fixture=False):
    audit = output / "InspectProject.lean"
    audit.write_text("import Lean\n" + "".join(f"import {m}\n" for m in order)
                     + INSPECT.replace("__MODULES__", json.dumps(order)), encoding="utf-8")
    stdout, stderr = command(["-R", output, "-DwarningAsError=true", audit], env, log)
    records = re.findall(r"^ENV-AUDIT (\S+) ([0-9]+) ([0-9]+)$", stdout, re.MULTILINE)
    if stderr.strip() or [m for m, _, _ in records] != order:
        raise CheckError("incomplete or unexpected environment audit output")
    if not any(int(total) for _, total, _ in records):
        raise CheckError("empty declaration inventory")
    if not fixture:
        expected = {"Bounded": (46, 0), "CTL": (283, 28), "Fair": (144, 3),
                    "Graph": (108, 0), "Planner": (222, 18),
                    "StarCompose": (229, 0), "Temporal": (58, 6)}
        seen = {m: (int(total), int(hidden)) for m, total, hidden in records}
        if any(seen.get(m) != counts for m, counts in expected.items()):
            raise CheckError("declaration inventory differs from reviewed baseline")
    if fixture and not any(int(hidden) for _, _, hidden in records):
        raise CheckError("missing private declaration in fixture")


def check(root, log=None, *, fixture=False):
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
        if not fixture:
            check_baseline(modules)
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
            requests = re.findall(r"(?m)^\s*#print\s+axioms\s+(\S+)", source_code(
                modules[module].read_text(encoding="utf-8")))
            expected = None if fixture else BASELINE.get(module, (None, None))[1]
            audit_log(stdout + "\n" + stderr, expected, requests)
            if not path.is_file():
                raise CheckError(f"missing freshly built artifact: {path}")
        if set(order) != set(modules) or len(order) != len(modules):
            raise CheckError("incomplete proof build")
        log_line(log, f"Kernel-checked {len(order)} modules in dependency order.")
        audit_environment(output, order, env, log, fixture)
        log_line(log, "Checked module declarations and transitive axioms, including private declarations.")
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
                result = check(root, fixture=True)
            except CheckError as exc:
                if expected_error is None or expected_error not in str(exc):
                    raise
                print(f"Expected rejection: {expected_error}")
                return
            if expected_error is not None:
                raise CheckError(f"negative fixture unexpectedly passed: {expected_error}")
            return result

    good = "'t' does not depend on any axioms"
    audit_log(good, [good], ["t"])
    for output in ("", "no reports", good + "\n" + good, good.replace("'t'", "'u'"),
                   "'t' depends on axioms: [propext]", "'t' depends on axioms: [Bad]"):
        try:
            audit_log(output, [good], ["t"])
        except CheckError:
            continue
        raise CheckError(f"bad audit output accepted: {output!r}")

    # Exercise the independent environment inspector on an unused private
    # assumption, without letting the separate source guard intercept it.
    with tempfile.TemporaryDirectory(prefix="sanguine-audit-control-") as tmp:
        root = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(root))
        fixture_src = root / "HiddenControl.lean"
        fixture_src.write_text("private axiom unreported : False\n", encoding="utf-8")
        command(["-R", root, "-DwarningAsError=true", "-o",
                 root / "HiddenControl.olean", fixture_src], env)
        try:
            audit_environment(root, ["HiddenControl"], env, None)
        except CheckError as exc:
            if "project axiom" not in str(exc) or "unreported" not in str(exc):
                raise
            print("Expected rejection: private declaration omitted from reports")
        else:
            raise CheckError("unreported private axiom escaped environment audit")

    positive = fixture({
        "A.lean": "import Z\nimport Nest.Middle\ntheorem a : True := by exact z\n#print axioms a\n",
        "Z.lean": "theorem z : True := by trivial\n",
        "Nest/Middle.lean": "import Z\ntheorem middle : True := z\n",
        "Orphan.lean": "private theorem orphan : True := by trivial\n",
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
                check(root, fixture=True)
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
            check(root, fixture=True)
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
