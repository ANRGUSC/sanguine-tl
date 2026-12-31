"""Build the two native query drivers, then check and measure identical fixtures."""
from pathlib import Path
import hashlib
import json
import os
import platform
import statistics
import subprocess

BASE = Path(__file__).resolve().parent
ROOT = BASE.parent
PIN = "5b822db061c6e71be3a18e3ead3182fae04a688b"
RUST = BASE / "target/release/protocol-time"
BLOOD = BASE / "target/release/blood-time"
GRAPH = [
    ("2pc", 3), ("2pc", 4), ("2pc", 5),
    ("raft", 2, 6), ("raft", 2, 8), ("raft", 3, 5),
]


def run(*args, **kw):
    return subprocess.run([str(x) for x in args], check=True, cwd=ROOT, **kw)


def build():
    src = BASE / "srtl"
    if not src.exists():
        run("git", "init", "--quiet", src)
    if run("git", "-C", src, "rev-parse", "--is-inside-work-tree",
           stdout=subprocess.PIPE).stdout.strip() != b"true":
        raise RuntimeError("not a git checkout")
    if not (src / "Cargo.toml").exists():
        run("git", "-C", src, "fetch", "--depth=1",
            "https://github.com/ANRGUSC/stateright-tl.git", PIN)
        run("git", "-C", src, "checkout", "--detach", PIN)
    actual = run("git", "-C", src, "rev-parse", "HEAD", stdout=subprocess.PIPE)
    if actual.stdout.decode().strip() != PIN:
        raise RuntimeError("SRTL revision mismatch")
    run("git", "-C", src, "diff", "--exit-code", "HEAD")
    # Use the upstream definitions and transition functions verbatim, omit CLI.
    for source, dest, driver in [
        ("2pc", "twopc", """
pub fn fixture(count: usize) {
    let views = std::cell::RefCell::new(Vec::<u8>::new());
    super::export(TwoPhaseSys { rms: 0..count }, None, |state| {
        views.borrow_mut().extend(state.rm_state.iter().map(|s| match s {
            RmState::Working => 0u8, RmState::Prepared => 1,
            RmState::Committed => 2, RmState::Aborted => 3,
        }));
        state.rm_state.iter().all(|s| matches!(s, RmState::Aborted | RmState::Committed))
    });
    if let Some(path) = std::env::args().nth(3) {
        std::fs::write(path, views.into_inner()).unwrap();
    }
}
"""),
        ("raft", "raft", """
pub fn fixture(server_count: usize, depth: usize) {
    let m = RaftModelCfg {
        server_count,
        network: Network::new_unordered_nonduplicating([]),
    }.into_model();
    super::export(m, Some(depth), |s| {
        s.actor_states.iter().any(|a| a.current_role == Role::Leader)
    })
}
""")]:
        model = (src / f"examples/{source}.rs").read_text()
        if "fn properties()" not in model:
            raise RuntimeError("missing example boundary")
        (BASE / f"src/{dest}.rs").write_text(model.split("fn properties()")[0] + driver)
    BLOOD.parent.mkdir(parents=True, exist_ok=True)
    run("blood", "build", "--release", "--frozen", "bench.protocol.main", "-o", BLOOD)
    run("cargo", "build", "--release", "--manifest-path", BASE / "Cargo.toml")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_report(output, n):
    lines = output.decode().splitlines()
    require(len(lines) == 25, f"expected labels and 24 decisions, got {lines[:3]}")
    labels = lines[0].removeprefix("labels ")
    require(len(labels) == n and set(labels) <= set("01"), "invalid CTL row")
    parsed = {}
    for line in lines[1:]:
        op, rep, elapsed, verdict = line.split()
        require(verdict in ("0", "1") and int(elapsed) > 0, line)
        key = op, int(rep)
        require(key not in parsed, "duplicate result")
        parsed[key] = int(elapsed), int(verdict)
    results = {}
    for op in ["ctl", "plain", "weak"]:
        records = [parsed[op, i] for i in range(8)]
        require(len(set(r[1] for r in records)) == 1, "unstable verdict")
        times = [r[0] for r in records[1:]]
        results[op] = dict(truth=records[0][1], warmup_ns=records[0][0],
                           times_ns=times, median_ns=statistics.median(times))
    require(results["ctl"]["truth"] == int(labels[0]), "invalid initial label")
    return labels, results


def main():
    build()
    out = dict(srtl=PIN, sanguine=os.getenv("GITHUB_SHA"), platform=platform.platform(),
               versions={exe: run(exe, "--version", stdout=subprocess.PIPE).stdout.decode().strip()
                         for exe in ("blood", "rustc")}, cases=[])
    for i, case in enumerate(GRAPH):
        print("Exporting", *case, flush=True)
        data = run(RUST, *case, stdout=subprocess.PIPE).stdout
        tokens = list(map(int, data.split()))
        n = tokens[0]
        k, edges, positive = 1, 0, 0
        for _ in range(n):
            label, degree = tokens[k:k + 2]
            positive += label
            edges += degree
            k += degree + 2
        require(k == len(tokens) and 0 < positive < n, "invalid fixture")
        commands = {"srtl": [RUST, "measure"], "blood": [BLOOD]}
        reports = {}
        for name in list(commands)[::1 if i % 2 == 0 else -1]:
            output = run(*commands[name], input=data, stdout=subprocess.PIPE).stdout
            reports[name] = read_report(output, n)
        a, b = reports["srtl"], reports["blood"]
        require(a[0] == b[0], "all-state CTL label mismatch")
        print(" ".join(map(str, case)), n, "states", edges, "real edges", positive, "goals")
        for op in ("ctl", "plain", "weak"):
            x, y = a[1][op], b[1][op]
            require(x["truth"] == y["truth"], f"{case} {op} verdict mismatch")
            print(" ".join(map(str, case)), op, x["truth"],
                  "SRTL", x["median_ns"], "Blood", y["median_ns"], "ns", flush=True)
        out["cases"].append(dict(model=case, states=n, edges=edges, goals=positive,
                                 sha256=hashlib.sha256(data).hexdigest(),
                                 labels=a[0], srtl=a[1], blood=b[1]))
    (BASE / "results.json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
