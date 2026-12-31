"""Matched bounded-safety trials. Run from the root as python3 pilot/measure.py."""
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import time

from dispatch import check

PIN = "4795efe1ca94afbdf5d173bcadcd386b3ed30c96"
CASES = (
    ("raft", 64, 4), ("raft", 4096, 1), ("raft", 4096, 4),
    ("reno", 64, 4), ("reno", 1024, 4), ("ring", 4, 5), ("ring", 16, 5),
    # Additional configurations fixed after the first ten cases.
    ("raft", 2048, 3), ("reno", 2048, 3), ("ring", 12, 5),
)
MUTANTS = (("raft", 4096, 4), ("reno", 1024, 4), ("ring", 16, 5))
ENGINES = ("bfs", "manyan", "z3", "auto")
TOOLS = ("srtl", "sanguine")
LIMIT = 10
REPS = 3
OUTPUT = Path("measurements-compact.json")


def require(condition, why):
    if not condition:
        raise ValueError(why)


def rust(model, choices, depth, fault, backend, timeout):
    cmd = [os.environ["SRTL_CLI"], backend, model, str(choices), str(depth),
           "mutant" if fault else "ok", str(timeout * 1000)]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout + 1)
    reply = json.loads(p.stdout)
    codes = {"safe_through": 0, "violation": 1, "unknown": 2}
    require(reply["depth"] == depth and codes[reply["verdict"]] == p.returncode,
            f"SRTL status mismatch: {reply} {p.stderr}")
    attempts = reply["attempts"]
    reply["backend"] = attempts[-1]["backend"].lower() if attempts else None
    return reply


def trial(tool, case, fault, backend):
    model, choices, depth = case
    run = rust if tool == "srtl" else check
    start = time.perf_counter_ns()
    try:
        answer = run(model, choices, depth, fault, backend, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        answer = dict(verdict="unknown", backend=None, inputs=[], attempts=[], error="timeout")
    elapsed = time.perf_counter_ns() - start
    expected = "violation" if fault else "safe_through"
    require(answer["verdict"] in (expected, "unknown"), (case, tool, backend, answer))
    if answer["verdict"] == expected:
        if backend != "auto":
            require(answer["backend"] == backend, f"unexpected dispatch: {answer}")
        if fault:
            # Additional replay outside the timed calls, including SRTL witnesses.
            path = answer["inputs"]
            require(0 < len(path) <= depth and all(type(x) is int and 0 <= x < choices
                                                    for x in path), "bad witness")
            replay = subprocess.run(
                [os.environ["COMPACT"], model, "1", str(choices), str(depth),
                 "replay", *map(str, path)],
                capture_output=True, text=True, timeout=LIMIT, check=True)
            require(replay.stdout.split()[:1] == ["violation"],
                    f"Blood replay failed: {case}, {tool}, {backend}, {path}")
    return dict(wall_ns=elapsed, answer=answer)


def summarize(trials):
    # Require a successful warmup too. No discarding timeouts to form speedups.
    chosen = [t["answer"]["backend"] for t in trials]
    unknown = sum(t["answer"]["verdict"] == "unknown" for t in trials)
    ms = None if unknown else median(t["wall_ns"] for t in trials[1:]) / 1e6
    return dict(chosen=chosen, unknown=unknown, median_ms=ms)


def measure(case, fault):
    samples = {b: {t: [] for t in TOOLS} for b in ENGINES}
    for rep in range(REPS + 1):
        for index, backend in enumerate(ENGINES):
            order = TOOLS if (index + rep) % 2 == 0 else TOOLS[::-1]
            for tool in order:
                samples[backend][tool].append(trial(tool, case, fault, backend))
    summary = {b: {t: summarize(samples[b][t]) for t in TOOLS} for b in ENGINES}
    model, choices, depth = case
    for b, pair in summary.items():
        def label(t):
            cell = pair[t]
            if cell["unknown"]:
                return f"{t}=incomplete({cell['unknown']} unknown)"
            engines = ','.join(sorted(set(cell["chosen"])))
            return f"{t}={cell['median_ms']:.3f}ms({engines})"

        print("RESULT", model, choices, depth, "mutant" if fault else "ok",
              b, *map(label, TOOLS), flush=True)
    return dict(model=model, choices=choices, depth=depth, fault=fault,
                summary=summary, trials=samples)


def main():
    root = os.getenv("SRTL_ROOT")
    if root:
        rev = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True)
        require(rev.strip() == PIN, "unexpected SRTL revision")
    report = dict(srtl_target=PIN, sanguine=os.getenv("GITHUB_SHA"),
                  platform=platform.platform(), repetitions=REPS, warmups=1,
                  timeout_seconds=LIMIT, cases=[])
    for fault, cases in ((False, CASES), (True, MUTANTS)):
        for case in cases:
            report["cases"].append(measure(case, fault))
            OUTPUT.write_text(json.dumps(report, indent=2) + "\n")
    # Fail a run without paired evidence. Incomplete forced cells remain visible.
    for row in report["cases"]:
        for tool in TOOLS:
            require(row["summary"]["auto"][tool]["unknown"] == 0, f"incomplete auto: {row['model']} {tool}")
    for b in ENGINES:
        for fault in (False, True):
            require(any(row["fault"] == fault and all(row["summary"][b][t]["unknown"] == 0
                                                      for t in TOOLS)
                        for row in report["cases"]), f"no complete pair for {b}, fault={fault}")


if __name__ == "__main__":
    main()
