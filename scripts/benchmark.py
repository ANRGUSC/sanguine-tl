"""Compare native processes on Linux. Nothing timed until after both builds."""
import argparse
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def sample(command, mode, n):
    # wait4 gives this child's RSS, excluding both compilers and previous runs.
    with tempfile.TemporaryFile() as stdout:
        start = time.perf_counter_ns()
        pid = os.posix_spawn(command[0], command, dict(os.environ),
                             file_actions=[(os.POSIX_SPAWN_DUP2, stdout.fileno(), 1)])
        _, status, usage = os.wait4(pid, 0)
        elapsed = time.perf_counter_ns() - start
        stdout.seek(0)
        reply = stdout.read().decode().strip()
    if status or reply != f"ok {mode} {n}":
        raise RuntimeError(f"{command} failed (wait status {status}): {reply!r}")
    return {"engine": mode, "states": n, "wall_ns": elapsed, "peak_kib": usage.ru_maxrss}


def run(directory, sizes, repeat):
    rust, blood = str(directory / "rust-tree"), str(directory / "blood-tree")
    builds = [
        ["rustc", "-O", "--edition=2021", "bench/tree.rs", "-o", rust],
        ["blood", "build", "--release", "--frozen", "bench.tree.main", "-o", blood],
    ]
    results = {"system": platform.platform(), "commit": os.getenv("GITHUB_SHA"),
               "versions": {}, "samples": [], "medians": []}
    for cmd in builds:
        results["versions"][cmd[0]] = subprocess.check_output(
            [cmd[0], "--version"], text=True, cwd=ROOT).strip()
        print("Building", *cmd, flush=True)
        subprocess.run(cmd, check=True, cwd=ROOT)
    for n in sizes:
        commands = {"rust": [rust, str(n)], "sanguine": [blood, str(n), "sanguine"],
                    "native": [blood, str(n), "native"]}
        rows = []
        for trial in range(repeat):
            modes = list(commands)
            k = trial % len(modes)
            for mode in modes[k:] + modes[:k]:
                row = sample(commands[mode], mode, n)
                rows.append(dict(row, trial=trial + 1))
        results["samples"].extend(rows)
        for mode in commands:
            records = [r for r in rows if r["engine"] == mode]
            wall = statistics.median(r["wall_ns"] for r in records)
            rss = statistics.median(r["peak_kib"] for r in records)
            print(f"{mode:9} {n} states, {n-1} edges, {wall/1e6:.3f} ms, {rss} KiB", flush=True)
            results["medians"].append(dict(engine=mode, states=n, wall_ns=wall, peak_kib=rss))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sizes", nargs="+", type=int, default=[1, 31, 10000, 1000000])
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--output", type=Path, default=Path("measurements.json"))
    args = parser.parse_args()
    if args.repeat < 1 or any(not 1 <= n <= 1000000 for n in args.sizes):
        parser.error("require a positive repeat and 1 to 1000000 states")
    if platform.system() != "Linux":
        parser.error("Linux is required for ru_maxrss units")
    with tempfile.TemporaryDirectory() as tmp:
        result = run(Path(tmp), args.sizes, args.repeat)
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
