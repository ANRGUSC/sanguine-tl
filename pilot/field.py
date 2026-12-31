"""Validate a real bounded state graph through the native Sanguine worker."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
import time
import large

PIN = "4795efe1ca94afbdf5d173bcadcd386b3ed30c96"
ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def validate(g):
    """Check the exporter's dense BFS contract, depth coverage and witness."""
    edges, bad = g["edges"], g["bad"]
    n = len(edges)
    roots = len(g["initial"])
    require(0 < roots <= n and g["initial"] == list(range(roots)), "roots")
    require(len(bad) == n and all(type(x) is bool for x in bad), "labels")
    require(type(g["depth"]) is int and 0 <= g["depth"] <= 256, "depth")
    distance = [0] * roots
    offsets = [0]
    for i, row in enumerate(edges):
        require(i < len(distance), "disconnected graph")
        require((distance[i] < g["depth"]) == (i < g["expanded"]), "missing layer")
        require(isinstance(row, list) and (i < g["expanded"] or not row), "frontier")
        for t in row:
            require(type(t) is int and 0 <= t < n and t <= len(distance), "bad BFS ID")
            if t == len(distance):
                distance.append(distance[i] + 1)
        offsets.append(offsets[-1] + len(row))
    native = g["native"]
    require(bool(native) == any(bad), "native verdict")
    if native:
        require(native[0] in g["initial"] and bad[native[-1]], "native endpoints")
        require(all(t in edges[s] for s, t in zip(native, native[1:])), "native step")
        require(len(native)-1 == distance[bad.index(True)], "native length")
    return offsets


def encode(g, file):
    # Terminal completion, three nodes (safe, bad, G safe), three queries.
    # Every graph is submitted once. No state exploration in the caller.
    file.write(f"0\n{len(g['initial'])}\n{len(g['bad'])}\n3\n3\n0\n0\n")
    for bad, row in zip(g['bad'], g['edges']):
        file.write(f"1\n{int(bad)}\n{len(row)}\n")
        for t in row:
            file.write(f"{t}\n0\n")
    for triple in ((0,0,0), (0,0,0), (4,0,0), (0,0,0), (1,1,0), (3,2,0)):
        file.write("%d\n%d\n%d\n" % triple)


def confirm(g, offsets, output):
    lines = output.splitlines()
    require(len(lines) == 3, "wrong worker result count")
    fault = bool(g["native"])
    expected = [1, 2, 1] if fault else [0, 3, 0]
    for k, line in enumerate(lines):
        status, s, length, *tail = map(int, line.split())
        require(status == expected[k], f"query {k} got {status}, expected {expected[k]}")
        require(0 <= length < len(tail) and len(tail) == length+1+tail[length], "format")
        prefix, cycle = tail[:length], tail[length+1:]
        if not fault:
            require(not prefix and not cycle, "unexpected witness")
            continue
        require(s in g["initial"] and bool(cycle) == (k == 2), "witness shape")
        path = [s]
        for e in prefix + cycle:
            if e == offsets[-1]:
                require(k == 2 and not g["edges"][s], "illegal silent edge")
            else:
                require(offsets[s] <= e < offsets[s+1], "bad witness edge")
                s = g["edges"][s][e - offsets[s]]
            path.append(s)
        if k == 2:
            require(s == path[length] and any(g["bad"][v] for v in path), "bad lasso")
        else:
            require(path == g["native"], "shortest witness differs from native replay")


def check(worker, name, g, tmp):
    offsets = validate(g)
    source = tmp / "rows.txt"
    with source.open("w") as f:
        encode(g, f)
    start = time.perf_counter()
    answer = subprocess.check_output([worker, source], timeout=180, text=True)
    ms = 1000 * (time.perf_counter() - start)
    confirm(g, offsets, answer)
    result = dict(model=name, depth=g["depth"], states=len(g["edges"]), edges=offsets[-1],
                  native_export_ms=g["explore_ms"], worker_wall_ms=round(ms, 3),
                  verdict="violation" if g["native"] else "safe_through",
                  witness_steps=len(g["native"])-1 if g["native"] else None)
    print("FIELD", json.dumps(result), flush=True)
    return result


def main():
    src = Path(os.environ["SRTL_ROOT"]).resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=src, text=True)
    require(revision.strip() == PIN, "wrong SRTL export version")
    subprocess.run(["git", "diff", "--exit-code", "HEAD"], cwd=src, check=True)
    consensus = src / "integration/symbolic/consensus"
    raft = consensus / "raft"
    env = os.environ.copy()
    env.pop("SRTL_LAZY", None)
    env.pop("CARGO_TARGET_DIR", None)
    results = []
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        worker = tmp / "worker"
        large.build(src, tmp)
        subprocess.run(["blood", "build", "--release", "--frozen", "wire.main",
                        "-o", worker], cwd=ROOT, check=True)
        subprocess.run(["cargo", "build", "--release", "--locked"], cwd=raft,
                       env=env, check=True)
        for mode, depth in [("fault", 3), ("normal", 7), ("normal", 8)]:
            path = tmp / f"raft-n3-{mode}-d{depth}.json"
            subprocess.run([raft / "target/release/srtl-raft-export", "3", str(depth),
                            mode, "500000", path], check=True, env=env)
            g = json.loads(path.read_text())
            require(g["depth"] == depth and bool(g["native"]) == (mode == "fault" or depth == 8),
                    "unexpected election result")
            if mode == "normal" and depth == 8:
                require(len(g["native"]) == 9 and sum(g["bad"]) == 12, "depth-8 regression")
            results.append(check(worker, path.stem, g, tmp))
            if len(g["edges"]) >= 10000:
                results[-1]["matched"] = large.compare(path.stem, g, tmp)
            del g
        subprocess.run([sys.executable, consensus / "malachite/exports.py", tmp],
                       cwd=src, env=env, check=True)
        paths = sorted(tmp.glob("mal-*.json"))
        require(len(paths) == 12, "incomplete Malachite suite")
        for path in paths:
            g = json.loads(path.read_text())
            results.append(check(worker, path.stem, g, tmp))
            if len(g["edges"]) >= 10000:
                results[-1]["matched"] = large.compare(path.stem, g, tmp)
    (ROOT / "pilot-field.json").write_text(json.dumps(dict(srtl=PIN, results=results), indent=2))


if __name__ == "__main__":
    main()
