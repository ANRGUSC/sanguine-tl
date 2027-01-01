"""Paired, bounded consensus experiment. Run from a clean Sanguine tree.

SRTL_ROOT must point at PIN. Run blood pkg fetch before this script.
All six properties are on the exported finite table with Terminal completion.
Only state safety is interpreted as a bounded native protocol result.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile
import time

from field import ROOT, require, validate
from large import STAGES, parse, safe_labels

PIN = "e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf"
QUERIES = ("atom", "and", "never", "edge", "initial", "fallback")


def plans(output, g):
    """Validate all trials against independent table predicates before summarizing."""
    require(not g["bad"][0], "F safe control requires a safe initial state")
    expected = [not any(g["bad"])] * 3 + [
        all(i not in row for i, row in enumerate(g["edges"])), True, True]
    rows = iter(output.splitlines())
    result = {}
    for k, query in enumerate(QUERIES):
        pairs = []
        for rep in range(8):
            pair = [None, None]
            for slot in range(2):
                line = next(rows, b"")
                require(len(line.split()) == 5, "incomplete paired result")
                index, trial, plan, ns, ok = map(int, line.split())
                require((index, trial, plan) == (k, rep, (rep + slot) % 2),
                        "missing or reordered trial")
                require(ok == expected[k] and ns > 0, f"{query} verdict or clock")
                pair[plan] = ns
            pairs.append(pair)
        result[query] = dict(ok=expected[k], warmups=pairs[:2], ns=pairs[2:],
                             median_ns=list(map(median, zip(*pairs[2:]))))
    require(next(rows, None) is None, "extra paired results")
    return result


def run(binary, mode, table):
    # Whole-process peak includes the parser, setup and all trials for that mode.
    rss = table.with_suffix(".rss")
    with table.open("rb") as source:
        output = subprocess.check_output(
            ["/usr/bin/time", "-f", "%M", "-o", rss, binary, mode],
            stdin=source, timeout=360)
    return output, int(rss.read_text())


def table_file(g, tmp):
    path = tmp / "scale-table.txt"
    with path.open("w", encoding="ascii") as f:
        f.write(str(len(g["bad"])))
        for bad, row in zip(g["bad"], g["edges"]):
            f.write(f" {int(not bad)} {len(row)}")
            if row:
                f.write(" " + " ".join(map(str, row)))
    return path


def compare(path, tmp, binaries, verify_table, min_states):
    g = json.loads(path.read_bytes())
    edge_count = validate(g)[-1]
    require(len(g["bad"]) > min_states, "instance did not exceed prior size")
    labels = safe_labels(g)
    table = table_file(g, tmp)
    data = dict(name=path.stem, depth=g["depth"], states=len(labels), edges=edge_count,
                expanded=g["expanded"], bad=sum(g["bad"]), native_path=g["native"],
                native_export_ms=g["explore_ms"], ag_true=labels.count(b"1"),
                ag_sha256=hashlib.sha256(labels).hexdigest(),
                input_sha256=hashlib.sha256(table.read_bytes()).hexdigest())
    print("SCALE", json.dumps(data), flush=True)
    if 'LAYOUT' in os.environ:
        with table.open('rb') as source:
            layout = json.loads(subprocess.check_output([os.environ['LAYOUT']], stdin=source))
        require(layout.pop('labels').encode() == labels, 'layout oracle mismatch')
        require(layout['states'] == len(labels) and layout['ag_true'] == data['ag_true'],
                'layout counts')
        for key in ('csr','nested'):
            require(len(layout[key]) == 8, 'missing layout trials')
        data['layout'] = layout
        print("LAYOUT", path.stem, json.dumps(layout), flush=True)
    start = time.monotonic()
    data["dispatch"] = verify_table(g, tmp)
    data["dispatch_wall_ms"] = 1000 * (time.monotonic() - start)
    print("ROUTE", path.stem, json.dumps(data["dispatch"]), data["dispatch_wall_ms"], flush=True)

    # Use existing single-atom paths in the build + AG + G workload. The
    # separate "plans" mode times dispatch on an already constructed graph.
    order = list(binaries)
    if path.stem.endswith("-fault"):
        order.reverse()
    data["order"] = order
    blocks = {engine: [] for engine in order}
    for engine in order + order[::-1]:
        mode = "fast" if engine == "srtl" else "safety"
        output, peak = run(binaries[engine], mode, table)
        blocks[engine].append(dict(parse(output, labels), peak_kib=peak))
    data["measurements"] = {}
    for engine in order:
        output, peak = run(binaries[engine], "plans", table)
        queries = plans(output, g)
        trials = [row for block in blocks[engine] for row in block["trials_ns"]]
        totals = dict(zip(STAGES, map(median, zip(*trials))))
        data["measurements"][engine] = dict(queries=queries, plans_peak_kib=peak,
                                            blocks=blocks[engine], median_ns=totals)
        print("PAIRED_SCALE", path.stem, engine, json.dumps(dict(
            build_ag_g_ns=totals, build_ag_g_peak_kib=[b["peak_kib"] for b in blocks[engine]],
            plans_peak_kib=peak, stock_planned_ns={k: v["median_ns"] for k, v in queries.items()},
            holds={k: v["ok"] for k, v in queries.items()})), flush=True)
    return data


def revision(directory):
    subprocess.run(["git", "diff", "--exit-code", "HEAD"], cwd=directory, check=True)
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True).strip()


def main():
    from planner import verify_table

    src = Path(os.environ["SRTL_ROOT"]).resolve()
    require(revision(src) == PIN, "wrong SRTL version")
    require("SRTL_LAZY" not in os.environ and "CARGO_TARGET_DIR" not in os.environ,
            "requires normal exporters and default build directories")
    report = dict(srtl=PIN, sanguine=revision(ROOT), stage_order=STAGES,
                  query_order=["stock", "planned"], results=[])
    consensus = src / "integration/symbolic/consensus"
    paired = src / "research/g-safety"
    raft = consensus / "raft"
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        binaries = {"srtl": paired / "target/release/paired", "sanguine": tmp / "bench"}
        subprocess.run(["cargo", "build", "--release"], cwd=paired, check=True)
        subprocess.run(["cargo", "build", "--release", "--locked"], cwd=raft, check=True)
        subprocess.run(["blood", "build", "--release", "--frozen", "bench.protocol.main",
                        "-o", binaries["sanguine"]], cwd=ROOT, check=True)

        def record(path, floor, depth, violation):
            entry = compare(path, tmp, binaries, verify_table, floor)
            require(entry["depth"] == depth and bool(entry["native_path"]) == violation,
                    "unexpected horizon or native result")
            report["results"].append(entry)
            print("RAW", json.dumps(entry, separators=(',', ':')), flush=True)
            (ROOT / "pilot-scale.json").write_text(json.dumps(report, indent=2) + "\n")

        path = tmp / "raft-n3-normal-d9.json"
        subprocess.run([raft / "target/release/srtl-raft-export", "3", "9", "normal",
                        "1600000", path], check=True)
        record(path, 277096, 9, True)
        require(len(report["results"][0]["native_path"]) == 9, "Raft witness changed")

        spec = importlib.util.spec_from_file_location("exports", consensus / "malachite/exports.py")
        exports = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(exports)
        for fault in (False, True):
            exports.export(tmp, exports.build(fault), 0, 3, 11, fault)
            name = "mal-v0-a3-d11" + ("-fault" if fault else "")
            record(tmp / (name + ".json"), 10733, 11, fault)


if __name__ == "__main__":
    main()
