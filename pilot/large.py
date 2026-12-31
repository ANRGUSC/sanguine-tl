"""Measure graph construction and AG safe / G safe on identical exported rows.

All three stages are timed inside each native process. Export, parsing, row
comparison, formula construction, witness rechecks, output and teardown are
excluded. The sum covers one build followed by both queries, once per trial.
"""
from importlib.util import module_from_spec, spec_from_file_location
import hashlib
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PIN = "4795efe1ca94afbdf5d173bcadcd386b3ed30c96"
STAGES = ("build", "ctl_ag", "ltl_g", "build_and_both")


def build(src, tmp):
    # Reuse the existing build procedure with this field run's SRTL revision.
    # A scratch manifest keeps both source checkouts and the older benchmark
    # checkout untouched. The normal build verifies HEAD and git diff.
    base = tmp / "large"
    (base / "src").mkdir(parents=True)
    (base / "srtl").symlink_to(src.resolve(), target_is_directory=True)
    for path in ("Cargo.toml", "src/main.rs"):
        shutil.copyfile(ROOT / "protocols" / path, base / path)
    module = spec_from_file_location("protocol_time", ROOT / "protocols/run.py")
    driver = module_from_spec(module)
    module.loader.exec_module(driver)
    driver.PIN, driver.BASE = PIN, base
    driver.BLOOD = base / "target/release/blood-time"
    if "CARGO_TARGET_DIR" in os.environ:
        raise RuntimeError("large benchmark needs the default Cargo target directory")
    driver.build()


def safe_labels(g):
    # AG safe is the complement of backwards reachability from bad states.
    rows = g["edges"]
    if g["initial"] != [0] or len(rows) != len(g["bad"]) or not rows:
        raise ValueError("expected a nonempty single-root graph")
    unsafe = [i for i, x in enumerate(g["bad"]) if x]
    labels = bytearray(b"1" * len(rows))
    if unsafe:
        reverse = [[] for _ in rows]
        for s, row in enumerate(rows):
            for t in row:
                reverse[t].append(s)
        for s in unsafe:
            labels[s] = ord("0")
        for t in unsafe:
            for s in reverse[t]:
                if labels[s] == ord("1"):
                    labels[s] = ord("0")
                    unsafe.append(s)
    if (labels[0] == ord("0")) != bool(g["native"]):
        raise ValueError("native safety mismatch")
    return bytes(labels)


def parse(output, labels):
    lines = output.splitlines()
    if len(lines) != 5 or lines[0] != b"labels " + labels:
        raise ValueError("incomplete safety run or AG labels disagree")
    samples = []
    for k, row in enumerate(lines[1:]):
        rep, build_ns, ctl_ns, ltl_ns = map(int, row.split())
        if k != rep or min(build_ns, ctl_ns, ltl_ns) <= 0:
            raise ValueError("missing or invalid timing")
        samples.append([build_ns, ctl_ns, ltl_ns, build_ns + ctl_ns + ltl_ns])
    medians = dict(zip(STAGES, map(median, zip(*samples[1:]))))
    return dict(warmup_ns=samples[0], trials_ns=samples[1:], median_ns=medians)


def compare(name, g, tmp):
    labels = safe_labels(g)
    path = tmp / "large-table.txt"
    with path.open("w", encoding="ascii") as f:
        f.write(str(len(labels)))
        for bad, row in zip(g["bad"], g["edges"]):
            f.write(f" {int(not bad)} {len(row)}")
            if row:
                f.write(" " + " ".join(map(str, row)))
    directory = tmp / "large/target/release"
    commands = [("srtl", "protocol-time"), ("blood", "blood-time")]
    if hashlib.sha256(name.encode()).digest()[0] & 1:
        commands.reverse()
    reports = {}
    for engine, binary in commands:
        with path.open("rb") as source:
            output = subprocess.check_output([directory / binary, "safety"],
                                             stdin=source, timeout=240)
        reports[engine] = parse(output, labels)
    ratios = {key: reports["srtl"]["median_ns"][key] /
              reports["blood"]["median_ns"][key] for key in STAGES}
    summary = dict(model=name, states=len(labels), edges=sum(map(len, g["edges"])),
                   safe_through=not bool(g["native"]), depth=g["depth"],
                   srtl_over_blood=ratios,
                   median_ns={k: v["median_ns"] for k, v in reports.items()})
    print("LARGE", json.dumps(summary), flush=True)
    return dict(**summary, timings=reports, stage_order=STAGES,
                input_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
