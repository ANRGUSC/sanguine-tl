# Phase 0 benchmark

On Linux, run these commands from the workspace root after resolving the
Blood packages. The script requires Python 3.10+, Rust 1.90 and the pinned
Blood toolchain. It builds both executables before timing.

```sh
python3 -m unittest discover -s scripts
python3 scripts/benchmark.py --sizes 1 31 10000 1000000 --repeat 3 --output measurements.json
```

For each size n, start at 0. Each state i admits actions 1 and 2 whenever
the resulting state 2i + action is less than n. This tree has n−1 edges,
depth floor(log₂ n), no cycles and no merged paths. Its BFS admission
order is the integer sequence from 0 through n−1.

* Sanguine-TL and the standalone Rust control check every admitted state,
  CSR row boundary, edge target and action against the tree formula.
  They check the range invariant, reachability and replay of n−1,
  and unreachability of n. The Rust implementation uses the standard library
  and does not invoke Stateright-TL.
* Blood's built-in `verify` checks its own invariant verdict, exhaustion,
  state order and edge count. Its public space API does not expose edges.
  It performs fewer checks and supplies a separate reference measurement.

Each sample includes process startup, exploration, checks and teardown.
The script rotates execution order across repetitions. JSON records raw
times and peak RSS per process, plus separate medians. It rejects any
unexpected answer or child failure. A single tree workload cannot establish
general engine parity or predict performance on protocol models.
