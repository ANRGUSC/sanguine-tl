# Temporal queries on two-phase commit and Raft

Run `blood pkg fetch` and then `python3 protocols/run.py` at the repository root on
Linux with the pinned Blood toolchain, Clang, Rust (edition 2024), Python 3.10+
and Git. The script checks out [Stateright-TL at 5b822db](https://github.com/ANRGUSC/stateright-tl/tree/5b822db061c6e71be3a18e3ead3182fae04a688b),
imports the examples' model definitions and transition functions up to the
property declarations, then builds both drivers in release mode. The generated
local files under `protocols/src` are covered by the upstream MIT license in
`protocols/srtl/LICENSE`. Keep the checkout with these files.

## Fixtures and questions

* [Two-phase commit](https://github.com/ANRGUSC/stateright-tl/blob/5b822db061c6e71be3a18e3ead3182fae04a688b/examples/2pc.rs)
  uses 3, 4 or 5 resource managers. The goal is that every resource manager has
  either committed or aborted. Explore the full reachable graph, including
  repeated message deliveries and self-loops, without symmetry reduction.
* [Raft](https://github.com/ANRGUSC/stateright-tl/blob/5b822db061c6e71be3a18e3ead3182fae04a688b/examples/raft.rs)
  uses the upstream actors, crash policy and unordered nonduplicating network.
  The goal is that at least one server currently has the leader role. The
  two-server fixtures use 6 and 8 transitions. The three-server fixture uses 5.
  Each vertex pairs the concrete state with its step number. The frontier
  admits no new real transition. A path ending there stutters forever.
  This checks a finite horizon with that explicit semantics. A failure at the
  frontier provides no evidence that election can fail forever in unbounded Raft.

The three queries are AG EF goal (can every reachable state still reach the
goal?), F goal on every execution, and F goal under weak fairness of the class
of all real edges changing the vertex ID. The third property disallows
remaining forever at an unchanged state if a change stays available. It does
not impose fairness on each message separately. On layered Raft every real
edge changes the step number, so this fairness assumption is redundant.
This gives a control for the additional cost of enforcing fairness.

## Timing boundary and checks

The Rust exporter enumerates each fixture once. Both processes receive the
same exact rows, including repeated destinations, zero-based local action
slots and a single Boolean goal label per vertex. Each re-explores this
integer-indexed model, checks all vertex IDs and outgoing rows, and uses
Terminal completion. Model execution, input, graph construction, formula
construction and output are outside the query timers. SRTL uses the
`temporal` feature and its serial `Graph::ctl_labels` and `Graph::check` APIs.
Sanguine-TL uses `ctl` and `ltl` with no trial cutoff. The timers include each
engine's internal indexing, product construction and built-in evidence checks.
SRTL obtains its predicate values through callbacks over the supplied tables.
Sanguine-TL receives the tables directly.

Each process runs the same three queries eight times. The first iteration
warms the process, then the script takes the median of seven individual
elapsed times in nanoseconds. Engine order alternates by fixture. The
script compares the full CTL label vector and rejects missing, inconclusive,
unstable or conflicting verdicts. Every LTL counterexample must replay and
satisfy its fairness class while avoiding the goal. These extra replay checks
occur after stopping the clock and operate on the exported model. The script
saves the graph digest, dimensions, CTL labels, verdicts and raw timings in
`protocols/results.json`. This experiment measures temporal decisions on
particular finite graphs. It does not measure frontend or exploration cost,
an implementation's production behavior, or general language performance.

## First native run

[GitHub Actions run 52914543476](https://github.com/ANRGUSC/sanguine-tl/actions/runs/52914543476)
tested [daca110](https://github.com/ANRGUSC/sanguine-tl/commit/daca110cdd98b99eba1d155389ad0f9ec6f4c688)
on Ubuntu x86-64 with Blood 0.0.28, Clang 18.1.3 and rustc 1.100.1.
Cells show median microseconds for **Sanguine-TL / SRTL** and the ratio
of SRTL time to Sanguine-TL time. Higher ratios favor Sanguine-TL.

| Protocol and size | States | Real edges | AG EF | F | Weak-fair F |
|---|---:|---:|---:|---:|---:|
| 2PC 3 | 288 | 1145 | 8.36 / 25.14 (3.01×) | 48.04 / 100.30 (2.09×) | 65.58 / 185.36 (2.83×) |
| 2PC 4 | 1568 | 8257 | 49.64 / 168.83 (3.40×) | 314.80 / 800.04 (2.54×) | 423.97 / 1590.83 (3.75×) |
| 2PC 5 | 8832 | 58145 | 367.51 / 1244.72 (3.39×) | 2084.50 / 5746.15 (2.76×) | 2916.12 / 11274.90 (3.87×) |
| Raft 2, h=6 | 530 | 1172 | 12.53 / 35.81 (2.86×) | 49.00 / 102.58 (2.09×) | 60.92 / 230.40 (3.78×) |
| Raft 2, h=8 | 2465 | 5354 | 65.48 / 170.25 (2.60×) | 77.18 / 358.18 (4.64×) | 156.89 / 1134.49 (7.23×) |
| Raft 3, h=5 | 6282 | 16029 | 164.25 / 561.87 (3.42×) | 846.79 / 2203.80 (2.60×) | 1103.06 / 4377.69 (3.97×) |

All 18 comparisons agreed, including all six CTL label vectors. Across
both processes this covers 252 timed calls plus 36 warmups. In 2PC every
state could reach a decision, yet repeated deliveries could stall progress.
Weak fairness eliminated these counterexamples. In bounded Raft all three
properties failed, since some paths exhausted the step budget without
a leader.

The geometric mean of the 18 ratios was 3.23× on this runner. The largest
ratio (7.23×) was for a redundant fairness constraint on the two-server
Raft fixture. It should not serve as an estimate for other workloads.
The samples share one hosted VM and one process per engine per fixture.
Scheduling, allocation and graph ordering may affect results across runs.
