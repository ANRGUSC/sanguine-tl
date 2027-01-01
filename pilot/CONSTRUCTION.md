# State interning and construction from dense tables

## Question and design

In the [storage experiment](RESEARCH.md), faster predecessor traversal competed with a rise in graph construction time. We now vary how the graph is built, leaving the property, input bytes and per-engine evidence checks fixed. Within each layout, does replacing a temporary hash map with an array help? How much further can we go when the table already carries BFS numbers?

In SRTL, **base** stores nested edge rows and nested CTL predecessors, **both** uses CSR for both. In Sanguine-TL, **blood** uses flat targets and actions. Each build exposes three methods.

1. **generic** calls the normal model interface and uses its ordinary interning machinery. All Rust methods share the same borrowed ResearchTable and bounds predicate. The older benchmark used its own Table, so use only within-run comparisons for attribution.
2. **dense** assigns identifiers by BFS and uses a vector indexed by the state value. In Rust this changes only the temporary lookup structure in the same generic traversal. Blood also specializes to one root, omits generic resource-limit handling and checks discovery order. A speed difference there measures the combined specialization.
3. **direct** reads rows in order, validates the discovery frontier, and constructs an owned graph with parent and action information. It bypasses model callbacks, temporary action buffers and general-purpose interning. Rust still checks resource limits. Both implementations retain their ordinary treatment of deadlocks. Rust materializes terminal stutters, while Blood handles them during checking.

These are experiments on single-root dense tables. A native actor state often lacks such a small key. Assigning one externally could move the same expense upstream. Native exploration, export, parsing, formula setup, row comparisons and external replay are excluded. Consequently none of these ratios estimate the speedup of model exploration or the effect of a language.

## Correctness controls

For direct import the discovered identifiers form the prefix [0,d), initially [0,1). Before consuming row s require s < d. For each target t require t < n. A target below d has already been seen. A target equal to d extends the prefix and its incoming edge fixes its BFS parent. Any larger target is rejected. Visiting every row then proves reachability by induction. The test applies to an already exported bounded table and does not prove completeness of the export against an arbitrary actor model.

The paired harness compares hashes with the earlier study, checks the native path, and compares every AG label with a separate backwards traversal. Each executable checks row order and action identity against the parsed model. A violation must replay. The Rust suite also exercises fairness and graph limits. No new temporal shortcut is introduced.

## Sampling

For each of the three exported tables we rotate the nine build/method combinations by 0, 4 and 8 positions respectively and repeat in reverse. Each cell has two separate processes. The first construction time from each is shown as a separate diagnostic. These are initial trials after parsing, with no attempt to flush OS caches. Each process contributes three subsequent timed trials. The total is the median of six per-trial sums. Stage medians need not add. All times are in milliseconds. MiB is the larger whole-process peak RSS across both blocks, including parsing, prior trials and validation. Total range covers the six retained trials. A median close to another median is weak evidence for a ranking on a shared runner. Stage timings can interact through allocation and cache history.

## Reproduction

* [Rust source, benchmark and workflow](https://github.com/ANRGUSC/stateright-tl/tree/64b3585763191ae13acdd9a940eda451a84dfc77) and [Blood source](https://github.com/ANRGUSC/sanguine-tl/tree/1b4fc12738170929b78e71de32bb42610ffe1b58). Follow the Rust repository's .github/workflows/construction.yml including both checkout paths and release builds. Blood uses SDK 0.0.28.
* [Rust and measurement jobs](https://github.com/ANRGUSC/stateright-tl/actions/runs/53063587132) and [Blood checks](https://github.com/ANRGUSC/sanguine-tl/actions/runs/53063538225). The all-feature Rust library suite passed 188 tests with two ignored. All 33 native Blood tests passed. Two Rust paired builds exercise both nested and flat storage.
* [Raw evidence](evidence/construction.json) reconstructs the workflow artifact from the three CONSTRUCTION log payloads, stage order and checkout revisions. Run `python3 pilot/construction_tables.py` from this branch to check the archived medians, per-trial sums, table identities and native paths against [the earlier run](evidence/storage.json) and regenerate the tables.

The matched runner reported AMD EPYC 7763, rustc 1.100.1 on Ubuntu 24.04. Each of the two Rust builds passed four paired tests and two fairness tests. In total the experiment retained 162 timed triples and separately recorded 54 initial triples.

## Findings

1. In the cleaner Rust intervention, replacing the temporary map with a vector reduces Raft construction from 345.22 to 165.87 ms with nested rows, and from 400.71 to 224.82 ms with both CSR features. These results support the hypothesis that interning accounts for a substantial part of the cost even when input keys are already integers. The vector consumes space proportional to the key range.
2. Direct import brings the nested build to 96.03 ms, close to Blood's 83.18 ms (1.15×). This does not imply similar total times. Nested AG takes 157.39 ms. With both CSR features the build takes 152.25 ms, AG takes 51.55 ms and total time is 204.83 ms versus 124.44 ms for Blood (1.65×). The fastest build can yield a slower combined workload. On clean Malachite the two Rust direct totals are within 1% with overlapping ranges.
3. Initial builds change the inference about storage. For direct Raft import each first nested construction took about 237 ms, each first CSR construction about 127 ms. Their subsequent medians are 96 and 152 ms. All three Raft methods show this reversal. A similar reversal occurs on both smaller tables. This supports measuring allocator reuse and page faults in a future study. It cannot identify their causal contributions. Initial trials and repeated trials agree on the benefits of direct import within each layout.
4. A pre-numbered table is an appropriate target for checked direct import in a graph adapter. Keep ordinary model exploration as the fallback for arbitrary keys and arbitrary discovery order. For large sparse ID ranges use a general map unless a compact, exact mapping is available. Further controls should vary query count per graph, allocation reuse, first-touch policy, and input representation independently. Results here do not justify enabling CSR unconditionally.

## Measurements

### raft-n3-normal-d9 

| Build and method | Build | AG | G | Total | MiB | Total range | First builds |
|---|---:|---:|---:|---:|---:|---:|---:|
| base-generic | 345.2227 | 167.4267 | 1.6419 | 515.7817 | 559.7 | 496.8579–552.2057 | 551.2068, 523.7028 |
| both-generic | 400.7091 | 45.1361 | 0.6451 | 446.4526 | 354.2 | 408.7944–460.2256 | 390.5793, 384.1381 |
| blood-generic | 221.3676 | 24.8983 | 0.0606 | 251.7248 | 245.4 | 233.0380–264.4497 | 232.0924, 222.4072 |
| base-dense | 165.8725 | 145.1161 | 1.2963 | 311.9249 | 562.8 | 301.6645–399.6923 | 323.8270, 325.7365 |
| both-dense | 224.8157 | 48.5043 | 0.6447 | 272.9767 | 324.4 | 265.2042–283.5220 | 200.7392, 196.6967 |
| blood-dense | 110.6019 | 39.1980 | 0.0601 | 148.8188 | 228.5 | 140.3399–152.2404 | 113.4434, 109.0798 |
| base-direct | 96.0341 | 157.3895 | 0.6966 | 254.0916 | 562.7 | 239.0206–297.9184 | 236.5475, 236.7622 |
| both-direct | 152.2534 | 51.5512 | 0.6456 | 204.8256 | 324.4 | 202.4666–206.8284 | 127.5845, 127.2141 |
| blood-direct | 83.1777 | 40.1092 | 0.0605 | 124.4441 | 228.5 | 121.6584–129.8675 | 88.7453, 92.7328 |

* base — generic / dense build 2.08×, generic / direct build 3.59×, generic / direct total 2.03×.
* both — generic / dense build 1.78×, generic / direct build 2.63×, generic / direct total 2.18×.
* blood — generic / dense build 2.00×, generic / direct build 2.66×, generic / direct total 2.02×.

### mal-v0-a3-d11 

| Build and method | Build | AG | G | Total | MiB | Total range | First builds |
|---|---:|---:|---:|---:|---:|---:|---:|
| base-generic | 2.0092 | 0.7205 | 0.0508 | 2.7800 | 7.6 | 2.6998–3.2710 | 3.9711, 3.6013 |
| both-generic | 2.7092 | 0.2360 | 0.0504 | 2.9946 | 5.8 | 2.6248–3.0205 | 2.4223, 2.4153 |
| blood-generic | 0.6137 | 0.1623 | 0.0043 | 0.7803 | 4.3 | 0.7646–0.8256 | 1.0072, 0.9951 |
| base-dense | 1.5604 | 0.7237 | 0.0504 | 2.3345 | 7.6 | 2.2746–2.7815 | 3.4140, 3.0097 |
| both-dense | 1.7901 | 0.3216 | 0.0504 | 2.1733 | 5.7 | 2.1488–2.4689 | 1.9099, 1.9072 |
| blood-dense | 0.2890 | 0.1805 | 0.0043 | 0.4728 | 3.9 | 0.4459–0.5764 | 0.4825, 0.4685 |
| base-direct | 0.6875 | 0.7249 | 0.0510 | 1.4911 | 7.6 | 1.4276–1.9372 | 2.0893, 2.1123 |
| both-direct | 1.1903 | 0.2347 | 0.0503 | 1.4817 | 5.6 | 1.2605–1.4918 | 0.9897, 0.9742 |
| blood-direct | 0.1852 | 0.1642 | 0.0043 | 0.3595 | 3.8 | 0.3363–0.3734 | 0.2998, 0.2818 |

* base — generic / dense build 1.29×, generic / direct build 2.92×, generic / direct total 1.86×.
* both — generic / dense build 1.51×, generic / direct build 2.28×, generic / direct total 2.02×.
* blood — generic / dense build 2.12×, generic / direct build 3.31×, generic / direct total 2.17×.

### mal-v0-a3-d11-fault 

| Build and method | Build | AG | G | Total | MiB | Total range | First builds |
|---|---:|---:|---:|---:|---:|---:|---:|
| base-generic | 2.0295 | 0.7588 | 0.0079 | 2.7738 | 7.6 | 2.7528–3.2794 | 3.8159, 3.6615 |
| both-generic | 2.6269 | 0.2517 | 0.0080 | 2.9038 | 5.8 | 2.5850–2.9253 | 2.4742, 2.3863 |
| blood-generic | 0.6198 | 0.1679 | 0.0016 | 0.7889 | 4.3 | 0.7622–0.8583 | 1.0396, 0.9834 |
| base-dense | 1.5753 | 0.7388 | 0.0076 | 2.3088 | 7.6 | 2.2603–2.7790 | 3.1165, 3.0087 |
| both-dense | 1.7949 | 0.3306 | 0.0079 | 2.1604 | 5.5 | 2.1052–2.2907 | 1.8465, 1.8685 |
| blood-dense | 0.3093 | 0.1704 | 0.0016 | 0.4874 | 4.1 | 0.4690–0.5657 | 0.4824, 0.4618 |
| base-direct | 0.6978 | 0.7456 | 0.0075 | 1.4448 | 7.6 | 1.4091–1.9307 | 2.1176, 2.0465 |
| both-direct | 0.9627 | 0.2664 | 0.0077 | 1.2678 | 5.7 | 1.2089–1.4928 | 0.9730, 0.9547 |
| blood-direct | 0.1697 | 0.1706 | 0.0016 | 0.3460 | 3.8 | 0.3302–0.3640 | 0.2892, 0.2928 |

* base — generic / dense build 1.29×, generic / direct build 2.91×, generic / direct total 1.92×.
* both — generic / dense build 1.46×, generic / direct build 2.73×, generic / direct total 2.29×.
* blood — generic / dense build 2.00×, generic / direct build 3.65×, generic / direct total 2.28×.

