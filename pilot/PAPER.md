# SRTL and Sanguine-TL — comparative lab notebook

## Research question and provenance

How much of a timing difference persists when both checkers receive identical transition tables, perform the same property-specific reductions and produce equivalent evidence? Which implementation choices still explain measurable work? A separate question asks when a compact symbolic representation can avoid explicit exploration.

* [Earlier optimizer experiment](QUERY-PLANS.md) and [SRTL invariant control](https://github.com/ANRGUSC/stateright-tl/tree/research/g-safety/research/g-safety) separate general LTL product construction from a scan. The optimized Rust checker recovered much of the apparent speedup. The upstream invariant BFS produces a different output and can stop early. Exclude it from paired dual-query ratios.
* [Initial larger run](https://github.com/ANRGUSC/sanguine-tl/actions/runs/53022819274) at f9400d2f5d160c3470bb1ab9acd50cb2b2365ca6 on an AMD EPYC 9V45. [Recorded log extracts](evidence/first.json) include the complete coordinator attempts. The larger Raft table took 331.96 ms for optimized SRTL and 139.08 ms for Sanguine to construct and answer both questions. Protocol exploration alone took 11.94 s. The graph workload ratio was 2.39×. Adding the same exploration cost to each median would imply about 1.016×. That arithmetic illustration excludes serialization and is not a measured end-to-end speedup.
* [Instrumented run](https://github.com/ANRGUSC/sanguine-tl/actions/runs/53023183340) at 543021e8d9d31e9f374e31445ba8bf8d4a47bdcd adds a within-Rust control and symbolic projections. All Rust comparisons use [SRTL e6d83b64](https://github.com/ANRGUSC/stateright-tl/tree/e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf). The workflow records host and compiler data. Never pool different runner medians into a single ratio.
* Review found a counterexample in the new streaming API at the instrumented revision. An export with roots [0,1] and a bad second root could violate a request specifying only root 0. The fix rejects mismatching roots before calling the worker. All timed exports have the matching single root [0], checked separately by the timing oracle. The regression remains in test_planner.py.

## Experiment A — native protocol export and graph checking

The three-server Raft actor example explores depth 9. The Malachite driver has three honest instances and a modeled Byzantine fourth validator, through depth 11. The control removes locking. Native export is timed separately and produces dense BFS IDs, truth labels, transitions and a native witness. Only safety through the bound transfers directly to the native protocol. In particular the Raft example permits loss of voting state across a crash. Its counterexample is about the example. Neither a protocol defect nor unbounded correctness follows.

Every table is checked for reachability, depth layers, frontier shape, native verdict and path. The bounded adapter evaluates invariant, reach and G safe in the Blood worker and checks native evidence. The paired benchmark separately sends exactly the same table bytes to both binaries. A Python backward-reachability oracle checks every AG label. Targets with no outgoing edges stutter. Edges to the truncated frontier are genuine, while added stutters implement table completion only. See [scale harness](scale.py), [Blood binary](../bench/protocol.blood) and [Rust binary](https://github.com/ANRGUSC/stateright-tl/blob/e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf/research/g-safety/src/main.rs).

For graph build + AG + G, two process blocks per engine run in forward and reverse order. Each discards one warmup and retains three trials. The total is a median of six per-trial sums. The Rust fast mode uses check_research, the exact atom shortcut used by check_planned. Sanguine safety mode uses its existing atom specialization. Both retain a reusable graph. Input parsing, export, setting up formulas and external replay are outside the timers. Internal checks are included. RSS is maximum resident memory of the entire process as reported by GNU time, including setup and parsing. Plans-mode RSS includes both algorithms. It cannot isolate planner memory.

For query-only comparisons each binary alternates stock and planned order on one graph, with two warmup pairs and six measured pairs. The split conjunction and ¬F bad are equivalent rewrites of G safe. The transition check forbids real self-loops, the initial test checks the safe root, and F safe exercises fallback. Early counterexamples can exaggerate scan gains. Root checks are timer-sensitive. Comparisons between languages include precomputed truth tables on the Blood side and Rust closures on the other.

## Experiment B — isolating a representation cost

[SRTL graph](https://github.com/ANRGUSC/stateright-tl/blob/e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf/src/temporal/mod.rs) stores per-state outgoing vectors with optional actions and slots. [Sanguine](../core/graph.blood) keeps offsets, targets and actions in separate contiguous arrays. SRTL materializes completion edges. Sanguine handles stutters during analysis. Both intern states. The [SRTL CTL routine](https://github.com/ANRGUSC/stateright-tl/blob/e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf/src/temporal/ctl.rs) pushes predecessors into a vector per vertex, polls limits and stores subformula values. The [Blood routine](../core/ctl.blood) counts predecessors, prefix-sums offsets and fills one contiguous reverse array.

[layout.rs](layout.rs) compares the two reverse-index construction strategies on identical rows within a single optimized Rust executable. The propagation algorithm is shared. It checks all labels on every trial and compares final labels with the independent Python oracle. Two warmup pairs precede six measured pairs in alternating order. Index construction includes temporary allocations and excludes destruction of the final index. With no bad states the propagation phase only copies and scans labels. The comparison isolates the combination of data layout and construction algorithm. It cannot separate allocation count, cache behavior and compiler optimization. It does not measure the outgoing graph representation, model construction, hash function, or all of CTL.

## Experiment C — compact transition systems

The [planner](planner.py) checks query semantics before cost. It reduces eligible state formulas to a bounded bad-state predicate, then the [generic driver](generic.py) selects Python tuple BFS or solver encodings. These measurements are separate from the native Blood BFS used by the older named-component CLI. The threshold uses the potential input tree, which overestimates distinct tuples when events merge or stutter. A small probe can prove a violation only. No partial search certifies bounded safety. Safe solver answers rely on correct translation and solver behavior, and every violation is replayed.

The fourth model is a parameterized two-phase commit coordinator. For four participants at depth six there are one million length-six input words. The clean BFS reached just 163 tuples. In the first run clean BFS took 5.45 ms of search, versus a 2.08 ms probe and 6.45 ms Manyan attempt in auto. These are single diagnostics. All four modes detected commit without unanimity in the faulty variant. Replay against an independent vote dictionary checks the omitted participant. This is not a network or crash-recovery model.

The [consensus projections](projections.py) are explicitly encoded schedules, independent of the exported graph tables. Compare every reachable state/input pair up to the bound against the pinned Rust step function. Replay solver witnesses against its returned transitions. Raft uses two competing candidates and a common voter in a single term, with an injected vote-memory fault. Malachite uses a single round, staged deliveries and a silent fourth validator, with an injected missing lock. Projection agreement validates translation within these schedules. It does not establish equivalence to all native executions. See [Raft restrictions](https://github.com/ANRGUSC/stateright-tl/tree/e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf/integration/symbolic/direct/raft) and [Malachite restrictions](https://github.com/ANRGUSC/stateright-tl/tree/e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf/integration/symbolic/direct/malachite).

Each compact timing includes planning, bounds checks, solver subprocesses when used and internal replay. It excludes model construction, oracle generation and extra Rust replay. The four backends rotate order over one warmup and three measured attempts each. The search budget is eight seconds. Stop on unknown and withhold that cell's median. These exploratory data do not train or validate a universal cost model.

## Fairness and evidence requirements

A bad prefix refutes G p under fairness only if some fair execution extends it. [SRTL regression](fairness.rs) supplies an explicit enabledness condition at a bad terminal with no matching action. With no fairness a counterexample exists. Under the condition only retrying runs are fair, so G p holds. If the impossible requirement applies everywhere, SRTL reports NoFairBehavior. A violated formula must replay, meet fairness and evaluate false on the returned lasso.

[Sanguine LTL regressions](../core/ltl_tests.blood) distinguish retry from completion. Action enabledness comes from a matching outgoing edge. In a finite total graph, a prefix can reach a bottom strongly connected component. A recurrent tour of all its edges meets every such action class. A particular first-edge cycle can still be unfair. Strong completion forces a retry violation to extend through completion in Terminal mode. TLC stuttering can change liveness when progress is absent. The planner deliberately delegates every nonempty fairness set, including simple invariants. The compact solver path declines fairness even when a solver is forced.

No claim of complete implementation verification is warranted. These are targeted regressions and cross-checks. They cover weak versus strong obligations, terminal versus TLC completion, an impossible low-level fairness relation, budget exhaustion, malformed fairness and rejection of mismatched roots. The new paths are outside the SRTL kernel proof.

## Reproduction and data

The [workflow](../.github/workflows/integrated.yml) contains the pinned tools and commands. [Scale samples](evidence/scale.json) include table hashes, label hashes, witnesses, measured blocks, warmups, raw query pairs, layout pairs and process peaks. [Projection samples](evidence/projections.json) include model-source hashes, selected backends, attempts, unknown results and replayable input prefixes. Run `python3 pilot/report.py` for the following tables. The two experiments run in separate jobs. They should not be compared as if timed on one machine.

The instrumented graph job ran on AMD EPYC 9V74. The projection job ran on Intel Xeon Platinum 8573C.

### Matched graph workloads

Times are milliseconds. RSS is the maximum across two process blocks in MiB.

| Graph | States | Edges | Engine | Build | AG | G | Combined | RSS |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| raft-n3-normal-d9 | 1,062,112 | 3,184,716 | srtl | 280.3322 | 161.6838 | 1.4754 | 443.6833 | 559.8 |
| raft-n3-normal-d9 | 1,062,112 | 3,184,716 | sanguine | 171.9253 | 16.9775 | 0.0542 | 189.5797 | 245.4 |
| mal-v0-a3-d11 | 13,558 | 20,349 | srtl | 1.5064 | 0.5934 | 0.0406 | 2.1437 | 7.7 |
| mal-v0-a3-d11 | 13,558 | 20,349 | sanguine | 0.4210 | 0.1110 | 0.0039 | 0.5365 | 4.5 |
| mal-v0-a3-d11-fault | 13,558 | 20,349 | sanguine | 0.4304 | 0.1170 | 0.0016 | 0.5597 | 4.5 |
| mal-v0-a3-d11-fault | 13,558 | 20,349 | srtl | 1.5234 | 0.6173 | 0.0064 | 2.1321 | 7.7 |

### Within-engine speedup

Stock median divided by planned median. Values below one are slower.

| Graph | Engine | G | Conjunction | Exclusion | Edge | Initial | F control |
|---|---|---:|---:|---:|---:|---:|---:|
| raft-n3-normal-d9 | srtl | 887.84× | 313.15× | 580.03× | 2664.91× | 130283.79× | 1.00× |
| raft-n3-normal-d9 | sanguine | 1.00× | 271.74× | 371.91× | 1511.89× | 38329.14× | 1.00× |
| mal-v0-a3-d11 | srtl | 68.71× | 23.10× | 44.00× | 18.74× | 6406.40× | 0.99× |
| mal-v0-a3-d11 | sanguine | 1.00× | 9.09× | 10.36× | 5.66× | 924.14× | 1.00× |
| mal-v0-a3-d11-fault | sanguine | 1.02× | 83.18× | 95.39× | 5.19× | 1057.08× | 1.00× |
| mal-v0-a3-d11-fault | srtl | 484.90× | 180.61× | 338.79× | 20.07× | 8249.57× | 1.00× |

### Reverse-index control in Rust

Milliseconds per index and propagation. Ratio compares median sums.

| Graph | Nested build | Nested AG | CSR build | CSR AG | Nested / CSR |
|---|---:|---:|---:|---:|---:|
| raft-n3-normal-d9 | 56.3283 | 11.3243 | 14.7114 | 1.3438 | 4.12× |
| mal-v0-a3-d11 | 0.2489 | 0.0042 | 0.0534 | 0.0079 | 4.13× |
| mal-v0-a3-d11-fault | 0.2516 | 0.0098 | 0.0546 | 0.0113 | 3.96× |

### Restricted schedule timings

Milliseconds per query. The last column lists selected engines in recorded auto trials.

| Schedule | Fault | Depth | Pairs | BFS | Manyan | Z3 | Auto | Choice |
|---|---|---:|---:|---:|---:|---:|---:|---|
| raft | False | 12 | 960 | 27.2254 | 238.8030 | 359.1878 | 240.1505 | manyan |
| raft | True | 12 | 1536 | 19.8048 | 29.8776 | 447.0356 | 30.4497 | manyan |
| malachite | False | 15 | 333 | 57.1111 | 83.9511 | 278.3057 | 88.4149 | manyan |
| malachite | True | 15 | 333 | 39.3984 | 58.3838 | 478.6009 | 55.4222 | manyan |

## Findings that the data support

1. **Avoiding products transfers between implementations.** Both planners accelerate the split invariant by over 250× on the instrumented Raft table. Sanguine already specialized G of an atom. Gains are query-only, after exploration and without fairness.
2. **After matching the algorithm, construction and CTL dominate.** The Raft build and CTL median gaps were about 108 and 145 ms. The G gap was 1.4 ms. Stage medians need not sum to the median total. Sanguine used 44% of SRTL's peak process memory in this workload. Heap attribution requires allocation profiling.
3. **Reverse adjacency matters within one language.** Switching from nested predecessor vectors to a counted flat index in the standalone Rust control reduced combined index and propagation time about fourfold. On clean Malachite the propagation itself was slower in the flat variant. These data support a contribution from layout and construction strategy. To estimate how much of the checker gap it explains, switch just the reverse index inside SRTL while keeping evidence, polling and metadata intact.
4. **Graph reuse determines practical savings.** Initial exploration of Raft is orders of magnitude more expensive than the optimized scan. Measure repeated query batches and include export, transfer and replay before making end-to-end claims.
5. **No general winner on individual queries.** Early exits, predicate shape and how labels are supplied matter. The first SRTL Raft fallback control rose from 110.08 ms to 119.00 ms. The instrumented pair was 149.45 ms and 149.05 ms. Repeat on independent hosts before estimating an overhead bound.
6. **The first cost policy missed all four restricted schedules.** It picked Manyan on input-tree size. BFS was faster in every cell, by 8.77× relative to Manyan on clean Raft. Millions of input words can lead to just dozens of tuples. Follow-up results on those cases are calibration data.

## Revised policy and new control

[Follow-up run](https://github.com/ANRGUSC/sanguine-tl/actions/runs/53023647281) at e282f76243df2d7fccf17b5de563b31a8e90324d. For a wide tree with at most 32 choices the probe now tries all inputs, with a limit of 4,096 examined transitions. Unfinished work cannot prove safety. A regression places the first violation on step 129 just beyond the work limit. For larger alphabets the probe remains deliberately incomplete. Deduplication assumes time-homogeneous transitions with all relevant history in the tuple.

[Credit accounting](credit.py) is a synthetic stress control added after observing the first policy miss. A sender with 512 credits faces two requests with 384 choices each. Clean accounting clips both counters at the grant. The mutant counts a partially fulfilled request in full. All 147,456 distinct reachable source/input pairs per variant are compared with a direct subtraction-based implementation. The clean equality is easy for symbolic simplification. This tests wide inputs. It cannot establish speedups for whole protocols. The explicit comparator here is interpreted Python.

### Adaptive policy and credit control

| Model | Fault | BFS ms | Manyan ms | Z3 ms | Auto ms | Auto choice |
|---|---|---:|---:|---:|---:|---|
| raft | False | 34.2093 | 273.3886 | 406.8705 | 34.4630 | bfs |
| raft | True | 24.1794 | 38.1121 | 540.4899 | 24.3295 | bfs |
| malachite | False | 71.3400 | 96.3877 | 343.4471 | 71.2039 | bfs |
| malachite | True | 49.9440 | 70.1146 | 560.5775 | 49.7417 | bfs |
| credit | False | 458.9291 | 5.7134 | 26.7317 | 5.8152 | manyan |
| credit | True | 122.6969 | 6.7486 | 64.6482 | 6.8098 | manyan |

### Replication of the matched graph workload

| Model | SRTL ms | Sanguine ms | SRTL / Sanguine |
|---|---:|---:|---:|
| raft-n3-normal-d9 | 296.0112 | 125.3226 | 2.36× |
| mal-v0-a3-d11 | 1.4587 | 0.3471 | 4.20× |
| mal-v0-a3-d11-fault | 1.4382 | 0.3483 | 4.13× |

The revised auto policy chose the fastest measured forced backend on all six calibration and stress cases. On clean credit it took 5.82 ms versus 458.93 ms for Python BFS (78.9×). With the injected fault it took 6.81 ms versus 122.70 ms (18.0×). The four restricted consensus times were within 1% of the corresponding forced BFS medians. Comparisons use within-job ratios. A trigger derived from these examples needs an independent suite before promotion to a default.

The [adaptive trials](evidence/adaptive.json) retain backend attempts, statuses and inputs. The [replication](evidence/replicate.json) retains raw timings. Input hashes, every AG label hash and native witness IDs matched the first instrumented run. The Raft ratio across the three paired jobs was 2.39×, 2.34× and 2.36×. These jobs differ in host hardware, so report the range. See [runner details and test counts](evidence/hosts.json).

## Proposed paper design

Separate three estimands. First, quantify the benefit of compiling local formulas to scans within each checker. Second, estimate the remaining graph workload difference after matching query plans, then use within-language ablations to identify mechanisms. Third, measure selection regret against the fastest successful backend on compact models. Treat failures, unknowns and timeouts as separate outcomes. Report time to first replayable failure separately from complete safety checks.

Before submission, freeze disjoint calibration and evaluation protocols. Include safe cases and faults at early and late depths, with fair liveness and nested branching queries kept separate. Repeat in randomized order on controlled machines with fixed cores, record dependency locks, and retain per-run allocations, instructions and cache misses. Check query batches over a single graph to find when saved analysis time pays for graph storage. A direct fully native comparison requires comparable model implementations and full exploration costs. The present results do not settle that question.

See the [CSR and extraction follow-up](RESEARCH.md) for the storage ablation, source checks, proofs and raw measurements.
