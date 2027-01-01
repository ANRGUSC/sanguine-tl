# Graph layout, source extraction and correctness of local queries

This follow-up to the [matched study](PAPER.md) separates three questions. Does a storage change recover the residual time after both engines optimize safety? Can the compact checker take source functions as input? Which parts of the query planner are justified independently of experiments?

## Storage design

The earlier 2.36×, 4.20× and 4.13× ratios already used optimized G safe on both sides. Here the SRTL baseline again calls check_research with empty fairness and the Blood command uses safety mode. The measured work constructs a reusable graph, labels every state for CTL AG safe, and checks LTL G safe from the root. The graph already exists as a parsed dense input table. This excludes native exploration, transfer and parsing. Time spent in internal checks remains included.

The SRTL experiment varies two compile-time features independently. Forward CSR places ordered edges with their action and slot in one contiguous vector, indexed by row offsets. Reverse CSR counts incoming edges, computes offsets and fills a flat predecessor index for CTL. Base uses nested rows in both directions. Both keeps the SRTL graph construction algorithm, state interning and edge records. Sanguine has its own table ingestion path and representation. Residual differences cannot be attributed to a programming language. The common code in all four Rust builds includes the experimental abstractions, so base here is a within-branch control.

Each model uses two process blocks per configuration. The model rotates the starting configuration and the second block reverses the order. Discard one warmup per block. Take the median of six within-trial sums, with stage medians computed separately. Gap closed is (base − both) / (base − Blood). RSS includes parsing, setup and repeated trials, taking the higher process peak. Ranges describe repeats on one runner. They are not confidence intervals. The two Malachite cases are related and provide little independent evidence for generality.

The three tables must match the archived input hash, all AG labels from an independent backward traversal, and native witness. Terminal completion adds self-loops at leaves. Only the safety result through the export depth transfers to the original bounded protocol. See the [earlier scope discussion](PAPER.md) for crash assumptions and mutant definitions.

## Source experiment

The [source readers](SOURCE.md) translate straight-line scalar functions into simultaneous updates. The Rust examples reuse previously prepared SRTL direct schedules. They already embody modeling choices about message delivery and state. Extraction removes the need to hand-write the second representation in Sanguine. It does not derive those schedules from arbitrary native actors. The Blood example checks for duplicate delivery under retransmission. Its mutant drops the freshness guard.

Compare compiled and translated successors for every reachable state and input below the horizon, then replay each reported violation against the native transition table. The depth bounds are 12 for Raft, 15 for Malachite and 16 for the channel. The clean result covers those bounds only. Translation is a single diagnostic measurement. Backend timings start with the extracted model and include planner and solver invocation. Each mode has one warmup and three timed trials in rotating order. External comparison and native replay are separate. BFS here runs in Python. The two symbolic encodings differ in integer representation and the Z3 build is pinned for replication. These data cannot rank current solvers in general.

## Formal scope

[Lean 4.36.0 checks](https://github.com/ANRGUSC/sanguine-tl/actions/runs/53062139212) cover [the temporal specification and bounded coverage argument](../proofs/README.md). A local safety failure extends to a lasso under reachability and totality. With fairness such an extension may be inadmissible. Every nonempty fairness list goes to the fallback in the specification. Correctness requires a sound fallback, with no fair execution giving an inconclusive verdict. Compact source checks refuse unsupported fair queries. Coverage at every enabled input below the bound is sufficient for bounded safety. A restricted probe can supply a refutation but cannot certify safety in general. These theorems leave concrete code, translation and the solver trust boundary open.

## Recorded measurements

* [Storage job](https://github.com/ANRGUSC/stateright-tl/actions/runs/53061985504/job/164308942989) used [SRTL 77128783](https://github.com/ANRGUSC/stateright-tl/blob/77128783fdc017d64dcdcd69c567ee9df31e975f/.github/workflows/storage.yml) and Sanguine 2c51e159408d04a0556e2e2b96fc64edd854358d on AMD EPYC 9V45. Raft has 1,062,112 states and 3,184,716 edges, both Malachite cases 13,558 states and 20,349 edges. All four configurations passed both paired tests and both fairness regressions. The separate all-feature library job passed 188 tests with two ignored.
* [Source job](https://github.com/ANRGUSC/sanguine-tl/actions/runs/53062139011/job/164309449822) used [Sanguine fc8825db](../.github/workflows/source.yml) and SRTL e6d83b64e4f4c5cafd7e2cd5a46ccf127bbbfcdf on Intel Xeon 6975P-C. Both jobs used Ubuntu 24.04, rustc 1.100.1 and Blood 0.0.28. The source experiment calls upstream Manyan 936f0e21eff4ac22a2a49e8f314fd66aa0479609 and Z3 5.5.0.0 as separate processes. Compare times only within each job.
* Follow the linked workflows to rebuild. The [storage](evidence/storage.json) and [source](evidence/source.json) arrays are the ordered JSON payloads of STORAGE and SOURCE log lines respectively. The storage array is the results field of the workflow artifact. Run `python3 pilot/research_tables.py` at the project root to validate and regenerate the following tables.

| Graph (ms) | SRTL fast | Forward | Reverse | Both | Blood | Fast / Blood | Both / Blood | Gap closed |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| raft-n3-normal-d9 | 344.9371 | 359.3350 | 292.4833 | 289.1773 | 144.9127 | 2.38× | 2.00× | 27.9% |
| mal-v0-a3-d11 | 1.5628 | 1.2676 | 1.5024 | 1.9618 | 0.3576 | 4.37× | 5.49× | -33.1% |
| mal-v0-a3-d11-fault | 1.5403 | 1.2718 | 1.4921 | 1.8987 | 0.3594 | 4.29× | 5.28× | -30.4% |

| Graph | Variant | Build ms | AG ms | G ms | Total range ms | Peak MiB |
| --- | --- | --- | --- | --- | --- | --- |
| raft-n3-normal-d9 | base | 214.1901 | 131.3942 | 1.3877 | 325.8720–378.3348 | 559.8 |
| raft-n3-normal-d9 | forward | 250.7750 | 112.0740 | 0.3636 | 349.2039–377.5920 | 404.5 |
| raft-n3-normal-d9 | reverse | 237.5061 | 54.3454 | 0.3734 | 280.1997–305.6128 | 506.8 |
| raft-n3-normal-d9 | both | 261.3090 | 26.5333 | 0.3767 | 283.5727–295.5056 | 354.2 |
| raft-n3-normal-d9 | blood | 130.2840 | 12.7646 | 0.0475 | 135.3610–154.6504 | 245.4 |
| mal-v0-a3-d11 | base | 1.0799 | 0.4632 | 0.0290 | 1.5480–1.9192 | 7.7 |
| mal-v0-a3-d11 | forward | 0.8114 | 0.4335 | 0.0287 | 1.2508–1.7328 | 5.6 |
| mal-v0-a3-d11 | reverse | 1.2897 | 0.1849 | 0.0286 | 1.4855–1.5230 | 7.0 |
| mal-v0-a3-d11 | both | 1.8024 | 0.1250 | 0.0288 | 1.6185–1.9770 | 5.9 |
| mal-v0-a3-d11 | blood | 0.2783 | 0.0760 | 0.0033 | 0.3526–0.4140 | 4.5 |
| mal-v0-a3-d11-fault | base | 1.0882 | 0.4556 | 0.0049 | 1.5060–1.9186 | 7.7 |
| mal-v0-a3-d11-fault | forward | 0.8308 | 0.4407 | 0.0051 | 1.2623–1.7405 | 5.7 |
| mal-v0-a3-d11-fault | reverse | 1.2906 | 0.2006 | 0.0049 | 1.4827–1.5190 | 7.0 |
| mal-v0-a3-d11-fault | both | 1.7485 | 0.1412 | 0.0047 | 1.6090–1.9101 | 5.9 |
| mal-v0-a3-d11-fault | blood | 0.2780 | 0.0812 | 0.0008 | 0.3531–0.4120 | 4.5 |

| Model | Fault | States | Pairs | First bad depth | Translate ms | BFS ms | Manyan ms | Z3 ms | Auto ms | Picked |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| raft | False | 60 | 960 | — | 10.735 | 21.167 | 199.721 | 259.885 | 21.432 | bfs |
| raft | True | 96 | 1536 | 6 | 11.611 | 14.531 | 21.547 | 371.133 | 14.572 | bfs |
| malachite | False | 113 | 333 | — | 26.096 | 36.065 | 65.852 | 214.282 | 36.136 | bfs |
| malachite | True | 113 | 333 | 5 | 27.235 | 29.534 | 43.031 | 374.306 | 29.642 | bfs |
| channel | False | 17 | 48 | — | 2.626 | 0.895 | 15.875 | 79.890 | 0.951 | bfs |
| channel | True | 81 | 216 | 2 | 1.037 | 0.840 | 4.334 | 144.752 | 0.902 | bfs |

## Interpretation and next controls

On Raft both CSR changes together reduce median total time by 16.2% and process peak RSS by 36.7%. The AG stage improves by 4.95×, but graph construction costs another 47 ms. The reverse-only result is within 1.2% of both and the timing ranges overlap. On Malachite, forward alone saves about 17–19%. Combining both raises total times by 23–26% despite consistently faster AG. The two directions interact. The reverse index is constructed after graph build, so any change in build time between forward-only and both cannot be a direct charge for creating the index. Allocation history, compiler layout and runner variation remain plausible. Isolate graph construction in fresh processes, replicate across hosts and compare direct dense-ID import with generic exploration before selecting defaults. Keep the features experimental.

All 3,426 state/input pairs agreed with compiled fixtures. The three injected faults first appear at depths 6, 5 and 2. Auto picked the fastest forced mode on all six runs. The Raft and Malachite schedules were already used for calibration. Only the channel adds a new model family here. All three have small alphabets and substantial state merging. Translation can cost more than explicit checking on the channel. Reuse extracted models for repeated queries. The [prior wide-input credit result](PAPER.md) motivates independently varying domain width, horizon, distinct states and arithmetic expressions. It provides no general ranking for arithmetic algorithms.

The [construction study](CONSTRUCTION.md) separates state interning from direct graph import and compares initial and repeated builds.
