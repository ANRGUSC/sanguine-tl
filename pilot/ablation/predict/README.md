# Graph layout selection and Malachite diagnostics

From pilot/ablation, run the following without compiling anything. Python 3.11+ and NumPy suffice. The archived data are independent of the earlier graph study's block order.

    python3 predict/model.py
    python3 predict/pilot.py
    python3 predict/choose.py 13558 20349 2827 4
    python3 predict/diag.py
    python3 predict/heap_report.py
    python3 predict/trim_report.py
    python3 predict/paired.py

choose.py takes vertices, real edges, terminal vertices and AG evaluations. The recommended setting minimizes geometric mean overhead on training data. The experimental ridge model uses log2 vertices, log2(1+mean degree), terminal fraction and log2 queries. Do not interpret it as a validated improvement. model.py holds out each family, keeping clean/fault and all sizes and query counts together. scores.txt gives times in ms, then geometric mean slowdown relative to the case minimum, maximum slowdown, exact wins and number within 10%. Rows under predictions give case, queries, ridge, training-best and fixed split-reserved choices. pilot.py selects from one or two early blocks of the same case and evaluates only on later blocks. Its costs exclude calibration.

## Repeat on Linux x86-64-v3

Use the pinned Rust and Blood builds described in match/README.md, including the updated executable, r19 and the three numbered tables in data. See match/environment.txt. Use the same glibc (2.41) for heap experiments. Run sequentially on an idle host. Save the original logs elsewhere before regenerating.

    python3 predict/models.py
    python3 predict/build.py
    rustc +1.85.1 -Ctarget-cpu=x86-64-v3 -Copt-level=3 predict/bench.rs -o bench
    python3 predict/run.py
    python3 predict/trace.py
    python3 predict/heap.py
    python3 predict/trim.py
    bash predict/sim.sh
    python3 predict/check.py

The new models are small abstract protocols. vote collects one yes/no vote per participant, aborting on any no or committing on unanimity. fork takes left then right forks and releases both. broadcast delivers from any informed sender to any uninformed recipient, retaining parallel choices. ring visits processes cyclically and clears a request at service. Each state numbered 256 modulo 257 is a test violation, not a protocol claim. models.py regenerates the twelve additional BFS tables with an independent backward traversal and records all hashes. Graphs 0/1/2 are Raft, Malachite clean and faulty.

Timing rows give [graph, block, layout, four trials]. Trial columns are repetition, build ns, first AG ns, four AG calls combined ns. AG always rebuilds the reverse index. Drop trial zero. Take medians of sums per process, then medians across four blocks (two shuffled orders and their reverses). One and four calls share the first measurement. flat separates actions from targets, pair uses two inline words, wide uses five, res reserves forward capacity. The six-way experiment uses Rust only. Outputs are validated against full AG labels. First execution overhead and parsing are excluded.

## Instrumentation

All binary probes use the same six monotonic clock calls per trial, checked with mark.c (compile with gcc -shared -fPIC and load with LD_PRELOAD). Build spans calls 1 to 2. AG spans calls 3 to 6 in the port, 3 to 4 in the references. Recheck this assumption for other revisions. The timers in instrumented runs are never used for performance comparisons. Binary names flat/reserve refer to matched Rust and both to original CSR SRTL. blood/updated are original/preallocated Blood.

trace.c interposes glibc entry points. It requires single-threaded benchmarks. Each trace row gives trial, stage (0 build or 1 AG), fresh calls, reallocations, frees, cumulative requested bytes including resizes, address-changing resizes, estimated payload at moved addresses, net and peak change in usable bytes since stage entry, and minor faults from getrusage. Payload uses min(old usable size, new requested size). It is not a physical copy counter. These are host calls, excluding direct mappings and runtime cache hits. No whole-process live heap is inferred. diagnostics.txt gives pooled medians after the initial trial. The separate heap and trim scripts cross four binaries with three settings in six order-balanced blocks per input. Suffix 0 denotes clean timings and 1 separate instrumented trials. heap.txt and trim.txt give median build plus AG ms and minor faults. heap columns are default, mmap threshold 128 KiB and 4 MiB. trim columns are default, trim 32 MiB and trim 32 MiB plus mmap 4 MiB. Explicit thresholds also affect glibc auto-tuning. These settings are experimental, not deployment recommendations.

Valgrind Callgrind 3.24.0 with matching libc debug symbols and headers is required for sim.sh. Simulated columns are instruction references, data references, L1 data misses, last-level data misses and branch mispredictions. Single simulation per binary and graph, median of three retained trials. perf.c records the hardware availability probe. Real counters could not be collected here. On a host with perf access run bash predict/hardware.sh >hardware.txt. It measures one event per launch, printing graph, binary, event (0 cycles, 1 instructions, 3 cache misses, 5 branch misses), trial, stage and count. It exits with a diagnostic if unsupported. No simulator output is used as hardware evidence.
