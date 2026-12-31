# Bounded consensus validation

Run from this checkout on Linux with Blood 0.0.28, Python 3.10+, Rust 1.90+
and Git, curl, tar and Clang. Use a fresh SRTL checkout and a clean build
directory. The exporter downloads the Malachite source and verifies its SHA-256.

```sh
export SRTL_ROOT="$(mktemp -d)"
git -C "$SRTL_ROOT" init -q
git -C "$SRTL_ROOT" fetch -q --depth=1 https://github.com/ANRGUSC/stateright-tl.git 4795efe1ca94afbdf5d173bcadcd386b3ed30c96
git -C "$SRTL_ROOT" checkout --detach FETCH_HEAD
blood pkg fetch
python3 pilot/field.py
```

The [pinned native exporters](https://github.com/ANRGUSC/stateright-tl/tree/4795efe1ca94afbdf5d173bcadcd386b3ed30c96/integration/symbolic/consensus)
explore each executable model once. The Raft actor example checks election and
state-machine safety with three servers through eight steps. A three-step control
allows promotion without a majority. The 500,000-state cap aborts the export if hit.
The Malachite matrix runs three real driver instances and models a fourth validator
as Byzantine. It covers six bounded configurations through depths 8, 10 and 24,
each repeated with a missing-lock mutation. The driver checks agreement, decision
validity, driver faults, equivocation and locks. One mutation configuration is
expected to remain undetected at its chosen horizon. Its cap is 100,000 states.

For each exported graph, the native Blood worker traverses all submitted rows,
checks the safety invariant, searches for a bad state and checks G safe on
the same snapshot. All three decisions must agree with the exporter. The first
two witnesses must follow the shortest state sequence replayed by the native
model. The temporal witness must follow enabled snapshot edges, visit a bad
state and close a cycle. Terminal stuttering is allowed at the horizon.
Every reached state has a shortest path within the bound. A longer lasso
describes the finite snapshot only. The exporter is trusted for state equality,
action completeness and label truth. These results establish bounded safety
or demonstrate injected faults. They do not establish protocol liveness.

`pilot-field.json` reports one native exploration-and-label time and one worker
wall time per model, both in milliseconds. Worker time includes process startup,
file parsing, graph traversal, three checks and reply serialization. It excludes
native model execution, Python conversion and independent witness checking.
The two times cover different operations and cannot establish a speedup.

The unmodified example also fails at depth eight. The first exploratory run
stopped at the unexpected result. The regression now checks both sides of
the boundary at depths seven and eight. In the sampled trace, node 1 votes
for node 0, crashes and recovers, then votes for node 2 in the same term.
The model uses unit storage and starts without a remembered vote. This
is a property of the example's recovery model. It does not establish a
failure of Raft with durable term and vote storage.

Graphs with at least 10,000 states also run the matched native comparison.
One warmup precedes three recorded samples. Both engines build the same
integer table and check AG safe and G safe in that order. The combined
time is the median of the three per-trial sums. File parsing, protocol
execution, formula construction and extra witness checks are excluded.
The Blood G atom scan uses reachability already established by exploration.
Do not extrapolate that ratio to general LTL or compare it with the cost of
an optimized direct invariant scan in another system.
