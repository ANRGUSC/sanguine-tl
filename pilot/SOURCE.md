# Checking source transitions

The planner accepts a compact transition system or a graph. The new source readers generate the compact form directly. No manually written tuple-update expression or precomputed graph is needed for an accepted source function. Compilation, comparison and execution of native fixtures are separate CI controls.

## Run

From the project root with Python 3.10+ try the stop-and-wait example.

```sh
python3 pilot/from_source.py extraction/channel.blood --width 3 --choices 3 --depth 16
python3 pilot/from_source.py "$SRTL_ROOT/integration/symbolic/direct/raft/step.rs" --choices 16 --depth 12
```

Use the SRTL revision pinned in [source.yml](../.github/workflows/source.yml). The command checks G safe, emits JSON, and exits with 0 for safe through the bound, 1 for a replayed counterexample or 2 for unknown or invalid input. The default is auto. Select --backend bfs, manyan or z3 to force a backend. Set MANYAN and Z3 to the corresponding executable paths. The command parses text without compiling or executing the source. Use only a well-typed standalone function accepted by its own compiler. The reader is a restricted translator and cannot replace compiler validation.

For other properties, import check_source from from_source with pilot on the Python path. Supply the [planner request](INTEGRATED.md), including every fairness condition. Fairness or a nonlocal temporal operator outside the supported fragment requires the graph checker. An unknown verdict is never a safety claim.

## Transition contracts

* Rust accepts a standalone step function from a fixed array of u64 plus a u64 input to the same array type. The state starts at zero. The final word being nonzero signals a hazard. The body can bind immutable local names and return an array literal. It can index states at constant positions, use comparisons, arithmetic (+, *, / and %), Boolean connectives and scalar conditionals. Divisors must be positive constants. No macros, function calls, references, loops, dynamic indexing or mutable state.
* Blood accepts a single namespace and the exact vector signature in [channel.blood](../extraction/channel.blood). Supply the vector width explicitly. Each line binds an immutable name to a simple expression or conditional. Use u64 literals, fixed vector indices and at most one binary operation per simple expression. The result is a vector of local names. No comments, mutation, general library calls or implicit effects. All actual inputs must have the specified width.
* In both cases the input alphabet is the range from zero to choices minus one. Depth counts transitions and includes checking the initial state and final frontier. Bounds must rule out negative numbers, division by zero and results beyond signed 64-bit maximum. Unsupported or potentially overflowing terms fail closed. This is conservative and may reject valid programs.
* The compact representation encodes simultaneous updates over a mathematical tuple. Exact tuple equality is essential. Time, nondeterminism and persistent effects must be included explicitly. With multiple agents, a hand-selected scheduler encoded by the step function restricts the executions covered.

## Test boundary

The native Blood oracle and pinned Rust programs are trusted fixtures compiled only by the test harness. For each case we enumerate reachable source states using extracted transitions. We compare every successor for every allowed input through the requested horizon with the compiled transition from that same state. With matching initial states and input alphabets this establishes bounded differential agreement by induction on the sequence length. The input-to-verdict path itself has no dependency on that enumeration. The extra native replay checks solver witnesses. A successful comparison cannot establish correctness for a different source, an omitted action, a longer horizon, or an unrestricted network model.
