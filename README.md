# Sanguine-TL

[![HOL Blood scan](https://img.shields.io/endpoint?url=https%3A%2F%2Fhol.org%2Fapi%2Fregistry%2Fbadges%2Fblood%2Fawesome-sanguine-tl)](https://hol.org/registry/blood-lang/awesome-sanguine-tl/trust?utm_source=hol_marketplace&utm_medium=blood_badge&utm_campaign=blood&utm_content=awesome-sanguine-tl&utm_term=awesome_blood)

[Blood Registry listing](https://hol.org/registry/blood-lang/awesome-sanguine-tl)

Sanguine-TL is a research project at USC ANRG on temporal model checking for [Blood](https://github.com/anomalyco/blood). It supports exact exploration, safety, reachability, nested CTL and fair linear temporal logic (LTL).

The project builds on experience with [Stateright-TL](https://github.com/ANRGUSC/stateright-tl) and the [Stateright Frontends Blood client](https://github.com/ANRGUSC/stateright-frontends/tree/main/blood). The native prototype has no implementation-level proof.

## Model check code in other languages with Stateright Frontends

**Use [Stateright Frontends](https://github.com/ANRGUSC/stateright-frontends) to run Sanguine-TL as a model-checking backend for code written in Go, C, C++, Java, Python, JavaScript and TypeScript.** Blood and Rattle frontends are also available. You do not need to rewrite the implementation in Blood: write a finite-state verification harness using the client library for your language, call the implementation's transition functions, and explicitly enumerate initial states, enabled actions, successor snapshots, properties and fault or fairness choices. The frontend sends the resulting state graph and proposition valuations to Sanguine-TL using a versioned protocol and translates returned witnesses into replayable paths or cycles.

- [Frontend repository, language examples and installation](https://github.com/ANRGUSC/stateright-frontends)
- [Interactive tutorials and language documentation](https://anrgusc.github.io/stateright-frontends/)
- [Native Sanguine bridge and installation prerequisites](adapter/README.md)
- [Explicit Sanguine-TL backend integration](https://github.com/ANRGUSC/stateright-frontends/pull/25)

With a Frontends checkout containing the explicit backend integration, install the optional native worker using `bash tools/install-sanguine.sh /path/to/sanguine-tl` and add its bin directory to PATH. Select `backend="sanguine-tl"` in Python (or the corresponding language-specific option) rather than masquerading as Stateright-TL:

```sh
python3 python/channel.py sanguine-tl Terminal 4 0
```

Sanguine-TL can check invariants, reachability, recovery, LTL, CTL* and supported fairness assumptions on the submitted model. Limits or unsupported requests are inconclusive; a model-checking result is only as sound as the harness's finite state representation and environment assumptions. The standalone TLA+ frontend uses a separate Rust integration.

## Run the prototype

Use Linux x86-64, Blood 0.0.28 with its adjacent std-store, Git, Clang 16+, Python 3.10+ and a recent stable Rust compiler. The [native workflow](.github/workflows/native.yml) pins the Blood archive by SHA-256. From this checkout run

```sh
blood pkg fetch
blood check --frozen
BLOOD_NO_VERDICT_CACHE=1 blood test --frozen --engine native --show-output
python3 -m unittest discover -s scripts
python3 scripts/benchmark.py --repeat 3
```

The [routes test](core/graph_tests.blood) has two distinct initial states. The shortest violation starts at 10 and reaches 3 via 2, one step sooner than a path from 0. The test also checks that replay rejects changed roots, disabled actions and changed destinations.

## Query an exact model

Pass an exact `verify.Spec` to `sanguine.explore(spec, sanguine.Limits {})`. The explorer calls the model directly. It does not import a previously explored `verify.Space`. It retains one graph for subsequent queries.

| Operation | Result |
|---|---|
| `sanguine.invariant(spec, g)` | Verified if no reachable state fails the model's checks, otherwise Violated with the first failing state ID |
| `sanguine.reach(g, target)` | Witness with a state ID or Unreachable for an exact state value |
| `sanguine.path(g, id)` | Shortest path of state IDs, including the initial and final states |
| `sanguine.replay(spec, g, id)` | Re-executes the recorded action slots and checks the initial state, actions and destinations |

Use the same deterministic model throughout. Equality and hashing must agree and distinguish all relevant behavior. Replay requires equality on actions and stable action order. It checks an execution only. An invariant result depends on the checks supplied by the model. With no checks the conjunction is vacuously true.

Treat the graph as immutable. Its arrays are publicly accessible and the implementation cannot detect arbitrary mutations or a mismatched model. State IDs are ordered by breadth-first discovery, with the distinct roots first. For state i, the half-open interval from `offsets[i]` to `offsets[i+1]` indexes parallel arrays of targets and actions. The explorer keeps explicit self-loops and parallel edges. It adds no synthetic transitions.

The `states`, `edges` and `depth` limits default to zero (unlimited). Depth is the maximum shortest distance from any root. A bound prevents completion only when additional work would exceed it. An empty initial set or a truncated exploration makes both queries Inconclusive. Treat incomplete rows as partial data. The explorer retains all discovered states and transitions, so use limits for large models.

## Evidence and scope

The [small graph suite](checks/relation_tests.blood) enumerates all 512 directed relations over three vertices with initial vertex 0. It compares reachability and path lengths against a direct calculation, checks every reachable adjacency row, replays each witness and compares safety with Blood's built-in explorer.

The [benchmark](bench/README.md) checks trees through one million states. It records wall time and peak resident memory in `measurements.json`. Small memory readings may reflect the launching process. The [first tree run](https://github.com/ANRGUSC/sanguine-tl/actions/runs/52911350697) used three repetitions per size and engine.

| One million states | Median wall time | Median peak RSS |
|---|---:|---:|
| Sanguine-TL | 101.302 ms | 107,572 KiB |
| Blood verify | 106.063 ms | 111,540 KiB |
| Standalone Rust control | 167.772 ms | 114,492 KiB |

These measurements include startup, checks and teardown. The Rust control is a separate implementation. Blood verify performs fewer checks. This synthetic result establishes feasibility on one runner. Comparison with Stateright-TL on protocol workloads remains open.

## Temporal queries

The same graph can answer two different questions about a pending request. Must every execution eventually reach an acknowledgment (F Ack)? Does every reachable state retain some route to acknowledgment (AG EF Ack)? A retry loop with an exit to Ack can violate the first property while satisfying the second.

For an exact graph `g`, let `ack` be a Boolean vector in BFS state order. In a package depending on `sanguine`, use

```blood
let eventual = sanguine.ltl(g, false, sanguine.LtlQuery {
    formula: [.Atom(0), .F(0)],
    atoms: [ack.clone()],
})
let recovery = sanguine.recover(g, false, ack)
```

The second argument chooses completion. False adds a synthetic self-loop only at dead ends (Terminal). True permits a synthetic self-loop everywhere (Tlc). Explicit self-loops always remain. The synthetic step satisfies no step predicate or fairness action.

### CTL and recovery

[CTL](core/ctl.blood) uses a reverse adjacency index and work queues. Call `sanguine.ctl(g, tlc, atoms, nodes)`. Each atom row has one Boolean per graph state. Nodes form a postorder list with zero-based references to earlier nodes. The last node determines the result. Use `[.Atom(0), .EF(0), .AG(1)]` for AG EF of the first atom. Boolean connectives, EX, AX, EF, AF, EG, AG, EU and AU can be nested. Binary operators use named fields such as `.EU { left: 0, right: 1 }`.

A decision includes all final state labels. Verification requires every initial state to satisfy the query. A CTL violation identifies a failing initial state. For AG EF, the specialized recovery query gives the first BFS state from which the goal is unreachable. Use `path` and `replay` to inspect a shortest path to this trap. CTL does not apply fairness assumptions.

### LTL and fairness

[LTL](core/ltl.blood) checks every fair execution from the initial set. Use the same postorder conventions with Top, Bottom, Atom, Step, Not, And, Or, X, F, G, U, W and R. Atom predicates apply at the source state. Each Step, weak or strong row contains one Boolean per original edge, in graph order. A fairness class is enabled when at least one outgoing edge belongs to it.

* Weak fairness requires an infinitely often taken action from the class if it remains continuously enabled from some point onward.
* Strong fairness requires infinitely many occurrences if the class is enabled infinitely often.

The product explores possible next-time truth values. Recurrence conditions for eventualities and their duals exclude indefinitely postponed obligations. The [cycle search](core/fair.blood) uses iterative strongly connected component decomposition and prunes recurrent edges that would force an impossible strong fairness response. The finite prefix may still use such edges.

A violation returns a root, a prefix and a nonempty repeatable cycle. Entries are graph edge indices. The sentinel `g.targets.len()` denotes a synthetic step. `sanguine.ltl_replay(spec, g, tlc, result)` re-executes the path and checks closure. It cannot establish the truth of a formula or the fairness of a changed query. See the [fair retry and replay tests](core/ltl_tests.blood).

**Resource limits.** Enumeration grows exponentially with the number of independent next-time obligations. The implementation allows up to 63 such bits and defaults to 10 million valuation trials including rejected guesses. Set `max_nodes`, `max_edges` and `max_trials` explicitly for large models. Zero disables the corresponding budget. Product limits do not bound memory for the original graph, fairness rows or all temporary allocations. Partial graphs, malformed queries, unsupported width, exhausted budgets and absence of any fair execution produce Inconclusive. Inspect the LTL reason before using a result.

### Validation

* [CTL oracle](core/ctl_tests.blood) compares nine formulas over all 512 three-state relations, eight goal sets and two completions. All three vertices are roots. The until guard depends on the graph mask. Recovery is checked separately.
* [Fair-cycle tests](core/fair_tests.blood) include all 4,096 labelings of one required class and one triggering and responding pair on a complete two-vertex graph, plus a 20,000-state chain.
* [Cross-logic tests](checks/temporal_tests.blood) use vertex zero as the sole root. They check seven equivalences across the same relation, goal and completion ranges and replay every returned LTL violation. These comparisons use no fairness.

## CTL*, diagnostics and frontend support

Use [ctl_star](core/star.blood) for nested path quantifiers with state atoms. Supply child nodes before their parents, a state formula at the root and shared fairness classes across quantifiers. The [examples](core/star_tests.blood) exercise the optional per-state audit, which shares LTL and SCC code with the optimized evaluator. A failing initial state identifies where a formula fails. A single path need not explain a branching-time failure. Product limits apply separately to each evaluation.

[Grouped diagnostics](core/groups.blood) use caller-supplied keys. Check coverage before interpreting empty groups. Finite state and edge scans can be complete. Temporal groups sample counterexamples and do not enumerate all failing behaviors.

Build the worker with `blood build --release --frozen wire.main -o /tmp/sanguine-worker`. The [Python bridge](adapter/README.md) connects it to both Stateright wire formats and can compare two Rust engines on the same rows. Run `python3 -m unittest discover -s adapter -v` for local validation. The native workflow supplies the executables and frontend for integration tests.

## Temporal performance

[Two-phase commit and bounded Raft](protocols/README.md) gave matching results on all 18 comparisons. The geometric mean ratio of SRTL time to Sanguine-TL time was 3.23 across these query medians on one runner. This excludes graph construction. Weak fairness changes the two-phase commit verdict and is redundant on the layered Raft graphs.

## Earlier exploration comparison

The separate [comparison branch](https://github.com/ANRGUSC/sanguine-tl/tree/14825431d8153eaf4e959002ee2c81104c0cb6e1) pins [Rust Stateright-TL](https://github.com/ANRGUSC/stateright-tl/commit/5b822db061c6e71be3a18e3ead3182fae04a688b) and uses Sanguine-TL from phase 1. Both retain an exact graph, validate every row against the model, check a range invariant, find a reachable target, rule out an absent target and replay a shortest path. All times include process startup and teardown. Both use 64-bit state and action values. The binary tree has explicit leaf self-loops to avoid differences in terminal completion. On the ring each vertex has edges to its next two successors modulo the size.

[Measurements and raw samples](https://github.com/ANRGUSC/sanguine-tl/actions/runs/52912959514) use six alternating trials per engine and configuration on one hosted Linux runner. The medians below cover the complete workload. Peak RSS at 10,000 states coincided with the launch overhead and is omitted.

| Graph | States | SRTL ms | Sanguine-TL ms | SRTL KiB | Sanguine-TL KiB |
|---|---:|---:|---:|---:|---:|
| Tree | 10,000 | 3.08 | 1.44 | — | — |
| Tree | 100,000 | 29.62 | 12.36 | 26,786 | 16,232 |
| Tree | 1,000,000 | 451.14 | 142.95 | 263,436 | 131,816 |
| Ring | 10,000 | 3.40 | 1.73 | — | — |
| Ring | 100,000 | 32.56 | 11.27 | 26,834 | 16,488 |
| Ring | 1,000,000 | 487.70 | 145.55 | 263,504 | 138,984 |

SRTL stores outgoing vectors per state. Sanguine-TL packs edges into contiguous arrays. Storage, allocation, hashing, checks and compiler behavior all differ. This experiment cannot attribute the timing difference to any one factor. The temporal experiment above measures a separate workload.

## Experimental dispatch

The [integrated planner](pilot/INTEGRATED.md) accepts one frontend query
and a compact transition model, a complete graph or a bounded protocol export.
Use it for new models. It can select exact tuple BFS, Manyan or Z3 for
bounded state safety. Its BFS runs in Python. The [original experiment](pilot/README.md)
retains generated native Blood kernels for three named component families.

The opt-in Blood API sanguine.ltl_planned specializes local state and
step predicates, invariants and forbidden events. The frontend wire worker
uses this planner. Fair LTL always goes through the full temporal checker.
The compact path declines fairness. See [experimental notes](pilot/PAPER.md)
for workloads, validation, raw data and limits of the comparison.

### Research extensions

See [checking source transitions](pilot/SOURCE.md), [proof scope](proofs/README.md) and [matched graph storage experiments](pilot/RESEARCH.md).
