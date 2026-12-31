# Sanguine-TL

Sanguine-TL is a research project at USC ANRG on temporal model checking for [Blood](https://github.com/anomalyco/blood). The first milestone is exact exploration of finite models, invariant and reachability checks, and replay of shortest paths.

The project builds on experience with [Stateright-TL](https://github.com/ANRGUSC/stateright-tl) and the [Stateright Frontends Blood client](https://github.com/ANRGUSC/stateright-frontends/tree/main/blood). The native prototype has no implementation-level proof. Temporal, branching-time and knowledge operators are research goals.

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

## Temporal verification roadmap

Work on nested CTL, fair cycle detection and general LTL is tracked in the [project pull requests](https://github.com/ANRGUSC/sanguine-tl/pulls). The initial explorer is the baseline for a direct comparison against Stateright-TL.
