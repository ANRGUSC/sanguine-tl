# Property-aware dispatch

This experiment lives alongside the original named-component CLI. Use the Python planner from the pilot directory. The solver front end accepts any total bounded integer transition system expressible in terms.Model. No family identifier, generated switch or new solver emitter is needed.

```python
from planner import safety, check
from terms import Model

# A bounded counter with a nondeterministic increment in 0..3.
counter = Model((0,), (('add', 's0', 'i'),), ('lt', 10, 's0'), 4, 4)
result = check(counter, safety())
assert result['verdict'] == 'violation' and sum(result['inputs']) > 10
```

Each transition reads the old tuple and one input i, then updates every field simultaneously. Field names start at s0. Operators include add, mul, lt, eq, div, mod and pick. Conditional tests treat nonzero as true. Division and remainder require positive constant divisors. Bounds are conservative, with no possible intermediate above 2^63−1. The model has one initial tuple, 1–4096 inputs and a horizon of 0–256. Time-varying behavior must have an explicit clock in the state. An arbitrary executable callback has no implied symbolic translation.

## Contract

Pass one query in the [frontend format](../adapter/bridge.py). The safety() helper constructs G safe. State atom names safe and bad mean zero and nonzero values of the model's bad expression. Extra names can be mapped to state-only terms with atoms. Local Boolean bodies support not, and, or and implies. The lowering budget is 128 expanded local nodes. An initial condition checks time zero only. An invariant, G local or not(eventually local) checks all prefixes through the horizon. A positive result is safe_through at the returned depth. A violation includes an input prefix replayed by the term interpreter. Limits on graph exploration are not interpreted as bounds for symbolic search.

The compact path declines fairness, step tests, branching time, unsupported temporal structure and non-Terminal requests. It returns unknown for incompatible semantics. Invalid inputs can raise exceptions. Do not interpret exceptions, unknown or inconclusive as safety. The planner never retries a fair property as an unrestricted one.

Pass Graph(rows, complete=True) only after establishing reachability closure. Each row has state truth node IDs and actions with name, to and step truth node IDs. IDs follow dense BFS discovery order. The existing bridge checks reachability, limits and lasso semantics. Set SANGUINE_WORKER to the compiled wire.main. This path preserves the frontend verdict names and graph completion mode. The wire client invokes the Blood LTL planner. Fair queries delegate to the full fair checker. Graph data cannot certify that an external exporter omitted no transitions. For the native protocol harness, pass BoundedExport(table, scratch) with safety(). This streams a fixed invariant, reachability and G safe batch using the exporter’s declared depth. Only a single matching root [0] is supported. As with complete graphs, the exporter must supply all transitions within its declared boundary. Mismatching roots or other requests return unknown.

## Search policy

The compact Python BFS deduplicates exact tuples and caps retained states at 500,000. For more than 100,000 possible full input words, auto first tries full-width BFS for alphabets of at most 32, stopping after 4,096 transitions. Only full exhaustion of reachable edges through the bound certifies safety. For wider alphabets it probes at most eight input choices per step for up to four steps. Only a replayed failure settles this restricted probe. If undecided it attempts Manyan, Z3 and full BFS in order. Smaller input trees start with BFS. Force bfs, z3 or manyan via backend. A shared search budget defaults to ten seconds and is checked cooperatively, not an OS process memory or hard wall-clock limit. Solver safety relies on the encoding and solver answer. Replay checks positive bug evidence only.

## Reproduce

The [workflow](../.github/workflows/integrated.yml) pins the SRTL research commit, Blood SDK and solver tools and lists the commands and environments. Use clean checkouts. The scale runner exports the original models before measuring the standalone graph algorithms. The fairness tests are copied into a disposable checkout of the pinned SRTL benchmark crate. Neither that repository nor its public APIs need a change.
