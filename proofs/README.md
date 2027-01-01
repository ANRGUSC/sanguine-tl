# Local temporal query planning

Run `lean -DwarningAsError=true proofs/Planner.lean` at the repository root with Lean 4.36.0. The file imports Std alone. Its final commands print the dependencies of the main theorems.

## Exact scope

[Planner.lean](Planner.lean) specifies the eligible fragment in the Blood and SRTL research planners. The theorem concerns mathematical query semantics on a closed graph. It does not certify compiled code. The stored vertex type must contain exactly the reachable states. The graph supplies all legal edges after completion, at least one root and a finite covering list. Each vertex has a designated legal successor. This is the only totality witness required. A deadlock therefore needs a stutter. The choice can depend on the vertex. Multiple legal edges between the same vertices can be distinguished by including an action slot in the action type.

1. `stateOnly` proves that the absence of step atoms makes a Boolean body independent of both action and target. `scansEdges` justifies evaluating such a body on a dummy self-edge at each selected state even if that self-edge is not legal.
2. `extendEdge` puts any given legal edge from a reachable source on an execution starting at a root. For a root source the edge can be first. From its destination the deterministic successor function eventually repeats a vertex, yielding a positive-period suffix with the same edge labels. This proves the existence of a lasso that keeps the offending transition.
3. `scanCorrect` establishes both directions of equivalence for initial predicates, globally applied predicates and negated eventualities. `lassoRefutation` gives an ultimately periodic counterexample to each failed scan.
4. `fairGuard` proves that any nonempty list of fairness assumptions selects the fallback verdict unchanged. `dispatchSound` proves that a sound fallback suffices for a sound combined decision. A positive verdict requires at least one admitted execution and truth on all admitted executions. A negative verdict requires an admitted lasso violating the property. `noFairRun` shows that a sound checker cannot issue either verdict if no execution is admitted.
5. `fairnessCounterexample` gives a closed two-root graph with one unfair bad self-loop and one fair good self-loop. Weak fairness uses an explicitly supplied enabledness predicate, as allowed by the SRTL research API. Sanguine's public LTL API derives enabledness from outgoing actions, so this exact counterexample applies to the broader specification. Even with derived enabledness, a particular lasso can be unfair.

## Remaining obligations

The input to the specification is a classified Boolean syntax tree and an outer scope. Matching concrete LTL encodings, reading labels, validating the DAG, interpreting step atoms on added stutters and enumerating all states and edges correctly remain implementation obligations. The proof establishes the existence of counterexamples and does not extract or verify the emitted trace data structure. The dispatch theorem leaves the general temporal checker as an explicit premise and permits an inconclusive result. It does not apply to incomplete or bounded exports. The finite-horizon symbolic solver, its translation, replay implementation, graph extraction, CSR indices, resource accounting and compilers are outside the theorem.

Executable regression cases in [the Blood suite](../core/ltl_tests.blood) and [the pinned SRTL integration test](../pilot/fairness.rs) complement the semantics with checks of real guard behavior.

## Bounded control

Run `lean -DwarningAsError=true proofs/Bounded.lean` separately. Given full successor coverage below the horizon, a rank bound and checked labels, `closedSafe` establishes safety for every input sequence through the bound. A concrete sequence reaching a bad state refutes that claim by `replayRefutes`. The Boolean counterexample in `restrictedProbe` shows why checking just a subset of inputs cannot certify safety. This argument assumes a total step function with no fairness constraints. It concerns the mathematical coverage certificate, leaving construction of such a certificate by a program unverified.


## Core temporal verification (research branch)

The five new modules use Lean 4.36.0's Std only. Stateright-TL reference sources
are pinned to [temporal revision 5b822db](https://github.com/ANRGUSC/stateright-tl/tree/5b822db061c6e71be3a18e3ead3182fae04a688b/verification).
The [fast-lean-prove](https://github.com/ANRGUSC/fast-lean-prove) workflow was used
to locate the closest prior theorems, divide independent proof obligations,
and audit dependencies. The CTL port retains its upstream license.

| Blood module | Lean model | Principal objectives | SRTL context |
|---|---|---|---|
| core/graph.blood | Graph.lean | Exact reachability and shortest parent distance from a BFS certificate; invariant and partial guard | Numbering, Replay |
| core/ctl.blood | CTL.lean | Finite CTL fixed points and path semantics, FIFO reverse-edge worklist, parallel-edge multiplicity, Terminal/TLC completion, nested evaluator and root aggregation | BranchCTL, BranchWorklist |
| core/fair.blood | Fair.lean | CSR replay, nonempty closed witness, acceptance recurrence, weak fairness encoding, safe Streett pruning and conditional component witness construction | Replay, Accept, Components, certification/Streett |
| core/ltl.blood | Temporal.lean | Local temporal recurrence and generalized Buchi justice; until, release, weak until, eventually, globally | Tableau, SharedStar |
| core/star.blood | Temporal.lean, StarCompose.lean | Quantifier polarity, reverse basins, fresh-cycle reasoning, bottom-up substitution under exact oracle rows | BranchStar, SharedStar |

Run `for f in proofs/*.lean; do lean -DwarningAsError=true "$f" || exit; done`.
The hosted Lean core workflow checks every file and reports public theorem dependencies.
These are research proof candidates until the workflow succeeds at the exact revision.

### Verification boundary

These modules are mathematical models and, for CTL, a Lean executable
analogue of the FIFO algorithm. They do not establish a source-to-Lean
refinement of the Blood implementation. Graph interning/CSR assembly must
establish the Graph certificate; LTL product construction and completeness
require linkage to the tableau lemmas; fairness SCC search needs termination
and acceptance coverage; CTL* composition and DAG validation require source
refinement. Resource limits, machine integer overflow, foreign interfaces and
the Blood compiler are outside this layer. Do not claim compiled-code
verification on the basis of these modules alone.
