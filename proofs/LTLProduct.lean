import Temporal
import Fair

/-!
Raw LTL query validation and semantic tableau completeness on arbitrary
infinite streams. Source correspondence: core/ltl.blood (ltl_valid, ltl_eval,
ltl_justice). Below, the finite product, CSR encoding and fairness rows are
modeled directly. Native compiler semantics and machine overflow remain
separate refinement obligations.

Proof lineage (Stateright-TL pinned commit
5b822db061c6e71be3a18e3ead3182fae04a688b, verification/lean/Proofs):
* Valid.lean valid_node_spec, valid_nodes_loop_spec, valid_atoms_loop_spec,
  valid_formula_spec: checkNode_correct, checkNodes_correct, nodeAt_spec,
  checkRows_correct, checkEval_correct, checkFair_correct. The Rust proof has
  one edge-labelled atom table and explicit selected root; Blood has state
  atoms, step labels, separate fairness rows, and a nonempty last-root table.
  The formal model validates every node including unused nodes.
* Letters.lean EdgeAt, OnEdge, read_node_spec, read_letter_loop_spec:
  synthetic_not_taken and edgeTaken/enabled are the split-label interface;
  the sentinel synthetic edge has no real index. Accept.lean Meets and
  Avoids inform WeakRow: enabledness refers to the original base. The
  filtered-enabled implication is only one direction (no reverse).
* Accept.lean until_unfold, release_unfold, sem_local, unmet_ends;
  Tableau.lean LocalAt, Unmet: releaseLocal/Justice, weakUntilLocal/Justice,
  eventuallyLocal/Justice, globallyLocal/Justice and row_sound/complete/iff.
  R is dual of U; W is dual of a distinct U; F/G are explicit. The pending
  obligations become recurring justice with Blood's operator-specific polarity.
  Soundness reuses Temporal.lean's checked arbitrary-stream fixed-point lemmas.
* Semantics.lean SemAt, Sem, truth, truth_sem, denotes_iff:
  MeaningAt, Denotes, meaning_congr, prefix_stable, prior_semantic,
  semantic_denotes, tableau_iff_denotes, tableau_sound/complete.
  Instead of well-founded recursive truth with a dangling-child fallback,
  use a prefix fold and prove stability; validity makes the fallback irrelevant
  at each real node. Denotations use all thirteen Blood node constructors.
* Tableau.lean Moment, LocalAt, Product.lean Stands, Covered, Closed;
  Accept.lean Follows, exists_follows: linked_local, productRows_tableau,
  semantic_productRows, counterexample_rows_iff. Rust uses ternary branch
  requirements; Blood projects only tracked bits from full valuations.
  These are unbounded unpacked trace statements, not finite BFS coverage.
  Main.lean verified_sound and violated_genuine remain downstream goals.

The pinned checker audits each theorem below and all transitive declarations.
-/

namespace SanguineLTL

open SanguineTemporal

inductive RawNode where
  | top | bottom | atom (row : Nat) | step (row : Nat)
  | neg (a : Nat) | conj (a b : Nat) | disj (a b : Nat)
  | next (a : Nat) | eventually (a : Nat) | globally (a : Nat)
  | u (a b : Nat) | r (a b : Nat) | w (a b : Nat)
  deriving DecidableEq

def NodeSpec (atoms steps i : Nat) : RawNode → Prop
  | .top | .bottom => True
  | .atom r => r < atoms
  | .step r => r < steps
  | .neg a | .next a | .eventually a | .globally a => a < i
  | .conj a b | .disj a b | .u a b | .r a b | .w a b =>
    a < i ∧ b < i

def checkNode (atoms steps i : Nat) : RawNode → Bool
  | .top | .bottom => true
  | .atom r => decide (r < atoms)
  | .step r => decide (r < steps)
  | .neg a | .next a | .eventually a | .globally a => decide (a < i)
  | .conj a b | .disj a b | .u a b | .r a b | .w a b =>
    decide (a < i) && decide (b < i)

theorem checkNode_correct (atoms steps i : Nat) (node : RawNode) :
    checkNode atoms steps i node = true ↔ NodeSpec atoms steps i node := by
  cases node <;> simp [checkNode, NodeSpec]

def NodesSpec (atoms steps : Nat) : Nat → List RawNode → Prop
  | _, [] => True
  | i, n :: ns => NodeSpec atoms steps i n ∧ NodesSpec atoms steps (i + 1) ns

def checkNodes (atoms steps : Nat) : Nat → List RawNode → Bool
  | _, [] => true
  | i, n :: ns =>
    checkNode atoms steps i n && checkNodes atoms steps (i + 1) ns

theorem checkNodes_correct (atoms steps i : Nat) (nodes : List RawNode) :
    checkNodes atoms steps i nodes = true ↔ NodesSpec atoms steps i nodes := by
  induction nodes generalizing i with
  | nil => simp [checkNodes, NodesSpec]
  | cons n ns ih =>
    simp only [checkNodes, NodesSpec, Bool.and_eq_true, checkNode_correct, ih]

/-- Even an unused node must be well formed. Index is relative to the
whole original list, not the root-selected subgraph. -/
theorem nodeAt_spec (atoms steps i j : Nat) (nodes : List RawNode) (n : RawNode)
    (h : NodesSpec atoms steps i nodes) (atIndex : nodes[j]? = some n) :
    NodeSpec atoms steps (i + j) n := by
  induction nodes generalizing i j with
  | nil => simp at atIndex
  | cons hd tl ih =>
    rcases j with _ | j
    · change some hd = some n at atIndex
      have eq : hd = n := Option.some.inj atIndex
      subst n
      simpa using h.1
    · change tl[j]? = some n at atIndex
      have hn := ih (i + 1) j h.2 atIndex
      have eq : i + (j + 1) = i + 1 + j := by omega
      simpa only [eq] using hn

def RowsSpec (width : Nat) (rows : List (List Bool)) : Prop :=
  ∀ r ∈ rows, r.length = width

def checkRows (width : Nat) (rows : List (List Bool)) : Bool :=
  rows.all (fun r => decide (r.length = width))

theorem checkRows_correct (width : Nat) (rows : List (List Bool)) :
    checkRows width rows = true ↔ RowsSpec width rows := by
  simp only [checkRows, List.all_eq_true, decide_eq_true_eq, RowsSpec]

/-- Evaluation labels are independent of the original graph's fairness
labels: CTL* subqueries can have empty query fairness while sharing one
product graph with the original fairness rows. -/
structure EvalQuery where
  nodes : List RawNode
  atoms : List (List Bool)
  steps : List (List Bool)

structure FairInput where
  weak : List (List Bool)
  strong : List (List Bool)

def ValidEval (states edges : Nat) (q : EvalQuery) : Prop :=
  q.nodes ≠ [] ∧ RowsSpec states q.atoms ∧ RowsSpec edges q.steps ∧
    NodesSpec q.atoms.length q.steps.length 0 q.nodes

def ValidFair (edges : Nat) (f : FairInput) : Prop :=
  RowsSpec edges f.weak ∧ RowsSpec edges f.strong

def checkEval (states edges : Nat) (q : EvalQuery) : Bool :=
  decide (q.nodes ≠ []) &&
    (checkRows states q.atoms &&
    (checkRows edges q.steps &&
     checkNodes q.atoms.length q.steps.length 0 q.nodes))

def checkFair (edges : Nat) (f : FairInput) : Bool :=
  checkRows edges f.weak && checkRows edges f.strong

theorem checkEval_correct (states edges : Nat) (q : EvalQuery) :
    checkEval states edges q = true ↔ ValidEval states edges q := by
  simp [checkEval, ValidEval, checkRows_correct, checkNodes_correct]

theorem checkFair_correct (edges : Nat) (f : FairInput) :
    checkFair edges f = true ↔ ValidFair edges f := by
  simp [checkFair, ValidFair, checkRows_correct]

/-- Separately validated evaluation and base-fairness rows do not require
the evaluation query to contain any copies of the fairness rows. -/
theorem emptyFair_valid (edges : Nat) :
    ValidFair edges ⟨[], []⟩ := by
  simp [ValidFair, RowsSpec]

/-- Edge labels are defined on real input edge indices only; a completed
synthetic edge takes none of the original action rows. -/
structure CompletedEdge where
  source : Nat
  target : Nat
  realIndex : Option Nat

def edgeTaken (row : Nat → Prop) (edge : CompletedEdge) : Prop :=
  ∃ e, edge.realIndex = some e ∧ row e

def enabled (base : List CompletedEdge) (row : Nat → Prop) (s : Nat) : Prop :=
  ∃ e ∈ base, e.source = s ∧ edgeTaken row e

theorem synthetic_not_taken (row : Nat → Prop) (s t : Nat) :
    ¬ edgeTaken row ⟨s, t, none⟩ := by
  simp [edgeTaken]

/-- Enabledness of a real action uses original outgoing edges, not the
product-compatible outgoing subset. -/
theorem filtered_enabled_implies_base
    (base subset : List CompletedEdge) (row : Nat → Prop) (s : Nat)
    (included : ∀ e ∈ subset, e ∈ base)
    (en : enabled subset row s) : enabled base row s := by
  obtain ⟨e, he, hs, ht⟩ := en
  exact ⟨e, included e he, hs, ht⟩

def WeakRow (base : List CompletedEdge) (row : Nat → Prop) (e : CompletedEdge) :
    Prop := ¬ enabled base row e.source ∨ edgeTaken row e

theorem weak_synthetic (base : List CompletedEdge) (row : Nat → Prop) (s : Nat) :
    WeakRow base row ⟨s, s, none⟩ ↔ ¬ enabled base row s := by
  simp [WeakRow, edgeTaken]

/-! Semantic valuation completeness for the five recursive operators.
The soundness directions use the checked theorems in Temporal.lean. -/

theorem releaseLocal (a b : Stream) : NuLocal a b (Release a b) := by
  classical
  intro i
  have h := untilLocal (fun k => ¬ a k) (fun k => ¬ b k) i
  change Until (fun k => ¬ a k) (fun k => ¬ b k) i ↔
    ¬ b i ∨ (¬ a i ∧ Until (fun k => ¬ a k) (fun k => ¬ b k) (i + 1)) at h
  simp only [Release]
  rw [h]
  by_cases ha : a i <;> by_cases hb : b i <;> simp [ha, hb]

theorem releaseJustice (a b : Stream) : NuJustice b (Release a b) := by
  exact untilJustice (fun k => ¬ a k) (fun k => ¬ b k)

theorem weakUntilLocal (a b : Stream) : MuLocal a b (WeakUntil a b) := by
  classical
  intro i
  have h := untilLocal (fun k => ¬ b k) (fun k => ¬ b k ∧ ¬ a k) i
  change Until (fun k => ¬ b k) (fun k => ¬ b k ∧ ¬ a k) i ↔
    (¬ b i ∧ ¬ a i) ∨
      (¬ b i ∧ Until (fun k => ¬ b k) (fun k => ¬ b k ∧ ¬ a k) (i + 1)) at h
  simp only [WeakUntil]
  rw [h]
  by_cases ha : a i <;> by_cases hb : b i <;> simp [ha, hb]

theorem weakUntilJustice (a b : Stream) :
    InfOften (fun j => WeakUntil a b j ∨ ¬ a j) := by
  intro i
  obtain ⟨j, hj, h⟩ := untilJustice (fun k => ¬ b k) (fun k => ¬ b k ∧ ¬ a k) i
  exact ⟨j, hj, h.elim Or.inl (fun h => Or.inr h.2)⟩

def Eventually (a : Stream) : Stream := fun i => ∃ j, i ≤ j ∧ a j
def Globally (a : Stream) : Stream := fun i => ∀ j, i ≤ j → a j

theorem eventuallyLocal (a : Stream) (i : Nat) :
    Eventually a i ↔ a i ∨ Eventually a (i + 1) := by
  constructor
  · rintro ⟨j, hj, ha⟩
    by_cases eq : j = i
    · exact Or.inl (eq ▸ ha)
    · exact Or.inr ⟨j, by omega, ha⟩
  · rintro (ha | ⟨j, hj, ha⟩)
    · exact ⟨i, by omega, ha⟩
    · exact ⟨j, by omega, ha⟩

theorem eventuallyJustice (a : Stream) : MuJustice a (Eventually a) := by
  classical
  intro i
  by_cases h : Eventually a i
  · obtain ⟨j, hj, ha⟩ := h
    exact ⟨j, hj, Or.inr ha⟩
  · exact ⟨i, by omega, Or.inl h⟩

theorem globallyLocal (a : Stream) (i : Nat) :
    Globally a i ↔ a i ∧ Globally a (i + 1) := by
  constructor
  · intro h
    exact ⟨h i (by omega), fun j hj => h j (by omega)⟩
  · rintro ⟨ha, ht⟩ j hj
    by_cases eq : j = i
    · exact eq.symm ▸ ha
    · exact ht j (by omega)

theorem globallyJustice (a : Stream) : NuJustice a (Globally a) := by
  classical
  intro i
  by_cases h : Globally a i
  · exact ⟨i, by omega, Or.inl h⟩
  · have witness : ∃ j, i ≤ j ∧ ¬ a j := by
      apply Classical.byContradiction
      intro hn
      apply h
      intro j hj
      apply Classical.byContradiction
      intro hna
      exact hn ⟨j, hj, hna⟩
    obtain ⟨j, hj, ha⟩ := witness
    exact ⟨j, hj, Or.inr ha⟩


/-! The row equations and justice predicates for every node. The meaning
function uses temporal denotations rather than those row equations. -/

abbrev Valuation := Nat → Stream

def MeaningAt (atoms steps vals : Valuation) : RawNode → Stream
  | .top => fun _ => True
  | .bottom => fun _ => False
  | .atom r => atoms r
  | .step r => steps r
  | .neg a => fun t => ¬ vals a t
  | .conj a b => fun t => vals a t ∧ vals b t
  | .disj a b => fun t => vals a t ∨ vals b t
  | .next a => fun t => vals a (t + 1)
  | .eventually a => Eventually (vals a)
  | .globally a => Globally (vals a)
  | .u a b => Until (vals a) (vals b)
  | .r a b => Release (vals a) (vals b)
  | .w a b => WeakUntil (vals a) (vals b)

def LocalAt (atoms steps vals : Valuation) (node : RawNode) (z : Stream) : Prop :=
  match node with
  | .eventually a => ∀ t, z t ↔ vals a t ∨ z (t + 1)
  | .globally a => ∀ t, z t ↔ vals a t ∧ z (t + 1)
  | .u a b | .w a b => MuLocal (vals a) (vals b) z
  | .r a b => NuLocal (vals a) (vals b) z
  | .top => ∀ t, z t ↔ True
  | .bottom => ∀ t, z t ↔ False
  | .atom r => ∀ t, z t ↔ atoms r t
  | .step r => ∀ t, z t ↔ steps r t
  | .neg a => ∀ t, z t ↔ ¬ vals a t
  | .conj a b => ∀ t, z t ↔ vals a t ∧ vals b t
  | .disj a b => ∀ t, z t ↔ vals a t ∨ vals b t
  | .next a => ∀ t, z t ↔ vals a (t + 1)

def JusticeAt (vals : Valuation) (node : RawNode) (z : Stream) : Prop :=
  match node with
  | .eventually a => MuJustice (vals a) z
  | .globally a => NuJustice (vals a) z
  | .u _ b => MuJustice (vals b) z
  | .r _ b => NuJustice (vals b) z
  | .w a _ => InfOften (fun j => z j ∨ ¬ vals a j)
  | _ => True

theorem row_sound (atoms steps vals : Valuation) (node : RawNode) (z : Stream)
    (hl : LocalAt atoms steps vals node z) (justice : JusticeAt vals node z) :
    z = MeaningAt atoms steps vals node := by
  apply funext
  intro t
  apply propext
  cases node with
  | eventually a => exact eventuallyCorrect (vals a) z hl justice t
  | globally a => exact globallyCorrect (vals a) z hl justice t
  | u a b => exact muCorrect (vals a) (vals b) z hl justice t
  | r a b => exact nuCorrect (vals a) (vals b) z hl justice t
  | w a b => exact weakUntilCorrect (vals a) (vals b) z hl justice t
  | top => exact hl t
  | bottom => exact hl t
  | atom r => exact hl t
  | step r => exact hl t
  | neg a => exact hl t
  | conj a b => exact hl t
  | disj a b => exact hl t
  | next a => exact hl t

theorem row_complete (atoms steps vals : Valuation) (node : RawNode) :
    LocalAt atoms steps vals node (MeaningAt atoms steps vals node) ∧
      JusticeAt vals node (MeaningAt atoms steps vals node) := by
  cases node with
  | eventually a => exact ⟨eventuallyLocal (vals a), eventuallyJustice (vals a)⟩
  | globally a => exact ⟨globallyLocal (vals a), globallyJustice (vals a)⟩
  | u a b => exact ⟨untilLocal (vals a) (vals b), untilJustice (vals a) (vals b)⟩
  | r a b => exact ⟨releaseLocal (vals a) (vals b), releaseJustice (vals a) (vals b)⟩
  | w a b => exact ⟨weakUntilLocal (vals a) (vals b), weakUntilJustice (vals a) (vals b)⟩
  | top => exact ⟨fun _ => Iff.rfl, True.intro⟩
  | bottom => exact ⟨fun _ => Iff.rfl, True.intro⟩
  | atom _ => exact ⟨fun _ => Iff.rfl, True.intro⟩
  | step _ => exact ⟨fun _ => Iff.rfl, True.intro⟩
  | neg _ => exact ⟨fun _ => Iff.rfl, True.intro⟩
  | conj _ _ => exact ⟨fun _ => Iff.rfl, True.intro⟩
  | disj _ _ => exact ⟨fun _ => Iff.rfl, True.intro⟩
  | next _ => exact ⟨fun _ => Iff.rfl, True.intro⟩

theorem row_iff (atoms steps vals : Valuation) (node : RawNode) (z : Stream) :
    LocalAt atoms steps vals node z ∧ JusticeAt vals node z ↔
      z = MeaningAt atoms steps vals node := by
  constructor
  · rintro ⟨hl, hj⟩
    exact row_sound atoms steps vals node z hl hj
  · intro h
    rw [h]
    exact row_complete atoms steps vals node

/-- Meaning at a validated parent is insensitive to valuations at the
parent itself and all later (possibly unrelated) nodes. -/
theorem meaning_congr (atoms steps v w : Valuation) (node : RawNode)
    (na ne i : Nat) (well : NodeSpec na ne i node)
    (below : ∀ j, j < i → v j = w j) :
    MeaningAt atoms steps v node = MeaningAt atoms steps w node := by
  cases node with
  | top => rfl
  | bottom => rfl
  | atom _ => rfl
  | step _ => rfl
  | neg a => simp only [MeaningAt, below a well]
  | next a => simp only [MeaningAt, below a well]
  | eventually a => simp only [MeaningAt, below a well]
  | globally a => simp only [MeaningAt, below a well]
  | conj a b => simp only [MeaningAt, below a well.1, below b well.2]
  | disj a b => simp only [MeaningAt, below a well.1, below b well.2]
  | u a b => simp only [MeaningAt, below a well.1, below b well.2]
  | r a b => simp only [MeaningAt, below a well.1, below b well.2]
  | w a b => simp only [MeaningAt, below a well.1, below b well.2]

def Denotes (atoms steps : Valuation) (nodes : List RawNode) (vals : Valuation) :
    Prop := ∀ i node, nodes[i]? = some node →
      vals i = MeaningAt atoms steps vals node

def Tableau (atoms steps : Valuation) (nodes : List RawNode) (vals : Valuation) :
    Prop := ∀ i node, nodes[i]? = some node →
      LocalAt atoms steps vals node (vals i) ∧ JusticeAt vals node (vals i)

/-- Exact arbitrary-run tableau characterization of the denotational
equations at every node (not merely for one polarity of the root). -/
theorem tableau_iff_denotes (atoms steps : Valuation) (nodes : List RawNode)
    (vals : Valuation) :
    Tableau atoms steps nodes vals ↔ Denotes atoms steps nodes vals := by
  constructor <;> intro h i node idx
  · exact (row_iff atoms steps vals node (vals i)).mp (h i node idx)
  · exact (row_iff atoms steps vals node (vals i)).mpr (h i node idx)


/-- Evaluate a finite postorder prefix using denotations of child streams.
Values outside that prefix are irrelevant to a validated node. -/
def semanticPrefix (atoms steps : Valuation) (nodes : List RawNode) : Nat → Valuation
  | 0 => fun _ _ => False
  | k + 1 => fun j =>
      if j = k then
        match nodes[k]? with
        | some node => MeaningAt atoms steps (semanticPrefix atoms steps nodes k) node
        | none => fun _ => False
      else semanticPrefix atoms steps nodes k j

theorem prefix_stable (atoms steps : Valuation) (nodes : List RawNode)
    (k d j : Nat) (before : j < k) :
    semanticPrefix atoms steps nodes (k + d) j =
      semanticPrefix atoms steps nodes k j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have neq : j ≠ k + d := by omega
    change semanticPrefix atoms steps nodes ((k + d) + 1) j = _
    rw [semanticPrefix]
    dsimp only
    rw [ite_eq_right neq]
    exact ih

def semantic (atoms steps : Valuation) (nodes : List RawNode) : Valuation :=
  fun i => semanticPrefix atoms steps nodes (i + 1) i

theorem prior_semantic (atoms steps : Valuation) (nodes : List RawNode)
    (i j : Nat) (before : j < i) :
    semanticPrefix atoms steps nodes i j = semantic atoms steps nodes j := by
  have eq : j + 1 + (i - (j + 1)) = i := by omega
  calc
    semanticPrefix atoms steps nodes i j =
        semanticPrefix atoms steps nodes (j + 1 + (i - (j + 1))) j :=
      congrArg (fun k => semanticPrefix atoms steps nodes k j) eq.symm
    _ = semanticPrefix atoms steps nodes (j + 1) j :=
      prefix_stable atoms steps nodes (j + 1) (i - (j + 1)) j (by omega)
    _ = semantic atoms steps nodes j := rfl

theorem semantic_denotes (atoms steps : Valuation) (nodes : List RawNode)
    (na ne : Nat) (well : NodesSpec na ne 0 nodes) :
    Denotes atoms steps nodes (semantic atoms steps nodes) := by
  intro i node idx
  have wh : NodeSpec na ne i node := by
    simpa using nodeAt_spec na ne 0 i nodes node well idx
  have eq : semantic atoms steps nodes i =
      MeaningAt atoms steps (semanticPrefix atoms steps nodes i) node := by
    simp [semantic, semanticPrefix, idx]
  rw [eq]
  exact meaning_congr atoms steps _ _ node na ne i wh
    (fun j hj => prior_semantic atoms steps nodes i j hj)

private theorem earlier_exists (nodes : List RawNode) (i j : Nat)
    (node : RawNode) (before : j < i) (idx : nodes[i]? = some node) :
    ∃ n, nodes[j]? = some n := by
  induction nodes generalizing i j with
  | nil => simp at idx
  | cons hd tl ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => exact ⟨hd, rfl⟩
      | succ j =>
        change tl[i]? = some node at idx
        exact ih i j (by omega) idx

/-- All accepting tableau rows are equal to independently computed
semantic streams at every actual node. -/
theorem tableau_sound (atoms steps : Valuation) (nodes : List RawNode)
    (na ne : Nat) (well : NodesSpec na ne 0 nodes) (vals : Valuation)
    (ht : Tableau atoms steps nodes vals) :
    ∀ i node, nodes[i]? = some node → vals i = semantic atoms steps nodes i := by
  have hd := (tableau_iff_denotes atoms steps nodes vals).mp ht
  have hs := semantic_denotes atoms steps nodes na ne well
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro node idx
    have wh : NodeSpec na ne i node := by
      simpa using nodeAt_spec na ne 0 i nodes node well idx
    rw [hd i node idx, hs i node idx]
    apply meaning_congr atoms steps _ _ node na ne i wh
    intro j hj
    obtain ⟨n, hget⟩ := earlier_exists nodes i j node hj idx
    exact ih j hj n hget

theorem tableau_complete (atoms steps : Valuation) (nodes : List RawNode)
    (na ne : Nat) (well : NodesSpec na ne 0 nodes) :
    Tableau atoms steps nodes (semantic atoms steps nodes) :=
  (tableau_iff_denotes atoms steps nodes _).mpr
    (semantic_denotes atoms steps nodes na ne well)


/-! Product-trace contract before bit packing. Each product edge supplies
current formula truth and a successor guess; only the tracked coordinates
have to match the next edge. This section does not assert enumeration of
these runs by ltl_product. -/

def Needed (i : Nat) (node : RawNode) (j : Nat) : Prop :=
  match node with
  | .next a => j = a
  | .eventually _ | .globally _ | .u _ _ | .r _ _ | .w _ _ => j = i
  | _ => False

def Tracked (nodes : List RawNode) (j : Nat) : Prop :=
  ∃ i node, nodes[i]? = some node ∧ Needed i node j

def EdgeAt (atoms steps vals guesses : Valuation) (i : Nat)
    (node : RawNode) (t : Nat) : Prop :=
  vals i t ↔
    match node with
    | .next a => guesses a t
    | .eventually a => vals a t ∨ guesses i t
    | .globally a => vals a t ∧ guesses i t
    | .u a b | .w a b => vals b t ∨ (vals a t ∧ guesses i t)
    | .r a b => vals b t ∧ (vals a t ∨ guesses i t)
    | .top => True
    | .bottom => False
    | .atom r => atoms r t
    | .step r => steps r t
    | .neg a => ¬ vals a t
    | .conj a b => vals a t ∧ vals b t
    | .disj a b => vals a t ∨ vals b t

def Linked (nodes : List RawNode) (vals guesses : Valuation) : Prop :=
  ∀ j, Tracked nodes j → ∀ t, guesses j t ↔ vals j (t + 1)

theorem linked_local (atoms steps vals guesses : Valuation)
    (nodes : List RawNode) (i : Nat) (node : RawNode)
    (idx : nodes[i]? = some node) (linked : Linked nodes vals guesses) :
    (∀ t, EdgeAt atoms steps vals guesses i node t) ↔
      LocalAt atoms steps vals node (vals i) := by
  have linkSelf (need : Needed i node i) (t : Nat) :
      guesses i t ↔ vals i (t + 1) := linked i ⟨i, node, idx, need⟩ t
  cases node with
  | top => rfl
  | bottom => rfl
  | atom _ => rfl
  | step _ => rfl
  | neg _ => rfl
  | conj _ _ => rfl
  | disj _ _ => rfl
  | next a =>
    have ha (t : Nat) : guesses a t ↔ vals a (t + 1) :=
      linked a ⟨i, .next a, idx, rfl⟩ t
    simp only [EdgeAt, LocalAt, ha]
  | eventually a =>
    have hi := linkSelf (by rfl)
    simp only [EdgeAt, LocalAt, hi]
  | globally a =>
    have hi := linkSelf (by rfl)
    simp only [EdgeAt, LocalAt, hi]
  | u a b =>
    have hi := linkSelf (by rfl)
    simp only [EdgeAt, LocalAt, MuLocal, hi]
  | r a b =>
    have hi := linkSelf (by rfl)
    simp only [EdgeAt, LocalAt, NuLocal, hi]
  | w a b =>
    have hi := linkSelf (by rfl)
    simp only [EdgeAt, LocalAt, MuLocal, hi]

def ProductRows (atoms steps : Valuation) (nodes : List RawNode)
    (vals guesses : Valuation) : Prop :=
  Linked nodes vals guesses ∧
  ∀ i node, nodes[i]? = some node →
    (∀ t, EdgeAt atoms steps vals guesses i node t) ∧
      JusticeAt vals node (vals i)

theorem productRows_tableau (atoms steps : Valuation) (nodes : List RawNode)
    (vals guesses : Valuation) (hp : ProductRows atoms steps nodes vals guesses) :
    Tableau atoms steps nodes vals := by
  intro i node idx
  have h := hp.2 i node idx
  exact ⟨(linked_local atoms steps vals guesses nodes i node idx hp.1).mp h.1, h.2⟩

/-- An arbitrary semantic run supplies all successor guesses, no search
completeness or finiteness assumption is used here. -/
theorem semantic_productRows (atoms steps : Valuation) (nodes : List RawNode)
    (na ne : Nat) (well : NodesSpec na ne 0 nodes) :
    ProductRows atoms steps nodes (semantic atoms steps nodes)
      (fun j t => semantic atoms steps nodes j (t + 1)) := by
  have ht := tableau_complete atoms steps nodes na ne well
  have link : Linked nodes (semantic atoms steps nodes)
      (fun j t => semantic atoms steps nodes j (t + 1)) :=
    fun _ _ _ => Iff.rfl
  refine ⟨link, ?_⟩
  intro i node idx
  have h := ht i node idx
  exact ⟨(linked_local atoms steps _ _ nodes i node idx link).mpr h.1, h.2⟩

/-- Accepting projected traces with a false root are exactly semantic
counterexample traces. This is at the unpacked row level, before proving
that the finite graph construction realizes every such trace. -/
theorem counterexample_rows_iff (atoms steps : Valuation) (nodes : List RawNode)
    (na ne root : Nat) (node : RawNode) (well : NodesSpec na ne 0 nodes)
    (idx : nodes[root]? = some node) :
    (∃ vals guesses, ProductRows atoms steps nodes vals guesses ∧ ¬ vals root 0) ↔
      ¬ semantic atoms steps nodes root 0 := by
  constructor
  · rintro ⟨vals, guesses, hp, hfalse⟩
    have eq := tableau_sound atoms steps nodes na ne well vals
      (productRows_tableau atoms steps nodes vals guesses hp) root node idx
    rw [eq] at hfalse
    exact hfalse
  · intro hf
    exact ⟨semantic atoms steps nodes, fun j t => semantic atoms steps nodes j (t + 1),
      semantic_productRows atoms steps nodes na ne well, hf⟩

/-! Finite layout and mask refinement for core/ltl.blood.
Stateright-TL (same pinned revision), Letters.lean bit_push and
plain_nodes_loop_spec justify induction on the processed prefix. Tableau.lean
dig_set and Accept.lean bit_set_true track updates of vector coordinates.
No corresponding packed integer representation occurs there. The Blood
layout needs a separate proof for first occurrence, deduplication, the
63-bit width guard and bitwise OR. Nat models exact unsigned values below
2^64, with bounds stated separately. -/

def needId (i : Nat) : RawNode → Option Nat
  | .next a => some a
  | .eventually _ | .globally _ | .u _ _ | .r _ _ | .w _ _ => some i
  | _ => none

theorem needId_spec (i j : Nat) (node : RawNode) :
    needId i node = some j ↔ Needed i node j := by
  cases node <;> simp [needId, Needed, eq_comm]

def requested (nodes : List RawNode) : List Nat :=
  (List.range nodes.length).filterMap fun i => nodes[i]?.bind (needId i)

theorem requested_spec (nodes : List RawNode) (j : Nat) :
    j ∈ requested nodes ↔ Tracked nodes j := by
  rw [requested, List.mem_filterMap]
  constructor
  · rintro ⟨i, _, h⟩
    cases hi : nodes[i]? with
    | none => simp [hi] at h
    | some node =>
      exact ⟨i, node, hi, (needId_spec i j node).mp (by simpa [hi] using h)⟩
  · rintro ⟨i, node, hi, need⟩
    have lt := (List.getElem?_eq_some_iff.mp hi).choose
    exact ⟨i, List.mem_range.mpr lt, by simpa [hi] using (needId_spec i j node).mpr need⟩

def assignIds : List Nat → List Nat → List Nat
  | [], done => done
  | j :: js, done =>
    if j ∈ done then assignIds js done else assignIds js (done ++ [j])

theorem assignIds_mem (js done : List Nat) (i : Nat) :
    i ∈ assignIds js done ↔ i ∈ done ∨ i ∈ js := by
  induction js generalizing done with
  | nil => simp [assignIds]
  | cons j js ih =>
    rw [assignIds]
    split
    · rename_i hj
      rw [ih, List.mem_cons]
      by_cases h : i = j
      · subst i
        simp [hj]
      · simp [h]
    · simp [ih, or_assoc, or_left_comm, or_comm]

theorem assignIds_nodup (js done : List Nat) (nd : done.Nodup) :
    (assignIds js done).Nodup := by
  induction js generalizing done with
  | nil => exact nd
  | cons j js ih =>
    rw [assignIds]
    split
    · exact ih done nd
    · rename_i h
      apply ih
      refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
      intro a ha b hb
      have hb' : b = j := by simpa using hb
      subst b
      intro eq
      exact h (eq ▸ ha)

def trackedIds (nodes : List RawNode) := assignIds (requested nodes) []

theorem trackedIds_spec (nodes : List RawNode) (j : Nat) :
    j ∈ trackedIds nodes ↔ Tracked nodes j := by
  simp [trackedIds, assignIds_mem, requested_spec]

theorem trackedIds_unique (nodes : List RawNode) : (trackedIds nodes).Nodup :=
  assignIds_nodup _ _ (by simp)

theorem assignIds_grow (js done : List Nat) :
    done.length ≤ (assignIds js done).length := by
  induction js generalizing done with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    rw [assignIds]
    split
    · exact ih done
    · exact Nat.le_trans (by simp) (ih (done ++ [j]))

/-- The guarded layout loop stops on the 64th distinct request.
It skips duplicate requests even after reaching the width limit. -/
def boundedIds : List Nat → List Nat → Option (List Nat)
  | [], done => some done
  | j :: js, done =>
    if j ∈ done then boundedIds js done
    else if done.length = 63 then none
    else boundedIds js (done ++ [j])

theorem boundedIds_spec (js done : List Nat) (ok : done.length ≤ 63) :
    boundedIds js done =
      if (assignIds js done).length ≤ 63 then some (assignIds js done) else none := by
  induction js generalizing done with
  | nil => simp [boundedIds, assignIds, ok]
  | cons j js ih =>
    rw [boundedIds, assignIds]
    by_cases seen : j ∈ done
    · simp only [ite_eq_left seen]
      exact ih done ok
    · simp only [ite_eq_right seen]
      by_cases full : done.length = 63
      · have grow := assignIds_grow js (done ++ [j])
        simp only [List.length_append, List.length_singleton] at grow
        rw [ite_eq_left full, ite_eq_right (by omega)]
      · rw [ite_eq_right full]
        apply ih
        simp only [List.length_append, List.length_singleton]
        omega

def combinations (nodes : List RawNode) : Nat :=
  match boundedIds (requested nodes) [] with
  | none => 0
  | some ids => 2 ^ ids.length

theorem layout_success_exact (nodes : List RawNode) :
    combinations nodes ≠ 0 ↔ (trackedIds nodes).length ≤ 63 := by
  unfold combinations trackedIds
  rw [boundedIds_spec _ _ (by simp)]
  by_cases hh : (assignIds (requested nodes) []).length ≤ 63 <;> simp [hh]

theorem combinations_of_success (nodes : List RawNode) (h : combinations nodes ≠ 0) :
    combinations nodes = 2 ^ (trackedIds nodes).length := by
  have ok := (layout_success_exact nodes).mp h
  unfold trackedIds at ok
  unfold combinations trackedIds
  rw [boundedIds_spec (requested nodes) [] (by simp)]
  simp [ok]

theorem no_overflow_layout (nodes : List RawNode) (h : combinations nodes ≠ 0) :
    combinations nodes < 2 ^ 64 := by
  rw [combinations_of_success nodes h]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le ((layout_success_exact nodes).mp h))

example : combinations [.top] = 1 := by decide
example : combinations [.top, .next 0, .next 0] = 2 := by decide

/-- The bit belonging to an ID is its position in discovery order.
Untracked positions retain the initial zero word. -/
def bitMask (ids : List Nat) (j : Nat) : Nat :=
  if j ∈ ids then 2 ^ ids.idxOf j else 0

theorem id_at_rank (ids : List Nat) (j : Nat) (hj : j ∈ ids) :
    ids[ids.idxOf j]? = some j :=
  List.getElem?_eq_some_iff.mpr
    ⟨List.idxOf_lt_length_of_mem hj, List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)⟩

theorem rank_injective (ids : List Nat) (i j : Nat) (hi : i ∈ ids) (hj : j ∈ ids)
    (h : ids.idxOf i = ids.idxOf j) : i = j := by
  have eq := id_at_rank ids i hi
  rw [h, id_at_rank ids j hj] at eq
  exact (Option.some.inj eq).symm

theorem layout_injective_mask (ids : List Nat) (i j : Nat)
    (hi : i ∈ ids) (hj : j ∈ ids) :
    bitMask ids i = bitMask ids j ↔ i = j := by
  constructor
  · intro eq
    have ht := congrArg (fun x : Nat => x.testBit (ids.idxOf j)) eq
    apply rank_injective ids i j hi hj
    simpa [bitMask, hi, hj, Nat.testBit_two_pow] using ht
  · intro eq
    rw [eq]

theorem bitMask_lt (ids : List Nat) (j : Nat) :
    bitMask ids j < 2 ^ ids.length := by
  unfold bitMask
  split
  · rename_i hj
    exact Nat.pow_lt_pow_right (by decide) (List.idxOf_lt_length_of_mem hj)
  · exact Nat.pow_pos (by decide)

theorem bitMask_read (ids : List Nat) (j x : Nat) (hj : j ∈ ids) :
    (bitMask ids j &&& x) ≠ 0 ↔ x.testBit (ids.idxOf j) = true := by
  rw [bitMask, ite_eq_left hj]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1.symm ▸ hk.2
  · intro h hz
    have eq := congrArg (fun n : Nat => n.testBit (ids.idxOf j)) hz
    simp [Nat.testBit_two_pow_self, h] at eq

/-- Sequential OR accumulation in the source's order, starting at acc.
The same lemma works for current node truth and justice hits. -/
def accumulate (ids : List Nat) (truth : Nat → Bool) : List Nat → Nat → Nat
  | [], acc => acc
  | j :: js, acc =>
    accumulate ids truth js (if truth j then acc ||| bitMask ids j else acc)

theorem accumulate_lt (ids js : List Nat) (truth : Nat → Bool)
    (acc : Nat) (lt : acc < 2 ^ ids.length) :
    accumulate ids truth js acc < 2 ^ ids.length := by
  induction js generalizing acc with
  | nil => exact lt
  | cons j js ih =>
    rw [accumulate]
    apply ih
    split
    · exact Nat.or_lt_two_pow lt (bitMask_lt ids j)
    · exact lt

theorem mask_bit_at (ids : List Nat) (i j : Nat) (hi : i ∈ ids) :
    (bitMask ids j).testBit (ids.idxOf i) = true ↔ j = i := by
  by_cases hj : j ∈ ids
  · rw [bitMask, ite_eq_left hj, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨rank_injective ids j i hj hi, fun eq => congrArg (fun k => ids.idxOf k) eq⟩
  · have ne : j ≠ i := fun eq => hj (eq.symm ▸ hi)
    simp [bitMask, hj, ne]

theorem accumulate_bit (ids js : List Nat) (truth : Nat → Bool)
    (i acc : Nat) (hi : i ∈ ids) :
    (accumulate ids truth js acc).testBit (ids.idxOf i) = true ↔
      acc.testBit (ids.idxOf i) = true ∨ (i ∈ js ∧ truth i = true) := by
  induction js generalizing acc with
  | nil => simp [accumulate]
  | cons j js ih =>
    rw [accumulate, ih]
    by_cases same : j = i
    · subst j
      cases h : truth i <;> simp [mask_bit_at ids i i hi]
    · have other : i ≠ j := Ne.symm same
      cases h : truth j <;> simp [other, mask_bit_at ids i j hi, same]

def pack (ids : List Nat) (truth : Nat → Bool) := accumulate ids truth ids 0

theorem pack_lt (ids : List Nat) (truth : Nat → Bool) :
    pack ids truth < 2 ^ ids.length :=
  accumulate_lt ids ids truth 0 (Nat.pow_pos (by decide))

theorem pack_roundtrip (ids : List Nat) (truth : Nat → Bool) (i : Nat)
    (hi : i ∈ ids) :
    (pack ids truth).testBit (ids.idxOf i) = truth i := by
  have h := accumulate_bit ids ids truth i 0 hi
  unfold pack
  cases h₁ : (accumulate ids truth ids 0).testBit (ids.idxOf i) <;>
    cases h₂ : truth i <;> simp_all

theorem bounded_word_ext (ids : List Nat) (nd : ids.Nodup) (x y : Nat)
    (hx : x < 2 ^ ids.length) (hy : y < 2 ^ ids.length)
    (h : ∀ i ∈ ids, x.testBit (ids.idxOf i) = y.testBit (ids.idxOf i)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < ids.length
  · have mem : ids[k] ∈ ids := List.getElem_mem hk
    have eq := nd.eq_of_getElem_eq (List.idxOf_lt_length_of_mem mem) hk
      (List.getElem_idxOf (List.idxOf_lt_length_of_mem mem))
    have t := h ids[k] mem
    rw [eq] at t
    exact t
  · have le : 2 ^ ids.length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

theorem guess_roundtrip (ids : List Nat) (nd : ids.Nodup) (x : Nat)
    (hx : x < 2 ^ ids.length) :
    pack ids (fun i => x.testBit (ids.idxOf i)) = x := by
  apply bounded_word_ext ids nd _ x (pack_lt _ _) hx
  exact fun i hi => pack_roundtrip ids _ i hi

/-- Every truth assignment has exactly one represented guess in the
literal loop range, including width zero. -/
theorem guess_enumeration (nodes : List RawNode) (truth : Nat → Bool)
    (ok : combinations nodes ≠ 0) :
    ∃ x ∈ List.range (combinations nodes),
      (∀ i, Tracked nodes i → ((bitMask (trackedIds nodes) i &&& x) ≠ 0 ↔ truth i = true)) ∧
      ∀ y ∈ List.range (combinations nodes),
        (∀ i, Tracked nodes i → y.testBit ((trackedIds nodes).idxOf i) = truth i) → y = x := by
  rw [combinations_of_success nodes ok]
  refine ⟨pack (trackedIds nodes) truth, List.mem_range.mpr (pack_lt _ _), ?_, ?_⟩
  · intro i hi
    have mem := (trackedIds_spec nodes i).mpr hi
    rw [bitMask_read _ _ _ mem, pack_roundtrip _ _ _ mem]
  · intro y hy h
    apply bounded_word_ext _ (trackedIds_unique nodes) y _ (List.mem_range.mp hy) (pack_lt _ _)
    intro i hi
    rw [pack_roundtrip _ _ _ hi]
    exact h i ((trackedIds_spec nodes i).mp hi)

/-- Only recursive operators contribute a recurring obligation. For
validated X nodes, a strictly earlier child cannot trigger self-justice. -/
def recursiveNode : RawNode → Bool
  | .eventually _ | .globally _ | .u _ _ | .r _ _ | .w _ _ => true
  | _ => false

theorem justice_test (na ne i : Nat) (node : RawNode) (well : NodeSpec na ne i node) :
    needId i node = some i ↔ recursiveNode node = true := by
  cases node <;> simp [needId, recursiveNode]
  exact Nat.ne_of_lt well

def justiceIds (nodes : List RawNode) : List Nat :=
  (List.range nodes.length).filter fun i =>
    match nodes[i]? with
    | some node => decide (needId i node = some i)
    | none => false

theorem justiceIds_spec (nodes : List RawNode) (na ne : Nat)
    (well : NodesSpec na ne 0 nodes) (i : Nat) (node : RawNode)
    (idx : nodes[i]? = some node) :
    i ∈ justiceIds nodes ↔ recursiveNode node = true := by
  have hi := (List.getElem?_eq_some_iff.mp idx).choose
  have ok : NodeSpec na ne i node := by
    simpa using nodeAt_spec na ne 0 i nodes node well idx
  rw [justiceIds, List.mem_filter, List.mem_range]
  simp only [idx, decide_eq_true_eq, justice_test na ne i node ok, hi, true_and]

def hitAt (vals : Valuation) (i : Nat) (node : RawNode) (t : Nat) : Prop :=
  match node with
  | .eventually a => ¬ vals i t ∨ vals a t
  | .u _ b => ¬ vals i t ∨ vals b t
  | .globally a => vals i t ∨ ¬ vals a t
  | .r _ b => vals i t ∨ ¬ vals b t
  | .w a _ => vals i t ∨ ¬ vals a t
  | _ => False

theorem hitAt_justice (vals : Valuation) (i : Nat) (node : RawNode) :
    JusticeAt vals node (vals i) ↔
      (recursiveNode node = true → InfOften (hitAt vals i node)) := by
  cases node <;> simp [recursiveNode, JusticeAt, MuJustice, NuJustice] <;> rfl

/-! Packed justice labels. Stateright-TL Accept.lean met_loop_spec and
Tableau.lean Unmet treat acceptance as vector flags. Blood stores the
corresponding recursive rows by first-occurrence mask. -/

def hitBool (vals : Nat → Bool) (i : Nat) : RawNode → Bool
  | .eventually a => !vals i || vals a
  | .u _ b => !vals i || vals b
  | .globally a => vals i || !vals a
  | .r _ b => vals i || !vals b
  | .w a _ => vals i || !vals a
  | _ => false

def asStreams (v : Nat → Nat → Bool) : Valuation := fun j t => v t j = true

theorem hitBool_spec (v : Nat → Nat → Bool) (i : Nat) (n : RawNode) (t : Nat) :
    hitBool (v t) i n = true ↔ hitAt (asStreams v) i n t := by
  cases n <;> simp [hitBool, hitAt, asStreams]

def justiceWord (nodes : List RawNode) (vals : Nat → Bool) : Nat :=
  accumulate (trackedIds nodes)
    (fun i => match nodes[i]? with
      | some node => hitBool vals i node
      | none => false)
    (justiceIds nodes) 0

theorem justice_mask_exact (nodes : List RawNode) (na ne : Nat)
    (well : NodesSpec na ne 0 nodes) (i : Nat) (n : RawNode)
    (idx : nodes[i]? = some n) (recurs : recursiveNode n = true)
    (v : Nat → Nat → Bool) (t : Nat) :
    (bitMask (trackedIds nodes) i &&& justiceWord nodes (v t)) ≠ 0 ↔
      hitAt (asStreams v) i n t := by
  have hi : i ∈ justiceIds nodes := (justiceIds_spec nodes na ne well i n idx).mpr recurs
  have ok : NodeSpec na ne i n := by
    simpa using nodeAt_spec na ne 0 i nodes n well idx
  have tracked : i ∈ trackedIds nodes :=
    (trackedIds_spec nodes i).mpr ⟨i, n, idx,
      (needId_spec i i n).mp ((justice_test na ne i n ok).mpr recurs)⟩
  rw [bitMask_read _ _ _ tracked, justiceWord, accumulate_bit _ _ _ _ _ tracked]
  simp [hi, idx, hitBool_spec]

theorem justice_rows_iff (nodes : List RawNode) (na ne : Nat)
    (well : NodesSpec na ne 0 nodes) (v : Nat → Nat → Bool) :
    (∀ i ∈ justiceIds nodes,
      InfOften (fun t => (bitMask (trackedIds nodes) i &&& justiceWord nodes (v t)) ≠ 0)) ↔
    (∀ i n, nodes[i]? = some n → JusticeAt (asStreams v) n (asStreams v i)) := by
  constructor
  · intro h i n idx
    apply (hitAt_justice (asStreams v) i n).mpr
    intro recurs start
    obtain ⟨t, le, hit⟩ := h i ((justiceIds_spec nodes na ne well i n idx).mpr recurs) start
    exact ⟨t, le, (justice_mask_exact nodes na ne well i n idx recurs v t).mp hit⟩
  · intro h i hi start
    have lt : i < nodes.length := List.mem_range.mp (List.mem_filter.mp hi).1
    have idx : nodes[i]? = some nodes[i] := List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩
    have recurs := (justiceIds_spec nodes na ne well i nodes[i] idx).mp hi
    obtain ⟨t, le, hit⟩ := (hitAt_justice _ i nodes[i]).mp (h i nodes[i] idx) recurs start
    exact ⟨t, le, (justice_mask_exact nodes na ne well i nodes[i] idx recurs v t).mpr hit⟩

def unpacked (nodes : List RawNode) (guesses : Nat → Nat) : Valuation :=
  fun i t => (bitMask (trackedIds nodes) i &&& guesses t) ≠ 0

theorem packed_linked_iff (nodes : List RawNode) (v : Nat → Nat → Bool)
    (guesses : Nat → Nat) (bound : ∀ t, guesses t < 2 ^ (trackedIds nodes).length) :
    Linked nodes (asStreams v) (unpacked nodes guesses) ↔
      ∀ t, guesses t = pack (trackedIds nodes) (v (t + 1)) := by
  constructor
  · intro h t
    apply bounded_word_ext _ (trackedIds_unique nodes) _ _ (bound t) (pack_lt _ _)
    intro i mem
    rw [pack_roundtrip _ _ _ mem]
    have ih := h i ((trackedIds_spec nodes i).mp mem) t
    unfold unpacked asStreams at ih
    rw [bitMask_read _ _ _ mem] at ih
    exact Bool.eq_iff_iff.mpr ih
  · intro h i ht t
    have mem := (trackedIds_spec nodes i).mpr ht
    unfold unpacked asStreams
    rw [h t, bitMask_read _ _ _ mem, pack_roundtrip _ _ _ mem]

/-! The local edge computation, following core/ltl.blood ltl_eval.
Stateright-TL Letters.lean read_node_spec and read_letter_loop_spec
compute edge letters. Here each evaluation additionally takes a packed
guess, distinct state and step labels, and the F/G/W operators. -/

def evaluateNode (atoms steps vals : Nat → Bool) (ids : List Nat)
    (guess i : Nat) : RawNode → Bool
  | .top => true
  | .bottom => false
  | .atom r => atoms r
  | .step r => steps r
  | .neg a => !vals a
  | .conj a b => vals a && vals b
  | .disj a b => vals a || vals b
  | .next a => decide ((bitMask ids a &&& guess) ≠ 0)
  | .eventually a => vals a || decide ((bitMask ids i &&& guess) ≠ 0)
  | .globally a => vals a && decide ((bitMask ids i &&& guess) ≠ 0)
  | .u a b | .w a b => vals b || (vals a && decide ((bitMask ids i &&& guess) ≠ 0))
  | .r a b => vals b && (vals a || decide ((bitMask ids i &&& guess) ≠ 0))

theorem evaluateNode_spec (atoms steps v : Nat → Nat → Bool)
    (nodes : List RawNode) (guesses : Nat → Nat) (i : Nat) (n : RawNode) (t : Nat) :
    v t i = evaluateNode (atoms t) (steps t) (v t) (trackedIds nodes) (guesses t) i n ↔
      EdgeAt (asStreams atoms) (asStreams steps) (asStreams v) (unpacked nodes guesses) i n t := by
  rw [Bool.eq_iff_iff]
  cases n <;> simp [EdgeAt, asStreams, unpacked, evaluateNode]

theorem eval_congr (atoms steps v w : Nat → Bool) (ids : List Nat)
    (guess i na ne : Nat) (n : RawNode) (well : NodeSpec na ne i n)
    (below : ∀ j, j < i → v j = w j) :
    evaluateNode atoms steps v ids guess i n = evaluateNode atoms steps w ids guess i n := by
  cases n with
  | neg a | eventually a | globally a => simp only [evaluateNode, below a well]
  | conj a b | disj a b | u a b | r a b | w a b =>
    simp only [evaluateNode, below a well.1, below b well.2]
  | _ => rfl

def evalPrefix (atoms steps : Nat → Bool) (nodes : List RawNode)
    (guess : Nat) : Nat → Nat → Bool
  | 0 => fun _ => false
  | k + 1 => fun j =>
    if j = k then
      match nodes[k]? with
      | some node => evaluateNode atoms steps (evalPrefix atoms steps nodes guess k)
                       (trackedIds nodes) guess k node
      | none => false
    else evalPrefix atoms steps nodes guess k j

theorem evalPrefix_stable (atoms steps : Nat → Bool) (nodes : List RawNode)
    (guess k d j : Nat) (before : j < k) :
    evalPrefix atoms steps nodes guess (k + d) j =
      evalPrefix atoms steps nodes guess k j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have neq : j ≠ k + d := by omega
    change evalPrefix atoms steps nodes guess ((k + d) + 1) j = _
    rw [evalPrefix]
    dsimp only
    rw [ite_eq_right neq]
    exact ih

def evalValues (atoms steps : Nat → Bool) (nodes : List RawNode)
    (guess : Nat) : Nat → Bool := evalPrefix atoms steps nodes guess nodes.length

theorem eval_prior (atoms steps : Nat → Bool) (nodes : List RawNode)
    (guess k j : Nat) (le : k ≤ nodes.length) (before : j < k) :
    evalPrefix atoms steps nodes guess k j = evalValues atoms steps nodes guess j := by
  have eq := evalPrefix_stable atoms steps nodes guess k (nodes.length - k) j before
  rw [Nat.add_sub_of_le le] at eq
  exact eq.symm

theorem eval_prefix_exact (atoms steps : Nat → Bool) (nodes : List RawNode)
    (guess na ne : Nat) (well : NodesSpec na ne 0 nodes)
    (i : Nat) (n : RawNode) (idx : nodes[i]? = some n) :
    evalValues atoms steps nodes guess i =
      evaluateNode atoms steps (evalValues atoms steps nodes guess) (trackedIds nodes) guess i n := by
  have lt := (List.getElem?_eq_some_iff.mp idx).choose
  have wh : NodeSpec na ne i n := by simpa using nodeAt_spec na ne 0 i nodes n well idx
  rw [← eval_prior atoms steps nodes guess (i + 1) i lt (by omega)]
  rw [evalPrefix]
  dsimp only
  rw [ite_eq_left rfl, idx]
  exact eval_congr atoms steps _ _ _ _ i na ne n wh
    (fun j hj => eval_prior atoms steps nodes guess i j (Nat.le_of_lt lt) hj)

theorem tracked_lt (nodes : List RawNode) (na ne : Nat) (well : NodesSpec na ne 0 nodes)
    (j : Nat) (hj : Tracked nodes j) : j < nodes.length := by
  obtain ⟨i, n, idx, need⟩ := hj
  have lt := (List.getElem?_eq_some_iff.mp idx).choose
  have wh : NodeSpec na ne i n := by simpa using nodeAt_spec na ne 0 i nodes n well idx
  cases n <;> simp [Needed, NodeSpec] at need wh <;> omega

def currentWord (nodes : List RawNode) (vals : Nat → Bool) :=
  accumulate (trackedIds nodes) vals (List.range nodes.length) 0

theorem eval_current_exact (nodes : List RawNode) (na ne : Nat)
    (well : NodesSpec na ne 0 nodes) (vals : Nat → Bool) :
    currentWord nodes vals = pack (trackedIds nodes) vals := by
  apply bounded_word_ext _ (trackedIds_unique nodes) _ _
    (accumulate_lt _ _ _ _ (Nat.pow_pos (by decide))) (pack_lt _ _)
  intro j mem
  have lt := tracked_lt nodes na ne well j ((trackedIds_spec nodes j).mp mem)
  rw [pack_roundtrip _ _ _ mem, Bool.eq_iff_iff, accumulate_bit _ _ _ _ _ mem]
  simp [lt]

def edgeValues (atoms steps : Nat → Nat → Bool) (nodes : List RawNode)
    (guesses : Nat → Nat) (t : Nat) : Nat → Bool :=
  evalValues (atoms t) (steps t) nodes (guesses t)

/-- The guesses are the ones examined by the finite inner loop.
The initial edge has its own false-root filter, while the successor's
current word must always agree with the last incoming guess. -/
def PackedTrace (atoms steps : Nat → Nat → Bool) (nodes : List RawNode)
    (root : Nat) (guesses : Nat → Nat) : Prop :=
  let vals := edgeValues atoms steps nodes guesses
  (∀ t, guesses t < combinations nodes) ∧
  vals 0 root = false ∧
  (∀ t, guesses t = currentWord nodes (vals (t + 1))) ∧
  ∀ i ∈ justiceIds nodes,
    InfOften (fun t => (bitMask (trackedIds nodes) i &&& justiceWord nodes (vals t)) ≠ 0)

theorem packed_trace_sound (atoms steps : Nat → Nat → Bool) (nodes : List RawNode)
    (na ne root : Nat) (node : RawNode) (well : NodesSpec na ne 0 nodes)
    (idx : nodes[root]? = some node) (guesses : Nat → Nat)
    (h : PackedTrace atoms steps nodes root guesses) :
    ¬ semantic (asStreams atoms) (asStreams steps) nodes root 0 := by
  let v := edgeValues atoms steps nodes guesses
  obtain ⟨bound, hf, link, justice⟩ := h
  have ok : combinations nodes ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (bound 0))
  have hb : ∀ t, guesses t < 2 ^ (trackedIds nodes).length := by
    rw [← combinations_of_success nodes ok]
    exact bound
  apply (counterexample_rows_iff _ _ _ na ne root node well idx).mp
  refine ⟨asStreams v, unpacked nodes guesses, ⟨?_, ?_⟩, ?_⟩
  · apply (packed_linked_iff nodes v guesses hb).mpr
    intro t
    rw [← eval_current_exact nodes na ne well]
    exact link t
  · intro i n get
    refine ⟨?_, (justice_rows_iff nodes na ne well v).mp justice i n get⟩
    intro t
    apply (evaluateNode_spec atoms steps v nodes guesses i n t).mp
    exact eval_prefix_exact (atoms t) (steps t) nodes (guesses t) na ne well i n get
  · change ¬ edgeValues atoms steps nodes guesses 0 root = true
    rw [hf]
    decide

/-- A linked family of Boolean rows satisfying the local equations agrees
with the actual postorder evaluator on every node at every edge. -/
theorem eval_unique (atoms steps v : Nat → Nat → Bool) (nodes : List RawNode)
    (guesses : Nat → Nat) (na ne : Nat) (well : NodesSpec na ne 0 nodes)
    (localRows : ∀ i n, nodes[i]? = some n → ∀ t,
      EdgeAt (asStreams atoms) (asStreams steps) (asStreams v)
        (unpacked nodes guesses) i n t) :
    ∀ i n, nodes[i]? = some n → ∀ t, edgeValues atoms steps nodes guesses t i = v t i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro n idx t
    have wh : NodeSpec na ne i n := by simpa using nodeAt_spec na ne 0 i nodes n well idx
    have he := (evaluateNode_spec atoms steps v nodes guesses i n t).mpr (localRows i n idx t)
    unfold edgeValues
    rw [eval_prefix_exact _ _ _ _ na ne well i n idx, he]
    apply eval_congr _ _ _ _ _ _ i na ne n wh
    intro j hj
    obtain ⟨prior, get⟩ := earlier_exists nodes i j n hj idx
    exact ih j hj prior get t

theorem packed_trace_complete (atoms steps : Nat → Nat → Bool) (nodes : List RawNode)
    (na ne root : Nat) (node : RawNode) (well : NodesSpec na ne 0 nodes)
    (idx : nodes[root]? = some node) (ok : combinations nodes ≠ 0)
    (hf : ¬ semantic (asStreams atoms) (asStreams steps) nodes root 0) :
    ∃ guesses, PackedTrace atoms steps nodes root guesses := by
  classical
  let den := semantic (asStreams atoms) (asStreams steps) nodes
  let v : Nat → Nat → Bool := fun t i => decide (den i t)
  let guesses := fun t => pack (trackedIds nodes) (v (t + 1))
  have hv : asStreams v = den := by
    funext i t
    simp [asStreams, v]
  have hb : ∀ t, guesses t < 2 ^ (trackedIds nodes).length := fun t => pack_lt _ _
  have link := (packed_linked_iff nodes v guesses hb).mpr (fun _ => rfl)
  have ht : Tableau (asStreams atoms) (asStreams steps) nodes (asStreams v) := by
    rw [hv]
    exact tableau_complete _ _ _ na ne well
  have loc : ∀ i n, nodes[i]? = some n → ∀ t, EdgeAt (asStreams atoms)
      (asStreams steps) (asStreams v) (unpacked nodes guesses) i n t :=
    fun i n get => (linked_local _ _ _ _ nodes i n get link).mpr (ht i n get).1
  have eq := eval_unique atoms steps v nodes guesses na ne well loc
  let out := edgeValues atoms steps nodes guesses
  have agree (i : Nat) (hi : i < nodes.length) (t : Nat) : out t i = v t i :=
    eq i nodes[i] (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩) t
  refine ⟨guesses, ?_, ?_, ?_, ?_⟩
  · rw [combinations_of_success nodes ok]
    exact hb
  · rw [eq root node idx 0]
    change ¬ den root 0 at hf
    simp [v, hf]
  · intro t
    rw [eval_current_exact nodes na ne well]
    apply bounded_word_ext _ (trackedIds_unique nodes) _ _ (hb t) (pack_lt _ _)
    intro j mem
    have lt := tracked_lt nodes na ne well j ((trackedIds_spec nodes j).mp mem)
    unfold guesses
    rw [pack_roundtrip _ _ _ mem, pack_roundtrip _ _ _ mem]
    exact (agree j lt (t + 1)).symm
  · apply (justice_rows_iff nodes na ne well out).mpr
    intro i n get
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    have wh : NodeSpec na ne i n := by simpa using nodeAt_spec na ne 0 i nodes n well get
    have same (j : Nat) (hj : j < nodes.length) : asStreams out j = asStreams v j := by
      funext t
      simp only [asStreams, agree j hj]
    rw [same i lt]
    have h := (ht i n get).2
    cases n with
    | eventually a | globally a =>
      simp only [JusticeAt, same a (Nat.lt_trans wh lt)]
      exact h
    | u a b | r a b =>
      simp only [JusticeAt, same b (Nat.lt_trans wh.2 lt)]
      exact h
    | w a b =>
      simp only [JusticeAt, same a (Nat.lt_trans wh.1 lt)]
      exact h
    | _ => trivial

theorem packed_trace_iff (atoms steps : Nat → Nat → Bool) (nodes : List RawNode)
    (na ne root : Nat) (node : RawNode) (well : NodesSpec na ne 0 nodes)
    (idx : nodes[root]? = some node) (ok : combinations nodes ≠ 0) :
    (∃ guesses, PackedTrace atoms steps nodes root guesses) ↔
      ¬ semantic (asStreams atoms) (asStreams steps) nodes root 0 := by
  constructor
  · rintro ⟨guesses, h⟩
    exact packed_trace_sound atoms steps nodes na ne root node well idx guesses h
  · exact packed_trace_complete atoms steps nodes na ne root node well idx ok

/-! Base completion and edge-labelled fairness. Stateright-TL Accept.lean
Meets/Avoids and sem_edge give the recurring-edge interpretation. Blood
has separate weak, strong, state and action rows. Synthetic step labels
must be false, even when the source has a real self-loop. -/

def completeRow (tlc : Bool) (s : Nat) (real : List (Nat × Nat)) :
    List CompletedEdge :=
  real.map (fun p => ⟨s, p.2, some p.1⟩) ++
    if tlc || real.isEmpty then [⟨s, s, none⟩] else []

theorem completeRow_real (tlc : Bool) (s : Nat) (real : List (Nat × Nat))
    (e t : Nat) :
    (⟨s, t, some e⟩ : CompletedEdge) ∈ completeRow tlc s real ↔ (e, t) ∈ real := by
  rw [completeRow, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨⟨j, u⟩, mem, h⟩ | h)
    · simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact mem
    · split at h <;> simp at h
  · exact fun h => Or.inl ⟨(e, t), h, rfl⟩

theorem completeRow_synthetic (tlc : Bool) (s : Nat) (real : List (Nat × Nat))
    (t : Nat) :
    (⟨s, t, none⟩ : CompletedEdge) ∈ completeRow tlc s real ↔
      t = s ∧ (tlc = true ∨ real = []) := by
  unfold completeRow
  split <;> simp_all

theorem completeRow_nonempty (tlc : Bool) (s : Nat) (real : List (Nat × Nat)) :
    completeRow tlc s real ≠ [] := by
  cases real <;> simp [completeRow]

def actionOn (row : Nat → Bool) (e : CompletedEdge) : Bool :=
  match e.realIndex with
  | none => false
  | some j => row j

theorem actionOn_spec (row : Nat → Bool) (e : CompletedEdge) :
    actionOn row e = true ↔ edgeTaken (fun j => row j = true) e := by
  unfold actionOn edgeTaken
  cases e.realIndex <;> simp

def rowActive (row : Nat → Bool) (real : List (Nat × Nat)) : Bool :=
  real.any fun p => row p.1

theorem rowActive_spec (tlc : Bool) (s : Nat) (real : List (Nat × Nat))
    (row : Nat → Bool) :
    rowActive row real = true ↔ enabled (completeRow tlc s real) (fun j => row j = true) s := by
  rw [rowActive, List.any_eq_true]
  constructor
  · rintro ⟨⟨j, t⟩, mem, flag⟩
    exact ⟨⟨s, t, some j⟩, (completeRow_real tlc s real j t).mpr mem, rfl, j, rfl, flag⟩
  · rintro ⟨⟨u, t, oe⟩, mem, hs, j, he, flag⟩
    change u = s at hs
    change oe = some j at he
    subst u
    subst oe
    exact ⟨(j, t), (completeRow_real tlc s real j t).mp mem, flag⟩

theorem weak_temporal_iff (active taken : Stream) :
    InfOften (fun t => ¬ active t ∨ taken t) ↔
      ((∃ start, ∀ t, start ≤ t → active t) → InfOften taken) := by
  classical
  constructor
  · rintro h ⟨start, hact⟩ i
    obtain ⟨j, hj, hit⟩ := h (max start i)
    exact ⟨j, by omega, hit.resolve_left (fun neg => neg (hact j (by omega)))⟩
  · intro h i
    by_cases live : ∀ t, i ≤ t → active t
    · obtain ⟨j, hj, ht⟩ := h ⟨i, live⟩ i
      exact ⟨j, hj, Or.inr ht⟩
    · apply Classical.byContradiction
      intro hn
      apply live
      intro t ht
      apply Classical.byContradiction
      intro inactive
      exact hn ⟨t, ht, Or.inl inactive⟩

theorem weak_row_infinite (base : List CompletedEdge) (row : Nat → Prop)
    (run : Nat → CompletedEdge) :
    InfOften (fun t => WeakRow base row (run t)) ↔
      ((∃ start, ∀ t, start ≤ t → enabled base row (run t).source) →
         InfOften (fun t => edgeTaken row (run t))) :=
  weak_temporal_iff _ _

/-! LTL product row enumeration. Stateright-TL Product.lean Covered
and successors_loop_spec supply the processed-row argument. The Blood
inner index is the entire guess range. Pairs retain the completed edge ID
to distinguish parallel edges, and initial keys carry no expected word. -/

structure LabeledBase where
  outgoing : Nat → List Nat
  target : Nat → Nat
  atom : Nat → Nat → Bool
  step : Nat → Nat → Bool

structure Vertex where
  state : Nat
  expected : Option Nat
  deriving DecidableEq

def compatible (nodes : List RawNode) (v : Vertex) (values : Nat → Bool) : Bool :=
  match v.expected with
  | none => !values (nodes.length - 1)
  | some x => decide (x = currentWord nodes values)

def trialOK (base : LabeledBase) (nodes : List RawNode) (v : Vertex) (trial : Nat × Nat) :=
  compatible nodes v
    (evalValues (base.atom v.state) (base.step trial.1) nodes trial.2)

def candidatePairs (base : LabeledBase) (nodes : List RawNode) (v : Vertex) :=
  (base.outgoing v.state).flatMap fun e =>
    (List.range (combinations nodes)).map (fun g => (e, g))

def productRow (base : LabeledBase) (nodes : List RawNode) (v : Vertex) :=
  (candidatePairs base nodes v).filter (trialOK base nodes v)

theorem productRow_spec (base : LabeledBase) (nodes : List RawNode)
    (v : Vertex) (e g : Nat) :
    (e,g) ∈ productRow base nodes v ↔
      e ∈ base.outgoing v.state ∧ g < combinations nodes ∧
      trialOK base nodes v (e,g) = true := by
  simp [productRow, candidatePairs, and_assoc]

theorem candidatePairs_count (base : LabeledBase) (nodes : List RawNode) (v : Vertex) :
    (candidatePairs base nodes v).length = (base.outgoing v.state).length * combinations nodes := by
  unfold candidatePairs
  generalize base.outgoing v.state = edges
  induction edges with
  | nil => simp
  | cons e es ih => simp [ih, Nat.succ_mul, Nat.add_comm]

def successor (base : LabeledBase) (trial : Nat × Nat) : Vertex :=
  ⟨base.target trial.1, some trial.2⟩

theorem placeholder_not_target (base : LabeledBase) (trial : Nat × Nat) (s : Nat) :
    successor base trial ≠ ⟨s, none⟩ := by
  simp [successor]

def projectedVertex (s g : Nat → Nat) : Nat → Vertex
  | 0 => ⟨s 0, none⟩
  | t+1 => ⟨s (t+1), some (g t)⟩

theorem projected_state (s g : Nat → Nat) (t : Nat) :
    (projectedVertex s g t).state = s t := by
  cases t <;> rfl

def BaseWalk (base : LabeledBase) (s e : Nat → Nat) : Prop :=
  ∀ t, e t ∈ base.outgoing (s t) ∧ base.target (e t) = s (t+1)

def RowWalk (base : LabeledBase) (nodes : List RawNode) (s e g : Nat → Nat) : Prop :=
  ∀ t, (e t, g t) ∈ productRow base nodes (projectedVertex s g t) ∧
    successor base (e t,g t) = projectedVertex s g (t+1)

theorem row_walk_iff (base : LabeledBase) (nodes : List RawNode) (s e g : Nat → Nat) :
    RowWalk base nodes s e g ↔
      BaseWalk base s e ∧ (∀ t, g t < combinations nodes) ∧
      (edgeValues (fun t => base.atom (s t)) (fun t => base.step (e t)) nodes g 0
        (nodes.length - 1) = false) ∧
      ∀ t, g t = currentWord nodes
        (edgeValues (fun j => base.atom (s j)) (fun j => base.step (e j)) nodes g (t+1)) := by
  constructor
  · intro run
    have row (t : Nat) := (productRow_spec _ _ _ _ _).mp (run t).1
    refine ⟨?_, fun t => (row t).2.1, ?_, ?_⟩
    · intro t
      exact ⟨by simpa [projected_state] using (row t).1, congrArg Vertex.state (run t).2⟩
    · simpa [trialOK, compatible, projectedVertex, edgeValues] using (row 0).2.2
    · intro t
      exact of_decide_eq_true (row (t+1)).2.2
  · rintro ⟨walk, bound, init, step⟩ t
    refine ⟨(productRow_spec _ _ _ _ _).mpr ⟨?_, bound t, ?_⟩, ?_⟩
    · rw [projected_state]
      exact (walk t).1
    · cases t with
      | zero => simpa [trialOK, compatible, projectedVertex, edgeValues] using init
      | succ t => exact decide_eq_true (step t)
    · simp [successor, projectedVertex, (walk t).2]

def RowJustice (base : LabeledBase) (nodes : List RawNode) (s e g : Nat → Nat) : Prop :=
  let v := edgeValues (fun t => base.atom (s t)) (fun t => base.step (e t)) nodes g
  ∀ i ∈ justiceIds nodes,
    InfOften (fun t => (bitMask (trackedIds nodes) i &&& justiceWord nodes (v t)) ≠ 0)

theorem row_accepting_iff (base : LabeledBase) (nodes : List RawNode)
    (s e : Nat → Nat) (na ne : Nat) (well : NodesSpec na ne 0 nodes)
    (root : RawNode) (idx : nodes[nodes.length - 1]? = some root) (ok : combinations nodes ≠ 0) :
    (∃ g, RowWalk base nodes s e g ∧ RowJustice base nodes s e g) ↔
      BaseWalk base s e ∧
      ¬ semantic (asStreams (fun t => base.atom (s t))) (asStreams (fun t => base.step (e t)))
        nodes (nodes.length - 1) 0 := by
  rw [← packed_trace_iff _ _ _ na ne _ root well idx ok]
  constructor
  · rintro ⟨g, walk, just⟩
    obtain ⟨bw, hg, init, matchesNext⟩ := (row_walk_iff _ _ _ _ _).mp walk
    exact ⟨bw, g, hg, init, matchesNext, just⟩
  · rintro ⟨bw, g, hg, init, matchesNext, just⟩
    exact ⟨g, (row_walk_iff _ _ _ _ _).mpr ⟨bw, hg, init, matchesNext⟩, just⟩

/-! Breadth-first queue for successful, untruncated traversal.
Stateright-TL Product.lean intern_spec, Larger.trans and explore_loop_spec
suggest keeping a processed prefix and extending coverage monotonically.
Here roots and keys are disjoint by construction. A membership test on
vertices with a present word therefore ignores the root placeholders.
The following queue model abstracts map lookup by a list search. -/

def addVertex (queue : List Vertex) (v : Vertex) :=
  if v ∈ queue then queue else queue ++ [v]

def scanRow (base : LabeledBase) : List (Nat × Nat) → List Vertex → List Vertex
  | [], q => q
  | t :: ts, q => scanRow base ts (addVertex q (successor base t))

theorem scanRow_prefix (base : LabeledBase) (trials : List (Nat × Nat)) (q : List Vertex) :
    ∃ extra, scanRow base trials q = q ++ extra := by
  induction trials generalizing q with
  | nil => exact ⟨[], by simp [scanRow]⟩
  | cons t ts ih =>
    rw [scanRow]
    obtain ⟨extra, eq⟩ := ih (addVertex q (successor base t))
    rw [eq, addVertex]
    split
    · exact ⟨extra, rfl⟩
    · exact ⟨successor base t :: extra, by simp⟩

theorem scanRow_mem (base : LabeledBase) (trials : List (Nat × Nat)) (q : List Vertex)
    (v : Vertex) :
    v ∈ scanRow base trials q ↔
      v ∈ q ∨ ∃ t ∈ trials, successor base t = v := by
  induction trials generalizing q with
  | nil => simp [scanRow]
  | cons t ts ih =>
    rw [scanRow, ih, addVertex]
    by_cases seen : successor base t ∈ q
    · rw [ite_eq_left seen]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
      by_cases eq : successor base t = v
      · subst v
        simp [seen]
      · simp [eq]
    · rw [ite_eq_right seen]
      simp [eq_comm, or_assoc]

theorem scanRow_nodup (base : LabeledBase) (trials : List (Nat × Nat))
    (q : List Vertex) (nd : q.Nodup) : (scanRow base trials q).Nodup := by
  induction trials generalizing q with
  | nil => exact nd
  | cons t ts ih =>
    rw [scanRow]
    apply ih
    unfold addVertex
    split
    · exact nd
    · rename_i fresh
      refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
      intro a ha b hb
      have eq : b = successor base t := by simpa using hb
      subst b
      intro bad
      exact fresh (bad ▸ ha)

def processed (base : LabeledBase) (nodes : List RawNode) (q : List Vertex) (head : Nat) :=
  ∀ i, i < head → ∀ v, q[i]? = some v →
    ∀ t ∈ productRow base nodes v, successor base t ∈ q

theorem processed_next (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (head : Nat) (v : Vertex) (get : q[head]? = some v)
    (prior : processed base nodes q head) :
    processed base nodes (scanRow base (productRow base nodes v) q) (head+1) := by
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  obtain ⟨extra, eq⟩ := scanRow_prefix base (productRow base nodes v) q
  intro i hi u atU t ht
  rw [eq, List.getElem?_append_left (by omega)] at atU
  apply (scanRow_mem _ _ _ _).mpr
  by_cases same : i = head
  · subst i
    rw [get] at atU
    have vu := Option.some.inj atU
    subst u
    exact Or.inr ⟨t, ht, rfl⟩
  · exact Or.inl (prior i (by omega) u atU t ht)

def explore (base : LabeledBase) (nodes : List RawNode) :
    Nat → Nat → List Vertex → Option (List Vertex)
  | 0, head, q => if head = q.length then some q else none
  | fuel+1, head, q =>
    match q[head]? with
    | none => some q
    | some v => explore base nodes fuel (head+1) (scanRow base (productRow base nodes v) q)

def Closed (base : LabeledBase) (nodes : List RawNode) (q : List Vertex) :=
  ∀ v ∈ q, ∀ t ∈ productRow base nodes v, successor base t ∈ q

theorem processed_closed (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (head : Nat) (prior : processed base nodes q head) (done : q.length ≤ head) :
    Closed base nodes q := by
  intro v mem
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  exact prior i (by omega) v get

theorem explore_success (base : LabeledBase) (nodes : List RawNode) (fuel head : Nat)
    (q result : List Vertex) (prior : processed base nodes q head)
    (success : explore base nodes fuel head q = some result) :
    Closed base nodes result ∧ (∀ v ∈ q, v ∈ result) ∧ (q.Nodup → result.Nodup) := by
  induction fuel generalizing head q with
  | zero =>
    rw [explore] at success
    split at success
    · rename_i heq
      obtain rfl := Option.some.inj success
      exact ⟨processed_closed _ _ _ _ prior (by omega), fun _ h => h, fun h => h⟩
    · contradiction
  | succ fuel ih =>
    rw [explore] at success
    cases get : q[head]? with
    | none =>
      rw [get] at success
      have eq : q = result := Option.some.inj success
      subst result
      exact ⟨processed_closed _ _ _ _ prior (List.getElem?_eq_none_iff.mp get),
        fun _ h => h, fun h => h⟩
    | some v =>
      rw [get] at success
      obtain ⟨closed, incl, unique⟩ :=
        ih _ _ (processed_next base nodes q head v get prior) success
      exact ⟨closed, fun x hx => incl x ((scanRow_mem _ _ _ _).mpr (Or.inl hx)),
        fun nd => unique (scanRow_nodup _ _ _ nd)⟩

/-! Finite-domain termination, independent of a prior successful return.
Stateright-TL Product.lean explore_spec proves closure given success.
Blood's literal finite guess space admits a domain-size fuel argument. -/

def placeholders (first roots : Nat) : List Vertex :=
  (List.range roots).map (fun r => ⟨r + first, none⟩)

theorem placeholders_unique (first roots : Nat) : (placeholders first roots).Nodup := by
  unfold placeholders List.Nodup
  rw [List.pairwise_map]
  apply (List.nodup_range (n := roots)).imp
  intro a b ne eq
  have heq : a + first = b + first := congrArg Vertex.state eq
  exact ne (by omega)

def keyDomain (states words : Nat) : List Vertex :=
  (List.range states).flatMap fun s =>
    (List.range words).map (fun g => ⟨s, some g⟩)

theorem keyDomain_count (states words : Nat) :
    (keyDomain states words).length = states * words := by
  have aux (ss : List Nat) :
      (ss.flatMap (fun s => (List.range words).map
        (fun g => (⟨s, some g⟩ : Vertex)))).length = ss.length * words := by
    induction ss with
    | nil => simp
    | cons s ss ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simpa [keyDomain] using aux (List.range states)

def domain (first roots states : Nat) (nodes : List RawNode) :=
  placeholders first roots ++ keyDomain states (combinations nodes)

theorem domain_count (first roots states : Nat) (nodes : List RawNode) :
    (domain first roots states nodes).length = roots + states * combinations nodes := by
  simp [domain, placeholders, keyDomain_count]

def TargetsIn (base : LabeledBase) (states : Nat) : Prop :=
  ∀ s, s < states → ∀ e ∈ base.outgoing s, base.target e < states

theorem domain_state (first roots states : Nat) (nodes : List RawNode)
    (slice : first + roots ≤ states) (v : Vertex)
    (mem : v ∈ domain first roots states nodes) : v.state < states := by
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    have lt := List.mem_range.mp hr
    change r + first < states
    omega
  · obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mp hs

theorem domain_closed (base : LabeledBase) (nodes : List RawNode)
    (first roots states : Nat) (slice : first + roots ≤ states)
    (targets : TargetsIn base states) :
    Closed base nodes (domain first roots states nodes) := by
  intro v hv t ht
  rcases t with ⟨e, g⟩
  obtain ⟨he, hg, _⟩ := (productRow_spec _ _ _ _ _).mp ht
  have lt := targets v.state (domain_state _ _ _ _ slice v hv) e he
  apply List.mem_append.mpr
  exact Or.inr (List.mem_flatMap.mpr ⟨base.target e, List.mem_range.mpr lt,
    List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩⟩)

theorem explore_total (base : LabeledBase) (nodes : List RawNode) (space : List Vertex)
    (closed : Closed base nodes space) (fuel head : Nat) (q : List Vertex)
    (sub : q ⊆ space) (nd : q.Nodup) (cursor : head ≤ q.length)
    (enough : space.length ≤ head + fuel) :
    ∃ result, explore base nodes fuel head q = some result := by
  induction fuel generalizing head q with
  | zero =>
    have le := nd.length_le_of_subset sub
    have h : head = q.length := by omega
    exact ⟨q, by simp [explore, h]⟩
  | succ fuel ih =>
    rw [explore]
    cases get : q[head]? with
    | none => exact ⟨q, rfl⟩
    | some v =>
      have lt := (List.getElem?_eq_some_iff.mp get).choose
      have mem : v ∈ space := sub (List.mem_of_getElem? get)
      let ext := scanRow base (productRow base nodes v) q
      have sub' : ext ⊆ space := by
        intro x hx
        rcases (scanRow_mem _ _ _ x).mp hx with h | ⟨t, ht, rfl⟩
        · exact sub h
        · exact closed v mem t ht
      have cur : head + 1 ≤ ext.length := by
        obtain ⟨extra, eq⟩ := scanRow_prefix base (productRow base nodes v) q
        unfold ext
        rw [eq, List.length_append]
        omega
      exact ih (head+1) ext sub' (scanRow_nodup _ _ _ nd) cur (by omega)

theorem product_queue_total (base : LabeledBase) (nodes : List RawNode)
    (first roots states : Nat) (slice : first + roots ≤ states)
    (targets : TargetsIn base states) :
    ∃ result, explore base nodes (roots + states * combinations nodes) 0
        (placeholders first roots) = some result ∧
      Closed base nodes result ∧ (∀ v ∈ placeholders first roots, v ∈ result) ∧ result.Nodup := by
  have nd := placeholders_unique first roots
  obtain ⟨result, h⟩ := explore_total base nodes _ (domain_closed base nodes first roots states slice targets)
    (roots + states * combinations nodes) 0 (placeholders first roots)
    (fun _ hx => List.mem_append.mpr (Or.inl hx)) nd (Nat.zero_le _)
    (by simp [domain_count])
  obtain ⟨cl, incl, unique⟩ := explore_success _ _ _ _ _ _ (by intro i hi; omega) h
  exact ⟨result, h, cl, incl, unique nd⟩

/-! CSR materialization. Product.lean Stands/Covered and
explore_loop_spec relate one row of the Rust product to a slice of output
edges. Blood appends target, via and hit to aligned arrays. We store each
triple together, then project. A row can be empty or have repeated edges. -/

def rowOffset {α : Type} (rows : List (List α)) (i : Nat) :=
  ((rows.take i).flatten).length

theorem offset_step {α : Type} (rows : List (List α)) (i : Nat) (row : List α)
    (get : rows[i]? = some row) :
    rowOffset rows (i+1) = rowOffset rows i + row.length := by
  simp [rowOffset, List.take_add_one, get]

theorem offset_end {α : Type} (rows : List (List α)) :
    rowOffset rows rows.length = rows.flatten.length := by
  simp [rowOffset]

theorem csr_exact {α : Type} (rows : List (List α)) (i : Nat) (row : List α)
    (get : rows[i]? = some row) (j : Nat) (lt : j < row.length) :
    rows.flatten[rowOffset rows i + j]? = row[j]? := by
  induction rows generalizing i with
  | nil => simp at get
  | cons r rs ih =>
    cases i with
    | zero =>
      have eq : r = row := Option.some.inj get
      subst r
      simp only [rowOffset, List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_add,
        List.flatten_cons, List.getElem?_append_left lt]
    | succ i =>
      have off : rowOffset (r :: rs) (i+1) = r.length + rowOffset rs i := by
        simp [rowOffset]
      rw [off, List.flatten_cons, List.getElem?_append_right (by omega)]
      have arith : r.length + rowOffset rs i + j - r.length = rowOffset rs i + j := by omega
      rw [arith]
      exact ih i get

structure StoredEdge where
  target : Nat
  via : Nat
  justice : Nat
  deriving DecidableEq

def encodeEdge (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (v : Vertex) (t : Nat × Nat) : StoredEdge :=
  ⟨q.idxOf (successor base t), t.1,
    justiceWord nodes (evalValues (base.atom v.state) (base.step t.1) nodes t.2)⟩

def rowsOf (base : LabeledBase) (nodes : List RawNode) (q : List Vertex) :=
  q.map (fun v => (productRow base nodes v).map (encodeEdge base nodes q v))

theorem rowsOf_exact (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (i : Nat) (v : Vertex) (get : q[i]? = some v) :
    (rowsOf base nodes q)[i]? =
      some ((productRow base nodes v).map (encodeEdge base nodes q v)) := by
  rw [rowsOf, List.getElem?_map, get]
  rfl

theorem csr_slot_exact (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (i : Nat) (v : Vertex) (get : q[i]? = some v)
    (j : Nat) (t : Nat × Nat) (trial : (productRow base nodes v)[j]? = some t) :
    (rowsOf base nodes q).flatten[rowOffset (rowsOf base nodes q) i + j]? =
      some (encodeEdge base nodes q v t) := by
  have lt := (List.getElem?_eq_some_iff.mp trial).choose
  rw [csr_exact _ _ _ (rowsOf_exact _ _ _ _ _ get) j (by simpa using lt),
    List.getElem?_map, trial]
  rfl

theorem stored_target_exact (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (closed : Closed base nodes q) (v : Vertex) (mem : v ∈ q)
    (t : Nat × Nat) (trial : t ∈ productRow base nodes v) :
    q[(encodeEdge base nodes q v t).target]? = some (successor base t) := by
  have ht := closed v mem t trial
  exact List.getElem?_eq_some_iff.mpr
    ⟨List.idxOf_lt_length_of_mem ht, List.getElem_idxOf (List.idxOf_lt_length_of_mem ht)⟩

theorem csr_decode {α : Type} (rows : List (List α)) (i : Nat) (row : List α)
    (get : rows[i]? = some row) (x : α) :
    (∃ j, rowOffset rows i ≤ j ∧ j < rowOffset rows (i+1) ∧ rows.flatten[j]? = some x) ↔
      x ∈ row := by
  rw [offset_step rows i row get]
  constructor
  · rintro ⟨j, lo, hi, hx⟩
    have lt : j - rowOffset rows i < row.length := by omega
    have eq := csr_exact rows i row get _ lt
    rw [Nat.add_sub_of_le lo, hx] at eq
    exact List.mem_of_getElem? eq.symm
  · intro h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
    have lt := (List.getElem?_eq_some_iff.mp hk).choose
    exact ⟨rowOffset rows i + k, by omega, by omega, (csr_exact rows i row get k lt).trans hk⟩

def InCSR (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (i : Nat) (edge : StoredEdge) : Prop :=
  let rows := rowsOf base nodes q
  ∃ j, rowOffset rows i ≤ j ∧ j < rowOffset rows (i+1) ∧ rows.flatten[j]? = some edge

theorem inCSR_iff (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (i : Nat) (v : Vertex) (get : q[i]? = some v) (edge : StoredEdge) :
    InCSR base nodes q i edge ↔
      ∃ t ∈ productRow base nodes v, encodeEdge base nodes q v t = edge := by
  exact (csr_decode _ _ _ (rowsOf_exact base nodes q i v get) edge).trans List.mem_map

theorem encoded_injective (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (closed : Closed base nodes q) (v : Vertex) (mem : v ∈ q)
    (t u : Nat × Nat) (ht : t ∈ productRow base nodes v)
    (hu : u ∈ productRow base nodes v)
    (eq : encodeEdge base nodes q v t = encodeEdge base nodes q v u) : t = u := by
  have h := stored_target_exact base nodes q closed v mem t ht
  rw [eq, stored_target_exact base nodes q closed v mem u hu] at h
  apply Prod.ext
  · exact congrArg StoredEdge.via eq
  · exact Option.some.inj (congrArg Vertex.expected (Option.some.inj h).symm)

/-- A transition can be reconstructed from its row, its completed-edge
identity and the destination's expected word. The concrete justice label
is preserved even when several transitions share a destination state. -/
theorem inCSR_trial_iff (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (closed : Closed base nodes q) (i : Nat) (v : Vertex)
    (get : q[i]? = some v) (e g : Nat) :
    (∃ edge, InCSR base nodes q i edge ∧ edge.via = e ∧
      q[edge.target]? = some (successor base (e,g)) ∧
      edge.justice = justiceWord nodes (evalValues (base.atom v.state) (base.step e) nodes g)) ↔
      (e,g) ∈ productRow base nodes v := by
  have mem := List.mem_of_getElem? get
  constructor
  · rintro ⟨edge, he, via, target, _⟩
    obtain ⟨⟨a,b⟩, h, rfl⟩ := (inCSR_iff base nodes q i v get edge).mp he
    rw [stored_target_exact base nodes q closed v mem (a,b) h] at target
    have eq : b = g := Option.some.inj (congrArg Vertex.expected (Option.some.inj target))
    change a = e at via
    subst a
    subst b
    exact h
  · intro h
    exact ⟨encodeEdge base nodes q v (e,g),
      (inCSR_iff _ _ _ _ _ get _).mpr ⟨(e,g), h, rfl⟩, rfl,
      stored_target_exact _ _ _ closed v mem _ h, rfl⟩

def CSRWalk (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (s e g : Nat → Nat) : Prop :=
  ∀ t, ∃ i edge, q[i]? = some (projectedVertex s g t) ∧
    InCSR base nodes q i edge ∧ edge.via = e t ∧
    q[edge.target]? = some (projectedVertex s g (t+1)) ∧
    edge.justice = justiceWord nodes
      (evalValues (base.atom (s t)) (base.step (e t)) nodes (g t))

theorem row_walk_stored (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (closed : Closed base nodes q) (s e g : Nat → Nat)
    (init : (⟨s 0, none⟩ : Vertex) ∈ q) :
    CSRWalk base nodes q s e g ↔ RowWalk base nodes s e g := by
  constructor
  · intro run t
    obtain ⟨i, edge, get, he, via, target, _⟩ := run t
    obtain ⟨⟨a,b⟩, h, rfl⟩ := (inCSR_iff _ _ _ _ _ get edge).mp he
    rw [stored_target_exact base nodes q closed _ (List.mem_of_getElem? get) _ h] at target
    have eq : b = g t := Option.some.inj (congrArg Vertex.expected (Option.some.inj target))
    change a = e t at via
    subst a
    subst b
    exact ⟨h, Option.some.inj target⟩
  · intro run
    have allMem : ∀ t, projectedVertex s g t ∈ q := by
      intro t
      induction t with
      | zero => exact init
      | succ t ih =>
        rw [← (run t).2]
        exact closed _ ih _ (run t).1
    intro t
    obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp (allMem t)
    obtain ⟨edge, he, via, target, hits⟩ :=
      (inCSR_trial_iff base nodes q closed _ _ get (e t) (g t)).mpr (run t).1
    rw [(run t).2] at target
    rw [projected_state] at hits
    exact ⟨i, edge, get, he, via, target, hits⟩

/-- For every starting slice, the untruncated finite product is built
within a finite bound. On each individual root, a CSR walk satisfying the
tableau justice rows exists exactly for a base walk falsifying the query.
This result has no successful traversal premise. -/
theorem product_csr_total_iff (base : LabeledBase) (nodes : List RawNode)
    (first roots states na ne : Nat) (slice : first + roots ≤ states)
    (targets : TargetsIn base states) (well : NodesSpec na ne 0 nodes)
    (root : RawNode) (idx : nodes[nodes.length - 1]? = some root)
    (ok : combinations nodes ≠ 0) :
    ∃ q, explore base nodes (roots + states * combinations nodes) 0
        (placeholders first roots) = some q ∧ q.Nodup ∧ Closed base nodes q ∧
      ∀ r < roots, ∀ s e : Nat → Nat, s 0 = r + first →
        ((∃ g, CSRWalk base nodes q s e g ∧ RowJustice base nodes s e g) ↔
          BaseWalk base s e ∧
          ¬ semantic (asStreams (fun t => base.atom (s t))) (asStreams (fun t => base.step (e t)))
            nodes (nodes.length - 1) 0) := by
  obtain ⟨q, built, closed, incl, unique⟩ := product_queue_total base nodes first roots states slice targets
  refine ⟨q, built, unique, closed, ?_⟩
  intro r hr s e start
  have mem : (⟨s 0, none⟩ : Vertex) ∈ q := by
    apply incl
    exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, by rw [start]⟩
  rw [← row_accepting_iff base nodes s e na ne well root idx ok]
  exact exists_congr (fun g => and_congr (row_walk_stored base nodes q closed s e g mem) Iff.rfl)

/-! Source budget guard order in core/ltl.blood ltl_product.
Product.lean intern_spec and successors_loop_spec prove successful
insertion and row growth under resource guards. Blood separately counts
every attempted guess when a trial cap is active. An incompatible guess
can exceed the trial budget, but cannot trigger the other two limits. -/

structure Limits where
  trials : Nat
  edges : Nat
  nodes : Nat

inductive LimitReason where
  | trials | edges | nodes
  deriving DecidableEq

structure Progress where
  queue : List Vertex
  trials : Nat
  edges : Nat

def exhausted (cap used : Nat) := cap ≠ 0 ∧ used ≥ cap

instance (cap used : Nat) : Decidable (exhausted cap used) := by
  unfold exhausted
  infer_instance

def bump (cap used : Nat) := if cap = 0 then used else used + 1

def scanLimited (base : LabeledBase) (nodes : List RawNode) (v : Vertex) (lim : Limits) :
    List (Nat × Nat) → Progress → Except LimitReason Progress
  | [], p => .ok p
  | t :: ts, p =>
    if exhausted lim.trials p.trials then .error .trials
    else
      let trials := bump lim.trials p.trials
      if trialOK base nodes v t then
        if exhausted lim.edges p.edges then .error .edges
        else if successor base t ∉ p.queue ∧ exhausted lim.nodes p.queue.length then .error .nodes
        else scanLimited base nodes v lim ts
          ⟨addVertex p.queue (successor base t), trials, p.edges + 1⟩
      else scanLimited base nodes v lim ts {p with trials := trials}

theorem scanLimited_success (base : LabeledBase) (nodes : List RawNode) (v : Vertex)
    (lim : Limits) (ts : List (Nat × Nat)) (p out : Progress)
    (run : scanLimited base nodes v lim ts p = .ok out) :
    out.queue = scanRow base (ts.filter (trialOK base nodes v)) p.queue ∧
    out.edges = p.edges + (ts.filter (trialOK base nodes v)).length ∧
    out.trials = (if lim.trials = 0 then p.trials else p.trials + ts.length) := by
  induction ts generalizing p with
  | nil =>
    rw [scanLimited] at run
    obtain rfl := Except.ok.inj run
    simp [scanRow]
  | cons t ts ih =>
    rw [scanLimited] at run
    split at run
    · contradiction
    · dsimp only at run
      split at run
      · rename_i accept
        split at run
        · contradiction
        · split at run
          · contradiction
          · obtain ⟨q, e, tr⟩ := ih _ run
            rw [List.filter_cons_of_pos accept, scanRow]
            simp only [List.length_cons]
            refine ⟨q, ?_, ?_⟩
            · dsimp only at e
              omega
            · by_cases h : lim.trials = 0
              · simpa [bump, h] using tr
              · simpa [bump, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tr
      · rename_i reject
        obtain ⟨q, e, tr⟩ := ih _ run
        rw [List.filter_cons_of_neg reject]
        refine ⟨q, e, ?_⟩
        by_cases h : lim.trials = 0
        · simpa [bump, h] using tr
        · simpa [bump, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using tr

/-- Out-of-fuel is an artifact of the model. A separate proof excludes
it at the finite-state upper bound. Budget errors remain explicit. -/
def limitedLoop (base : LabeledBase) (nodes : List RawNode) (lim : Limits) :
    Nat → Nat → Progress → Option (Except LimitReason Progress)
  | 0, head, p => if head = p.queue.length then some (.ok p) else none
  | fuel+1, head, p =>
    match p.queue[head]? with
    | none => some (.ok p)
    | some v =>
      match scanLimited base nodes v lim (candidatePairs base nodes v) p with
      | .error why => some (.error why)
      | .ok next => limitedLoop base nodes lim fuel (head+1) next

theorem limitedLoop_success (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (fuel head : Nat) (p out : Progress)
    (run : limitedLoop base nodes lim fuel head p = some (.ok out)) :
    explore base nodes fuel head p.queue = some out.queue := by
  induction fuel generalizing head p with
  | zero =>
    rw [limitedLoop] at run
    rw [explore]
    split at run
    · rename_i done
      have eq := Except.ok.inj (Option.some.inj run)
      rw [ite_eq_left done, eq]
    · contradiction
  | succ fuel ih =>
    rw [limitedLoop] at run
    rw [explore]
    cases get : p.queue[head]? with
    | none =>
      rw [get] at run
      have eq : p = out := Except.ok.inj (Option.some.inj run)
      rw [eq]
    | some v =>
      rw [get] at run
      cases hs : scanLimited base nodes v lim (candidatePairs base nodes v) p with
      | error why =>
        simp [hs] at run
      | ok next =>
        simp only [hs] at run
        have eq := (scanLimited_success _ _ _ _ _ _ _ hs).1
        have result := ih (head+1) next run
        rw [eq] at result
        exact result

def limitedProduct (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (first roots states : Nat) :=
  if lim.nodes ≠ 0 ∧ roots > lim.nodes then some (.error LimitReason.nodes)
  else limitedLoop base nodes lim (roots + states * combinations nodes) 0
    ⟨placeholders first roots, 0, 0⟩

theorem limitedProduct_success (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (first roots states : Nat) (out : Progress)
    (run : limitedProduct base nodes lim first roots states = some (.ok out)) :
    explore base nodes (roots + states * combinations nodes) 0
      (placeholders first roots) = some out.queue := by
  unfold limitedProduct at run
  split at run
  · simp at run
  · exact limitedLoop_success _ _ _ _ _ _ _ run

theorem limitedLoop_total (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (fuel head : Nat) (p : Progress) (q : List Vertex)
    (full : explore base nodes fuel head p.queue = some q) :
    ∃ outcome, limitedLoop base nodes lim fuel head p = some outcome := by
  induction fuel generalizing head p with
  | zero =>
    rw [explore] at full
    split at full
    · rename_i done
      exact ⟨.ok p, by simp [limitedLoop, done]⟩
    · contradiction
  | succ fuel ih =>
    rw [limitedLoop]
    rw [explore] at full
    cases get : p.queue[head]? with
    | none => exact ⟨.ok p, rfl⟩
    | some v =>
      rw [get] at full
      dsimp only
      cases hs : scanLimited base nodes v lim (candidatePairs base nodes v) p with
      | error why => exact ⟨.error why, rfl⟩
      | ok next =>
        have eq := (scanLimited_success _ _ _ _ _ _ _ hs).1
        have recFull : explore base nodes fuel (head + 1) next.queue = some q := by
          rw [eq]
          exact full
        exact ih (head+1) next recFull

theorem limitedProduct_total (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (first roots states : Nat) (slice : first + roots ≤ states)
    (targets : TargetsIn base states) :
    ∃ outcome, limitedProduct base nodes lim first roots states = some outcome := by
  unfold limitedProduct
  split
  · exact ⟨.error .nodes, rfl⟩
  · obtain ⟨q, h, _⟩ := product_queue_total base nodes first roots states slice targets
    exact limitedLoop_total base nodes lim _ 0 ⟨placeholders first roots, 0, 0⟩ q h

theorem limited_csr_iff (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (first roots states na ne : Nat) (slice : first + roots ≤ states)
    (targets : TargetsIn base states) (well : NodesSpec na ne 0 nodes)
    (root : RawNode) (idx : nodes[nodes.length - 1]? = some root)
    (ok : combinations nodes ≠ 0) (out : Progress)
    (run : limitedProduct base nodes lim first roots states = some (.ok out))
    (r : Nat) (hr : r < roots) (s e : Nat → Nat) (start : s 0 = r + first) :
    (∃ g, CSRWalk base nodes out.queue s e g ∧ RowJustice base nodes s e g) ↔
      BaseWalk base s e ∧
       ¬ semantic (asStreams (fun t => base.atom (s t))) (asStreams (fun t => base.step (e t)))
         nodes (nodes.length - 1) 0 := by
  obtain ⟨q, built, _, _, spec⟩ :=
    product_csr_total_iff base nodes first roots states na ne slice targets well root idx ok
  have checks := limitedProduct_success _ _ _ _ _ _ _ run
  rw [built] at checks
  have eq := Option.some.inj checks
  rw [← eq]
  exact spec r hr s e start

/-! Separate fairness input for CTL* subformula evaluation. The lifted
rows refer to the completed base, independently of evaluation atom rows.
Accept.lean Meets and Avoids of the pinned reference use recurrent edge
classes. Here the weak condition is eventual continuous enabledness,
while the strong condition only requires recurring enabledness. -/

structure BaseLabels where
  real : Nat → List (Nat × Nat)
  original : Nat → Option Nat

def readBit (row : List Bool) (j : Nat) : Bool := row[j]?.getD false

def takenAt (labels : BaseLabels) (row : List Bool) (e : Nat) : Bool :=
  match labels.original e with
  | some j => readBit row j
  | none => false

def activeAt (labels : BaseLabels) (row : List Bool) (s : Nat) : Bool :=
  rowActive (readBit row) (labels.real s)

def fairRun (labels : BaseLabels) (f : FairInput) (s e : Nat → Nat) : Prop :=
  (∀ row ∈ f.weak,
     (∃ start, ∀ t, start ≤ t → activeAt labels row (s t) = true) →
       InfOften (fun t => takenAt labels row (e t) = true)) ∧
  (∀ row ∈ f.strong,
     InfOften (fun t => activeAt labels row (s t) = true) →
       InfOften (fun t => takenAt labels row (e t) = true))

def liftedFair (labels : BaseLabels) (f : FairInput) (s : Nat → Nat)
    (edges : Nat → StoredEdge) : Prop :=
  (∀ row ∈ f.weak,
     InfOften (fun t => (!activeAt labels row (s t) || takenAt labels row (edges t).via) = true)) ∧
  (∀ row ∈ f.strong,
     InfOften (fun t => activeAt labels row (s t) = true) →
       InfOften (fun t => takenAt labels row (edges t).via = true))

theorem lift_fair_iff (labels : BaseLabels) (f : FairInput) (s e : Nat → Nat)
    (edges : Nat → StoredEdge) (via : ∀ t, (edges t).via = e t) :
    liftedFair labels f s edges ↔ fairRun labels f s e := by
  unfold liftedFair fairRun
  simp only [via, Bool.or_eq_true]
  apply and_congr _ Iff.rfl
  apply forall_congr'
  intro row
  apply forall_congr'
  intro _
  simpa using weak_temporal_iff (fun t => activeAt labels row (s t) = true)
    (fun t => takenAt labels row (e t) = true)

def storedRun (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (s e g : Nat → Nat) (edges : Nat → StoredEdge) : Prop :=
  ∀ t, ∃ i, q[i]? = some (projectedVertex s g t) ∧
    InCSR base nodes q i (edges t) ∧ (edges t).via = e t ∧
    q[(edges t).target]? = some (projectedVertex s g (t+1)) ∧
    (edges t).justice = justiceWord nodes
      (evalValues (base.atom (s t)) (base.step (e t)) nodes (g t))

theorem storedRun_iff (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (s e g : Nat → Nat) :
    (∃ edges, storedRun base nodes q s e g edges) ↔ CSRWalk base nodes q s e g := by
  constructor
  · rintro ⟨edges, run⟩ t
    obtain ⟨i, h⟩ := run t
    exact ⟨i, edges t, h⟩
  · intro run
    let edge := fun t => Classical.choose (Classical.choose_spec (run t))
    exact ⟨edge, fun t => ⟨Classical.choose (run t),
      Classical.choose_spec (Classical.choose_spec (run t))⟩⟩

def storedJustice (nodes : List RawNode) (edges : Nat → StoredEdge) :=
  ∀ i ∈ justiceIds nodes, InfOften (fun t => (bitMask (trackedIds nodes) i &&& (edges t).justice) ≠ 0)

theorem stored_acceptance_iff (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (s e g : Nat → Nat) (edges : Nat → StoredEdge) (labels : BaseLabels) (f : FairInput)
    (run : storedRun base nodes q s e g edges) :
    (liftedFair labels f s edges ∧ storedJustice nodes edges) ↔
      fairRun labels f s e ∧ RowJustice base nodes s e g := by
  have via (t : Nat) : (edges t).via = e t := by
    obtain ⟨_, _, _, h, _⟩ := run t
    exact h
  have hits (t : Nat) : (edges t).justice = justiceWord nodes
      (evalValues (base.atom (s t)) (base.step (e t)) nodes (g t)) := by
    obtain ⟨_, _, _, _, _, h⟩ := run t
    exact h
  rw [lift_fair_iff labels f s e edges via]
  simp only [storedJustice, hits, RowJustice, edgeValues]

theorem limited_fair_product_iff (base : LabeledBase) (nodes : List RawNode)
    (labels : BaseLabels) (f : FairInput) (lim : Limits)
    (first roots states na ne : Nat) (slice : first + roots ≤ states)
    (targets : TargetsIn base states) (well : NodesSpec na ne 0 nodes)
    (root : RawNode) (idx : nodes[nodes.length - 1]? = some root)
    (ok : combinations nodes ≠ 0) (out : Progress)
    (run : limitedProduct base nodes lim first roots states = some (.ok out))
    (r : Nat) (hr : r < roots) (s e : Nat → Nat) (start : s 0 = r + first) :
    (∃ g edges, storedRun base nodes out.queue s e g edges ∧
      liftedFair labels f s edges ∧ storedJustice nodes edges) ↔
      fairRun labels f s e ∧ BaseWalk base s e ∧
        ¬ semantic (asStreams (fun t => base.atom (s t))) (asStreams (fun t => base.step (e t)))
          nodes (nodes.length - 1) 0 := by
  rw [← limited_csr_iff base nodes lim first roots states na ne slice targets well root idx ok out run
    r hr s e start]
  constructor
  · rintro ⟨g, edges, actual, fair, just⟩
    obtain ⟨fairBase, j⟩ := (stored_acceptance_iff _ _ _ _ _ _ _ labels f actual).mp ⟨fair, just⟩
    exact ⟨fairBase, g, (storedRun_iff _ _ _ _ _ _).mp ⟨edges, actual⟩, j⟩
  · rintro ⟨fair, g, walk, just⟩
    obtain ⟨edges, actual⟩ := (storedRun_iff _ _ _ _ _ _).mpr walk
    exact ⟨g, edges, actual, (stored_acceptance_iff _ _ _ _ _ _ _ labels f actual).mpr ⟨fair, just⟩⟩

/-! Reading an actual stored edge. The edge carries no independent
assumption about its justice label, destination or guess. Decode these
from CSR membership and the destination queue lookup. -/

def NativeWalk (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (r : Nat) (ids : Nat → Nat) (edges : Nat → StoredEdge) : Prop :=
  ids 0 = r ∧ ∀ t, InCSR base nodes q (ids t) (edges t) ∧ (edges t).target = ids (t+1)

theorem explore_prefix (base : LabeledBase) (nodes : List RawNode) (fuel head : Nat)
    (q result : List Vertex) (success : explore base nodes fuel head q = some result) :
    ∃ extra, result = q ++ extra := by
  induction fuel generalizing head q with
  | zero =>
    rw [explore] at success
    split at success
    · obtain rfl := Option.some.inj success
      exact ⟨[], by simp⟩
    · contradiction
  | succ fuel ih =>
    rw [explore] at success
    cases get : q[head]? with
    | none =>
      rw [get] at success
      have eq : q = result := Option.some.inj success
      exact ⟨[], by simp [eq]⟩
    | some v =>
      rw [get] at success
      obtain ⟨later, eq⟩ := ih (head + 1) (scanRow base (productRow base nodes v) q) success
      obtain ⟨next, add⟩ := scanRow_prefix base (productRow base nodes v) q
      exact ⟨next ++ later, by rw [eq, add, List.append_assoc]⟩

theorem placeholder_index (base : LabeledBase) (nodes : List RawNode) (fuel first roots : Nat)
    (q : List Vertex) (success : explore base nodes fuel 0 (placeholders first roots) = some q)
    (r : Nat) (hr : r < roots) : q[r]? = some ⟨r+first, none⟩ := by
  obtain ⟨extra, eq⟩ := explore_prefix _ _ _ _ _ _ success
  rw [eq, List.getElem?_append_left (by simpa [placeholders] using hr)]
  simp [placeholders, hr]

theorem native_target (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (closed : Closed base nodes q) (i : Nat) (v : Vertex) (get : q[i]? = some v)
    (edge : StoredEdge) (mem : InCSR base nodes q i edge) :
    ∃ g, q[edge.target]? = some ⟨base.target edge.via, some g⟩ ∧
      edge.justice = justiceWord nodes
        (evalValues (base.atom v.state) (base.step edge.via) nodes g) := by
  obtain ⟨⟨e, g⟩, h, rfl⟩ := (inCSR_iff _ _ _ _ _ get edge).mp mem
  exact ⟨g, stored_target_exact _ _ _ closed v (List.mem_of_getElem? get) (e,g) h, rfl⟩

theorem native_decode (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (closed : Closed base nodes q) (r start : Nat) (root : q[r]? = some ⟨start, none⟩)
    (ids : Nat → Nat) (edges : Nat → StoredEdge) (run : NativeWalk base nodes q r ids edges) :
    ∃ s g, s 0 = start ∧ storedRun base nodes q s (fun t => (edges t).via) g edges := by
  have initial : q[ids 0]? = some ⟨start, none⟩ := by rw [run.1, root]
  have each : ∀ t, ∃ v, q[ids t]? = some v := by
    intro t
    induction t with
    | zero => exact ⟨_, initial⟩
    | succ t ih =>
      obtain ⟨v, get⟩ := ih
      obtain ⟨g, next, _⟩ := native_target _ _ _ closed _ v get (edges t) (run.2 t).1
      rw [(run.2 t).2] at next
      exact ⟨_, next⟩
  let v := fun t => Classical.choose (each t)
  have get (t : Nat) : q[ids t]? = some (v t) := Classical.choose_spec (each t)
  have step (t : Nat) := native_target _ _ _ closed _ _ (get t) (edges t) (run.2 t).1
  let g := fun t => Classical.choose (step t)
  let s := fun t => (v t).state
  have v0 : v 0 = ⟨start, none⟩ := Option.some.inj ((get 0).symm.trans initial)
  have agree (t : Nat) : projectedVertex s g t = v t := by
    cases t with
    | zero => simp [projectedVertex, s, v0]
    | succ t =>
      have next : q[(edges t).target]? = some ⟨base.target (edges t).via, some (g t)⟩ :=
        (Classical.choose_spec (step t)).1
      rw [(run.2 t).2, get] at next
      have eq : v (t+1) = ⟨base.target (edges t).via, some (g t)⟩ := Option.some.inj next
      simp [projectedVertex, s, eq]
  refine ⟨s, g, congrArg Vertex.state v0, ?_⟩
  intro t
  refine ⟨ids t, ?_, (run.2 t).1, rfl, ?_, (Classical.choose_spec (step t)).2⟩
  · rw [agree, get]
  · rw [(run.2 t).2, agree, get]

theorem native_encode (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (nd : q.Nodup) (r : Nat) (s e g : Nat → Nat) (edges : Nat → StoredEdge)
    (root : q[r]? = some ⟨s 0, none⟩) (run : storedRun base nodes q s e g edges) :
    ∃ ids, NativeWalk base nodes q r ids edges := by
  let ids := fun t => Classical.choose (run t)
  have get (t : Nat) : q[ids t]? = some (projectedVertex s g t) :=
    (Classical.choose_spec (run t)).1
  refine ⟨ids, ?_, ?_⟩
  · exact nd.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp (get 0)).choose
      ((get 0).trans root.symm)
  · intro t
    have recd := Classical.choose_spec (run t)
    have target : q[(edges t).target]? = some (projectedVertex s g (t+1)) := recd.2.2.2.1
    exact ⟨recd.2.1, nd.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp target).choose
      (target.trans (get (t+1)).symm)⟩

/-- The fairness rows are read at the actual source queue slot, using
the original completed-edge identity in the via column. -/
def stateAt (q : List Vertex) (ids : Nat → Nat) (t : Nat) : Nat :=
  ((q[ids t]?).getD ⟨0, none⟩).state

theorem native_state_eq (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (r : Nat) (ids : Nat → Nat) (edges : Nat → StoredEdge)
    (s e g : Nat → Nat) (root : q[r]? = some ⟨s 0, none⟩)
    (run : NativeWalk base nodes q r ids edges)
    (recorded : storedRun base nodes q s e g edges) : stateAt q ids = s := by
  funext t
  cases t with
  | zero => simp [stateAt, run.1, root]
  | succ t =>
    obtain ⟨_, _, _, _, dest, _⟩ := recorded t
    rw [(run.2 t).2] at dest
    simp [stateAt, dest, projected_state]

def acceptsAt (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (labels : BaseLabels) (f : FairInput) (r : Nat) :=
  ∃ ids edges, NativeWalk base nodes q r ids edges ∧
    liftedFair labels f (stateAt q ids) edges ∧ storedJustice nodes edges

theorem acceptsAt_iff (base : LabeledBase) (nodes : List RawNode) (labels : BaseLabels)
    (f : FairInput) (lim : Limits) (first roots states na ne : Nat)
    (slice : first + roots ≤ states) (targets : TargetsIn base states)
    (well : NodesSpec na ne 0 nodes) (root : RawNode)
    (idx : nodes[nodes.length - 1]? = some root) (ok : combinations nodes ≠ 0)
    (out : Progress) (run : limitedProduct base nodes lim first roots states = some (.ok out))
    (r : Nat) (hr : r < roots) :
    acceptsAt base nodes out.queue labels f r ↔
      ∃ s e, s 0 = r + first ∧ fairRun labels f s e ∧ BaseWalk base s e ∧
        ¬ semantic (asStreams (fun t => base.atom (s t))) (asStreams (fun t => base.step (e t)))
          nodes (nodes.length - 1) 0 := by
  have full := limitedProduct_success _ _ _ _ _ _ _ run
  have initial := placeholder_index _ _ _ _ _ _ full r hr
  obtain ⟨closed, _, unique⟩ := explore_success _ _ _ _ _ _ (by intro i hi; omega) full
  have nd := unique (placeholders_unique first roots)
  constructor
  · rintro ⟨ids, edges, path, fair, hits⟩
    obtain ⟨s, g, start, stored⟩ := native_decode _ _ _ closed _ _ initial ids edges path
    have h0 : out.queue[r]? = some ⟨s 0, none⟩ := by rw [start, initial]
    rw [native_state_eq _ _ _ _ _ _ _ _ _ h0 path stored] at fair
    refine ⟨s, fun t => (edges t).via, start, ?_⟩
    apply (limited_fair_product_iff base nodes labels f lim first roots states na ne
      slice targets well root idx ok out run r hr s _ start).mp
    exact ⟨g, edges, stored, fair, hits⟩
  · rintro ⟨s, e, start, h⟩
    obtain ⟨g, edges, stored, fair, hits⟩ :=
      (limited_fair_product_iff base nodes labels f lim first roots states na ne
        slice targets well root idx ok out run r hr s e start).mpr h
    have h0 : out.queue[r]? = some ⟨s 0, none⟩ := by rw [start, initial]
    obtain ⟨ids, path⟩ := native_encode _ _ _ nd _ _ _ _ _ h0 stored
    exact ⟨ids, edges, path, (native_state_eq _ _ _ _ _ _ _ _ _ h0 path stored).symm ▸ fair, hits⟩

/-! Input to completed edge rows. Edges are given in source order as
pairs of original CSR edge ID and target. The indexing proof below
relates each completed CSR slot to exactly the corresponding real or
synthetic edge. The original edge sentinel is only interpreted after
the comparison against the real edge count. -/

structure RealInput where
  states : Nat
  count : Nat
  row : Nat → List (Nat × Nat)

def InputOK (b : RealInput) : Prop :=
  ∀ s, s < b.states → ∀ t ∈ b.row s, t.1 < b.count ∧ t.2 < b.states

def completedRows (b : RealInput) (tlc : Bool) :=
  (List.range b.states).map (fun s => completeRow tlc s (b.row s))

def completedSlot (b : RealInput) (tlc : Bool) (e : Nat) : CompletedEdge :=
  ((completedRows b tlc).flatten[e]?).getD ⟨0, 0, none⟩

def completedOut (b : RealInput) (tlc : Bool) (s : Nat) : List Nat :=
  (List.range (completeRow tlc s (b.row s)).length).map
    (fun j => rowOffset (completedRows b tlc) s + j)

theorem completed_get (b : RealInput) (tlc : Bool) (s : Nat) (hs : s < b.states) :
    (completedRows b tlc)[s]? = some (completeRow tlc s (b.row s)) := by
  simp [completedRows, hs]

theorem completed_slot_iff (b : RealInput) (tlc : Bool) (s : Nat) (hs : s < b.states)
    (a : CompletedEdge) :
    (∃ e ∈ completedOut b tlc s, completedSlot b tlc e = a) ↔
      a ∈ completeRow tlc s (b.row s) := by
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have lt := List.mem_range.mp hj
    have slot := csr_exact _ _ _ (completed_get b tlc s hs) j lt
    unfold completedSlot
    rw [slot, List.getElem?_eq_getElem lt]
    exact List.getElem_mem lt
  · intro h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
    have lt := (List.getElem?_eq_some_iff.mp hj).choose
    refine ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr lt, rfl⟩, ?_⟩
    unfold completedSlot
    rw [csr_exact _ _ _ (completed_get b tlc s hs) j lt, hj]
    rfl

theorem completed_bounds (b : RealInput) (tlc : Bool) (valid : InputOK b)
    (s : Nat) (hs : s < b.states) (e : Nat) (he : e ∈ completedOut b tlc s) :
    (completedSlot b tlc e).source = s ∧
    (completedSlot b tlc e).target < b.states ∧
    (∀ j, (completedSlot b tlc e).realIndex = some j → j < b.count) := by
  have h := (completed_slot_iff b tlc s hs _).mp ⟨e, he, rfl⟩
  generalize completedSlot b tlc e = a at *
  rcases List.mem_append.mp h with real | synthetic
  · obtain ⟨⟨j,t⟩, mem, rfl⟩ := List.mem_map.mp real
    obtain ⟨le, lt⟩ := valid s hs (j,t) mem
    exact ⟨rfl, lt, fun _ eq => Option.some.inj eq ▸ le⟩
  · split at synthetic
    · obtain rfl := List.mem_singleton.mp synthetic
      exact ⟨rfl, hs, by simp⟩
    · contradiction

def originalID (b : RealInput) (tlc : Bool) (e : Nat) :=
  (completedSlot b tlc e).realIndex.getD b.count

def originalIndex (b : RealInput) (tlc : Bool) (e : Nat) :=
  if originalID b tlc e < b.count then some (originalID b tlc e) else none

theorem originalIndex_spec (b : RealInput) (tlc : Bool) (valid : InputOK b)
    (s : Nat) (hs : s < b.states) (e : Nat) (he : e ∈ completedOut b tlc s) :
    originalIndex b tlc e = (completedSlot b tlc e).realIndex := by
  unfold originalIndex originalID
  cases h : (completedSlot b tlc e).realIndex with
  | none => simp
  | some j => simp [(completed_bounds b tlc valid s hs e he).2.2 j h]

def baseLabels (b : RealInput) (tlc : Bool) : BaseLabels :=
  ⟨b.row, originalIndex b tlc⟩

def toBase (b : RealInput) (tlc : Bool) (q : EvalQuery) : LabeledBase where
  outgoing := completedOut b tlc
  target := fun e => (completedSlot b tlc e).target
  atom := fun s i => readBit (q.atoms[i]?.getD []) s
  step := fun e i => takenAt (baseLabels b tlc) (q.steps[i]?.getD []) e

theorem toBase_targets (b : RealInput) (tlc : Bool) (q : EvalQuery) (valid : InputOK b) :
    TargetsIn (toBase b tlc q) b.states :=
  fun s hs e he => (completed_bounds b tlc valid s hs e he).2.1

theorem atom_label_exact (b : RealInput) (tlc : Bool) (q : EvalQuery)
    (valid : ValidEval b.states b.count q) (s : Nat) (hs : s < b.states)
    (i : Nat) (hi : i < q.atoms.length) :
    q.atoms[i][s]? = some ((toBase b tlc q).atom s i) := by
  have width := valid.2.1 q.atoms[i] (List.getElem_mem hi)
  have lt : s < q.atoms[i].length := by omega
  simp [toBase, readBit, hi, lt]

theorem step_label_exact (b : RealInput) (tlc : Bool) (q : EvalQuery)
    (valid : ValidEval b.states b.count q) (input : InputOK b)
    (s : Nat) (hs : s < b.states) (e : Nat) (he : e ∈ completedOut b tlc s)
    (i : Nat) (hi : i < q.steps.length) :
    match (completedSlot b tlc e).realIndex with
    | none => (toBase b tlc q).step e i = false
    | some j => q.steps[i][j]? = some ((toBase b tlc q).step e i) := by
  have width := valid.2.2.1 q.steps[i] (List.getElem_mem hi)
  simp only [toBase, takenAt, baseLabels, originalIndex_spec b tlc input s hs e he]
  cases h : (completedSlot b tlc e).realIndex with
  | none => rfl
  | some j =>
    have lt : j < q.steps[i].length := by
      rw [width]
      exact (completed_bounds b tlc input s hs e he).2.2 j h
    simp [hi, readBit, lt]

theorem fair_label_exact (b : RealInput) (tlc : Bool) (input : InputOK b)
    (s : Nat) (hs : s < b.states) (e : Nat) (he : e ∈ completedOut b tlc s)
    (row : List Bool) (width : row.length = b.count) :
    (activeAt (baseLabels b tlc) row s = true ↔
        enabled (completeRow tlc s (b.row s)) (fun j => readBit row j = true) s) ∧
    (match (completedSlot b tlc e).realIndex with
      | none => takenAt (baseLabels b tlc) row e = false
      | some j => row[j]? = some (takenAt (baseLabels b tlc) row e)) := by
  refine ⟨rowActive_spec tlc s (b.row s) (readBit row), ?_⟩
  simp only [takenAt, baseLabels, originalIndex_spec b tlc input s hs e he]
  cases h : (completedSlot b tlc e).realIndex with
  | none => rfl
  | some j =>
    have lt : j < row.length := by
      rw [width]
      exact (completed_bounds b tlc input s hs e he).2.2 j h
    simp [readBit, lt]

theorem raw_valid_iff (q : EvalQuery) (f : FairInput) (n m : Nat) :
    (checkEval n m q && checkFair m f) = true ↔ ValidEval n m q ∧ ValidFair m f := by
  rw [Bool.and_eq_true, checkEval_correct, checkFair_correct]

theorem last_node_exists (b : RealInput) (q : EvalQuery)
    (valid : ValidEval b.states b.count q) :
    ∃ n, q.nodes[q.nodes.length - 1]? = some n := by
  have pos := List.length_pos_iff.mpr valid.1
  have lt : q.nodes.length - 1 < q.nodes.length := by omega
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩⟩

/-- A source-level input row, a query without copied fairness classes
and a separately supplied fairness table share the same completed base.
All returned successful products are exact for each root. -/
theorem rooted_product_iff (b : RealInput) (tlc : Bool) (input : InputOK b)
    (q : EvalQuery) (f : FairInput) (lim : Limits)
    (first roots : Nat) (slice : first + roots ≤ b.states)
    (valid : ValidEval b.states b.count q) (ok : combinations q.nodes ≠ 0)
    (out : Progress)
    (run : limitedProduct (toBase b tlc q) q.nodes lim first roots b.states = some (.ok out))
    (r : Nat) (hr : r < roots) :
    acceptsAt (toBase b tlc q) q.nodes out.queue (baseLabels b tlc) f r ↔
      ∃ s e, s 0 = r + first ∧ fairRun (baseLabels b tlc) f s e ∧
        BaseWalk (toBase b tlc q) s e ∧
        ¬ semantic (asStreams (fun t => (toBase b tlc q).atom (s t)))
          (asStreams (fun t => (toBase b tlc q).step (e t))) q.nodes (q.nodes.length - 1) 0 := by
  obtain ⟨root, idx⟩ := last_node_exists b q valid
  exact acceptsAt_iff _ _ _ _ _ _ _ _ _ _ slice (toBase_targets b tlc q input)
    valid.2.2.2 root idx ok out run r hr

theorem completed_has_edge (b : RealInput) (tlc : Bool) (s : Nat) (hs : s < b.states) :
    ∃ e, e ∈ completedOut b tlc s := by
  have pos := List.length_pos_iff.mpr (completeRow_nonempty tlc s (b.row s))
  obtain ⟨a, mem⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨e, he, _⟩ := (completed_slot_iff b tlc s hs a).mpr mem
  exact ⟨e, he⟩

theorem base_path_exists (base : LabeledBase) (states start : Nat)
    (init : start < states) (targets : TargetsIn base states)
    (total : ∀ s, s < states → ∃ e, e ∈ base.outgoing s) :
    ∃ s e, s 0 = start ∧ BaseWalk base s e := by
  let edge := fun i : Fin states => Classical.choose (total i.val i.isLt)
  have legal (i : Fin states) : edge i ∈ base.outgoing i.val :=
    Classical.choose_spec (total i.val i.isLt)
  let next := fun i : Fin states =>
    (⟨base.target (edge i), targets i.val i.isLt _ (legal i)⟩ : Fin states)
  let walk := fun t : Nat => Nat.rec (motive := fun _ => Fin states)
    ⟨start, init⟩ (fun _ i => next i) t
  exact ⟨fun t => (walk t).val, fun t => edge (walk t), rfl,
    fun t => ⟨legal (walk t), rfl⟩⟩

theorem no_fairness_nonvacuous (b : RealInput) (tlc : Bool) (input : InputOK b)
    (q : EvalQuery) (start : Nat) (init : start < b.states) :
    ∃ s e, s 0 = start ∧ fairRun (baseLabels b tlc) ⟨[], []⟩ s e ∧ BaseWalk (toBase b tlc q) s e := by
  obtain ⟨s,e,h,w⟩ := base_path_exists _ _ _ init (toBase_targets b tlc q input)
    (completed_has_edge b tlc)
  exact ⟨s, e, h, by simp [fairRun], w⟩

/-! Transition to the actual SanguineFair CSR and its Legal predicate.
The pinned Product.lean ProdOk and explore_loop_spec likewise maintain
a final offset and bounded targets. Rows here materialize the exact
completed edge ID and acceptance word alongside every target. -/

def storedAt (base : LabeledBase) (nodes : List RawNode) (q : List Vertex) (e : Nat) :=
  ((rowsOf base nodes q).flatten[e]?).getD (⟨0, 0, 0⟩ : StoredEdge)

def fairCSR (base : LabeledBase) (nodes : List RawNode) (q : List Vertex) (roots : Nat) :
    SanguineFair.CSR where
  vertices := q.length
  edges := (rowsOf base nodes q).flatten.length
  roots := roots
  offsets := rowOffset (rowsOf base nodes q)
  targets := fun e => (storedAt base nodes q e).target

theorem fairCSR_shape (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (roots : Nat) (bound : roots ≤ q.length) (closed : Closed base nodes q) :
    SanguineFair.Shape (fairCSR base nodes q roots) := by
  refine ⟨bound, ?_, ?_, ?_, ?_⟩
  · simp [fairCSR, rowOffset]
  · have eq : (rowsOf base nodes q).length = q.length := by simp [rowsOf]
    simpa [eq, fairCSR] using offset_end (rowsOf base nodes q)
  · intro i hi
    change i < q.length at hi
    have get : q[i]? = some q[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
    change rowOffset (rowsOf base nodes q) i ≤ rowOffset (rowsOf base nodes q) (i+1)
    rw [offset_step _ _ _ (rowsOf_exact base nodes q i q[i] get)]
    exact Nat.le_add_right _ _
  · intro e he
    change e < (rowsOf base nodes q).flatten.length at he
    have mem : storedAt base nodes q e ∈ (rowsOf base nodes q).flatten := by
      rw [storedAt, List.getElem?_eq_getElem he]
      exact List.getElem_mem he
    obtain ⟨row, rowMem, edgeMem⟩ := List.mem_flatten.mp mem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp rowMem
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp edgeMem
    change (storedAt base nodes q e).target < q.length
    rw [← eq]
    exact (List.getElem?_eq_some_iff.mp (stored_target_exact _ _ _ closed _ hv t ht)).choose

theorem legal_storage_iff (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (roots i : Nat) (hi : i < q.length) (edge : StoredEdge) :
    InCSR base nodes q i edge ↔
      ∃ e, SanguineFair.Legal (fairCSR base nodes q roots) i e ∧
        storedAt base nodes q e = edge := by
  constructor
  · rintro ⟨e, lo, high, get⟩
    exact ⟨e, ⟨hi, (List.getElem?_eq_some_iff.mp get).choose, lo, high⟩,
      by rw [storedAt, get]; rfl⟩
  · rintro ⟨e, ⟨_, he, lo, high⟩, rfl⟩
    refine ⟨e, lo, high, ?_⟩
    change e < (rowsOf base nodes q).flatten.length at he
    rw [storedAt, List.getElem?_eq_getElem he]
    rfl


def SlotWalk (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (roots r : Nat) (ids slots : Nat → Nat) : Prop :=
  ids 0 = r ∧ ∀ t, SanguineFair.Legal (fairCSR base nodes q roots) (ids t) (slots t) ∧
    (fairCSR base nodes q roots).targets (slots t) = ids (t+1)

theorem slots_iff_native (base : LabeledBase) (nodes : List RawNode) (q : List Vertex)
    (roots r : Nat) (ids : Nat → Nat) (edges : Nat → StoredEdge) :
    NativeWalk base nodes q r ids edges ↔
      ∃ slots, SlotWalk base nodes q roots r ids slots ∧
        ∀ t, storedAt base nodes q (slots t) = edges t := by
  constructor
  · intro walk
    have pick (t : Nat) : ∃ e, SanguineFair.Legal (fairCSR base nodes q roots) (ids t) e ∧
        storedAt base nodes q e = edges t := by
      have bound : ids t < q.length := by
        apply Nat.lt_of_not_ge
        intro h
        have le : (rowsOf base nodes q).length ≤ ids t := by simpa [rowsOf] using h
        obtain ⟨e, low, high, _⟩ := (walk.2 t).1
        rw [rowOffset, List.take_of_length_le le] at low
        rw [rowOffset, List.take_of_length_le (Nat.le.step le)] at high
        exact Nat.not_lt_of_ge low high
      exact (legal_storage_iff _ _ _ roots _ bound _).mp (walk.2 t).1
    refine ⟨fun t => (pick t).choose, ⟨walk.1, fun t => ⟨(pick t).choose_spec.1, ?_⟩⟩,
      fun t => (pick t).choose_spec.2⟩
    exact (congrArg StoredEdge.target (pick t).choose_spec.2).trans (walk.2 t).2
  · rintro ⟨slots, walk, eq⟩
    refine ⟨walk.1, fun t => ⟨?_, ?_⟩⟩
    · exact (legal_storage_iff _ _ _ roots _ (walk.2 t).1.1 _).mpr
        ⟨slots t, (walk.2 t).1, eq t⟩
    · rw [← eq t]
      exact (walk.2 t).2


/-! Rows.lean row-wise fairness transport and Accept.lean justice masks
adapted to ltl_lift and ltl_project. The completed source determines
enabledness. The synthetic edge shares the native sentinel b.count. -/
def ltlLift (via : Nat → Nat) (row : SanguineFair.Row) : SanguineFair.Row :=
  fun e => row (via e)

def ltlProject (b : RealInput) (tlc : Bool) (via : Nat → Nat) (edges : List Nat) :=
  edges.map (fun e => originalID b tlc (via e))

theorem project_get (b : RealInput) (tlc : Bool) (via : Nat → Nat) (edges : List Nat)
    (i : Nat) : (ltlProject b tlc via edges)[i]? =
      edges[i]?.map (fun e => originalID b tlc (via e)) := by
  simp [ltlProject]

def requiredRows (b : RealInput) (tlc : Bool) (nodes : List RawNode)
    (f : FairInput) (edge : Nat → StoredEdge) : List SanguineFair.Row :=
  (f.weak.map fun row => ltlLift (fun e => (edge e).via) (fun j =>
    !activeAt (baseLabels b tlc) row (completedSlot b tlc j).source ||
    takenAt (baseLabels b tlc) row j)) ++
  ((justiceIds nodes).map fun i => fun e =>
    decide ((bitMask (trackedIds nodes) i &&& (edge e).justice) ≠ 0))

def strongPairs (b : RealInput) (tlc : Bool) (f : FairInput)
    (edge : Nat → StoredEdge) : List (SanguineFair.Row × SanguineFair.Row) :=
  f.strong.map fun row =>
    (ltlLift (fun e => (edge e).via) (fun j =>
      activeAt (baseLabels b tlc) row (completedSlot b tlc j).source),
     ltlLift (fun e => (edge e).via) (takenAt (baseLabels b tlc) row))

def slotAcceptance (slots : Nat → Nat) (required : List SanguineFair.Row)
    (pairs : List (SanguineFair.Row × SanguineFair.Row)) : Prop :=
  (∀ row ∈ required, InfOften (fun i => row (slots i) = true)) ∧
  (∀ pair ∈ pairs, InfOften (fun i => pair.1 (slots i) = true) →
    InfOften (fun i => pair.2 (slots i) = true))

theorem slotAcceptance_iff (b : RealInput) (tlc : Bool) (nodes : List RawNode)
    (f : FairInput) (edge : Nat → StoredEdge) (slots s : Nat → Nat)
    (source : ∀ t, (completedSlot b tlc (edge (slots t)).via).source = s t) :
    slotAcceptance slots (requiredRows b tlc nodes f edge) (strongPairs b tlc f edge) ↔
      liftedFair (baseLabels b tlc) f s (fun t => edge (slots t)) ∧
      storedJustice nodes (fun t => edge (slots t)) := by
  simp only [slotAcceptance, requiredRows, strongPairs, List.forall_mem_append,
    List.forall_mem_map, ltlLift, source, decide_eq_true_eq, liftedFair, storedJustice]
  exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

theorem native_source (b : RealInput) (tlc : Bool) (input : InputOK b)
    (q : EvalQuery) (vs : List Vertex) (closed : Closed (toBase b tlc q) q.nodes vs)
    (r start : Nat) (init : start < b.states) (get : vs[r]? = some ⟨start, none⟩)
    (ids : Nat → Nat) (edges : Nat → StoredEdge)
    (walk : NativeWalk (toBase b tlc q) q.nodes vs r ids edges) :
    ∀ t, (completedSlot b tlc (edges t).via).source = stateAt vs ids t := by
  obtain ⟨s, g, h, stored⟩ := native_decode _ _ _ closed _ _ get ids edges walk
  have h0 : vs[r]? = some ⟨s 0, none⟩ := by rw [h, get]
  rw [native_state_eq _ _ _ _ _ _ _ _ _ h0 walk stored]
  have csr := (storedRun_iff _ _ _ s (fun t => (edges t).via) g).mp ⟨edges, stored⟩
  have row := (row_walk_stored _ _ _ closed _ _ _ (List.mem_of_getElem? h0)).mp csr
  have path := ((row_walk_iff _ _ _ _ _).mp row).1
  have bound (t : Nat) : s t < b.states := by
    induction t with
    | zero => rw [h]; exact init
    | succ t ih =>
      rw [← (path t).2]
      exact (completed_bounds b tlc input _ ih _ (path t).1).2.1
  exact fun t => (completed_bounds b tlc input _ (bound t) _ (path t).1).1

def slotAcceptsAt (b : RealInput) (tlc : Bool) (q : EvalQuery) (vs : List Vertex)
    (f : FairInput) (roots r : Nat) :=
  let edge := storedAt (toBase b tlc q) q.nodes vs
  ∃ ids slots, SlotWalk (toBase b tlc q) q.nodes vs roots r ids slots ∧
    slotAcceptance slots (requiredRows b tlc q.nodes f edge) (strongPairs b tlc f edge)

theorem slotAcceptsAt_iff (b : RealInput) (tlc : Bool) (input : InputOK b)
    (q : EvalQuery) (vs : List Vertex) (closed : Closed (toBase b tlc q) q.nodes vs)
    (f : FairInput) (roots r start : Nat) (init : start < b.states)
    (get : vs[r]? = some ⟨start, none⟩) :
    slotAcceptsAt b tlc q vs f roots r ↔
      acceptsAt (toBase b tlc q) q.nodes vs (baseLabels b tlc) f r := by
  let edge := storedAt (toBase b tlc q) q.nodes vs
  constructor
  · rintro ⟨ids, slots, walk, acc⟩
    have path := (slots_iff_native _ _ _ roots r ids (fun t => edge (slots t))).mpr
      ⟨slots, walk, fun _ => rfl⟩
    have src := native_source b tlc input q vs closed r start init get ids _ path
    exact ⟨ids, _, path, (slotAcceptance_iff b tlc q.nodes f edge slots _ src).mp acc⟩
  · rintro ⟨ids, edges, path, acc⟩
    obtain ⟨slots, walk, eq⟩ := (slots_iff_native _ _ _ roots _ _ _).mp path
    have src := native_source b tlc input q vs closed r start init get ids _ path
    have same : (fun t => edge (slots t)) = edges := funext eq
    refine ⟨ids, slots, walk, ?_⟩
    have src' : ∀ t, (completedSlot b tlc (edge (slots t)).via).source = stateAt vs ids t :=
      fun t => by rw [show edge (slots t) = edges t from eq t]; exact src t
    apply (slotAcceptance_iff b tlc q.nodes f edge slots _ src').mpr
    rw [same]
    exact acc

theorem successful_shape (base : LabeledBase) (nodes : List RawNode)
    (lim : Limits) (first roots states : Nat) (out : Progress)
    (run : limitedProduct base nodes lim first roots states = some (.ok out)) :
    SanguineFair.Shape (fairCSR base nodes out.queue roots) := by
  have full := limitedProduct_success _ _ _ _ _ _ _ run
  have closed := (explore_success _ _ _ _ _ _ (by intro i hi; omega) full).1
  obtain ⟨extra, eq⟩ := explore_prefix _ _ _ _ _ _ full
  apply fairCSR_shape _ _ _ _ _ closed
  rw [eq, List.length_append]
  simp [placeholders]

theorem rooted_slots_iff (b : RealInput) (tlc : Bool) (input : InputOK b)
    (q : EvalQuery) (f : FairInput) (lim : Limits)
    (first roots : Nat) (slice : first + roots ≤ b.states)
    (valid : ValidEval b.states b.count q) (ok : combinations q.nodes ≠ 0)
    (out : Progress)
    (run : limitedProduct (toBase b tlc q) q.nodes lim first roots b.states = some (.ok out))
    (r : Nat) (hr : r < roots) :
    slotAcceptsAt b tlc q out.queue f roots r ↔
      ∃ s e, s 0 = r + first ∧ fairRun (baseLabels b tlc) f s e ∧
        BaseWalk (toBase b tlc q) s e ∧
        ¬ semantic (asStreams (fun t => (toBase b tlc q).atom (s t)))
          (asStreams (fun t => (toBase b tlc q).step (e t))) q.nodes (q.nodes.length - 1) 0 := by
  have full := limitedProduct_success _ _ _ _ _ _ _ run
  have closed := (explore_success _ _ _ _ _ _ (by intro i hi; omega) full).1
  have get := placeholder_index _ _ _ _ _ _ full r hr
  exact (slotAcceptsAt_iff b tlc input q out.queue closed f roots r (r+first)
    (by omega) get).trans (rooted_product_iff b tlc input q f lim first roots slice valid ok out run r hr)


/-! The base graph uses contiguous CSR ranges in core/ltl.blood.
Replay.lean Walk.append and Walk.facts use explicit (state,edge) pairs.
Here ltl_project emits only the original numeric ID, including m for
every silent step. The source must therefore be recovered inductively. -/
def fromCSR (g : SanguineFair.CSR) : RealInput where
  states := g.vertices
  count := g.edges
  row := fun s => (List.range (g.offsets (s+1) - g.offsets s)).map fun i =>
    (g.offsets s + i, g.targets (g.offsets s + i))

theorem fromCSR_exact (g : SanguineFair.CSR) (ok : SanguineFair.Shape g)
    (s : Nat) (hs : s < g.vertices) (e t : Nat) :
    (e,t) ∈ (fromCSR g).row s ↔ SanguineFair.Legal g s e ∧ g.targets e = t := by
  rw [SanguineFair.legal_iff_row g ok s e hs]
  constructor
  · intro mem
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hi
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨by omega, rfl⟩
  · rintro ⟨⟨lo, hi⟩, rfl⟩
    exact List.mem_map.mpr ⟨e - g.offsets s, List.mem_range.mpr (by omega),
      by simp [Nat.add_sub_of_le lo]⟩

theorem fromCSR_valid (g : SanguineFair.CSR) (ok : SanguineFair.Shape g) :
    InputOK (fromCSR g) := by
  rintro s hs ⟨e,t⟩ mem
  obtain ⟨legal,rfl⟩ := (fromCSR_exact g ok s hs e t).mp mem
  exact ⟨legal.2.1, ok.2.2.2.2 e legal.2.1⟩

def OriginalStep (g : SanguineFair.CSR) (tlc : Bool) (s e t : Nat) : Prop :=
  (SanguineFair.Legal g s e ∧ g.targets e = t) ∨
    (e = g.edges ∧ t = s ∧ (tlc = true ∨ g.offsets s = g.offsets (s+1)))

theorem projected_step (g : SanguineFair.CSR) (ok : SanguineFair.Shape g)
    (tlc : Bool) (s : Nat) (hs : s < g.vertices) (e : Nat)
    (he : e ∈ completedOut (fromCSR g) tlc s) :
    OriginalStep g tlc s (originalID (fromCSR g) tlc e)
      (completedSlot (fromCSR g) tlc e).target := by
  have mem := (completed_slot_iff (fromCSR g) tlc s hs _).mp ⟨e, he, rfl⟩
  unfold originalID
  generalize completedSlot (fromCSR g) tlc e = a at *
  rcases List.mem_append.mp mem with real | synthetic
  · obtain ⟨⟨j,t⟩, hj, rfl⟩ := List.mem_map.mp real
    exact Or.inl ((fromCSR_exact g ok s hs j t).mp hj)
  · split at synthetic
    · rename_i cond
      obtain rfl := List.mem_singleton.mp synthetic
      refine Or.inr ⟨rfl, rfl, ?_⟩
      have mono := ok.2.2.2.1 s hs
      simp only [Bool.or_eq_true] at cond
      rcases cond with h | h
      · exact Or.inl h
      · have nil : (fromCSR g).row s = [] := by simpa using h
        have len := congrArg List.length nil
        simp [fromCSR] at len
        exact Or.inr (by omega)
    · simp at synthetic


def OriginalWalk (g : SanguineFair.CSR) (tlc : Bool) : Nat → List Nat → Nat → Prop
  | s, [], t => s = t
  | s, e :: es, t => ∃ u, OriginalStep g tlc s e u ∧ OriginalWalk g tlc u es t

def projectSlots (g : SanguineFair.CSR) (tlc : Bool) (q : EvalQuery)
    (vs : List Vertex) (slots : List Nat) :=
  ltlProject (fromCSR g) tlc
    (fun i => (storedAt (toBase (fromCSR g) tlc q) q.nodes vs i).via) slots

theorem projected_walk (g : SanguineFair.CSR) (ok : SanguineFair.Shape g)
    (tlc : Bool) (q : EvalQuery) (vs : List Vertex)
    (closed : Closed (toBase (fromCSR g) tlc q) q.nodes vs)
    (roots i j : Nat) (v : Vertex) (get : vs[i]? = some v) (valid : v.state < g.vertices)
    (xs : List Nat)
    (walk : SanguineFair.Walk (fairCSR (toBase (fromCSR g) tlc q) q.nodes vs roots) i xs j) :
    ∃ u, vs[j]? = some u ∧ u.state < g.vertices ∧
      OriginalWalk g tlc v.state (projectSlots g tlc q vs xs) u.state := by
  let base := toBase (fromCSR g) tlc q
  induction xs generalizing i v with
  | nil =>
    rw [SanguineFair.Walk] at walk
    subst j
    exact ⟨v, get, valid, rfl⟩
  | cons x xs ih =>
    rw [SanguineFair.Walk] at walk
    let edge := storedAt base q.nodes vs x
    have mem : InCSR base q.nodes vs i edge :=
      (legal_storage_iff base q.nodes vs roots i walk.1.1 edge).mpr ⟨x, walk.1, rfl⟩
    obtain ⟨guess, next, _⟩ := native_target _ _ _ closed _ _ get edge mem
    have out : edge.via ∈ completedOut (fromCSR g) tlc v.state := by
      obtain ⟨⟨e,k⟩, he, eq⟩ := (inCSR_iff _ _ _ _ _ get edge).mp mem
      rw [← eq]
      exact ((productRow_spec _ _ _ _ _).mp he).1
    have bound := (completed_bounds _ _ (fromCSR_valid g ok) _ valid _ out).2.1
    obtain ⟨u, last, hu, rest⟩ := ih edge.target ⟨base.target edge.via, some guess⟩
      next bound walk.2
    exact ⟨u, last, hu, base.target edge.via, projected_step g ok tlc v.state valid _ out, rest⟩


theorem projected_lasso (g : SanguineFair.CSR) (ok : SanguineFair.Shape g)
    (tlc : Bool) (q : EvalQuery) (lim : Limits) (out : Progress)
    (run : limitedProduct (toBase (fromCSR g) tlc q) q.nodes lim 0 g.roots g.vertices =
      some (.ok out))
    (w : SanguineFair.Witness) (required : List SanguineFair.Row)
    (pairs : List (SanguineFair.Row × SanguineFair.Row))
    (checked : SanguineFair.replay
      (fairCSR (toBase (fromCSR g) tlc q) q.nodes out.queue g.roots) w required pairs = true) :
    w.root < g.roots ∧ projectSlots g tlc q out.queue w.cycle ≠ [] ∧
      ∃ u, OriginalWalk g tlc w.root (projectSlots g tlc q out.queue w.stem) u ∧
        OriginalWalk g tlc u (projectSlots g tlc q out.queue w.cycle) u := by
  obtain ⟨header, j, stem, cycle, _⟩ :=
    (SanguineFair.replay_correct _ _ _ _).mp checked
  have hr : w.root < g.roots := header.2.2.1
  have full := limitedProduct_success _ _ _ _ _ _ _ run
  have closed := (explore_success _ _ _ _ _ _ (by intro i hi; omega) full).1
  have get := placeholder_index _ _ _ _ _ _ full w.root hr
  obtain ⟨u, hu, bound, path⟩ :=
    projected_walk g ok tlc q out.queue closed g.roots _ _ _ get
      (Nat.lt_of_lt_of_le hr ok.1) _ stem
  obtain ⟨v, hv, _, loop⟩ :=
    projected_walk g ok tlc q out.queue closed g.roots _ _ u hu bound _ cycle
  have eq := Option.some.inj (hu.symm.trans hv)
  subst v
  refine ⟨hr, ?_, u.state, path, loop⟩
  simpa [projectSlots, ltlProject] using header.2.2.2


/-! Product.explore_loop_spec covers unrestricted traversal. A zero
Blood budget means unrestricted and the trial counter stays zero. -/
theorem unlimited_scan (base : LabeledBase) (nodes : List RawNode)
    (v : Vertex) (ts : List (Nat × Nat)) (p : Progress) :
    ∃ out, scanLimited base nodes v ⟨0,0,0⟩ ts p = .ok out := by
  induction ts generalizing p with
  | nil => exact ⟨p, rfl⟩
  | cons t ts ih =>
    rw [scanLimited]
    by_cases h : trialOK base nodes v t = true
    · simpa [h, exhausted, bump] using ih
        ⟨addVertex p.queue (successor base t), p.trials, p.edges + 1⟩
    · simpa [h, exhausted, bump] using ih p

theorem unlimited_loop (base : LabeledBase) (nodes : List RawNode)
    (fuel head : Nat) (p : Progress) (reason : LimitReason) :
    limitedLoop base nodes ⟨0,0,0⟩ fuel head p ≠ some (.error reason) := by
  induction fuel generalizing head p with
  | zero => rw [limitedLoop]; split <;> simp
  | succ fuel ih =>
    rw [limitedLoop]
    cases h : p.queue[head]? with
    | none => simp
    | some v =>
      obtain ⟨out, eq⟩ := unlimited_scan base nodes v (candidatePairs base nodes v) p
      simpa [eq] using ih (head+1) out

theorem unlimited_success (base : LabeledBase) (nodes : List RawNode)
    (first roots states : Nat) (slice : first + roots ≤ states)
    (targets : TargetsIn base states) :
    ∃ out, limitedProduct base nodes ⟨0,0,0⟩ first roots states = some (.ok out) := by
  obtain ⟨outcome, eq⟩ :=
    limitedProduct_total base nodes ⟨0,0,0⟩ first roots states slice targets
  cases outcome with
  | ok out => exact ⟨out, eq⟩
  | error reason =>
    simp only [limitedProduct, ne_eq, not_true_eq_false, false_and, ite_false] at eq
    exact False.elim (unlimited_loop _ _ _ _ _ _ eq)


def countedTrials (base : LabeledBase) (nodes : List RawNode) (lim : Limits) (v : Vertex) :=
  if lim.trials = 0 then 0 else (candidatePairs base nodes v).length

theorem loop_counts (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (fuel head : Nat) (p out : Progress)
    (run : limitedLoop base nodes lim fuel head p = some (.ok out)) :
    out.edges = p.edges + (rowsOf base nodes (out.queue.drop head)).flatten.length ∧
    out.trials = p.trials + ((out.queue.drop head).map (countedTrials base nodes lim)).sum := by
  induction fuel generalizing head p with
  | zero =>
    rw [limitedLoop] at run
    split at run
    · rename_i done
      obtain rfl := Except.ok.inj (Option.some.inj run)
      simp [done, rowsOf]
    · contradiction
  | succ fuel ih =>
    rw [limitedLoop] at run
    cases get : p.queue[head]? with
    | none =>
      rw [get] at run
      have eq : p = out := Except.ok.inj (Option.some.inj run)
      have le := List.getElem?_eq_none_iff.mp get
      subst out
      simp [List.drop_eq_nil_of_le le, rowsOf]
    | some v =>
      have all := limitedLoop_success base nodes lim (fuel+1) head p out
        (by rw [limitedLoop]; exact run)
      obtain ⟨extra, eq⟩ := explore_prefix _ _ _ _ _ _ all
      have slot : out.queue[head]? = some v := by
        rw [eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose, get]
      have tail : out.queue.drop head = v :: out.queue.drop (head+1) := by
        rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp slot).choose,
          (List.getElem?_eq_some_iff.mp slot).choose_spec]
      rw [get] at run
      cases hs : scanLimited base nodes v lim (candidatePairs base nodes v) p with
      | error why => simp [hs] at run
      | ok next =>
        simp only [hs] at run
        obtain ⟨ce,ct⟩ := ih (head+1) next run
        obtain ⟨_,he,ht⟩ := scanLimited_success _ _ _ _ _ _ _ hs
        rw [tail]
        constructor
        · simp only [rowsOf, List.map_cons, List.flatten_cons, List.length_append, List.length_map,
            productRow] at ce ⊢
          rw [ce, he, Nat.add_assoc]
          simp only [List.length_flatten, List.map_map, Function.comp_def, List.length_map]
        · rw [ct, ht, List.map_cons, List.sum_cons, countedTrials]
          split <;> omega

theorem product_counts (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (first roots states : Nat) (out : Progress)
    (run : limitedProduct base nodes lim first roots states = some (.ok out)) :
    out.edges = (fairCSR base nodes out.queue roots).edges ∧
    out.trials = (out.queue.map (countedTrials base nodes lim)).sum := by
  unfold limitedProduct at run
  split at run
  · simp at run
  · simpa [fairCSR] using loop_counts _ _ _ _ _ _ _ run


/-! The preliminary fair_cycle call uses only completed rows. As in the
pinned Rows.lean fairness transfer, no tableau choice is required for
feasibility. In Blood all paths traverse edge IDs, including stutters. -/
def completedCSR (b : RealInput) (tlc : Bool) (roots : Nat) : SanguineFair.CSR where
  vertices := b.states
  edges := (completedRows b tlc).flatten.length
  roots := roots
  offsets := rowOffset (completedRows b tlc)
  targets := fun e => (completedSlot b tlc e).target

theorem completed_shape (b : RealInput) (tlc : Bool) (input : InputOK b)
    (roots : Nat) (bound : roots ≤ b.states) :
    SanguineFair.Shape (completedCSR b tlc roots) := by
  refine ⟨bound, ?_, ?_, ?_, ?_⟩
  · simp [completedCSR, rowOffset]
  · have eq : (completedRows b tlc).length = b.states := by simp [completedRows]
    simpa [eq, completedCSR] using offset_end (completedRows b tlc)
  · intro i hi
    change rowOffset (completedRows b tlc) i ≤ rowOffset (completedRows b tlc) (i+1)
    rw [offset_step _ _ _ (completed_get b tlc i hi)]
    exact Nat.le_add_right _ _
  · intro e he
    change e < (completedRows b tlc).flatten.length at he
    have mem : completedSlot b tlc e ∈ (completedRows b tlc).flatten := by
      rw [completedSlot, List.getElem?_eq_getElem he]
      exact List.getElem_mem he
    obtain ⟨row, hr, ha⟩ := List.mem_flatten.mp mem
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have lt := List.mem_range.mp hs
    obtain ⟨j, hj, eq⟩ := (completed_slot_iff b tlc s lt _).mpr ha
    change (completedSlot b tlc e).target < b.states
    rw [← eq]
    exact (completed_bounds b tlc input s lt j hj).2.1

theorem completed_legal (b : RealInput) (tlc : Bool) (input : InputOK b)
    (roots : Nat) (bound : roots ≤ b.states) (s e : Nat) (hs : s < b.states) :
    SanguineFair.Legal (completedCSR b tlc roots) s e ↔ e ∈ completedOut b tlc s := by
  rw [SanguineFair.legal_iff_row _ (completed_shape b tlc input roots bound) _ _ hs]
  change (rowOffset (completedRows b tlc) s ≤ e ∧
    e < rowOffset (completedRows b tlc) (s+1)) ↔ _
  rw [offset_step _ _ _ (completed_get b tlc s hs)]
  constructor
  · rintro ⟨lo, hi⟩
    exact List.mem_map.mpr ⟨e - rowOffset (completedRows b tlc) s,
      List.mem_range.mpr (by omega), Nat.add_sub_of_le lo⟩
  · intro mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hj
    omega


def fairSlots (g : SanguineFair.CSR) (required : List SanguineFair.Row)
    (pairs : List (SanguineFair.Row × SanguineFair.Row)) :=
  ∃ s e : Nat → Nat, s 0 < g.roots ∧
    (∀ t, SanguineFair.Legal g (s t) (e t) ∧ g.targets (e t) = s (t+1)) ∧
    slotAcceptance e required pairs

def baseEdge (b : RealInput) (tlc : Bool) (e : Nat) : StoredEdge :=
  ⟨(completedSlot b tlc e).target, e, 0⟩

theorem feasible_iff (b : RealInput) (tlc : Bool) (input : InputOK b)
    (roots : Nat) (bound : roots ≤ b.states) (q : EvalQuery) (f : FairInput) :
    fairSlots (completedCSR b tlc roots)
      (requiredRows b tlc [] f (baseEdge b tlc)) (strongPairs b tlc f (baseEdge b tlc)) ↔
    ∃ s e, s 0 < roots ∧ BaseWalk (toBase b tlc q) s e ∧ fairRun (baseLabels b tlc) f s e := by
  have equivalence (s e : Nat → Nat) (lt : ∀ t, s t < b.states)
      (path : BaseWalk (toBase b tlc q) s e) :
      slotAcceptance e (requiredRows b tlc [] f (baseEdge b tlc))
        (strongPairs b tlc f (baseEdge b tlc)) ↔ fairRun (baseLabels b tlc) f s e := by
    have src : ∀ t, (completedSlot b tlc (baseEdge b tlc (e t)).via).source = s t :=
      fun t => (completed_bounds b tlc input _ (lt t) _ (path t).1).1
    rw [slotAcceptance_iff b tlc [] f _ _ s src,
      lift_fair_iff (baseLabels b tlc) f s e _ (fun _ => rfl)]
    simp [storedJustice, justiceIds]
  constructor
  · rintro ⟨s,e,root,walk,accepted⟩
    have lt : ∀ t, s t < b.states := fun t => (walk t).1.1
    have path : BaseWalk (toBase b tlc q) s e := fun t =>
      ⟨(completed_legal b tlc input roots bound _ _ (lt t)).mp (walk t).1, (walk t).2⟩
    exact ⟨s,e,root,path,(equivalence s e lt path).mp accepted⟩
  · rintro ⟨s,e,root,path,fair⟩
    have lt (t : Nat) : s t < b.states := by
      induction t with
      | zero => exact Nat.lt_of_lt_of_le root bound
      | succ t ih =>
        rw [← (path t).2]
        exact (completed_bounds b tlc input _ ih _ (path t).1).2.1
    exact ⟨s,e,root,fun t =>
      ⟨(completed_legal b tlc input roots bound _ _ (lt t)).mpr (path t).1, (path t).2⟩,
      (equivalence s e lt path).mpr fair⟩

theorem product_fairSlots_iff (b : RealInput) (tlc : Bool) (q : EvalQuery) (vs : List Vertex)
    (f : FairInput) (roots : Nat) :
    fairSlots (fairCSR (toBase b tlc q) q.nodes vs roots)
      (requiredRows b tlc q.nodes f (storedAt (toBase b tlc q) q.nodes vs))
      (strongPairs b tlc f (storedAt (toBase b tlc q) q.nodes vs)) ↔
      ∃ r, r < roots ∧ slotAcceptsAt b tlc q vs f roots r := by
  constructor
  · rintro ⟨s,e,hr,walk,accepted⟩
    exact ⟨s 0,hr,s,e,⟨rfl,walk⟩,accepted⟩
  · rintro ⟨r,hr,s,e,⟨eq,walk⟩,accepted⟩
    exact ⟨s,e,eq.symm ▸ hr,walk,accepted⟩


def violates (b : RealInput) (tlc : Bool) (q : EvalQuery) (f : FairInput) (roots : Nat) :=
  ∃ s e, s 0 < roots ∧ fairRun (baseLabels b tlc) f s e ∧
    BaseWalk (toBase b tlc q) s e ∧
    ¬ semantic (asStreams (fun t => (toBase b tlc q).atom (s t)))
      (asStreams (fun t => (toBase b tlc q).step (e t))) q.nodes (q.nodes.length - 1) 0

def productAccepts (b : RealInput) (tlc : Bool) (q : EvalQuery) (f : FairInput)
    (roots : Nat) (vs : List Vertex) :=
  fairSlots (fairCSR (toBase b tlc q) q.nodes vs roots)
    (requiredRows b tlc q.nodes f (storedAt (toBase b tlc q) q.nodes vs))
    (strongPairs b tlc f (storedAt (toBase b tlc q) q.nodes vs))

theorem productAccepts_iff (b : RealInput) (tlc : Bool) (input : InputOK b)
    (q : EvalQuery) (f : FairInput) (lim : Limits) (roots : Nat) (bound : roots ≤ b.states)
    (valid : ValidEval b.states b.count q) (ok : combinations q.nodes ≠ 0)
    (out : Progress)
    (run : limitedProduct (toBase b tlc q) q.nodes lim 0 roots b.states = some (.ok out)) :
    productAccepts b tlc q f roots out.queue ↔ violates b tlc q f roots := by
  unfold productAccepts
  rw [product_fairSlots_iff]
  have rooted := rooted_slots_iff b tlc input q f lim 0 roots (by omega) valid ok out run
  constructor
  · rintro ⟨r, hr, accept⟩
    obtain ⟨s,e,eq,h⟩ := (rooted r hr).mp accept
    exact ⟨s,e,by omega,h⟩
  · rintro ⟨s,e,hr,h⟩
    exact ⟨s 0,hr,(rooted _ hr).mpr ⟨s,e,rfl,h⟩⟩

theorem no_product_acceptance_iff (b : RealInput) (tlc : Bool) (input : InputOK b)
    (q : EvalQuery) (f : FairInput) (lim : Limits) (roots : Nat) (bound : roots ≤ b.states)
    (valid : ValidEval b.states b.count q) (ok : combinations q.nodes ≠ 0)
    (out : Progress)
    (run : limitedProduct (toBase b tlc q) q.nodes lim 0 roots b.states = some (.ok out)) :
    (¬ productAccepts b tlc q f roots out.queue) ↔
    ∀ s e, s 0 < roots → fairRun (baseLabels b tlc) f s e →
      BaseWalk (toBase b tlc q) s e →
      semantic (asStreams (fun t => (toBase b tlc q).atom (s t)))
        (asStreams (fun t => (toBase b tlc q).step (e t))) q.nodes (q.nodes.length - 1) 0 := by
  rw [productAccepts_iff b tlc input q f lim roots bound valid ok out run]
  constructor
  · intro no s e hr fair walk
    exact Classical.byContradiction fun bad => no ⟨s,e,hr,fair,walk,bad⟩
  · rintro universal ⟨s,e,hr,fair,walk,bad⟩
    exact bad (universal s e hr fair walk)


/-- Preserve the exact stream so the witness itself can be identified. -/
theorem accepting_slots_refute (b : RealInput) (tlc : Bool) (input : InputOK b)
    (q : EvalQuery) (f : FairInput) (lim : Limits) (roots : Nat) (bound : roots ≤ b.states)
    (valid : ValidEval b.states b.count q) (ok : combinations q.nodes ≠ 0)
    (out : Progress)
    (run : limitedProduct (toBase b tlc q) q.nodes lim 0 roots b.states = some (.ok out))
    (r : Nat) (hr : r < roots) (ids slots : Nat → Nat)
    (walk : SlotWalk (toBase b tlc q) q.nodes out.queue roots r ids slots)
    (accepted : slotAcceptance slots
      (requiredRows b tlc q.nodes f (storedAt (toBase b tlc q) q.nodes out.queue))
      (strongPairs b tlc f (storedAt (toBase b tlc q) q.nodes out.queue))) :
    let base := toBase b tlc q
    let via := fun t => (storedAt base q.nodes out.queue (slots t)).via
    let s := stateAt out.queue ids
    s 0 = r ∧ fairRun (baseLabels b tlc) f s via ∧ BaseWalk base s via ∧
      ¬ semantic (asStreams (fun t => base.atom (s t))) (asStreams (fun t => base.step (via t)))
        q.nodes (q.nodes.length - 1) 0 := by
  let edge := storedAt (toBase b tlc q) q.nodes out.queue
  let edges := fun t => edge (slots t)
  have full := limitedProduct_success _ _ _ _ _ _ _ run
  have closed := (explore_success _ _ _ _ _ _ (by intro i hi; omega) full).1
  have get := placeholder_index _ _ _ _ _ _ full r hr
  have path := (slots_iff_native _ _ _ roots r ids edges).mpr ⟨slots,walk,fun _ => rfl⟩
  have src := native_source b tlc input q out.queue closed r r (by omega) get ids edges path
  have fair := (slotAcceptance_iff b tlc q.nodes f edge slots _ src).mp accepted
  obtain ⟨s,g,start,stored⟩ := native_decode _ _ _ closed _ _ get ids edges path
  have h0 : out.queue[r]? = some ⟨s 0, none⟩ := by rw [start, get]
  have eq := native_state_eq _ _ _ _ _ _ _ _ _ h0 path stored
  obtain ⟨root,idx⟩ := last_node_exists b q valid
  dsimp only
  rw [eq] at fair ⊢
  exact ⟨start,(limited_fair_product_iff (toBase b tlc q) q.nodes (baseLabels b tlc)
    f lim 0 roots b.states _ _ (by omega) (toBase_targets b tlc q input) valid.2.2.2
    root idx ok out run r hr s (fun t => (edges t).via) start).mp ⟨g,edges,stored,fair⟩⟩


def WithinCaps (lim : Limits) (p : Progress) :=
  (if lim.trials = 0 then p.trials = 0 else p.trials ≤ lim.trials) ∧
  (lim.edges ≠ 0 → p.edges ≤ lim.edges) ∧
  (lim.nodes ≠ 0 → p.queue.length ≤ lim.nodes)

theorem scan_caps (base : LabeledBase) (nodes : List RawNode) (v : Vertex)
    (lim : Limits) (ts : List (Nat × Nat)) (p out : Progress)
    (start : WithinCaps lim p) (run : scanLimited base nodes v lim ts p = .ok out) :
    WithinCaps lim out := by
  induction ts generalizing p with
  | nil =>
    rw [scanLimited] at run
    obtain rfl := Except.ok.inj run
    exact start
  | cons t ts ih =>
    rw [scanLimited] at run
    split at run
    · contradiction
    · rename_i canTry
      obtain ⟨htr,he,hn⟩ := start
      have trial :
          if lim.trials = 0 then bump lim.trials p.trials = 0
          else bump lim.trials p.trials ≤ lim.trials := by
        unfold exhausted at canTry
        by_cases h : lim.trials = 0
        · simpa [bump,h] using htr
        · simp only [bump,h,ite_false]
          omega
      dsimp only at run
      split at run
      · split at run
        · contradiction
        · rename_i canEdge
          split at run
          · contradiction
          · rename_i canNode
            refine ih _ ?_ run
            refine ⟨trial, ?_, ?_⟩
            · dsimp only
              unfold exhausted at canEdge
              omega
            · dsimp only
              unfold addVertex
              split
              · exact hn
              · simp only [List.length_append, List.length_cons, List.length_nil]
                rename_i fresh
                intro capped
                have room : ¬ exhausted lim.nodes p.queue.length := fun h => canNode ⟨fresh,h⟩
                unfold exhausted at room
                omega
      · exact ih {p with trials := bump lim.trials p.trials} ⟨trial,he,hn⟩ run

theorem loop_caps (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (fuel head : Nat) (p out : Progress) (start : WithinCaps lim p)
    (run : limitedLoop base nodes lim fuel head p = some (.ok out)) :
    WithinCaps lim out := by
  induction fuel generalizing head p with
  | zero =>
    rw [limitedLoop] at run
    split at run
    · obtain rfl := Except.ok.inj (Option.some.inj run)
      exact start
    · contradiction
  | succ fuel ih =>
    rw [limitedLoop] at run
    cases get : p.queue[head]? with
    | none =>
      rw [get] at run
      have eq : p = out := Except.ok.inj (Option.some.inj run)
      exact eq ▸ start
    | some v =>
      rw [get] at run
      cases hs : scanLimited base nodes v lim (candidatePairs base nodes v) p with
      | error why => simp [hs] at run
      | ok next =>
        simp only [hs] at run
        exact ih _ _ (scan_caps _ _ _ _ _ _ _ start hs) run

theorem product_caps (base : LabeledBase) (nodes : List RawNode) (lim : Limits)
    (first roots states : Nat) (out : Progress)
    (run : limitedProduct base nodes lim first roots states = some (.ok out)) :
    WithinCaps lim out := by
  unfold limitedProduct at run
  split at run
  · simp at run
  · rename_i bound
    refine loop_caps _ _ _ _ _ _ _ ?_ run
    simp [WithinCaps, placeholders] <;> omega

/-! core/ltl.blood ltl_safety. The two-node branch precedes the
budget checks. Pinned Semantics.lean truth_sem interprets reachable
states via trace positions. We extend an actual legal CSR prefix under
either completion policy, then interpret the state atom at that position. -/
def AllReached (g : SanguineFair.CSR) :=
  ∀ v, v < g.vertices → ∃ r xs, r < g.roots ∧ SanguineFair.Walk g r xs v

theorem extend_real_walk (g : SanguineFair.CSR) (shape : SanguineFair.Shape g)
    (tlc : Bool) (q : EvalQuery) (r v : Nat) (hr : r < g.vertices)
    (xs : List Nat) (path : SanguineFair.Walk g r xs v) :
    ∃ s e, s 0 = r ∧ s xs.length = v ∧ BaseWalk (toBase (fromCSR g) tlc q) s e := by
  induction xs generalizing r with
  | nil =>
    obtain ⟨s,e,start,_,walk⟩ :=
      no_fairness_nonvacuous (fromCSR g) tlc (fromCSR_valid g shape) q r hr
    change r = v at path
    exact ⟨s,e,start,start.trans path,walk⟩
  | cons x xs ih =>
    rw [SanguineFair.Walk] at path
    have mem := (fromCSR_exact g shape r hr x (g.targets x)).mpr ⟨path.1,rfl⟩
    have real := (completeRow_real tlc r _ x (g.targets x)).mpr mem
    obtain ⟨j,hj,eq⟩ := (completed_slot_iff (fromCSR g) tlc r hr _).mpr real
    obtain ⟨s,e,start,finish,walk⟩ := ih (g.targets x) (shape.2.2.2.2 x path.1.2.1) path.2
    let prepend (a : Nat) (f : Nat → Nat) : Nat → Nat := fun
      | 0 => a
      | t+1 => f t
    refine ⟨prepend r s,prepend j e,rfl,finish,?_⟩
    intro t
    cases t with
    | zero =>
      refine ⟨hj, ?_⟩
      change (completedSlot (fromCSR g) tlc j).target = s 0
      rw [eq, start]
    | succ t => exact walk t

theorem safety_scan_iff (g : SanguineFair.CSR) (shape : SanguineFair.Shape g)
    (reach : AllReached g) (tlc : Bool) (q : EvalQuery) (a : Nat)
    (formula : q.nodes = [.atom a, .globally 0]) :
    (∀ i, i < g.vertices → (toBase (fromCSR g) tlc q).atom i a = true) ↔
      ¬ violates (fromCSR g) tlc q ⟨[],[]⟩ g.roots := by
  let base := toBase (fromCSR g) tlc q
  constructor
  · intro safe
    rintro ⟨s,e,root,_,path,bad⟩
    apply bad
    rw [formula]
    change ∀ t, 0 ≤ t → base.atom (s t) a = true
    intro t ht
    clear ht
    apply safe
    induction t with
    | zero => exact Nat.lt_of_lt_of_le root shape.1
    | succ t ih =>
      rw [← (path t).2]
      exact (toBase_targets (fromCSR g) tlc q (fromCSR_valid g shape)) _ ih _ (path t).1
  · intro none i hi
    obtain ⟨r,xs,hr,path⟩ := reach i hi
    obtain ⟨s,e,start,finish,walk⟩ :=
      extend_real_walk g shape tlc q r i (Nat.lt_of_lt_of_le hr shape.1) xs path
    apply Classical.byContradiction
    intro bad
    apply none
    refine ⟨s,e,by rw [start]; exact hr,by simp [fairRun],walk,?_⟩
    rw [formula]
    change ¬ ∀ t, 0 ≤ t → base.atom (s t) a = true
    intro all
    have h := all xs.length (Nat.zero_le _)
    rw [finish] at h
    exact bad h

theorem safety_table_iff (g : SanguineFair.CSR) (shape : SanguineFair.Shape g)
    (reach : AllReached g) (tlc : Bool) (q : EvalQuery) (a : Nat)
    (formula : q.nodes = [.atom a, .globally 0]) (valid : ValidEval g.vertices g.edges q) :
    (q.atoms[a]?.getD []).all id = true ↔
      ¬ violates (fromCSR g) tlc q ⟨[],[]⟩ g.roots := by
  have ha : a < q.atoms.length :=
    nodeAt_spec _ _ _ 0 _ (.atom a) valid.2.2.2 (by rw [formula]; rfl)
  have width := valid.2.1 q.atoms[a] (List.getElem_mem ha)
  rw [← safety_scan_iff g shape reach tlc q a formula,
    List.getElem?_eq_getElem ha, List.all_eq_true]
  change (∀ x ∈ q.atoms[a], x = true) ↔ _
  constructor
  · intro all i hi
    exact all _ (List.mem_of_getElem? (atom_label_exact (fromCSR g) tlc q valid i hi a ha))
  · intro safe bit mem
    obtain ⟨i,eq⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp eq).choose
    have hi : i < g.vertices := by omega
    have get := atom_label_exact (fromCSR g) tlc q valid i hi a ha
    rw [eq, safe i hi] at get
    exact Option.some.inj get

#print axioms checkNode_correct
#print axioms checkNodes_correct
#print axioms nodeAt_spec
#print axioms checkRows_correct
#print axioms checkEval_correct
#print axioms checkFair_correct
#print axioms emptyFair_valid
#print axioms synthetic_not_taken
#print axioms filtered_enabled_implies_base
#print axioms weak_synthetic
#print axioms releaseLocal
#print axioms releaseJustice
#print axioms weakUntilLocal
#print axioms weakUntilJustice
#print axioms eventuallyLocal
#print axioms eventuallyJustice
#print axioms globallyLocal
#print axioms globallyJustice
#print axioms row_sound
#print axioms row_complete
#print axioms row_iff
#print axioms meaning_congr
#print axioms tableau_iff_denotes
#print axioms prefix_stable
#print axioms prior_semantic
#print axioms semantic_denotes
#print axioms tableau_sound
#print axioms tableau_complete
#print axioms linked_local
#print axioms productRows_tableau
#print axioms semantic_productRows
#print axioms counterexample_rows_iff
#print axioms needId_spec
#print axioms requested_spec
#print axioms assignIds_mem
#print axioms assignIds_nodup
#print axioms trackedIds_spec
#print axioms trackedIds_unique
#print axioms assignIds_grow
#print axioms boundedIds_spec
#print axioms layout_success_exact
#print axioms combinations_of_success
#print axioms no_overflow_layout
#print axioms id_at_rank
#print axioms rank_injective
#print axioms layout_injective_mask
#print axioms bitMask_lt
#print axioms bitMask_read
#print axioms accumulate_lt
#print axioms mask_bit_at
#print axioms accumulate_bit
#print axioms pack_lt
#print axioms pack_roundtrip
#print axioms bounded_word_ext
#print axioms guess_roundtrip
#print axioms guess_enumeration
#print axioms justice_test
#print axioms justiceIds_spec
#print axioms hitAt_justice
#print axioms hitBool_spec
#print axioms justice_mask_exact
#print axioms justice_rows_iff
#print axioms packed_linked_iff
#print axioms evaluateNode_spec
#print axioms eval_congr
#print axioms evalPrefix_stable
#print axioms eval_prior
#print axioms eval_prefix_exact
#print axioms tracked_lt
#print axioms eval_current_exact
#print axioms packed_trace_sound
#print axioms eval_unique
#print axioms packed_trace_complete
#print axioms packed_trace_iff
#print axioms completeRow_real
#print axioms completeRow_synthetic
#print axioms completeRow_nonempty
#print axioms actionOn_spec
#print axioms rowActive_spec
#print axioms weak_temporal_iff
#print axioms weak_row_infinite
#print axioms productRow_spec
#print axioms candidatePairs_count
#print axioms placeholder_not_target
#print axioms projected_state
#print axioms row_walk_iff
#print axioms row_accepting_iff
#print axioms scanRow_prefix
#print axioms scanRow_mem
#print axioms scanRow_nodup
#print axioms processed_next
#print axioms processed_closed
#print axioms explore_success
#print axioms placeholders_unique
#print axioms keyDomain_count
#print axioms domain_count
#print axioms domain_state
#print axioms domain_closed
#print axioms explore_total
#print axioms product_queue_total
#print axioms offset_step
#print axioms offset_end
#print axioms csr_exact
#print axioms rowsOf_exact
#print axioms csr_slot_exact
#print axioms stored_target_exact
#print axioms csr_decode
#print axioms inCSR_iff
#print axioms encoded_injective
#print axioms inCSR_trial_iff
#print axioms row_walk_stored
#print axioms product_csr_total_iff
#print axioms scanLimited_success
#print axioms limitedLoop_success
#print axioms limitedProduct_success
#print axioms limitedLoop_total
#print axioms limitedProduct_total
#print axioms limited_csr_iff
#print axioms lift_fair_iff
#print axioms storedRun_iff
#print axioms stored_acceptance_iff
#print axioms limited_fair_product_iff
#print axioms explore_prefix
#print axioms placeholder_index
#print axioms native_target
#print axioms native_decode
#print axioms native_encode
#print axioms native_state_eq
#print axioms acceptsAt_iff
#print axioms completed_get
#print axioms completed_slot_iff
#print axioms completed_bounds
#print axioms originalIndex_spec
#print axioms toBase_targets
#print axioms atom_label_exact
#print axioms step_label_exact
#print axioms fair_label_exact
#print axioms raw_valid_iff
#print axioms last_node_exists
#print axioms rooted_product_iff
#print axioms completed_has_edge
#print axioms base_path_exists
#print axioms no_fairness_nonvacuous
#print axioms fairCSR_shape
#print axioms legal_storage_iff
#print axioms slots_iff_native
#print axioms project_get
#print axioms slotAcceptance_iff
#print axioms native_source
#print axioms slotAcceptsAt_iff
#print axioms successful_shape
#print axioms rooted_slots_iff
#print axioms fromCSR_exact
#print axioms fromCSR_valid
#print axioms projected_step
#print axioms projected_walk
#print axioms projected_lasso
#print axioms unlimited_scan
#print axioms unlimited_loop
#print axioms unlimited_success
#print axioms loop_counts
#print axioms product_counts
#print axioms completed_shape
#print axioms completed_legal
#print axioms feasible_iff
#print axioms product_fairSlots_iff
#print axioms productAccepts_iff
#print axioms no_product_acceptance_iff
#print axioms accepting_slots_refute
#print axioms scan_caps
#print axioms loop_caps
#print axioms product_caps
#print axioms extend_real_walk
#print axioms safety_scan_iff
#print axioms safety_table_iff

end SanguineLTL
