import Temporal

/-!
Raw LTL query validation and semantic tableau completeness on arbitrary
infinite streams. Source correspondence: core/ltl.blood (ltl_valid, ltl_eval,
ltl_justice). The source's finite implementation and the product graph
enumerator are separate refinement obligations.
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

end SanguineLTL
