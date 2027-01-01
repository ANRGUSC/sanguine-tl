import Std

/-!
Mathematical CTL* composition model for star_path / ctl_star in core/star.blood.
Informed by Stateright-TL verification/lean/Proofs/BranchStar.lean
(theorems flatten_correct and label_correct; actual rows may depend on
the flattened subquery). This is structural substitution, not a translation
of Blood postorder-DAG storage or a proof of the product oracle itself.
-/
namespace StarCompose

abbrev Run (S : Type) := Nat → S

inductive Flat (S : Type) where
  | atom (p : S → Prop)
  | neg (a : Flat S)
  | conj (a b : Flat S)
  | disj (a b : Flat S)
  | next (a : Flat S)
  | until (a b : Flat S)
  | release (a b : Flat S)
  | weakUntil (a b : Flat S)
  | eventually (a : Flat S)
  | globally (a : Flat S)

inductive Star (S : Type) where
  | atom (p : S → Prop)
  | neg (a : Star S)
  | conj (a b : Star S)
  | disj (a b : Star S)
  | next (a : Star S)
  | until (a b : Star S)
  | release (a b : Star S)
  | weakUntil (a b : Star S)
  | eventually (a : Star S)
  | globally (a : Star S)
  | ex (a : Star S)
  | all (a : Star S)

variable {S : Type}

def Flat.meaning : Flat S → Run S → Nat → Prop
  | .atom p, r, i => p (r i)
  | .neg a, r, i => ¬ a.meaning r i
  | .conj a b, r, i => a.meaning r i ∧ b.meaning r i
  | .disj a b, r, i => a.meaning r i ∨ b.meaning r i
  | .next a, r, i => a.meaning r (i + 1)
  | .until a b, r, i =>
    ∃ j, i ≤ j ∧ b.meaning r j ∧ ∀ k, i ≤ k → k < j → a.meaning r k
  | .release a b, r, i =>
    ¬ ∃ j, i ≤ j ∧ ¬ b.meaning r j ∧ ∀ k, i ≤ k → k < j → ¬ a.meaning r k
  | .weakUntil a b, r, i =>
    (∃ j, i ≤ j ∧ b.meaning r j ∧ ∀ k, i ≤ k → k < j → a.meaning r k) ∨
    (∀ k, i ≤ k → a.meaning r k)
  | .eventually a, r, i => ∃ j, i ≤ j ∧ a.meaning r j
  | .globally a, r, i => ∀ j, i ≤ j → a.meaning r j

abbrev Admitted (S : Type) := S → Run S → Prop
abbrev Oracle (S : Type) := Flat S → S → Prop

def meaning (ok : Admitted S) : Star S → Run S → Nat → Prop
  | .atom p, r, i => p (r i)
  | .neg a, r, i => ¬ meaning ok a r i
  | .conj a b, r, i => meaning ok a r i ∧ meaning ok b r i
  | .disj a b, r, i => meaning ok a r i ∨ meaning ok b r i
  | .next a, r, i => meaning ok a r (i + 1)
  | .until a b, r, i =>
    ∃ j, i ≤ j ∧ meaning ok b r j ∧ ∀ k, i ≤ k → k < j → meaning ok a r k
  | .release a b, r, i =>
    ¬ ∃ j, i ≤ j ∧ ¬ meaning ok b r j ∧ ∀ k, i ≤ k → k < j → ¬ meaning ok a r k
  | .weakUntil a b, r, i =>
    (∃ j, i ≤ j ∧ meaning ok b r j ∧ ∀ k, i ≤ k → k < j → meaning ok a r k) ∨
    (∀ k, i ≤ k → meaning ok a r k)
  | .eventually a, r, i => ∃ j, i ≤ j ∧ meaning ok a r j
  | .globally a, r, i => ∀ j, i ≤ j → meaning ok a r j
  | .ex a, r, i => ∃ q, ok (r i) q ∧ meaning ok a q 0
  | .all a, r, i => ∀ q, ok (r i) q → meaning ok a q 0

/-- A quantified child becomes a state-predicate row. For A we use the
complement of the existential row of a negated child. -/
def flatten (o : Oracle S) : Star S → Flat S
  | .atom p => .atom p
  | .neg a => .neg (flatten o a)
  | .conj a b => .conj (flatten o a) (flatten o b)
  | .disj a b => .disj (flatten o a) (flatten o b)
  | .next a => .next (flatten o a)
  | .until a b => .until (flatten o a) (flatten o b)
  | .release a b => .release (flatten o a) (flatten o b)
  | .weakUntil a b => .weakUntil (flatten o a) (flatten o b)
  | .eventually a => .eventually (flatten o a)
  | .globally a => .globally (flatten o a)
  | .ex a => .atom (o (flatten o a))
  | .all a => .atom (fun s => ¬ o (.neg (flatten o a)) s)

/-- Require the oracle to be correct only on each flattened subquery
actually called, never on the entire nested semantic formula. All calls
share the same admissibility (legal path and fairness) relation. -/
def Ready (ok : Admitted S) (o : Oracle S) : Star S → Prop
  | .atom _ => True
  | .neg a | .next a | .eventually a | .globally a => Ready ok o a
  | .conj a b | .disj a b | .until a b | .release a b | .weakUntil a b =>
    Ready ok o a ∧ Ready ok o b
  | .ex a => Ready ok o a ∧ ∀ s, o (flatten o a) s ↔
    ∃ r, ok s r ∧ (flatten o a).meaning r 0
  | .all a => Ready ok o a ∧ ∀ s, o (.neg (flatten o a)) s ↔
    ∃ r, ok s r ∧ (Flat.neg (flatten o a)).meaning r 0

/-- Substituting state rows bottom-up preserves the meaning of every path
operator and nested state quantifier at every time on an arbitrary path. -/
theorem flattenCorrect (ok : Admitted S) (o : Oracle S) (a : Star S)
    (ready : Ready ok o a) : ∀ r i, (flatten o a).meaning r i ↔ meaning ok a r i := by
  classical
  induction a with
  | atom _ =>
    intro r i; rfl
  | neg a ih =>
    intro r i
    simp only [flatten, Flat.meaning, meaning, ih ready]
  | conj a b ia ib =>
    intro r i
    simp only [flatten, Flat.meaning, meaning, ia ready.1, ib ready.2]
  | disj a b ia ib =>
    intro r i
    simp only [flatten, Flat.meaning, meaning, ia ready.1, ib ready.2]
  | next a ih =>
    intro r i
    simp only [flatten, Flat.meaning, meaning, ih ready]
  | «until» a b ia ib =>
    intro r i
    simp only [flatten, Flat.meaning, meaning, ia ready.1, ib ready.2]
  | release a b ia ib =>
    intro r i
    simp only [flatten, Flat.meaning, meaning, ia ready.1, ib ready.2]
  | weakUntil a b ia ib =>
    intro r i
    simp only [flatten, Flat.meaning, meaning, ia ready.1, ib ready.2]
  | eventually a ih =>
    intro r i
    simp only [flatten, Flat.meaning, meaning, ih ready]
  | globally a ih =>
    intro r i
    simp only [flatten, Flat.meaning, meaning, ih ready]
  | ex a ih =>
    intro r i
    change o (flatten o a) (r i) ↔ ∃ q, ok (r i) q ∧ meaning ok a q 0
    rw [ready.2 (r i)]
    simp only [ih ready.1]
  | all a ih =>
    intro r i
    change ¬ o (.neg (flatten o a)) (r i) ↔ ∀ q, ok (r i) q → meaning ok a q 0
    rw [ready.2 (r i)]
    simp only [Flat.meaning, ih ready.1]
    constructor
    · intro noBad q hq
      apply Classical.byContradiction
      intro bad
      exact noBad ⟨q, hq, bad⟩
    · intro allTrue
      rintro ⟨q, hq, bad⟩
      exact bad (allTrue q hq)

/-- A state formula depends only on the state at the selected time, not on
which ambient path is used. This matches nonempty state rows in ctl_star. -/
def StateOnly : Star S → Prop
  | .atom _ | .ex _ | .all _ => True
  | .neg a => StateOnly a
  | .conj a b | .disj a b => StateOnly a ∧ StateOnly b
  | _ => False

theorem stateOnlyCorrect (ok : Admitted S) (a : Star S) (st : StateOnly a)
    (p q : Run S) (i j : Nat) (same : p i = q j) :
    meaning ok a p i ↔ meaning ok a q j := by
  induction a with
  | atom _ => simp only [meaning, same]
  | neg a ih =>
    simp only [meaning, ih st]
  | conj a b ia ib =>
    simp only [meaning, ia st.1, ib st.2]
  | disj a b ia ib =>
    simp only [meaning, ia st.1, ib st.2]
  | ex a _ => simp only [meaning, same]
  | all a _ => simp only [meaning, same]
  | next _ _ => exact False.elim st
  | «until» _ _ _ _ => exact False.elim st
  | release _ _ _ _ => exact False.elim st
  | weakUntil _ _ _ _ => exact False.elim st
  | eventually _ _ => exact False.elim st
  | globally _ _ => exact False.elim st

#print axioms flattenCorrect
#print axioms stateOnlyCorrect
end StarCompose
