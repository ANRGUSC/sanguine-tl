import Std

namespace Bounded
variable {S I : Type}

structure Model (S I : Type) where
  initial : S
  step : S → I → S
  bad : S → Prop

def Safe (m : Model S I) (k : Nat) : Prop :=
  ∀ xs : List I, xs.length ≤ k → ¬m.bad (xs.foldl m.step m.initial)

/-- Sufficient postcondition for full-width BFS. Every tuple reached before
the horizon has all successors covered at no greater than the next rank. -/
structure Closed (m : Model S I) (k : Nat) where
  seen : S → Prop
  rank : S → Nat
  start : seen m.initial
  zero : rank m.initial = 0
  expanded : ∀ s, seen s → rank s < k → ∀ i,
    seen (m.step s i) ∧ rank (m.step s i) ≤ rank s + 1
  checked : ∀ s, seen s → ¬m.bad s

theorem covers (m : Model S I) (k : Nat) (c : Closed m k) (xs : List I)
    (s : S) (seen : c.seen s) (limit : c.rank s + xs.length ≤ k) :
    c.seen (xs.foldl m.step s) := by
  induction xs generalizing s with
  | nil => exact seen
  | cons i xs ih =>
    rw [List.length_cons] at limit
    obtain ⟨next, bound⟩ := c.expanded s seen (by omega) i
    exact ih (m.step s i) next (by omega)

theorem closedSafe (m : Model S I) (k : Nat) (c : Closed m k) : Safe m k := by
  intro xs limit
  exact c.checked _ (covers m k c xs m.initial c.start (by rw [c.zero, Nat.zero_add]; exact limit))

theorem replayRefutes (m : Model S I) (k : Nat) (xs : List I)
    (limit : xs.length ≤ k) (bad : m.bad (xs.foldl m.step m.initial)) : ¬Safe m k :=
  fun safe => safe xs limit bad

/-- Examining just one choice cannot certify even a one-step bound. -/
theorem restrictedProbe :
    ∃ m : Model Bool Bool, ¬m.bad m.initial ∧ ¬m.bad (m.step m.initial false) ∧ ¬Safe m 1 := by
  let m : Model Bool Bool := ⟨false, fun _ i => i, fun s => s = true⟩
  exact ⟨m, Bool.false_ne_true, Bool.false_ne_true, replayRefutes m 1 [true] (by decide) rfl⟩

#print axioms closedSafe
#print axioms replayRefutes
#print axioms restrictedProbe
end Bounded
