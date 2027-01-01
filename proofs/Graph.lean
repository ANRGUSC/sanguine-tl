import Std

/-! Semantic certificate for core/graph.blood. Reference: SRTL
Proofs/Numbering.lean (Numbered), Proofs/Replay.lean (Walk).
This is a certificate theorem, not a translation of Blood code. -/
namespace SanguineGraph
variable {S A : Type}

structure Model (S A : Type) where
  initial : S → Prop
  step : S → A → S → Prop

inductive Reach (m : Model S A) : S → Prop where
  | root {s} : m.initial s → Reach m s
  | next {s a t} : Reach m s → m.step s a t → Reach m t

inductive Distance (m : Model S A) : S → Nat → Prop where
  | root {s} : m.initial s → Distance m s 0
  | next {s a t n} : Distance m s n → m.step s a t → Distance m t (n+1)

/-- Postconditions of a completed BFS snapshot. Parents carry actual actions. -/
structure Closed (m : Model S A) where
  states : List S
  unique : states.Nodup
  rank : S → Nat
  rootPresent : ∀ s, m.initial s → s ∈ states
  rootRank : ∀ s, m.initial s → rank s = 0
  rankRoot : ∀ s, s ∈ states → rank s = 0 → m.initial s
  parent : ∀ s, s ∈ states → rank s ≠ 0 →
    ∃ p a, p ∈ states ∧ m.step p a s ∧ rank p + 1 = rank s
  closed : ∀ s a t, s ∈ states → m.step s a t → t ∈ states
  edgeRank : ∀ s a t, s ∈ states → m.step s a t → rank t ≤ rank s + 1

theorem complete (m : Model S A) (g : Closed m) {s : S}
    (h : Reach m s) : s ∈ g.states := by
  induction h with
  | root h => exact g.rootPresent _ h
  | next _ h ih => exact g.closed _ _ _ ih h

theorem parentDistance (m : Model S A) (g : Closed m) (k : Nat) :
    ∀ s, s ∈ g.states → g.rank s ≤ k → Distance m s (g.rank s) := by
  induction k with
  | zero =>
    intro s hs hk
    have z : g.rank s = 0 := by omega
    rw [z]
    exact .root (g.rankRoot s hs z)
  | succ k ih =>
    intro s hs hk
    by_cases z : g.rank s = 0
    · rw [z]
      exact .root (g.rankRoot s hs z)
    · obtain ⟨p, a, hp, edge, hr⟩ := g.parent s hs z
      have d := ih p hp (by omega)
      rw [← hr]
      exact .next d edge

theorem distanceReach (m : Model S A) {s : S} {n : Nat}
    (d : Distance m s n) : Reach m s := by
  induction d with
  | root h => exact .root h
  | next _ h ih => exact .next ih h

theorem shortestLowerBound (m : Model S A) (g : Closed m)
    {s : S} {n : Nat} (d : Distance m s n) : g.rank s ≤ n := by
  induction d with
  | root h => rw [g.rootRank _ h]; exact Nat.le_refl 0
  | @next p a t n d edge ih =>
    have mem := complete m g (distanceReach m d)
    have hr := g.edgeRank p a t mem edge
    omega

theorem exactReachability (m : Model S A) (g : Closed m) (s : S) :
    s ∈ g.states ↔ Reach m s :=
  ⟨fun h => distanceReach m (parentDistance m g (g.rank s) s h (Nat.le_refl _)),
    complete m g⟩

theorem shortest (m : Model S A) (g : Closed m) (s : S)
    (h : s ∈ g.states) :
    Distance m s (g.rank s) ∧ ∀ n, Distance m s n → g.rank s ≤ n :=
  ⟨parentDistance m g (g.rank s) s h (Nat.le_refl _),
    fun _ d => shortestLowerBound m g d⟩

inductive Verdict where
  | verified | violated | inconclusive
  deriving DecidableEq

def scan (isComplete : Bool) (states : List S) (good : S → Bool) : Verdict :=
  if isComplete then
    if states.all good then .verified else .violated
  else .inconclusive

theorem partialGuard (states : List S) (good : S → Bool) :
    scan false states good = .inconclusive := rfl

theorem allCorrect (states : List S) (good : S → Bool) :
    states.all good = true ↔ ∀ s ∈ states, good s = true := by
  induction states with
  | nil => simp
  | cons s ss ih => simp [List.all, ih]

theorem invariantCorrect (m : Model S A) (g : Closed m) (good : S → Bool) :
    scan true g.states good = .verified ↔
      ∀ s, Reach m s → good s = true := by
  change (if g.states.all good = true then Verdict.verified else Verdict.violated) = Verdict.verified ↔ _
  by_cases h : g.states.all good = true
  · rw [ite_eq_left h]
    constructor
    · intro _ s r
      exact (allCorrect g.states good).mp h s (complete m g r)
    · intro _
      rfl
  · rw [ite_eq_right h]
    constructor
    · intro impossible
      cases impossible
    · intro safe
      exact False.elim (h ((allCorrect g.states good).mpr
        (fun s hs => safe s ((exactReachability m g s).mp hs))))

theorem targetCorrect (m : Model S A) (g : Closed m) [DecidableEq S] (target : S) :
    g.states.any (fun s => decide (s = target)) = true ↔ Reach m target := by
  rw [← exactReachability m g target]
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact hs
  · intro h
    exact ⟨target, h, rfl⟩

#print axioms exactReachability
#print axioms shortest
#print axioms invariantCorrect
#print axioms targetCorrect
#print axioms partialGuard
end SanguineGraph
