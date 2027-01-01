/-
MIT License

Copyright (c) 2018 Jonathan Nadal and other Stateright contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


-/
import Std

/-!
A finite-graph CTL semantics, independent evaluator and rank certificate checker.
Adapted from ANRGUSC/stateright-tl, temporal, source tree
5b822db061c6e71be3a18e3ead3182fae04a688b (verification/BranchCTL.lean).
The companion FIFO machine below is adapted from verification/BranchWorklist.lean.

These definitions model the mathematical algorithms of core/ctl.blood, not
compiled Blood. The graph is a finite adjacency multilist. Storage, CSR
construction, checked-integer arithmetic, postorder table decoding, and graph
extraction must separately refine this representation.
-/
namespace SanguineCTL

abbrev Graph (n : Nat) := Fin n → List (Fin n)
abbrev Label (n : Nat) := Fin n → Bool
abbrev Pred (n : Nat) := Fin n → Prop

inductive Formula (n : Nat) where
  | atom (values : Label n)
  | neg (a : Formula n)
  | conj (a b : Formula n)
  | disj (a b : Formula n)
  | next (all : Bool) (a : Formula n)
  | until (all : Bool) (guard goal : Formula n)
  | globally (all : Bool) (a : Formula n)

variable {n : Nat}

/-- True selects universal branching, false selects existential branching. -/
def Pre (g : Graph n) (all : Bool) (p : Pred n) (s : Fin n) : Prop :=
  if all then ∀ t ∈ g s, p t else ∃ t ∈ g s, p t

/-- The intersection of *all* pre-fixed points of goal ∨ (guard ∧ Pre X).
This excludes self-supporting cycles that never reach the goal. -/
def Until (g : Graph n) (all : Bool) (guard goal : Pred n) (s : Fin n) : Prop :=
  ∀ X : Pred n, (∀ i, goal i ∨ (guard i ∧ Pre g all X i) → X i) → X s

def Holds (g : Graph n) : Formula n → Pred n
  | .atom v => fun s => v s = true
  | .neg a => fun s => ¬ Holds g a s
  | .conj a b => fun s => Holds g a s ∧ Holds g b s
  | .disj a b => fun s => Holds g a s ∨ Holds g b s
  | .next all a => Pre g all (Holds g a)
  | .until all a b => Until g all (Holds g a) (Holds g b)
  | .globally all a =>
      fun s => ¬ Until g (!all) (fun _ => True) (fun t => ¬ Holds g a t) s

private theorem pre_mono {p q : Pred n} (g : Graph n) (all : Bool) (s : Fin n)
    (h : ∀ t, p t → q t) : Pre g all p s → Pre g all q s := by
  cases all <;> simp only [Pre, Bool.false_eq_true, ite_false, ite_true]
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, ht, h t hp⟩
  · exact fun hp t ht => h t (hp t ht)

def preB (g : Graph n) (all : Bool) (p : Label n) (s : Fin n) : Bool :=
  if all then (g s).all p else (g s).any p

theorem preB_spec (g : Graph n) (all : Bool) (p : Label n) (s : Fin n) :
    preB g all p s = true ↔ Pre g all (fun t => p t = true) s := by
  cases all <;> simp [preB, Pre, List.all_eq_true, List.any_eq_true]

/-- Materialize each row once. Without this, evaluating the next iteration
would recursively recompute a predecessor tree for each lookup. -/
private def tab (p : Label n) : Label n :=
  let a := Array.ofFn p
  fun s => a[s.val]'(by simp [a])

@[simp] private theorem tab_eq (p : Label n) (s : Fin n) : tab p s = p s := by
  simp [tab]

def approx (g : Graph n) (all : Bool) (guard goal : Label n) : Nat → Label n
  | 0 => fun _ => false
  | k+1 =>
    let prev := approx g all guard goal k
    tab (fun i => goal i || (guard i && preB g all prev i))

private theorem step (g : Graph n) (all : Bool) (a b : Label n) (k : Nat) (i : Fin n) :
    approx g all a b (k+1) i = true ↔
      b i = true ∨ (a i = true ∧ Pre g all (fun t => approx g all a b k t = true) i) := by
  simp only [approx, tab_eq, Bool.or_eq_true, Bool.and_eq_true, preB_spec]

private theorem grows (g : Graph n) (all : Bool) (a b : Label n) (k : Nat) :
    ∀ i, approx g all a b k i = true → approx g all a b (k+1) i = true := by
  induction k with
  | zero => simp [approx]
  | succ k ih =>
    intro i h
    rw [step] at h ⊢
    exact h.imp_right (fun hp => ⟨hp.1, pre_mono g all i ih hp.2⟩)

private theorem filtered_sub {α : Type} (p q : α → Bool) (h : ∀ i, p i = true → q i = true)
    (xs : List α) : (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons i xs ih =>
    cases hp : p i with
    | true => simpa [List.filter, hp, h i hp] using ih.cons_cons i
    | false =>
      cases hq : q i with
      | false => simpa [List.filter, hp, hq] using ih
      | true => simpa [List.filter, hp, hq] using ih.cons i

/-- Unless iteration has stabilized, each successive truth set is strictly
larger. This also handles the zero-state case. -/
private theorem stable (g : Graph n) (all : Bool) (a b : Label n) :
    approx g all a b n = approx g all a b (n+1) := by
  let v := approx g all a b
  let row := fun k => (List.finRange n).filter (v k)
  have lt (k : Nat) (hne : v k ≠ v (k+1)) :
      (row k).length < (row (k+1)).length := by
    have sub : (row k).Sublist (row (k+1)) :=
      filtered_sub _ _ (grows g all a b k) _
    exact Nat.lt_of_le_of_ne sub.length_le (by
      intro eq
      have same := sub.eq_of_length eq
      apply hne
      funext i
      have hi : i ∈ row k ↔ i ∈ row (k+1) := by rw [same]
      simp [row] at hi
      exact hi)
  have bound : ∀ k, v k ≠ v (k+1) → k+1 ≤ (row (k+1)).length := by
    intro k
    induction k with
    | zero => exact fun ne => Nat.lt_of_le_of_lt (Nat.zero_le _) (lt 0 ne)
    | succ k ih =>
      intro ne
      have prev : v k ≠ v (k+1) := by
        intro e
        apply ne
        exact congrArg (fun q => tab (fun i => b i || (a i && preB g all q i))) e
      exact Nat.lt_of_le_of_lt (ih prev) (lt (k+1) ne)
  apply Classical.byContradiction
  intro ne
  have h := bound n ne
  have ub := List.length_filter_le (v (n+1)) (List.finRange n)
  rw [List.length_finRange] at ub
  exact Nat.not_succ_le_self n (Nat.le_trans h ub)

theorem approx_spec (g : Graph n) (all : Bool) (a b : Label n) (s : Fin n) :
    approx g all a b n s = true ↔
      Until g all (fun t => a t = true) (fun t => b t = true) s := by
  constructor
  · intro h X closed
    have incl (k : Nat) : ∀ i, approx g all a b k i = true → X i := by
      induction k with
      | zero => simp [approx]
      | succ k ih =>
        intro i hi
        rw [step] at hi
        exact closed i (hi.imp_right (fun hp => ⟨hp.1, pre_mono g all i ih hp.2⟩))
    exact incl n s h
  · intro h
    apply h (fun i => approx g all a b n i = true)
    intro i hi
    exact (congrFun (stable g all a b) i).trans ((step g all a b n i).mpr hi)

/-- Independent reference evaluation. A constant is an atom with a constant row. -/
def eval (g : Graph n) : Formula n → Label n
  | .atom v => v
  | .neg a => tab (fun s => !(eval g a s))
  | .conj a b => tab (fun s => eval g a s && eval g b s)
  | .disj a b => tab (fun s => eval g a s || eval g b s)
  | .next all a => tab (preB g all (eval g a))
  | .until all a b => approx g all (eval g a) (eval g b) n
  | .globally all a =>
    let bad := approx g (!all) (fun _ => true) (fun t => !(eval g a t)) n
    tab (fun s => !(bad s))

theorem eval_spec (g : Graph n) (f : Formula n) (s : Fin n) :
    eval g f s = true ↔ Holds g f s := by
  induction f generalizing s with
  | atom v => rfl
  | neg a ih => simp [eval, Holds, ← ih]
  | conj a b ha hb => simp [eval, Holds, ha, hb]
  | disj a b ha hb => simp [eval, Holds, ha, hb]
  | next all a ih =>
    simp only [eval, Holds, tab_eq, preB_spec]
    rw [show (fun t => eval g a t = true) = Holds g a from funext fun t => propext (ih t)]
  | «until» all a b ha hb =>
    simp only [eval, Holds, approx_spec]
    rw [show (fun t => eval g a t = true) = Holds g a from funext fun t => propext (ha t),
        show (fun t => eval g b t = true) = Holds g b from funext fun t => propext (hb t)]
  | globally all a ih =>
    simp only [eval, Holds, tab_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      approx_spec, ih, eq_self]

def checkLabels (g : Graph n) (f : Formula n) (labels : Label n) : Bool :=
  let actual := eval g f
  (List.finRange n).all fun s => labels s == actual s

theorem checkLabels_sound (g : Graph n) (f : Formula n) (labels : Label n)
    (h : checkLabels g f labels = true) (s : Fin n) :
    labels s = true ↔ Holds g f s := by
  have eq := List.all_eq_true.mp h s (List.mem_finRange s)
  rw [eq_of_beq eq]
  exact eval_spec g f s

theorem checkLabels_complete (g : Graph n) (f : Formula n) (labels : Label n)
    (h : ∀ s, labels s = true ↔ Holds g f s) :
    checkLabels g f labels = true := by
  apply List.all_eq_true.mpr
  intro s _
  exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr ((h s).trans (eval_spec g f s).symm))

/-- Check both inclusions for a proposed EU/AU row. The first test enforces
closure, including at every *false* state. The second requires all positive
non-goal claims to be justified by smaller ranks. Ranks of other states need
not be constrained for soundness. -/
def checkUntil (g : Graph n) (all : Bool) (guard goal labels : Label n)
    (rank : Fin n → Nat) : Bool :=
  (List.finRange n).all fun s =>
    (!(goal s || (guard s && preB g all labels s)) || labels s) &&
    (!labels s || goal s || (guard s &&
      preB g all (fun t => labels t && decide (rank t < rank s)) s))

theorem checkUntil_sound (g : Graph n) (all : Bool) (guard goal labels : Label n)
    (rank : Fin n → Nat) (h : checkUntil g all guard goal labels rank = true) (s : Fin n) :
    labels s = true ↔ Until g all (fun i => guard i = true) (fun i => goal i = true) s := by
  have atState := fun i => List.all_eq_true.mp h i (List.mem_finRange i)
  constructor
  · intro hs X closed
    have incl (k : Nat) : ∀ i, rank i = k → labels i = true → X i := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro i hk hi
        have pos := (Bool.and_eq_true _ _ |>.mp (atState i)).2
        simp only [hi, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
          preB_spec, decide_eq_true_eq] at pos
        apply closed
        rcases pos with done | ⟨hg, hp⟩
        · exact .inl done
        · exact .inr ⟨hg, pre_mono g all i (fun t ht =>
            ih (rank t) (hk ▸ ht.2) t rfl ht.1) hp⟩
    exact incl (rank s) s rfl hs
  · intro hs
    apply hs (fun t => labels t = true)
    intro i hi
    have neg := (Bool.and_eq_true _ _ |>.mp (atState i)).1
    have req : (goal i || (guard i && preB g all labels i)) = true := by
      simpa only [Bool.or_eq_true, Bool.and_eq_true, preB_spec] using hi
    simpa [req] using neg

/-- A slow reference rank generator for completeness. An actual exporter can
use the more efficient discovery order of its reverse-edge worklist. -/
def firstRound (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if p k then firstRound p k else k+1

private theorem firstRound_spec (p : Nat → Bool)
    (mono : ∀ k, p k = true → p (k+1) = true) (k : Nat) :
    (p k = true → p (firstRound p k) = true) ∧
    (∀ j, j ≤ k → p j = true → firstRound p k ≤ j) := by
  induction k with
  | zero => simp [firstRound]
  | succ k ih =>
    cases h : p k with
    | false =>
      simp only [firstRound, h, Bool.false_eq_true, ite_false]
      refine ⟨id, ?_⟩
      intro j hj hp
      by_cases je : j = k+1
      · omega
      have up : ∀ l, j ≤ l → p l = true := by
        intro l hle
        induction hle with
        | refl => exact hp
        | step _ ih' => exact mono _ ih'
      have := up k (by omega)
      simp [h] at this
    | true =>
      simp only [firstRound, h, ite_true]
      refine ⟨fun _ => ih.1 h, ?_⟩
      intro j hj hp
      by_cases je : j = k+1
      · exact Nat.le_trans (ih.2 k (Nat.le_refl _) h) (by omega)
      · exact ih.2 j (by omega) hp

def ranks (g : Graph n) (all : Bool) (a b : Label n) (s : Fin n) : Nat :=
  firstRound (fun k => approx g all a b k s) n

/-- Every exact row has a locally checkable certificate. -/
theorem checkUntil_complete (g : Graph n) (all : Bool) (a b labels : Label n)
    (h : ∀ i, labels i = true ↔ Until g all (fun t => a t = true) (fun t => b t = true) i) :
    checkUntil g all a b labels (ranks g all a b) = true := by
  let v := approx g all a b
  let r := ranks g all a b
  have eq : labels = v n := by
    funext i
    exact Bool.eq_iff_iff.mpr ((h i).trans (approx_spec g all a b i).symm)
  have rankSpec (s : Fin n) :
      (v n s = true → v (r s) s = true) ∧
      (∀ j, j ≤ n → v j s = true → r s ≤ j) :=
    firstRound_spec (fun k => v k s) (fun k => grows g all a b k s) n
  rw [eq]
  apply List.all_eq_true.mpr
  intro s _
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · have fix : (b s || (a s && preB g all (v n) s)) = v n s := by
      exact Bool.eq_iff_iff.mpr (by
        unfold v
        rw [congrFun (stable g all a b) s] -- unfold only the right-hand side
        simp only [step, Bool.or_eq_true, Bool.and_eq_true, preB_spec])
    rw [fix]
    simp
  · cases hs : v n s with
    | false => simp
    | true =>
      have pos := (rankSpec s).1 hs
      have le := (rankSpec s).2 n (Nat.le_refl _) hs
      cases hr : r s with
      | zero =>
        rw [hr] at pos
        simp [v, approx] at pos
      | succ k =>
        rw [hr] at pos le
        rw [step] at pos
        simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
          preB_spec, decide_eq_true_eq]
        apply pos.imp_right
        intro hp
        refine ⟨hp.1, pre_mono g all s ?_ hp.2⟩
        intro t ht
        have hlt : r t ≤ k := (rankSpec t).2 k (by omega) ht
        have mem : v n t = true := by
          have up : ∀ l, k ≤ l → v l t = true := by
            intro l hle
            induction hle with
            | refl => exact ht
            | step m ih => exact grows g all a b _ t ih
          exact up n (by omega)
        exact ⟨mem, show r t < r s by omega⟩

/-! ## Connection with infinite-path semantics -/

def Total (g : Graph n) : Prop := ∀ i, ∃ j, j ∈ g i

def Path (g : Graph n) (s : Fin n) (ρ : Nat → Fin n) : Prop :=
  ρ 0 = s ∧ ∀ k, ρ (k+1) ∈ g (ρ k)

def Hit (a b : Pred n) (ρ : Nat → Fin n) : Prop :=
  ∃ j, b (ρ j) ∧ ∀ k, k < j → a (ρ k)

private def follow (f : Fin n → Fin n) (s : Fin n) : Nat → Fin n
  | 0 => s
  | k+1 => f (follow f s k)

private theorem until_intro (g : Graph n) (all : Bool) (a b : Pred n) (s : Fin n)
    (h : b s ∨ (a s ∧ Pre g all (Until g all a b) s)) : Until g all a b s := by
  intro X closed
  exact closed s (h.imp_right (fun hp =>
    ⟨hp.1, pre_mono g all s (fun _ ht => ht X closed) hp.2⟩))

/-- EU is exactly the existence of an infinite run with a finite until witness.
Seriality is used to extend a witness that ends immediately at its goal. -/
theorem eu_path (g : Graph n) (total : Total g) (a b : Pred n) (s : Fin n) :
    Until g false a b s ↔ ∃ ρ, Path g s ρ ∧ Hit a b ρ := by
  constructor
  · intro h
    apply h (fun i => ∃ ρ, Path g i ρ ∧ Hit a b ρ)
    intro i hi
    rcases hi with goal | ⟨guard, pred⟩
    · let f := fun t => Classical.choose (total t)
      exact ⟨follow f i, ⟨rfl, fun k => Classical.choose_spec (total (follow f i k))⟩,
        ⟨0, goal, fun k lt => False.elim (Nat.not_lt_zero k lt)⟩⟩
    · change ∃ t ∈ g i, ∃ ρ, Path g t ρ ∧ Hit a b ρ at pred
      obtain ⟨t, ht, ρ, ⟨hr, he⟩, j, hj, ha⟩ := pred
      let σ : Nat → Fin n := fun k => match k with
        | 0 => i
        | k+1 => ρ k
      refine ⟨σ, ⟨rfl, ?_⟩, j+1, hj, ?_⟩
      · intro k
        cases k with
        | zero => exact show ρ 0 ∈ g i from hr.symm ▸ ht
        | succ k => exact he k
      · intro k hk
        cases k with
        | zero => exact guard
        | succ k => exact ha k (Nat.lt_of_succ_lt_succ hk)
  · rintro ⟨ρ, ⟨hr, he⟩, j, hj, ha⟩
    intro X closed
    have back (k : Nat) : ∀ i, i + k = j → X (ρ i) := by
      induction k with
      | zero =>
        intro i hi
        rw [show i = j by omega]
        exact closed _ (.inl hj)
      | succ k ih =>
        intro i hi
        apply closed
        exact .inr ⟨ha i (by omega), show ∃ t ∈ g (ρ i), X t from
          ⟨ρ (i+1), he i, ih (i+1) (by omega)⟩⟩
    rw [← hr]
    exact back j 0 (by omega)

/-- AU is exactly the requirement that every run eventually hits the goal
after a guard prefix. If a state is outside the fixed point we can keep
choosing a successor outside it until the guard fails, or forever. -/
theorem au_path (g : Graph n) (total : Total g) (a b : Pred n) (s : Fin n) :
    Until g true a b s ↔ ∀ ρ, Path g s ρ → Hit a b ρ := by
  constructor
  · intro h
    apply h (fun i => ∀ ρ, Path g i ρ → Hit a b ρ)
    intro i hi ρ hp
    rcases hi with goal | ⟨guard, pred⟩
    · exact ⟨0, hp.1.symm ▸ goal, fun k lt => False.elim (Nat.not_lt_zero k lt)⟩
    · change ∀ t ∈ g i, ∀ σ, Path g t σ → Hit a b σ at pred
      have he : ρ 1 ∈ g i := by simpa [hp.1] using hp.2 0
      obtain ⟨j, hj, ha⟩ := pred (ρ 1) he (fun k => ρ (k+1)) ⟨rfl, fun k => hp.2 (k+1)⟩
      refine ⟨j+1, hj, ?_⟩
      intro k hk
      cases k with
      | zero => exact hp.1.symm ▸ guard
      | succ k => exact ha k (Nat.lt_of_succ_lt_succ hk)
  · intro h
    let U := Until g true a b
    have choice (i : Fin n) : ∃ t ∈ g i, (¬ U i → a i → ¬ U t) := by
      by_cases bad : ¬ U i ∧ a i
      · apply Classical.byContradiction
        intro fail
        apply bad.1
        apply until_intro
        refine .inr ⟨bad.2, ?_⟩
        change ∀ t ∈ g i, U t
        intro t ht
        exact Classical.byContradiction fun hnt => fail ⟨t, ht, fun _ _ => hnt⟩
      · obtain ⟨t, ht⟩ := total i
        exact ⟨t, ht, fun hn ha => False.elim (bad ⟨hn, ha⟩)⟩
    let f := fun i => Classical.choose (choice i)
    let ρ := follow f s
    have prop (k : Nat) : ρ (k+1) ∈ g (ρ k) ∧ (¬ U (ρ k) → a (ρ k) → ¬ U (ρ (k+1))) :=
      Classical.choose_spec (choice (ρ k))
    obtain ⟨j, hj, ha⟩ := h ρ ⟨rfl, fun k => (prop k).1⟩
    apply Classical.byContradiction
    intro bad
    have out : ∀ k, k ≤ j → ¬ U (ρ k) := by
      intro k
      induction k with
      | zero => exact fun _ => bad
      | succ k ih =>
        intro hk
        exact (prop k).2 (ih (by omega)) (ha k hk)
    exact out j (Nat.le_refl _) (until_intro g true a b (ρ j) (.inl hj))

theorem eg_path (g : Graph n) (total : Total g) (a : Formula n) (s : Fin n) :
    Holds g (.globally false a) s ↔
      ∃ ρ, Path g s ρ ∧ ∀ k, Holds g a (ρ k) := by
  simp [Holds, au_path g total, Hit, Classical.not_forall]

theorem ag_path (g : Graph n) (total : Total g) (a : Formula n) (s : Fin n) :
    Holds g (.globally true a) s ↔
      ∀ ρ, Path g s ρ → ∀ k, Holds g a (ρ k) := by
  simp [Holds, eu_path g total, Hit]

/-! ## Worklist discovery order

A push is justified by the goal or by the guard and a predecessor test over
already discovered states. Stack, queue and parallel-edge counters are abstracted
away. The final row must still be closed. Verifying these two hypotheses for
the Rust loops themselves would be an additional refinement theorem.
-/
def put {α : Type} (row : Fin n → α) (i : Fin n) (v : α) : Fin n → α :=
  fun j => if j = i then v else row j

inductive Discovery (g : Graph n) (all : Bool) (a b : Label n) :
    Nat → Label n → (Fin n → Nat) → Prop where
  | empty : Discovery g all a b 0 (fun _ => false) (fun _ => 0)
  | push {k : Nat} {v : Label n} {r : Fin n → Nat} (i : Fin n)
      (prev : Discovery g all a b k v r) (fresh : v i = false)
      (ok : b i = true ∨ (a i = true ∧ Pre g all (fun t => v t = true) i)) :
      Discovery g all a b (k+1) (put v i true) (put r i k)

theorem discovery_invariant (g : Graph n) (all : Bool) (a b : Label n)
    {k : Nat} {v : Label n} {r : Fin n → Nat} (d : Discovery g all a b k v r) :
    ∀ s, v s = true → r s < k ∧ (b s = true ∨ (a s = true ∧
      Pre g all (fun t => v t = true ∧ r t < r s) s)) := by
  induction d with
  | empty => simp
  | @push k v r i _ fresh ok ih =>
    intro s hs
    by_cases eq : s = i
    · subst s
      simp only [put, ite_true]
      refine ⟨Nat.lt_succ_self _, ok.imp_right ?_⟩
      intro hp
      refine ⟨hp.1, pre_mono g all i ?_ hp.2⟩
      intro t ht
      have ne : t ≠ i := fun e => by simp [e, fresh] at ht
      simp [ne, ht, (ih t ht).1]
    · simp only [put, eq, ite_false] at hs ⊢
      have old := ih s hs
      refine ⟨Nat.lt_succ_of_lt old.1, old.2.imp_right ?_⟩
      intro hp
      refine ⟨hp.1, pre_mono g all s ?_ hp.2⟩
      intro t ht
      have ne : t ≠ i := fun e => by simp [e, fresh] at ht
      simpa [ne] using ht

theorem discovery_checked (g : Graph n) (all : Bool) (a b : Label n)
    {k : Nat} {v : Label n} {r : Fin n → Nat} (d : Discovery g all a b k v r)
    (closed : ∀ s, b s = true ∨ (a s = true ∧ Pre g all (fun t => v t = true) s) →
      v s = true) : checkUntil g all a b v r = true := by
  apply List.all_eq_true.mpr
  intro s _
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · cases h : (b s || (a s && preB g all v s)) with
    | false => rfl
    | true =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, preB_spec] at h
      simp [closed s h]
  · cases hs : v s with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        preB_spec, decide_eq_true_eq]
      exact (discovery_invariant g all a b d s hs).2

#print axioms eval_spec
#print axioms checkUntil_sound
#print axioms checkUntil_complete
#print axioms checkLabels_sound
#print axioms checkLabels_complete
#print axioms eu_path
#print axioms au_path
#print axioms eg_path
#print axioms ag_path
#print axioms discovery_checked
end SanguineCTL

/-!
Reverse-edge FIFO worklist from core/ctl.blood. The implementation retains
already-consumed queue entries behind its increasing head index; the model
represents only the unconsumed suffix, with newly marked vertices appended.
Discovery ranks are ghost data. For existential until, the model uses a ghost
threshold 1, equivalent to marking at the first eligible predecessor hit.
For universal until, the threshold is the completed outdegree, including each
parallel edge occurrence and any synthetic stutter; the invariant establishes
that every relevant decrement is positive. Exact machine-word arithmetic and
storage refinement are not claimed.
-/
namespace SanguineCTL.Worklist
variable {n : Nat}

/-- The inverse graph retains one occurrence per forward edge. -/
def reverse (g : Graph n) (t : Fin n) : List (Fin n) :=
  (List.finRange n).flatMap fun s => List.replicate ((g s).count t) s

def Inverse (g rev : Graph n) : Prop :=
  ∀ t i, (rev t).count i = (g i).count t

private theorem once {xs : List (Fin n)} (nd : xs.Nodup) (i : Fin n) : xs.count i ≤ 1 := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases eq : t = i
    · subst t
      simp [List.count_eq_zero_of_not_mem fresh]
    · rw [List.count_cons_of_ne eq]
      exact ih tail

theorem reverse_ok (g : Graph n) : Inverse g (reverse g) := by
  intro t i
  have mult (xs : List (Fin n)) :
      (xs.flatMap (fun s => List.replicate ((g s).count t) s)).count i =
        xs.count i * (g i).count t := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      by_cases h : s = i
      · subst s
        simp [List.count_append, ih, Nat.add_mul, Nat.add_comm]
      · simp [List.count_append, ih, List.count_cons_of_ne h, List.count_replicate, h]
  have h1 := once (List.nodup_finRange n) i
  have h2 := List.count_pos_iff.mpr (List.mem_finRange i)
  have he : (List.finRange n).count i = 1 := by omega
  simp [reverse, mult, he]

def threshold (g : Graph n) (all : Bool) (s : Fin n) : Nat :=
  if all then (g s).length else 1

structure Machine (n : Nat) where
  result : Label n
  rank : Fin n → Nat
  work : List (Fin n)
  needed : Fin n → Nat
  discovery : Nat

def init (g : Graph n) (all : Bool) (b : Label n) : Machine n :=
  ⟨b, fun _ => 0, ((List.finRange n).filter b), threshold g all, 0⟩

def push (x : Machine n) (i : Fin n) : Machine n :=
  ⟨put x.result i true, put x.rank i (x.discovery + 1), x.work ++ [i],
    put x.needed i 0, x.discovery + 1⟩

def tick (a : Label n) (x : Machine n) (i : Fin n) : Machine n :=
  if x.result i || !a i then x
  else if x.needed i - 1 = 0 then push x i
  else {x with needed := put x.needed i (x.needed i - 1)}

/-- Marked and already popped, including the vertex currently being scanned. -/
def popped (x : Machine n) (i : Fin n) : Bool :=
  x.result i && !x.work.contains i

def hits (g : Graph n) (x : Machine n) (i : Fin n) : Nat :=
  ((g i).filter (popped x)).length

def progress (x : Machine n) : Nat :=
  ((List.finRange n).filter (popped x)).length

/-- The remaining reverse edges compensate for the current vertex being
counted as popped before its predecessor list has been completely scanned.
The equation is per *occurrence*, not just per distinct predecessor. -/
structure Inv (g : Graph n) (all : Bool) (a b : Label n)
    (x : Machine n) (remaining : List (Fin n)) : Prop where
  unique : ∀ i, x.work.count i ≤ 1
  pending : ∀ i ∈ x.work, x.result i = true
  goals : ∀ i, b i = true → x.result i = true
  justify : ∀ i, x.result i = true → x.rank i ≤ x.discovery ∧
    (b i = true ∨ (a i = true ∧ Pre g all (fun t => x.result t = true ∧ x.rank t < x.rank i) i))
  counter : ∀ i, x.result i = false → a i = true → 0 < x.needed i ∧
    x.needed i + hits g x i = threshold g all i + remaining.count i

private theorem init_popped (g : Graph n) (all : Bool) (b : Label n) :
    popped (init g all b) = fun _ => false := by
  funext i
  cases h : b i <;> simp [popped, init, h]

theorem init_ok (g : Graph n) (total : Total g) (all : Bool) (a b : Label n) :
    Inv g all a b (init g all b) [] := by
  constructor
  · intro i
    unfold init
    exact once (List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)) i
  · simp [init]
  · exact fun _ h => h
  · exact fun _ h => ⟨Nat.le_refl _, .inl h⟩
  · intro i _ _
    have pos : 0 < threshold g all i := by
      cases all
      · exact Nat.zero_lt_succ _
      · exact List.length_pos_iff_exists_mem.mpr (total i)
    simp only [hits, init_popped]
    simpa [init] using pos

private theorem pop_delta (x : Machine n) (t : Fin n) (tail : List (Fin n))
    (work : x.work = t :: tail) (mark : x.result t = true) (fresh : t ∉ tail)
    (xs : List (Fin n)) :
    (xs.filter (popped {x with work := tail})).length =
      (xs.filter (popped x)).length + xs.count t := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    by_cases eq : s = t
    · subst s
      have after : popped {x with work := tail} t = true := by simp [popped, fresh, mark]
      have before : popped x t = false := by simp [popped, work]
      simp [after, before, ih, Nat.add_assoc]
    · have same : popped {x with work := tail} s = popped x s := by simp [popped, work, eq]
      rw [List.filter_cons, List.filter_cons, List.count_cons_of_ne eq, same]
      cases popped x s <;> simp [ih, Nat.add_right_comm]

theorem pop_ok {g rev : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    (hr : Inverse g rev) (h : Inv g all a b x []) {t : Fin n} {tail : List (Fin n)}
    (work : x.work = t :: tail) :
    Inv g all a b {x with work := tail} (rev t) ∧
    progress x < progress {x with work := tail} := by
  have uniq := h.unique t
  rw [work, List.count_cons_self] at uniq
  have fresh := List.count_eq_zero.mp (show tail.count t = 0 by omega)
  have mark := h.pending t (by simp [work])
  have delta := pop_delta x t tail work mark fresh
  constructor
  · constructor
    · intro i
      have u := h.unique i
      rw [work, List.count_cons] at u
      exact Nat.le_trans (Nat.le_add_right _ _) u
    · exact fun i hi => h.pending i (by simp [work, hi])
    · exact h.goals
    · exact h.justify
    · intro i hn ha
      obtain ⟨pos, eq⟩ := h.counter i hn ha
      refine ⟨pos, ?_⟩
      simp only [List.count_nil, Nat.add_zero] at eq
      unfold hits at *
      rw [delta, hr, ← Nat.add_assoc]
      exact congrArg (· + _) eq
  · unfold progress
    rw [delta]
    have := List.count_pos_iff.mpr (List.mem_finRange t)
    omega

private theorem push_popped (x : Machine n) (i : Fin n) (hn : x.result i = false) :
    popped (push x i) = popped x := by
  funext t
  by_cases eq : t = i
  · subst t
    simp [popped, push, hn]
  · simp [popped, push, put, eq]

private theorem reached (g : Graph n) (all : Bool) (x : Machine n) (i : Fin n)
    (enough : threshold g all i ≤ hits g x i) :
    Pre g all (fun t => popped x t = true) i := by
  cases all with
  | false => exact List.length_filter_pos_iff.mp enough
  | true =>
    exact List.length_filter_eq_length_iff.mp (Nat.le_antisymm (List.length_filter_le _ _) enough)

private theorem strengthen {g : Graph n} {all : Bool} {p q : Pred n} {i : Fin n}
    (hp : Pre g all p i) (f : ∀ t, p t → q t) : Pre g all q i := by
  cases all with
  | false =>
    obtain ⟨t, ht, h⟩ := hp
    exact ⟨t, ht, f t h⟩
  | true => exact fun t ht => f t (hp t ht)

theorem push_ok {g : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    {i : Fin n} {rem : List (Fin n)} (h : Inv g all a b x (i :: rem))
    (hn : x.result i = false) (ha : a i = true) (last : x.needed i - 1 = 0) :
    Inv g all a b (push x i) rem := by
  obtain ⟨pos, eq⟩ := h.counter i hn ha
  rw [List.count_cons_self] at eq
  have enough : threshold g all i ≤ hits g x i := by omega
  have fresh : i ∉ x.work := fun hi => by have := h.pending i hi; simp [hn] at this
  have keep (t : Fin n) (ht : x.result t = true) :
      (push x i).result t = true ∧ (push x i).rank t = x.rank t := by
    have ne : t ≠ i := fun e => by simp [e, hn] at ht
    simp [push, put, ne, ht]
  constructor
  · intro t
    by_cases e : i = t
    · subst t
      simp [push, List.count_append, List.count_eq_zero_of_not_mem fresh]
    · simpa only [push, List.count_append, List.count_cons_of_ne e, List.count_nil,
        Nat.add_zero] using h.unique t
  · intro t ht
    change t ∈ x.work ++ [i] at ht
    rcases List.mem_append.mp ht with prev | last
    · exact (keep t (h.pending t prev)).1
    · have e : t = i := by simpa using last
      simp [push, put, e]
  · exact fun t ht => (keep t (h.goals t ht)).1
  · intro t ht
    by_cases e : t = i
    · subst t
      have rk : (push x i).rank i = x.discovery + 1 := by simp [push, put]
      rw [rk]
      refine ⟨Nat.le_refl _, .inr ⟨ha, ?_⟩⟩
      apply strengthen (reached g all x i enough)
      intro s hp
      have mark := (Bool.and_eq_true _ _ |>.mp hp).1
      exact ⟨(keep s mark).1, (keep s mark).2 ▸ Nat.lt_succ_of_le (h.justify s mark).1⟩
    · have mark : x.result t = true := by simpa [push, put, e] using ht
      rw [(keep t mark).2]
      obtain ⟨bound, prev⟩ := h.justify t mark
      refine ⟨Nat.le.step bound, prev.imp_right ?_⟩
      intro hp
      refine ⟨hp.1, strengthen hp.2 ?_⟩
      intro s hs
      rw [(keep s hs.1).2]
      exact ⟨(keep s hs.1).1, hs.2⟩
  · intro t ht guard
    have ne : i ≠ t := fun e => by simp [push, put, e] at ht
    have old : x.result t = false := by simpa [push, put, Ne.symm ne] using ht
    have inv := h.counter t old guard
    rw [List.count_cons_of_ne ne] at inv
    simp only [hits, push_popped x i hn]
    simpa only [push, put, Ne.symm ne, ite_false, hits] using inv

theorem tick_ok {g : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    {i : Fin n} {rem : List (Fin n)} (h : Inv g all a b x (i :: rem)) :
    Inv g all a b (tick a x i) rem ∧ progress (tick a x i) = progress x := by
  unfold tick
  split
  · rename_i skip
    refine ⟨⟨h.unique, h.pending, h.goals, h.justify, ?_⟩, rfl⟩
    intro t hn ha
    have ne : i ≠ t := fun e => by simp [e, hn, ha] at skip
    simpa only [List.count_cons_of_ne ne] using h.counter t hn ha
  · rename_i use
    have hn : x.result i = false := by
      cases e : x.result i <;> simp_all only [Bool.true_or, Bool.false_or, not_true_eq_false]
    have ha : a i = true := by
      cases e : a i <;> simp_all only [Bool.not_false, Bool.or_true, not_true_eq_false]
    split
    · rename_i last
      exact ⟨push_ok h hn ha last, by simp [progress, push_popped x i hn]⟩
    · rename_i more
      refine ⟨⟨h.unique, h.pending, h.goals, h.justify, ?_⟩, rfl⟩
      intro t ht hg
      have inv := h.counter t ht hg
      by_cases eq : i = t
      · subst t
        rw [List.count_cons_self] at inv
        change 0 < put x.needed i (x.needed i - 1) i ∧
          put x.needed i (x.needed i - 1) i + hits g x i = threshold g all i + rem.count i
        simp only [put, ite_true]
        omega
      · rw [List.count_cons_of_ne eq] at inv
        change 0 < put x.needed i (x.needed i - 1) t ∧
          put x.needed i (x.needed i - 1) t + hits g x t = threshold g all t + rem.count t
        simpa only [put, Ne.symm eq, ite_false] using inv

theorem scan_ok {g : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    {rem : List (Fin n)} (h : Inv g all a b x rem) :
    Inv g all a b (rem.foldl (tick a) x) [] ∧
    progress (rem.foldl (tick a) x) = progress x := by
  induction rem generalizing x with
  | nil => exact ⟨h,rfl⟩
  | cons i rem ih =>
    obtain ⟨next, eq⟩ := tick_ok h
    obtain ⟨done, last⟩ := ih next
    exact ⟨done, last.trans eq⟩

def run (rev : Graph n) (a : Label n) : Nat → Machine n → Machine n
  | 0, x => x
  | fuel+1, x =>
    match x.work with
    | [] => x
    | t :: tail =>
      run rev a fuel ((rev t).foldl (tick a) {x with work := tail})

theorem finishes {g rev : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    (hr : Inverse g rev) (h : Inv g all a b x []) (fuel : Nat)
    (enough : n ≤ progress x + fuel) :
    Inv g all a b (run rev a fuel x) [] ∧ (run rev a fuel x).work = [] := by
  induction fuel generalizing x with
  | zero =>
    refine ⟨h, ?_⟩
    cases hw : x.work with
    | nil => exact hw
    | cons t tail =>
      have lt := (pop_ok hr h hw).2
      have ub : progress {x with work := tail} ≤ n := by
        unfold progress
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
      omega
  | succ fuel ih =>
    rw [run]
    cases hw : x.work with
    | nil => exact ⟨h, hw⟩
    | cons t tail =>
      obtain ⟨next, lt⟩ := pop_ok hr h hw
      obtain ⟨after, eq⟩ := scan_ok next
      exact ih after (by omega)

theorem checked {g : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    (h : Inv g all a b x []) (empty : x.work = []) :
    checkUntil g all a b x.result x.rank = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · cases hm : x.result i with
    | true => simp
    | false =>
      have goal : b i = false := by
        cases e : b i with
        | false => rfl
        | true => have := h.goals i e; simp [hm] at this
      cases ha : a i with
      | false => simp [goal]
      | true =>
        obtain ⟨pos, eq⟩ := h.counter i hm ha
        rw [List.count_nil, Nat.add_zero] at eq
        have lt : hits g x i < threshold g all i := by omega
        have pop : popped x = x.result := by funext t; simp [popped, empty]
        unfold hits at lt
        rw [pop] at lt
        have bad : ¬ preB g all x.result i = true := by
          intro hp
          cases all with
          | false =>
            have hit : 0 < ((g i).filter x.result).length :=
              List.length_filter_pos_iff.mpr ((preB_spec _ _ _ _).mp hp)
            exact Nat.not_le.mpr lt hit
          | true =>
            have hit := List.length_filter_eq_length_iff.mpr ((preB_spec _ _ _ _).mp hp)
            exact Nat.ne_of_lt lt hit
        simp [goal, bad]
  · cases hm : x.result i with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        preB_spec, decide_eq_true_eq]
      exact (h.justify i hm).2

def solve (g : Graph n) (all : Bool) (a b : Label n) : Machine n :=
  run (reverse g) a n (init g all b)

theorem solve_checked (g : Graph n) (total : Total g) (all : Bool) (a b : Label n) :
    checkUntil g all a b (solve g all a b).result (solve g all a b).rank = true := by
  obtain ⟨h, empty⟩ := finishes (reverse_ok g) (init_ok g total all a b) n (by omega)
  exact checked h empty

theorem solve_correct (g : Graph n) (total : Total g) (all : Bool)
    (a b : Label n) (s : Fin n) :
    (solve g all a b).result s = true ↔
      Until g all (fun t => a t = true) (fun t => b t = true) s :=
  checkUntil_sound _ _ _ _ _ _ (solve_checked g total all a b) s

/-- The checked machine and independent bounded iteration agree. -/
theorem solve_eq_approx (g : Graph n) (total : Total g) (all : Bool)
    (a b : Label n) : (solve g all a b).result = approx g all a b n := by
  funext s
  exact Bool.eq_iff_iff.mpr ((solve_correct g total all a b s).trans
    (approx_spec g all a b s).symm)

section
-- One self-loop stops AU but not EU. Vertex 1 has two parallel edges to
-- the goal, so reaching it requires two decrements in one reverse scan.
private def sample : Graph 3 := fun s =>
  if s == 0 then [0, 1] else if s == 1 then [2, 2] else [2]

private def sampleRun (all : Bool) := solve sample all (fun _ => true) (fun i => i == 2)

example : (List.finRange 3).map (sampleRun true).result = [false, true, true] := by decide
example : (List.finRange 3).map (sampleRun false).result = [true, true, true] := by decide
example : (List.finRange 3).map (sampleRun true).needed = [1, 0, 1] := by decide
example : (List.finRange 3).map (sampleRun false).rank = [2, 1, 0] := by decide
example : (sampleRun true).work = [] := by decide
example : (sampleRun false).work = [] := by decide
end

#print axioms reverse_ok
#print axioms solve_eq_approx
#print axioms tick_ok
#print axioms finishes
#print axioms solve_checked
#print axioms solve_correct
end SanguineCTL.Worklist


namespace SanguineCTL.Worklist
variable {n : Nat}

/-- The order of each reverse row is immaterial. A supplied CSR reverse graph
must preserve multiplicity, not merely set membership. -/
def solveOn (g rev : Graph n) (all : Bool) (a b : Label n) : Machine n :=
  run rev a n (init g all b)

theorem solveOn_finishes (g rev : Graph n) (total : Total g) (inv : Inverse g rev)
    (all : Bool) (a b : Label n) :
    (solveOn g rev all a b).work = [] ∧
      checkUntil g all a b (solveOn g rev all a b).result (solveOn g rev all a b).rank = true := by
  obtain ⟨h, empty⟩ := finishes inv (init_ok g total all a b) n (by omega)
  exact ⟨empty, checked h empty⟩

theorem solveOn_correct (g rev : Graph n) (total : Total g) (inv : Inverse g rev)
    (all : Bool) (a b : Label n) (s : Fin n) :
    (solveOn g rev all a b).result s = true ↔
      Until g all (fun t => a t = true) (fun t => b t = true) s :=
  checkUntil_sound _ _ _ _ _ _ (solveOn_finishes g rev total inv all a b).2 s

theorem solveOn_eq_approx (g rev : Graph n) (total : Total g) (inv : Inverse g rev)
    (all : Bool) (a b : Label n) :
    (solveOn g rev all a b).result = approx g all a b n := by
  funext s
  exact Bool.eq_iff_iff.mpr ((solveOn_correct g rev total inv all a b s).trans
    (approx_spec g all a b s).symm)

#print axioms solveOn_finishes
#print axioms solveOn_correct
#print axioms solveOn_eq_approx
end SanguineCTL.Worklist

namespace SanguineCTL
variable {n : Nat}

/-- The completion used by ctl_reverse: append one synthetic stutter
at every vertex under TLC, or only at dead ends under Terminal. In particular,
a pre-existing real self-loop is retained. -/
def completeGraph (g : Graph n) (tlc : Bool) : Graph n := fun s =>
  if tlc || (g s).isEmpty then g s ++ [s] else g s

theorem completeGraph_total (g : Graph n) (tlc : Bool) : Total (completeGraph g tlc) := by
  intro s
  unfold completeGraph
  split
  · exact ⟨s, by simp⟩
  · rename_i skip
    cases h : g s with
    | nil => simp [h] at skip
    | cons t rest => exact ⟨t, by simp⟩

/-- Reverse-column scatter of ctl_next: all labels start at universal;
a successor whose goal differs from that default flips the predecessor's
label. Multiple flips are idempotent. -/
def reverseNext (rev : Graph n) (all : Bool) (p : Label n) (s : Fin n) : Bool :=
  if all then !(List.finRange n).any (fun t => !p t && (rev t).contains s)
  else (List.finRange n).any (fun t => p t && (rev t).contains s)

theorem reverseNext_spec (g rev : Graph n) (inv : Worklist.Inverse g rev)
    (all : Bool) (p : Label n) (s : Fin n) :
    reverseNext rev all p s = true ↔ Pre g all (fun t => p t = true) s := by
  have revMem (t : Fin n) : (rev t).contains s = true ↔ t ∈ g s := by
    have hh : s ∈ rev t ↔ t ∈ g s := by
      constructor
      · intro hs
        have hp := List.count_pos_iff.mpr hs
        rw [inv t s] at hp
        exact List.count_pos_iff.mp hp
      · intro ht
        have hp := List.count_pos_iff.mpr ht
        rw [← inv t s] at hp
        exact List.count_pos_iff.mp hp
    simpa using hh
  cases all with
  | false =>
    change (List.finRange n).any (fun t => p t && (rev t).contains s) = true ↔
      ∃ t ∈ g s, p t = true
    constructor
    · intro h
      obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
      obtain ⟨mark, edge⟩ := (Bool.and_eq_true _ _).mp ht
      exact ⟨t, (revMem t).mp edge, mark⟩
    · rintro ⟨t, ht, mark⟩
      exact List.any_eq_true.mpr ⟨t, List.mem_finRange t,
        (Bool.and_eq_true _ _).mpr ⟨mark, (revMem t).mpr ht⟩⟩
  | true =>
    change (!(List.finRange n).any (fun t => !p t && (rev t).contains s)) = true ↔
      ∀ t ∈ g s, p t = true
    constructor
    · intro h t ht
      cases mark : p t with
      | true => rfl
      | false =>
        have anyEq : (List.finRange n).any (fun t => !p t && (rev t).contains s) = true :=
          List.any_eq_true.mpr ⟨t, List.mem_finRange t,
            (Bool.and_eq_true _ _).mpr ⟨congrArg Bool.not mark, (revMem t).mpr ht⟩⟩
        rw [anyEq] at h
        exact h
    · intro h
      cases anyEq : (List.finRange n).any (fun t => !p t && (rev t).contains s) with
      | false => rfl
      | true =>
        obtain ⟨t, _, ht⟩ := List.any_eq_true.mp anyEq
        obtain ⟨mark, edge⟩ := (Bool.and_eq_true _ _).mp ht
        have pos := h t ((revMem t).mp edge)
        simp [pos] at mark

theorem reverseNext_eq_preB (g rev : Graph n) (inv : Worklist.Inverse g rev)
    (all : Bool) (p : Label n) : reverseNext rev all p = preB g all p := by
  funext s
  exact Bool.eq_iff_iff.mpr ((reverseNext_spec g rev inv all p s).trans (preB_spec g all p s).symm)

/-- The recursive expression-tree view of the postorder Blood CTL table.
EF/AF use true as the until guard. EG/AG dualize the goal and result and
switch the universal flag, exactly as ctl_until(..., dual=true) does. -/
def queueEval (g rev : Graph n) : Formula n → Label n
  | .atom v => v
  | .neg a => fun s => !(queueEval g rev a s)
  | .conj a b => fun s => queueEval g rev a s && queueEval g rev b s
  | .disj a b => fun s => queueEval g rev a s || queueEval g rev b s
  | .next all a => reverseNext rev all (queueEval g rev a)
  | .until all a b => (Worklist.solveOn g rev all (queueEval g rev a) (queueEval g rev b)).result
  | .globally all a =>
    let bad := (Worklist.solveOn g rev (!all) (fun _ => true) (fun t => !(queueEval g rev a t))).result
    fun s => !(bad s)

theorem queueEval_eq_eval (g rev : Graph n) (total : Total g) (inv : Worklist.Inverse g rev)
    (f : Formula n) : queueEval g rev f = eval g f := by
  induction f with
  | atom v => rfl
  | neg a ih =>
    funext s
    simp only [queueEval, eval, tab_eq, ih]
  | conj a b ha hb =>
    funext s
    simp only [queueEval, eval, tab_eq, ha, hb]
  | disj a b ha hb =>
    funext s
    simp only [queueEval, eval, tab_eq, ha, hb]
  | next all a ih =>
    funext s
    simp only [queueEval, eval, tab_eq, ih, reverseNext_eq_preB g rev inv]
  | «until» all a b ha hb =>
    simp only [queueEval, eval, ha, hb, Worklist.solveOn_eq_approx g rev total inv]
  | globally all a ih =>
    funext s
    simp only [queueEval, eval, tab_eq, ih, Worklist.solveOn_eq_approx g rev total inv]

theorem queueEval_spec (g rev : Graph n) (total : Total g) (inv : Worklist.Inverse g rev)
    (f : Formula n) (s : Fin n) : queueEval g rev f s = true ↔ Holds g f s := by
  rw [queueEval_eq_eval g rev total inv]
  exact eval_spec g f s

/-- Root aggregation, conditional on completeness of the supplied graph and
on the formula and atom rows representing the concrete request. -/
theorem verifyRoots_spec (g rev : Graph n) (total : Total g) (inv : Worklist.Inverse g rev)
    (f : Formula n) (roots : List (Fin n)) :
    roots.all (queueEval g rev f) = true ↔ ∀ s ∈ roots, Holds g f s := by
  simp only [List.all_eq_true, queueEval_spec g rev total inv]

theorem completedQueue_spec (g : Graph n) (tlc : Bool) (f : Formula n) (s : Fin n) :
    queueEval (completeGraph g tlc) (Worklist.reverse (completeGraph g tlc)) f s = true ↔
      Holds (completeGraph g tlc) f s :=
  queueEval_spec _ _ (completeGraph_total g tlc) (Worklist.reverse_ok _) f s

example : completeGraph (fun _ : Fin 1 => [0]) true 0 = [0,0] := by decide
example : completeGraph (fun _ : Fin 1 => [0]) false 0 = [0] := by decide
example : completeGraph (fun _ : Fin 1 => []) false 0 = [0] := by decide

#print axioms completeGraph_total
#print axioms reverseNext_spec
#print axioms queueEval_eq_eval
#print axioms queueEval_spec
#print axioms verifyRoots_spec
#print axioms completedQueue_spec

end SanguineCTL

