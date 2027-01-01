import Fair

/-!
An incremental proof of the fair-cycle search, building on the checked CSR
and witness contracts in Fair.lean. This file proves the infinite-run
support and pruning kernel and connects it to a *conditional* frozen SCC
partition. It does not yet prove that the source's iterative Kosaraju
traversal or raw-array decoder produces those contracts.
-/
namespace SanguineFairSearch
open SanguineFair

def Recurring (run : Nat → Nat) (x : Nat) : Prop :=
  InfOften (fun i => run i = x)

theorem nonrec_cutoff (run : Nat → Nat) (x : Nat)
    (h : ¬ Recurring run x) : ∃ n, ∀ i, n ≤ i → run i ≠ x := by
  classical
  unfold Recurring InfOften at h
  obtain ⟨n,hn⟩ := Classical.not_forall.mp h
  exact ⟨n,fun i hi eq => hn ⟨i,hi,eq⟩⟩

/-- Finite support stabilizes: every value below the finite bound observed
after one common cutoff occurs infinitely often. No periodicity assumed. -/
theorem finite_cutoff (run : Nat → Nat) (m : Nat) :
    ∃ n, ∀ i, n ≤ i → run i < m → Recurring run (run i) := by
  classical
  induction m with
  | zero =>
    exact ⟨0,fun i _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases rec : Recurring run m
    · refine ⟨n,?_⟩
      intro i hi h
      by_cases lt : run i < m
      · exact hn i hi lt
      · have eq : run i = m := by omega
        rw [eq]
        exact rec
    · obtain ⟨k,hk⟩ := nonrec_cutoff run m rec
      refine ⟨max n k,?_⟩
      intro i hi h
      have hin : n ≤ i := Nat.le_trans (Nat.le_max_left _ _) hi
      have hik : k ≤ i := Nat.le_trans (Nat.le_max_right _ _) hi
      have neq := hk i hik
      exact hn i hin (by omega)

/-- Recurring row hits are equivalent to some recurring edge hitting that
row, for any infinite stream on a finite edge domain. -/
theorem row_recurrence (run : Nat → Nat) (m : Nat)
    (bound : ∀ i, run i < m) (r : Row) :
    InfOften (fun i => r (run i) = true) ↔
      ∃ x, Recurring run x ∧ r x = true := by
  constructor
  · intro inf
    obtain ⟨n,hn⟩ := finite_cutoff run m
    obtain ⟨i,hi,hr⟩ := inf n
    exact ⟨run i,hn i hi (bound i),hr⟩
  · intro ⟨x,hx,hr⟩ n
    obtain ⟨i,hi,eq⟩ := hx n
    exact ⟨i,hi,by rw [eq]; exact hr⟩

/-- Caller encoding of weak fairness, on arbitrary infinite streams. -/
theorem weak_row_stream (run : Nat → Nat) (enabled taken : Row) :
    InfOften (fun i => weakRow enabled taken (run i) = true) ↔
      ((∃ n, ∀ i, n ≤ i → enabled (run i) = true) →
        InfOften (fun i => taken (run i) = true)) := by
  classical
  constructor
  · intro h ⟨n,hn⟩ k
    obtain ⟨i,hi,hr⟩ := h (max n k)
    have nin : n ≤ i := Nat.le_trans (Nat.le_max_left _ _) hi
    have kin : k ≤ i := Nat.le_trans (Nat.le_max_right _ _) hi
    refine ⟨i,kin,?_⟩
    simpa [weakRow,hn i nin] using hr
  · intro h k
    by_cases continuous : ∃ n, ∀ i, n ≤ i → enabled (run i) = true
    · obtain ⟨i,hi,ht⟩ := h continuous k
      exact ⟨i,hi,by simp [weakRow,ht]⟩
    · apply Classical.byContradiction
      intro no
      apply continuous
      refine ⟨k,?_⟩
      intro i hi
      cases he : enabled (run i) with
      | true => rfl
      | false => exact False.elim (no ⟨i,hi,by simp [weakRow,he]⟩)

structure Run (g : CSR) where
  vertex : Nat → Nat
  edge : Nat → Nat
  root : vertex 0 < g.roots
  legal : ∀ i, Legal g (vertex i) (edge i)
  advance : ∀ i, g.targets (edge i) = vertex (i+1)

def AcceptRun {g : CSR} (r : Run g) (required : List Row)
    (pairs : List (Row × Row)) : Prop :=
  (∀ row ∈ required, InfOften (fun i => row (r.edge i) = true)) ∧
  (∀ pair ∈ pairs, InfOften (fun i => pair.1 (r.edge i) = true) →
    InfOften (fun i => pair.2 (r.edge i) = true))

def Segment (edge : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n+1 => edge i :: Segment edge (i+1) n

theorem segment_walk {g : CSR} (r : Run g) (i n : Nat) :
    Walk g (r.vertex i) (Segment r.edge i n) (r.vertex (i+n)) := by
  induction n generalizing i with
  | zero => simp [Segment,Walk]
  | succ n ih =>
    change Legal g (r.vertex i) (r.edge i) ∧
      Walk g (g.targets (r.edge i)) (Segment r.edge (i+1) n)
        (r.vertex (i+(n+1)))
    refine ⟨r.legal i,?_⟩
    rw [r.advance i, show i+(n+1) = i+1+n by omega]
    exact ih (i+1)

theorem segment_kept (edge : Nat → Nat) (keep : Row) (i n : Nat)
    (h : ∀ j, i ≤ j → keep (edge j) = true) :
    ∀ x ∈ Segment edge i n, keep x = true := by
  induction n generalizing i with
  | zero => simp [Segment]
  | succ n ih =>
    intro x hx
    change x ∈ edge i :: Segment edge (i+1) n at hx
    rcases List.mem_cons.mp hx with eq | mem
    · rw [eq]
      exact h i (Nat.le_refl _)
    · exact ih (i+1) (fun j hj => h j (by omega)) x mem

def KeepReach (g : CSR) (keep : Row) (u v : Nat) : Prop :=
  ∃ xs, Walk g u xs v ∧ ∀ e ∈ xs, keep e = true

def SameSCC (g : CSR) (keep : Row) (u v : Nat) : Prop :=
  KeepReach g keep u v ∧ KeepReach g keep v u

def RootReach (g : CSR) (v : Nat) : Prop :=
  ∃ u, u < g.roots ∧ ∃ xs, Walk g u xs v

theorem run_reachable {g : CSR} (r : Run g) (i : Nat) :
    RootReach g (r.vertex i) := by
  refine ⟨r.vertex 0,r.root,Segment r.edge 0 i,?_⟩
  simpa using segment_walk r 0 i

theorem run_kept_reaches {g : CSR} (r : Run g) (keep : Row) (i j : Nat)
    (ij : i ≤ j) (h : ∀ k, i ≤ k → keep (r.edge k) = true) :
    KeepReach g keep (r.vertex i) (r.vertex j) := by
  refine ⟨Segment r.edge i (j-i),?_,segment_kept r.edge keep i (j-i) h⟩
  have hw := segment_walk r i (j-i)
  rw [show i+(j-i) = j by omega] at hw
  exact hw

/-- If all recurrent edges survive, an arbitrary infinite path eventually
stays in one SCC of the frozen round-entry mask. -/
theorem recurring_scc {g : CSR} (r : Run g) (keep : Row)
    (preserved : ∀ e, Recurring r.edge e → keep e = true) :
    ∃ n, ∀ i, n ≤ i → SameSCC g keep (r.vertex n) (r.vertex i) := by
  obtain ⟨a,ha⟩ := finite_cutoff r.edge g.edges
  obtain ⟨b,hb⟩ := finite_cutoff r.vertex g.vertices
  let n := max a b
  have an : a ≤ n := Nat.le_max_left _ _
  have bn : b ≤ n := Nat.le_max_right _ _
  have kept : ∀ i, n ≤ i → keep (r.edge i) = true := by
    intro i hi
    exact preserved _ (ha i (Nat.le_trans an hi) (r.legal i).2.1)
  have nv : Recurring r.vertex (r.vertex n) :=
    hb n bn (r.legal n).1
  refine ⟨n,?_⟩
  intro i hi
  refine ⟨run_kept_reaches r keep n i hi kept,?_⟩
  obtain ⟨j,hj,eq⟩ := nv i
  have reach := run_kept_reaches r keep i j hj (fun k hk => kept k (Nat.le_trans hi hk))
  rw [eq] at reach
  exact reach

private theorem offset_mono (g : CSR) (h : Shape g) (s k : Nat)
    (bound : s+k ≤ g.vertices) : g.offsets s ≤ g.offsets (s+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact Nat.le_trans (ih (by omega)) (h.2.2.2.1 (s+k) (by omega))

theorem unique_src (g : CSR) (h : Shape g) {u v e : Nat}
    (hu : Legal g u e) (hv : Legal g v e) : u = v := by
  by_cases lt : u < v
  · have mono := offset_mono g h (u+1) (v-(u+1)) (by have := hv.1; omega)
    rw [show u+1+(v-(u+1)) = v by omega] at mono
    have eu := hu.2.2.2
    have ev := hv.2.2.1
    omega
  · by_cases gt : v < u
    · have mono := offset_mono g h (v+1) (u-(v+1)) (by have := hu.1; omega)
      rw [show v+1+(u-(v+1)) = u by omega] at mono
      have ev := hv.2.2.2
      have eu := hu.2.2.1
      omega
    · omega

/-- Label exactness at the round-entry mask, NOT at the potentially pruned
live mask. This is the contract still to be proved of concrete Kosaraju. -/
structure FrozenPartition (g : CSR) (entry : Row) where
  label : Nat → Nat
  exact : ∀ u v, RootReach g u → RootReach g v →
    (label u = label v ↔ SameSCC g entry u v)

def Internal (g : CSR) (keep : Row) (label : Nat → Nat) (c e : Nat) : Prop :=
  ∃ u, RootReach g u ∧ Legal g u e ∧ keep e = true ∧
    label u = c ∧ label (g.targets e) = c

/-- All recurrent edges are internal to one frozen SCC. -/
theorem support_component {g : CSR} (r : Run g) (entry : Row)
    (p : FrozenPartition g entry) (preserved : ∀ e, Recurring r.edge e → entry e = true) :
    ∃ c, ∀ e, Recurring r.edge e → Internal g entry p.label c e := by
  obtain ⟨n,hn⟩ := recurring_scc r entry preserved
  refine ⟨p.label (r.vertex n),?_⟩
  intro e rec
  obtain ⟨i,hi,eq⟩ := rec n
  have li := (p.exact _ _ (run_reachable r n) (run_reachable r i)).mpr (hn i hi)
  have lj := (p.exact _ _ (run_reachable r n) (run_reachable r (i+1))).mpr
    (hn (i+1) (by omega))
  refine ⟨r.vertex i,run_reachable r i,?_,preserved e rec,li.symm,?_⟩
  · rw [← eq]
    exact r.legal i
  · rw [← eq,r.advance i]
    exact lj.symm

theorem internal_disjoint (g : CSR) (shape : Shape g) (keep : Row)
    (label : Nat → Nat) {a b e : Nat}
    (ha : Internal g keep label a e) (hb : Internal g keep label b e) : a = b := by
  obtain ⟨u,_,hu,_,la,_⟩ := ha
  obtain ⟨v,_,hv,_,lb,_⟩ := hb
  rw [unique_src g shape hu hv] at la
  exact la.symm.trans lb

def prune (keep : Row) (inside : List Nat) (trigger : Row) : Row :=
  fun e => keep e && !(inside.contains e && trigger e)

theorem prune_subset (keep : Row) (inside : List Nat) (trigger : Row) (e : Nat)
    (h : prune keep inside trigger e = true) : keep e = true := by
  change (keep e && !(inside.contains e && trigger e)) = true at h
  rw [Bool.and_eq_true] at h
  exact h.1

/-- One source-style deletion over the captured inside list preserves all
recurrent edges. The previously chosen mask may already have had unrelated
edges deleted; absence of a response is checked in the frozen list. -/
theorem prune_preserves {g : CSR} (shape : Shape g) (r : Run g)
    (entry live : Row) (p : FrozenPartition g entry) (c : Nat) (inside : List Nat)
    (captured : ∀ e, e ∈ inside ↔ Internal g entry p.label c e)
    (hentry : ∀ e, Recurring r.edge e → entry e = true)
    (hlive : ∀ e, Recurring r.edge e → live e = true)
    (trigger response : Row)
    (fair : InfOften (fun i => trigger (r.edge i) = true) →
      InfOften (fun i => response (r.edge i) = true))
    (absent : ∀ e ∈ inside, response e = false) :
    ∀ e, Recurring r.edge e → prune live inside trigger e = true := by
  obtain ⟨d,hd⟩ := support_component r entry p hentry
  intro e he
  have hl := hlive e he
  unfold prune
  by_cases hit : e ∈ inside
  · have eq := internal_disjoint g shape entry p.label
      ((captured e).mp hit) (hd e he)
    have ht : trigger e = false := by
      cases ht' : trigger e with
      | false => rfl
      | true =>
        have tr := (row_recurrence r.edge g.edges (fun i => (r.legal i).2.1) trigger).mpr
          ⟨e,he,ht'⟩
        obtain ⟨x,hx,hr⟩ := (row_recurrence r.edge g.edges
          (fun i => (r.legal i).2.1) response).mp (fair tr)
        have ix : x ∈ inside := (captured x).mpr (by rw [eq]; exact hd x hx)
        simp [absent x ix] at hr
    simp [hl,ht]
  · simp [hl,hit]

/-- Counting retained in-range edges for the strict descent measure. -/
def KeepCount (keep : Row) : Nat → Nat
  | 0 => 0
  | n+1 => KeepCount keep n + (if keep n then 1 else 0)

theorem count_mono (a b : Row) (n : Nat)
    (sub : ∀ e, e < n → a e = true → b e = true) :
    KeepCount a n ≤ KeepCount b n := by
  induction n with
  | zero => simp [KeepCount]
  | succ n ih =>
    have prev := ih (fun e he => sub e (by omega))
    have this := sub n (by omega)
    cases ha : a n <;> cases hb : b n <;> simp [KeepCount,ha,hb] at * <;> omega

theorem count_strict (a b : Row) (n : Nat)
    (sub : ∀ e, e < n → a e = true → b e = true)
    (removed : ∃ e, e < n ∧ a e = false ∧ b e = true) :
    KeepCount a n < KeepCount b n := by
  induction n with
  | zero => obtain ⟨e,he,_,_⟩ := removed; omega
  | succ n ih =>
    obtain ⟨e,he,ha,hb⟩ := removed
    have sub' : ∀ e, e < n → a e = true → b e = true :=
      fun x hx => sub x (by omega)
    by_cases eq : e = n
    · subst e
      have prev := count_mono a b n sub'
      simp [KeepCount,ha,hb]
      omega
    · have lt : e < n := by omega
      have prev := ih sub' ⟨e,lt,ha,hb⟩
      have this := sub n (by omega)
      cases haa : a n <;> cases hbb : b n <;> simp [KeepCount,haa,hbb] at * <;> omega

theorem prune_strict (keep : Row) (inside : List Nat) (trigger : Row) (m e : Nat)
    (bound : e < m) (he : e ∈ inside) (hk : keep e = true) (ht : trigger e = true) :
    KeepCount (prune keep inside trigger) m < KeepCount keep m := by
  apply count_strict _ _ _
    (fun x _ h => prune_subset keep inside trigger x h)
  exact ⟨e,bound,by simp [prune,he,hk,ht],hk⟩

#print axioms finite_cutoff
#print axioms row_recurrence
#print axioms weak_row_stream
#print axioms segment_walk
#print axioms recurring_scc
#print axioms unique_src
#print axioms support_component
#print axioms internal_disjoint
#print axioms prune_preserves
#print axioms prune_strict
end SanguineFairSearch
