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
    exact ⟨i,hi,by change r (run i) = true; rw [eq]; exact hr⟩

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

/-- The source scans the captured inside list, not the live mask. Edge
membership is enough to determine each of its three component decisions. -/
inductive Decision where
  | skip | cut | accept
  deriving DecidableEq

def badPair (inside : List Nat) (p : Row × Row) : Bool :=
  inside.any p.1 && !(inside.any p.2)

def classify (inside : List Nat) (required : List Row)
    (pairs : List (Row × Row)) : Decision :=
  if inside.isEmpty then .skip
  else if !(required.all fun row => inside.any row) then .skip
  else if pairs.any (badPair inside) then .cut else .accept

/-- Exact acceptance classification. Nonempty internal edges are needed
for a recurrent walk even when every obligation list is empty. -/
theorem classify_accept (inside : List Nat) (required : List Row)
    (pairs : List (Row × Row)) :
    classify inside required pairs = .accept ↔
      inside ≠ [] ∧ Accepted inside required pairs := by
  unfold classify Accepted
  cases hi : inside.isEmpty with
  | true =>
    have eq : inside = [] := List.isEmpty_iff.mp hi
    subst inside
    simp
  | false =>
    have ne : inside ≠ [] := by
      intro eq
      simp [eq] at hi
    cases hr : required.all (fun row => inside.any row) with
    | false =>
      have no : ¬ ∀ row ∈ required, Hit inside row := by
        intro h
        have all : required.all (fun row => inside.any row) = true :=
          List.all_eq_true.mpr (fun row hm => (hit_iff inside row).mpr (h row hm))
        rw [hr] at all
        cases all
      constructor
      · intro hh; simp at hh
      · intro hh; exact False.elim (no hh.2.1)
    | true =>
      have yes : ∀ row ∈ required, Hit inside row :=
        fun row hm => (hit_iff inside row).mp (List.all_eq_true.mp hr row hm)
      have pairsCorrect : pairs.any (badPair inside) = false ↔
          ∀ pair ∈ pairs, Hit inside pair.1 → Hit inside pair.2 := by
        rw [List.any_eq_false]
        constructor
        · intro h pair hp hit
          have hp' := h pair hp
          unfold badPair at hp'
          have trigger := (hit_iff inside pair.1).mpr hit
          rw [trigger] at hp'
          have response : inside.any pair.2 = true := by
            cases hh : inside.any pair.2
            · simp [hh] at hp'
            · rfl
          exact (hit_iff inside pair.2).mp response
        · intro h pair hp
          unfold badPair
          cases ht : inside.any pair.1 with
          | false => simp
          | true =>
            have response := (hit_iff inside pair.2).mpr
              (h pair hp ((hit_iff inside pair.1).mp ht))
            simp [response]
      cases hb : pairs.any (badPair inside) with
      | false =>
        have ok := pairsCorrect.mp hb
        exact ⟨fun _ => ⟨ne,yes,ok⟩,fun _ => rfl⟩
      | true =>
        have no : ¬ ∀ pair ∈ pairs, Hit inside pair.1 → Hit inside pair.2 := by
          intro h
          have contra := pairsCorrect.mpr h
          rw [hb] at contra
          cases contra
        constructor
        · intro hh; simp at hh
        · intro hh; exact False.elim (no hh.2.2)

/-- A component containing the recurrent support of a fair run cannot be
skipped for an empty inside list or failing required row. It may be cut
if nonrecurrent triggering edges remain; that distinction is crucial. -/
theorem support_not_skipped {g : CSR} (r : Run g) (required : List Row)
    (pairs : List (Row × Row)) (fair : AcceptRun r required pairs)
    (inside : List Nat) (support : ∀ e, Recurring r.edge e → e ∈ inside) :
    classify inside required pairs ≠ .skip := by
  obtain ⟨n,hn⟩ := finite_cutoff r.edge g.edges
  have hit := support _ (hn n (Nat.le_refl _) (r.legal n).2.1)
  have nonempty : inside.isEmpty = false := by
    cases inside with
    | nil => simp at hit
    | cons x xs => rfl
  have all : required.all (fun row => inside.any row) = true := by
    apply List.all_eq_true.mpr
    intro row hm
    obtain ⟨e,he,hr⟩ := (row_recurrence r.edge g.edges
      (fun i => (r.legal i).2.1) row).mp (fair.1 row hm)
    exact (hit_iff inside row).mpr ⟨e,support e he,hr⟩
  cases hb : pairs.any (badPair inside) <;> simp [classify,nonempty,all,hb]

/-- Prune every trigger whose response is absent from the *captured* list,
in pair order. This is the mask update in the source inner Streett loop. -/
def prunePairs (inside : List Nat) : Row → List (Row × Row) → Row
  | live, [] => live
  | live, p :: ps =>
    prunePairs inside (if badPair inside p then prune live inside p.1 else live) ps

theorem prunePairs_subset (inside : List Nat) (pairs : List (Row × Row))
    (live : Row) (e : Nat) (h : prunePairs inside live pairs e = true) :
    live e = true := by
  induction pairs generalizing live with
  | nil => exact h
  | cons p ps ih =>
    have step := ih (if badPair inside p then prune live inside p.1 else live) h
    cases hb : badPair inside p with
    | false => simpa [hb] using step
    | true => exact prune_subset live inside p.1 e (by simpa [hb] using step)

/-- The per-component scan preserves each recurrent edge even if earlier
pairs already pruned others. Keep the entry mask and captured list frozen. -/
theorem prunePairs_preserves {g : CSR} (shape : Shape g) (r : Run g)
    (entry live : Row) (p : FrozenPartition g entry) (c : Nat) (inside : List Nat)
    (captured : ∀ e, e ∈ inside ↔ Internal g entry p.label c e)
    (hentry : ∀ e, Recurring r.edge e → entry e = true)
    (hlive : ∀ e, Recurring r.edge e → live e = true)
    (pairs : List (Row × Row))
    (fair : ∀ q ∈ pairs, InfOften (fun i => q.1 (r.edge i) = true) →
      InfOften (fun i => q.2 (r.edge i) = true)) :
    ∀ e, Recurring r.edge e → prunePairs inside live pairs e = true := by
  induction pairs generalizing live with
  | nil => exact hlive
  | cons q qs ih =>
    have rest : ∀ t ∈ qs, InfOften (fun i => t.1 (r.edge i) = true) →
        InfOften (fun i => t.2 (r.edge i) = true) :=
      fun t ht => fair t (List.mem_cons.mpr (Or.inr ht))
    have first : ∀ e, Recurring r.edge e →
        (if badPair inside q then prune live inside q.1 else live) e = true := by
      intro e he
      cases hq : badPair inside q with
      | false => simpa [hq] using hlive e he
      | true =>
        have no : inside.any q.2 = false := by
          unfold badPair at hq
          rw [Bool.and_eq_true] at hq
          cases hr : inside.any q.2
          · rfl
          · simp [hr] at hq
        have absent : ∀ x ∈ inside, q.2 x = false := by
          rw [List.any_eq_false] at no
          intro x hx
          have nn := no x hx
          cases hh : q.2 x
          · rfl
          · exact False.elim (nn hh)
        have result := prune_preserves shape r entry live p c inside captured
          hentry hlive q.1 q.2 (fair q (by simp)) absent e he
        simpa [hq] using result
    exact ih (if badPair inside q then prune live inside q.1 else live)
      first rest

/-- In an untouched component, the first reported cut really removes
a retained edge. Later pairs may remove the same edge again; counting
strict decrease only once handles the source's stale inside list. -/
theorem prunePairs_strict (inside : List Nat) (pairs : List (Row × Row))
    (live : Row) (m : Nat)
    (untouched : ∀ e ∈ inside, e < m ∧ live e = true)
    (cut : ∃ q ∈ pairs, badPair inside q = true) :
    KeepCount (prunePairs inside live pairs) m < KeepCount live m := by
  induction pairs generalizing live with
  | nil =>
    obtain ⟨q,hq,_⟩ := cut
    exact False.elim (List.not_mem_nil hq)
  | cons q qs ih =>
    cases hq : badPair inside q with
    | false =>
      obtain ⟨p,hp,hbad⟩ := cut
      have rest : p ∈ qs := by
        rcases List.mem_cons.mp hp with eq | mem
        · rw [eq,hq] at hbad
          cases hbad
        · exact mem
      have result := ih live untouched ⟨p,rest,hbad⟩
      simpa [prunePairs,hq] using result
    | true =>
      have active : inside.any q.1 = true := by
        unfold badPair at hq
        rw [Bool.and_eq_true] at hq
        exact hq.1
      obtain ⟨e,he,ht⟩ := (hit_iff inside q.1).mp active
      have strict := prune_strict live inside q.1 m e (untouched e he).1 he
        (untouched e he).2 ht
      have mono := count_mono
        (prunePairs inside (prune live inside q.1) qs) (prune live inside q.1) m
        (fun x _ hx => prunePairs_subset inside qs (prune live inside q.1) x hx)
      have result := Nat.lt_of_le_of_lt mono strict
      simpa [prunePairs,hq] using result

/-- Conditional stable-negative theorem: if the actual SCC enumeration
supplies complete internal rows and every component is skipped, no fair
path whose support was preserved can exist. The outer search proof must
discharge these hypotheses from its actual stable, nonaccepting branch. -/
theorem stable_negative {g : CSR} (entry : Row) (p : FrozenPartition g entry)
    (rows : Nat → List Nat)
    (captured : ∀ c e, e ∈ rows c ↔ Internal g entry p.label c e)
    (required : List Row) (pairs : List (Row × Row))
    (allSkipped : ∀ c, classify (rows c) required pairs = .skip)
    (r : Run g) (preserved : ∀ e, Recurring r.edge e → entry e = true) :
    ¬ AcceptRun r required pairs := by
  intro fair
  obtain ⟨c,hc⟩ := support_component r entry p preserved
  have mem : ∀ e, Recurring r.edge e → e ∈ rows c :=
    fun e he => (captured c e).mpr (hc e he)
  exact support_not_skipped r required pairs fair (rows c) mem (allSkipped c)

/-- Raw lengths and shape guard, before array access in Blood fair_shape.
Partial lookups are total in the Lean model but only used semantically after
the source's shape/header checks. -/
structure Raw where
  roots : Nat
  offsets : List Nat
  targets : List Nat
  required : List (List Bool)
  enabled : List (List Bool)
  taken : List (List Bool)

def Raw.decode (r : Raw) : CSR :=
  ⟨r.offsets.length-1,r.targets.length,r.roots,
    fun i => (r.offsets[i]?).getD 0,fun e => (r.targets[e]?).getD 0⟩

def Raw.requiredRows (r : Raw) : List Row :=
  r.required.map (fun row e => (row[e]?).getD false)

def Raw.streettPairs (r : Raw) : List (Row × Row) :=
  (r.enabled.zip r.taken).map (fun pair =>
    (fun e => (pair.1[e]?).getD false,fun e => (pair.2[e]?).getD false))

def boundedAll (n : Nat) (p : Nat → Bool) : Bool :=
  (List.range n).all p

theorem boundedAll_correct (n : Nat) (p : Nat → Bool) :
    boundedAll n p = true ↔ ∀ i, i < n → p i = true := by
  simp [boundedAll,List.all_eq_true]

def rawShape (r : Raw) : Bool :=
  let n := r.offsets.length-1
  let m := r.targets.length
  decide (r.offsets.length ≠ 0) &&
  decide (r.roots < r.offsets.length) &&
  decide ((r.offsets[0]?).getD 0 = 0) &&
  decide ((r.offsets[n]?).getD 0 = m) &&
  decide (r.enabled.length = r.taken.length) &&
  boundedAll n (fun i => decide ((r.offsets[i]?).getD 0 ≤ (r.offsets[i+1]?).getD 0)) &&
  r.targets.all (fun v => decide (v < n)) &&
  r.required.all (fun a => decide (a.length = m)) &&
  r.enabled.all (fun a => decide (a.length = m)) &&
  r.taken.all (fun a => decide (a.length = m))

def RawWellFormed (r : Raw) : Prop :=
  r.offsets.length ≠ 0 ∧ r.roots < r.offsets.length ∧
  (r.offsets[0]?).getD 0 = 0 ∧
  (r.offsets[r.offsets.length-1]?).getD 0 = r.targets.length ∧
  r.enabled.length = r.taken.length ∧
  (∀ i, i < r.offsets.length-1 →
    (r.offsets[i]?).getD 0 ≤ (r.offsets[i+1]?).getD 0) ∧
  (∀ v ∈ r.targets, v < r.offsets.length-1) ∧
  (∀ row ∈ r.required, row.length = r.targets.length) ∧
  (∀ row ∈ r.enabled, row.length = r.targets.length) ∧
  (∀ row ∈ r.taken, row.length = r.targets.length)

theorem raw_shape_correct (r : Raw) :
    rawShape r = true ↔ RawWellFormed r := by
  simp only [rawShape, RawWellFormed, Bool.and_eq_true, decide_eq_true_eq,
    boundedAll_correct, List.all_eq_true, and_assoc]

theorem getD_mem (xs : List Nat) (i : Nat) (h : i < xs.length) :
    (xs[i]?).getD 0 ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hm := ih i (by simpa using h)
      exact List.mem_cons.mpr (Or.inr hm)

/-- Header shape derives the mathematical CSR precondition rather than
requiring arbitrary shape correctness from the caller. -/
theorem raw_decode_shape (r : Raw) (h : RawWellFormed r) : Shape r.decode := by
  obtain ⟨nonempty,root,head,last,_,mono,targets,_,_,_⟩ := h
  refine ⟨?_,head,last,mono,?_⟩
  · change r.roots ≤ r.offsets.length-1
    omega
  · intro e he
    change e < r.targets.length at he
    change (r.targets[e]?).getD 0 < r.offsets.length-1
    exact targets _ (getD_mem r.targets e he)

def replayRaw (r : Raw) (w : Witness) : Bool :=
  if rawShape r then replay r.decode w r.requiredRows r.streettPairs else false

theorem replayRaw_correct (r : Raw) (w : Witness) :
    replayRaw r w = true ↔ RawWellFormed r ∧
      ReplaySpec r.decode w r.requiredRows r.streettPairs := by
  unfold replayRaw
  cases h : rawShape r
  · have no : ¬ RawWellFormed r := by
      intro hw
      have eq := (raw_shape_correct r).mpr hw
      rw [h] at eq
      cases eq
    simp [no]
  · have hw := (raw_shape_correct r).mp h
    simp [hw,replay_correct]

/- Pinned Stateright-TL 5b822db061c6e71be3a18e3ead3182fae04a688b.
   verification/lean/Proofs/Components.lean Gr.Reach.trans and done_reach
   motivate closure below, instantiated with retained CSR edge IDs.
   Replay.lean Walk.append and follow_loop_spec use vector words, while
   the witness here follows the raw CSR indices of core/fair.blood.
   Accept.lean judge_spec and Persistent.safe track recurrent support.
   certification/Streett.lean eliminate and Acceptance.lean noAccept use
   rankings. Here prunePairs_preserves and stable_negative instead reason
   about the exact frozen internal edges and sequential mask deletions. -/

theorem keep_trans {g : CSR} {keep : Row} {u v w : Nat}
    (a : KeepReach g keep u v) (b : KeepReach g keep v w) :
    KeepReach g keep u w := by
  obtain ⟨xs,hx,kx⟩ := a
  obtain ⟨ys,hy,ky⟩ := b
  refine ⟨xs ++ ys,walk_append g xs ys u v w hx hy,?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (kx e) (ky e)

theorem root_step {g : CSR} {u e : Nat} (hu : RootReach g u)
    (he : Legal g u e) : RootReach g (g.targets e) := by
  obtain ⟨r,hr,xs,hx⟩ := hu
  exact ⟨r,hr,xs ++ [e],walk_append g xs [e] r u _ hx ⟨he,rfl⟩⟩

theorem keep_step {g : CSR} {keep : Row} {u e : Nat} (he : Legal g u e)
    (hk : keep e = true) : KeepReach g keep u (g.targets e) :=
  ⟨[e],⟨he,rfl⟩,by simpa using hk⟩

/-- Every retained path between equally labelled vertices stays internal.
A return path from the destination closes every intermediate prefix. -/
theorem path_inside {g : CSR} {keep : Row} (p : FrozenPartition g keep)
    {u v c : Nat} (hu : RootReach g u) (hv : RootReach g v)
    (lu : p.label u = c) (lv : p.label v = c) (xs : List Nat)
    (walk : Walk g u xs v) (kept : ∀ e ∈ xs, keep e = true) :
    ∀ e ∈ xs, Internal g keep p.label c e := by
  induction xs generalizing u with
  | nil => simp
  | cons e es ih =>
    change Legal g u e ∧ Walk g (g.targets e) es v at walk
    have ht := root_step hu walk.1
    have hk := kept e (by simp)
    have tail : ∀ f ∈ es, keep f = true :=
      fun f hf => kept f (List.mem_cons.mpr (.inr hf))
    have back := ((p.exact u v hu hv).mp (lu.trans lv.symm)).2
    have eq := (p.exact u (g.targets e) hu ht).mpr
      ⟨keep_step walk.1 hk,keep_trans ⟨es,walk.2,tail⟩ back⟩
    have lt := eq.symm.trans lu
    intro f hf
    rcases List.mem_cons.mp hf with h | h
    · subst f
      exact ⟨u,hu,walk.1,hk,lu,lt⟩
    · exact ih ht lt walk.2 tail f h

/-- The reverse-index source contract needs only reachable rows. -/
def SourceIndex (g : CSR) (src : Nat → Nat) : Prop :=
  ∀ u e, RootReach g u → Legal g u e → src e = u

def frozenComponent {g : CSR} {keep : Row} (p : FrozenPartition g keep)
    (c : Nat) (inside : List Nat) (src : Nat → Nat) (index : SourceIndex g src)
    (captured : ∀ e, e ∈ inside ↔ Internal g keep p.label c e) : Component g where
  member u := RootReach g u ∧ p.label u = c
  inside := inside
  src := src
  edgeSound := by
    intro e he
    obtain ⟨u,hu,leg,_,lu,lt⟩ := (captured e).mp he
    rw [index u e hu leg]
    exact ⟨⟨hu,lu⟩,⟨root_step hu leg,lt⟩,leg⟩
  link := by
    intro u v hu hv
    have same := (p.exact u v hu.1 hv.1).mp (hu.2.trans hv.2.symm)
    obtain ⟨xs,hx,hk⟩ := same.1
    refine ⟨xs,hx,?_⟩
    exact fun e he => (captured e).mpr (path_inside p hu.1 hv.1 hu.2 hv.2 xs hx hk e he)

/-- A positively classified component has a replayable witness. Visiting
all internal edges suffices for existence, independently of the smaller
subset the implementation chooses. -/
theorem accepted_component_witness {g : CSR} {keep : Row} (p : FrozenPartition g keep)
    (c : Nat) (inside : List Nat) (src : Nat → Nat) (index : SourceIndex g src)
    (captured : ∀ e, e ∈ inside ↔ Internal g keep p.label c e)
    (required : List Row) (pairs : List (Row × Row))
    (h : classify inside required pairs = .accept) :
    ∃ w : Witness, replay g w required pairs = true := by
  have ok := (classify_accept inside required pairs).mp h
  have edge : ∃ e, e ∈ inside := by
    cases inside with
    | nil => exact False.elim (ok.1 rfl)
    | cons e es => exact ⟨e,by simp⟩
  obtain ⟨e,he⟩ := edge
  obtain ⟨u,hu,_,_,lu,_⟩ := (captured e).mp he
  obtain ⟨r,hr,xs,hx⟩ := hu
  exact component_witness g (frozenComponent p c inside src index captured)
    inside r u xs required pairs hr hx ⟨⟨r,hr,xs,hx⟩,lu⟩ ok.1
    (fun _ he' => he') ok.2.1 ok.2.2

/- Stateright-TL Accept.lean core_eventually, Persistent.safe, and
   Replay.lean fair_class_spec reason about stable suffixes and lasso
   fairness. Here a single closed interval of an arbitrary fair run
   realizes its entire recurring edge support, without periodicity. -/
theorem segment_mem (edge : Nat → Nat) (i k j : Nat)
    (lo : i ≤ j) (hi : j < i+k) : edge j ∈ Segment edge i k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [Segment]
    by_cases h : j = i
    · subst j
      exact List.mem_cons.mpr (.inl rfl)
    · exact List.mem_cons.mpr (.inr (ih (i+1) (by omega) (by omega)))

theorem finite_cover (edge : Nat → Nat) (bound start : Nat) :
    ∃ stop, start < stop ∧ ∀ e, e < bound → Recurring edge e →
      ∃ j, start ≤ j ∧ j < stop ∧ edge j = e := by
  induction bound with
  | zero => exact ⟨start+1,by omega,fun e he => False.elim (Nat.not_lt_zero _ he)⟩
  | succ m ih =>
    obtain ⟨k,hk,cover⟩ := ih
    by_cases h : Recurring edge m
    · obtain ⟨j,hj,eq⟩ := h k
      refine ⟨j+1,by omega,?_⟩
      intro e he hr
      by_cases same : e = m
      · exact ⟨j,by omega,by omega,eq.trans same.symm⟩
      obtain ⟨i,hi,lt,atI⟩ := cover e (by omega) hr
      exact ⟨i,hi,by omega,atI⟩
    · refine ⟨k,hk,?_⟩
      intro e he hr
      have ne : e ≠ m := fun eq => h (eq ▸ hr)
      exact cover e (by omega) hr

theorem segment_index (edge : Nat → Nat) (i k e : Nat)
    (h : e ∈ Segment edge i k) : ∃ j, i ≤ j ∧ j < i+k ∧ edge j = e := by
  induction k generalizing i with
  | zero => simp [Segment] at h
  | succ k ih =>
    rw [Segment] at h
    rcases List.mem_cons.mp h with first | tail
    · exact ⟨i,by omega,by omega,first.symm⟩
    obtain ⟨j,lo,hi,eq⟩ := ih (i+1) tail
    exact ⟨j,by omega,by omega,eq⟩

theorem closed_support {g : CSR} (r : Run g) :
    ∃ n k, 0 < k ∧ r.vertex (n+k) = r.vertex n ∧
      ∀ e, e ∈ Segment r.edge n k ↔ Recurring r.edge e := by
  obtain ⟨a,ha⟩ := finite_cutoff r.edge g.edges
  obtain ⟨b,hb⟩ := finite_cutoff r.vertex g.vertices
  let n := max a b
  have an : a ≤ n := Nat.le_max_left _ _
  have bn : b ≤ n := Nat.le_max_right _ _
  obtain ⟨t,nt,cover⟩ := finite_cover r.edge g.edges n
  obtain ⟨j,tj,eq⟩ := hb n bn (r.legal n).1 t
  refine ⟨n,j-n,by omega,?_,?_⟩
  · rwa [show n+(j-n) = j by omega]
  intro e
  constructor
  · intro mem
    obtain ⟨i,ni,_,atI⟩ := segment_index r.edge n (j-n) e mem
    rw [← atI]
    exact ha i (by omega) (r.legal i).2.1
  · intro rec
    obtain ⟨i,_,atI⟩ := rec 0
    have he : e < g.edges := by rw [← atI]; exact (r.legal i).2.1
    obtain ⟨l,nl,lt,atL⟩ := cover e he rec
    rw [← atL]
    exact segment_mem r.edge n (j-n) l nl (by omega)

theorem accepting_run_replays {g : CSR} (r : Run g) (required : List Row)
    (pairs : List (Row × Row)) (fair : AcceptRun r required pairs) :
    ∃ w : Witness, replay g w required pairs = true := by
  obtain ⟨n,k,pos,closed,support⟩ := closed_support r
  let cycle := Segment r.edge n k
  have iffHit : ∀ row : Row, Hit cycle row ↔ InfOften (fun i => row (r.edge i) = true) := by
    intro row
    rw [row_recurrence r.edge g.edges (fun i => (r.legal i).2.1) row]
    exact ⟨fun ⟨e,h,t⟩ => ⟨e,(support e).mp h,t⟩,
      fun ⟨e,h,t⟩ => ⟨e,(support e).mpr h,t⟩⟩
  have hc := segment_walk r n k
  rw [closed] at hc
  obtain ⟨root,hroot,stem,hstem⟩ := run_reachable r n
  have ne : cycle ≠ [] := by
    have mem : r.edge n ∈ cycle := segment_mem r.edge n k n (by omega) (by omega)
    intro eq
    rw [eq] at mem
    exact List.not_mem_nil mem
  let w : Witness := ⟨true,true,root,stem,cycle⟩
  refine ⟨w,(replay_correct g w required pairs).mpr
    ⟨⟨rfl,rfl,hroot,ne⟩,r.vertex n,hstem,hc,?_,?_⟩⟩
  · exact fun row hr => (iffHit row).mpr (fair.1 row hr)
  · exact fun p hp hit => (iffHit p.2).mpr (fair.2 p hp ((iffHit p.1).mp hit))

#print axioms nonrec_cutoff
#print axioms finite_cutoff
#print axioms row_recurrence
#print axioms weak_row_stream
#print axioms segment_walk
#print axioms segment_kept
#print axioms run_reachable
#print axioms run_kept_reaches
#print axioms recurring_scc
#print axioms offset_mono
#print axioms unique_src
#print axioms support_component
#print axioms internal_disjoint
#print axioms prune_subset
#print axioms prune_preserves
#print axioms count_mono
#print axioms count_strict
#print axioms prune_strict
#print axioms classify_accept
#print axioms support_not_skipped
#print axioms prunePairs_subset
#print axioms prunePairs_preserves
#print axioms prunePairs_strict
#print axioms stable_negative
#print axioms boundedAll_correct
#print axioms raw_shape_correct
#print axioms getD_mem
#print axioms raw_decode_shape
#print axioms replayRaw_correct
#print axioms keep_trans
#print axioms root_step
#print axioms keep_step
#print axioms path_inside
#print axioms accepted_component_witness
#print axioms segment_mem
#print axioms finite_cover
#print axioms segment_index
#print axioms closed_support
#print axioms accepting_run_replays
end SanguineFairSearch
