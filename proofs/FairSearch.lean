import Fair

/-!
An incremental proof of the fair-cycle search, building on the checked CSR
and witness contracts in Fair.lean. The proof separates raw input guards,
infinite-run semantics, lasso replay, Kosaraju event traces, and Streett
rounds. Parent and via array writes, link backtracking and witness emission
are tracked explicitly. The scope is a mathematical Nat/list model.
The proofs do not certify compiled Blood, machine arithmetic or allocation.
Layouts abstract the order of whole-component enumeration and row collection;
the verdict is independent of that choice.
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

/-- An explicit infinite walk obtained by cycling through the edge word.
The cursor always points at the first pending edge. On consuming the last
edge it reloads the cycle, even if the stem is empty. -/
def nextList (cycle xs : List Nat) : List Nat :=
  match xs with
  | [] => cycle
  | e :: es => e :: es

def play (g : CSR) (w : Witness) : Nat → Nat × List Nat
  | 0 => (w.root, nextList w.cycle w.stem)
  | i+1 =>
    let a := play g w i
    (g.targets (a.2.headD 0),nextList w.cycle a.2.tail)

def playEdge (g : CSR) (w : Witness) (i : Nat) := (play g w i).2.headD 0

theorem play_chunk (g : CSR) (w : Witness) (xs : List Nat) (t u v : Nat)
    (start : play g w t = (u,nextList w.cycle xs)) (path : Walk g u xs v) :
    play g w (t+xs.length) = (v,w.cycle) ∧
    (∀ i, t ≤ i → i < t+xs.length →
      Legal g (play g w i).1 (playEdge g w i) ∧ playEdge g w i ∈ xs) ∧
    (∀ e ∈ xs, ∃ i, t ≤ i ∧ i < t+xs.length ∧ playEdge g w i = e) := by
  induction xs generalizing t u with
  | nil =>
    change u = v at path
    subst v
    refine ⟨start,?_,?_⟩
    · intro i lo hi
      simp only [List.length_nil] at hi
      omega
    · simp
  | cons e es ih =>
    change play g w t = (u,e::es) at start
    change Legal g u e ∧ Walk g (g.targets e) es v at path
    have step : play g w (t+1) = (g.targets e,nextList w.cycle es) := by
      rw [play,start]
      rfl
    obtain ⟨finish,legal,visit⟩ := ih (t+1) (g.targets e) step path.2
    have atT : playEdge g w t = e := by
      unfold playEdge
      rw [start]
      rfl
    rw [List.length_cons,show t+(es.length+1) = t+1+es.length by omega]
    refine ⟨finish,?_,?_⟩
    · intro i lo hi
      by_cases eq : i = t
      · subst i
        rw [atT,start]
        exact ⟨path.1,List.mem_cons.mpr (.inl rfl)⟩
      have facts := legal i (by omega) hi
      exact ⟨facts.1,List.mem_cons.mpr (.inr facts.2)⟩
    · intro f hf
      rcases List.mem_cons.mp hf with same | tail
      · exact ⟨t,by omega,by omega,atT.trans same.symm⟩
      obtain ⟨j,lo,hi,eq⟩ := visit f tail
      exact ⟨j,by omega,hi,eq⟩

theorem replay_accepting_run_exact (g : CSR) (w : Witness) (required : List Row)
    (pairs : List (Row × Row)) (ok : replay g w required pairs = true) :
    ∃ r : Run g, AcceptRun r required pairs ∧ r.edge = playEdge g w ∧ r.vertex 0 = w.root := by
  obtain ⟨header,s,stem,cycle,accepted⟩ := (replay_correct g w required pairs).mp ok
  have pos : 0 < w.cycle.length := List.length_pos_iff.mpr header.2.2.2
  have init : play g w 0 = (w.root,nextList w.cycle w.stem) := rfl
  obtain ⟨finish,legal,_⟩ := play_chunk g w w.stem 0 w.root s init stem
  rw [Nat.zero_add] at finish
  have reload : nextList w.cycle w.cycle = w.cycle := by
    cases h : w.cycle with
    | nil => rfl
    | cons e es => rfl
  have cycles : ∀ n, play g w (w.stem.length + n*w.cycle.length) = (s,w.cycle) := by
    intro n
    induction n with
    | zero => simpa using finish
    | succ n ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (play_chunk g w w.cycle _ s s (by rw [reload]; exact ih) cycle).1
  have blocks (n : Nat) := play_chunk g w w.cycle
    (w.stem.length+n*w.cycle.length) s s (by rw [reload]; exact cycles n) cycle
  have tail : ∀ i, w.stem.length ≤ i →
      Legal g (play g w i).1 (playEdge g w i) ∧ playEdge g w i ∈ w.cycle := by
    intro i hi
    let n := (i-w.stem.length) / w.cycle.length
    have lo : n*w.cycle.length ≤ i-w.stem.length := Nat.div_mul_le_self _ _
    have hi' : i-w.stem.length < n*w.cycle.length+w.cycle.length := by
      have bound := Nat.mod_lt (i-w.stem.length) pos
      have div := Nat.mod_add_div (i-w.stem.length) w.cycle.length
      rw [Nat.mul_comm w.cycle.length] at div
      unfold n
      omega
    exact (blocks n).2.1 i (by omega) (by omega)
  let r : Run g := {
    vertex := fun i => (play g w i).1
    edge := playEdge g w
    root := header.2.2.1
    legal := by
      intro i
      by_cases h : w.stem.length ≤ i
      · exact (tail i h).1
      · exact (legal i (by omega) (by omega)).1
    advance := fun _ => rfl }
  have hit (row : Row) : InfOften (fun i => row (r.edge i) = true) ↔ Hit w.cycle row := by
    constructor
    · intro inf
      obtain ⟨i,hi,hh⟩ := inf w.stem.length
      exact ⟨r.edge i,(tail i hi).2,hh⟩
    · intro ⟨e,he,hr⟩ n
      obtain ⟨i,lo,_,eq⟩ := (blocks n).2.2 e he
      have le : n ≤ n*w.cycle.length := by
        simpa using Nat.mul_le_mul_left n pos
      exact ⟨i,by omega,by change row (playEdge g w i) = true; rw [eq]; exact hr⟩
  refine ⟨r,⟨?_,?_⟩,rfl,rfl⟩
  · exact fun row h => (hit row).mpr (accepted.1 row h)
  · exact fun p hp h => (hit p.2).mpr (accepted.2 p hp ((hit p.1).mp h))

theorem replay_accepting_run (g : CSR) (w : Witness) (required : List Row)
    (pairs : List (Row × Row)) (ok : replay g w required pairs = true) :
    ∃ r : Run g, AcceptRun r required pairs := by
  obtain ⟨r,h,_,_⟩ := replay_accepting_run_exact g w required pairs ok
  exact ⟨r,h⟩

theorem fair_lasso_iff (g : CSR) (required : List Row) (pairs : List (Row × Row)) :
    (∃ r : Run g, AcceptRun r required pairs) ↔
    ∃ w : Witness, replay g w required pairs = true :=
  ⟨fun ⟨r,h⟩ => accepting_run_replays r required pairs h,
   fun ⟨w,h⟩ => replay_accepting_run g w required pairs h⟩

/- The Blood implementation searches forward for the first required hit,
   and keeps replacing the response until it has the last one. Reading
   the reversed row with the same first-hit procedure gives that last hit.
   SRTL Accept.lean met_loop_spec handles marker hits, but does not choose
   this pair of first/last policies. -/
def firstHit (r : Row) : List Nat → List Nat
  | [] => []
  | e::es => if r e then [e] else firstHit r es

theorem firstHit_sound (r : Row) (xs : List Nat) :
    (∀ e ∈ firstHit r xs, e ∈ xs ∧ r e = true) ∧
    (Hit xs r → Hit (firstHit r xs) r) := by
  induction xs with
  | nil => simp [firstHit,Hit]
  | cons e es ih =>
    cases h : r e with
    | true => simp [firstHit,h,Hit]
    | false =>
      rw [firstHit,ite_eq_right (by simp [h])]
      constructor
      · intro f hf
        have found := ih.1 f hf
        exact ⟨List.mem_cons.mpr (.inr found.1),found.2⟩
      · intro ⟨f,hf,hr⟩
        apply ih.2
        rcases List.mem_cons.mp hf with same | mem
        · subst f
          simp [h] at hr
        · exact ⟨f,mem,hr⟩

def requiredChosen (inside : List Nat) (required : List Row) :=
  required.flatMap (fun r => firstHit r inside)

def responseChosen (inside : List Nat) (pairs : List (Row × Row)) :=
  pairs.flatMap (fun p => if inside.any p.1 then firstHit p.2 inside.reverse else [])

def ensureEdge (inside : List Nat) : List Nat → List Nat
  | [] => inside.take 1
  | x :: xs => x :: xs

def chooseEdges (inside : List Nat) (required : List Row) (pairs : List (Row × Row)) :=
  ensureEdge inside (requiredChosen inside required ++ responseChosen inside pairs)

theorem chosen_contract (inside : List Nat) (required : List Row)
    (pairs : List (Row × Row)) (ok : classify inside required pairs = .accept) :
    let chosen := chooseEdges inside required pairs
    chosen ≠ [] ∧ (∀ e ∈ chosen, e ∈ inside) ∧
    (∀ r ∈ required, Hit chosen r) ∧ (∀ p ∈ pairs, Hit inside p.1 → Hit chosen p.2) := by
  obtain ⟨ne,rq,ps⟩ := (classify_accept inside required pairs).mp ok
  let both := requiredChosen inside required ++ responseChosen inside pairs
  have all : ∀ e ∈ both, e ∈ inside := by
    intro e he
    rcases List.mem_append.mp he with left | right
    · obtain ⟨r,_,h⟩ := List.mem_flatMap.mp left
      exact ((firstHit_sound r inside).1 e h).1
    · obtain ⟨p,_,h⟩ := List.mem_flatMap.mp right
      change e ∈ (if inside.any p.1 then firstHit p.2 inside.reverse else []) at h
      split at h
      · exact List.mem_reverse.mp (((firstHit_sound p.2 inside.reverse).1 e h).1)
      · exact False.elim (List.not_mem_nil h)
  let chosen := chooseEdges inside required pairs
  have shape : chosen ≠ [] ∧ (∀ e ∈ chosen, e ∈ inside) ∧ (∀ e ∈ both, e ∈ chosen) := by
    have eq : chosen = ensureEdge inside both := rfl
    rw [eq]
    cases hb : both with
    | nil =>
      cases inside with
      | nil => exact False.elim (ne rfl)
      | cons e es => simp [ensureEdge]
    | cons x xs =>
      rw [hb] at all
      exact ⟨by simp [ensureEdge],all,fun _ he => he⟩
  refine ⟨shape.1,shape.2.1,?_,?_⟩
  · intro r hr
    obtain ⟨e,he,hit⟩ := (firstHit_sound r inside).2 (rq r hr)
    exact ⟨e,shape.2.2 e (List.mem_append.mpr (.inl
      (List.mem_flatMap.mpr ⟨r,hr,he⟩))),hit⟩
  · intro p hp h
    have active := (hit_iff inside p.1).mpr h
    obtain ⟨f,hf,hit⟩ := ps p hp h
    obtain ⟨e,he,hr⟩ := (firstHit_sound p.2 inside.reverse).2
      ⟨f,List.mem_reverse.mpr hf,hit⟩
    refine ⟨e,shape.2.2 e (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨p,hp,?_⟩))),hr⟩
    change e ∈ (if inside.any p.1 then firstHit p.2 inside.reverse else [])
    rw [ite_eq_left active]
    exact he

theorem selected_witness {g : CSR} {keep : Row} (p : FrozenPartition g keep)
    (c : Nat) (inside : List Nat) (src : Nat → Nat) (index : SourceIndex g src)
    (captured : ∀ e, e ∈ inside ↔ Internal g keep p.label c e)
    (required : List Row) (pairs : List (Row × Row))
    (ok : classify inside required pairs = .accept) :
    ∃ w : Witness, replay g w required pairs = true := by
  obtain ⟨ne,sub,hreq,hpair⟩ := chosen_contract inside required pairs ok
  let chosen := chooseEdges inside required pairs
  have edge : ∃ e, e ∈ chosen := by
    change chosen ≠ [] at ne
    cases hc : chosen with
    | nil => exact False.elim (ne hc)
    | cons e es => exact ⟨e,by simp⟩
  obtain ⟨e,he⟩ := edge
  obtain ⟨u,hu,_,_,lu,_⟩ := (captured e).mp (sub e he)
  obtain ⟨r,hr,xs,hx⟩ := hu
  exact component_witness g (frozenComponent p c inside src index captured)
    chosen r u xs required pairs hr hx ⟨⟨r,hr,xs,hx⟩,lu⟩ ne sub hreq hpair

/- Kosaraju uses decreasing finish order and a reverse traversal. There is
   no direct analogue of this choice of algorithm in pinned SRTL
   Components.lean, where enter_inv, merge_step and close_inv maintain a
   pending-component stack. The common invariant is closure of swept
   edges. At pop time a previously swept target is either already finished
   or an active ancestor with a retained path to the vertex about to pop. -/
def PopBoundary (g : CSR) (keep : Row) (rank : Nat → Nat) : Prop :=
  ∀ x u e, RootReach g x → RootReach g u → rank u ≤ rank x →
    Legal g u e → keep e = true → rank x < rank (g.targets e) →
    KeepReach g keep (g.targets e) x

theorem kept_refl (g : CSR) (keep : Row) (u : Nat) : KeepReach g keep u u :=
  ⟨[],rfl,by simp⟩

theorem first_exit {g : CSR} {keep : Row} {x u s : Nat} (rank : Nat → Nat)
    (reach : RootReach g u) (low : rank u ≤ rank x) (high : rank x < rank s)
    (path : KeepReach g keep u s) :
    ∃ v e, RootReach g v ∧ rank v ≤ rank x ∧ Legal g v e ∧ keep e = true ∧
      rank x < rank (g.targets e) ∧ KeepReach g keep u (g.targets e) := by
  obtain ⟨xs,walk,hk⟩ := path
  induction xs generalizing u with
  | nil =>
    change u = s at walk
    subst u
    omega
  | cons e es ih =>
    change Legal g u e ∧ Walk g (g.targets e) es s at walk
    have he := hk e (by simp)
    have one := keep_step walk.1 he
    by_cases h : rank x < rank (g.targets e)
    · exact ⟨u,e,reach,low,walk.1,he,h,one⟩
    have rest : ∀ f ∈ es, keep f = true :=
      fun f hf => hk f (List.mem_cons.mpr (.inr hf))
    obtain ⟨v,f,hv,lr,leg,kf,gt,tail⟩ :=
      ih (root_step reach walk.1) (by omega) walk.2 rest
    exact ⟨v,f,hv,lr,leg,kf,gt,keep_trans one tail⟩

/-- The reverse flood of the highest unfinished vertex cannot gather a
foreign component. The residual domain is successor-closed, even if a
previous component's internal edges have already been discarded. -/
theorem reverse_seed {g : CSR} {keep : Row} (rank : Nat → Nat)
    (boundary : PopBoundary g keep rank) (pending : Nat → Prop)
    (closed : ∀ u v, pending u → KeepReach g keep u v → pending v)
    (valid : ∀ u, pending u → RootReach g u) (s : Nat)
    (last : ∀ u, pending u → u ≠ s → rank u < rank s)
    (u : Nat) (hu : pending u) (path : KeepReach g keep u s) :
    KeepReach g keep s u := by
  suffices solve : ∀ n x, rank s ≤ rank x + n → pending x →
      KeepReach g keep x s → KeepReach g keep s x by
    exact solve (rank s) u (by omega) hu path
  intro n
  induction n with
  | zero =>
    intro x le hx _
    by_cases eq : x = s
    · subst x; exact kept_refl _ _ _
    · have := last x hx eq
      omega
  | succ n ih =>
    intro x le hx xs
    by_cases eq : x = s
    · subst x; exact kept_refl _ _ _
    have lt := last x hx eq
    obtain ⟨v,e,hv,lo,leg,hk,gt,step⟩ :=
      first_exit rank (valid x hx) (Nat.le_refl _) lt xs
    have back := boundary x v e (valid x hx) hv lo leg hk gt
    exact keep_trans (ih (g.targets e) (by omega)
      (closed x _ hx step) (keep_trans back xs)) back

theorem reverse_component {g : CSR} {keep : Row} (rank : Nat → Nat)
    (boundary : PopBoundary g keep rank) (pending : Nat → Prop)
    (closed : ∀ u v, pending u → KeepReach g keep u v → pending v)
    (valid : ∀ u, pending u → RootReach g u) (s : Nat)
    (last : ∀ u, pending u → u ≠ s → rank u < rank s)
    (u : Nat) (hu : pending u) :
    KeepReach g keep u s ↔ SameSCC g keep s u :=
  ⟨fun path => ⟨reverse_seed rank boundary pending closed valid s last u hu path,path⟩,
    fun h => h.2⟩

theorem pending_after {g : CSR} {keep : Row} (pending : Nat → Prop)
    (closed : ∀ u v, pending u → KeepReach g keep u v → pending v)
    (s u v : Nat) (hu : pending u ∧ ¬ KeepReach g keep u s)
    (uv : KeepReach g keep u v) :
    pending v ∧ ¬ KeepReach g keep v s :=
  ⟨closed u v hu.1 uv,fun vs => hu.2 (keep_trans uv vs)⟩

/-- The discovery/pop projection of fair_finish. The rank of a popped
vertex is the slot written into the output order. Skipped edges have no
observable effect on this projection. The pop rule checks all kept
outgoing edges, including self edges and previously seen targets.
The cursor refinement must provide this coverage at offsets[v+1]. -/
inductive FinishTrace (g : CSR) (keep : Row) (rank : Nat → Nat) :
    Nat → List Nat → Prop where
  | beginScan : FinishTrace g keep rank 0 []
  | seed {n s} : FinishTrace g keep rank n [] → RootReach g s →
      FinishTrace g keep rank n [s]
  | push {n x st e} : FinishTrace g keep rank n (x::st) →
      Legal g x e → keep e = true →
      FinishTrace g keep rank n (g.targets e::x::st)
  | pop {n x st} : FinishTrace g keep rank n (x::st) → rank x = n →
      (∀ e, Legal g x e → keep e = true →
        rank (g.targets e) < n ∨ g.targets e ∈ x::st) →
      FinishTrace g keep rank (n+1) st

structure FinishInv (g : CSR) (keep : Row) (rank : Nat → Nat)
    (n : Nat) (st : List Nat) : Prop where
  vertices : ∀ u ∈ st, RootReach g u
  spine : List.Pairwise (fun x a => KeepReach g keep a x) st
  swept : ∀ u e, RootReach g u → rank u < n → Legal g u e → keep e = true →
    rank (g.targets e) < n ∨ g.targets e ∈ st
  past : ∀ x u e, RootReach g x → rank x < n → RootReach g u → rank u ≤ rank x →
    Legal g u e → keep e = true → rank x < rank (g.targets e) →
    KeepReach g keep (g.targets e) x

theorem finish_inv {g : CSR} {keep : Row} {rank : Nat → Nat}
    (inj : ∀ u v, RootReach g u → RootReach g v → rank u = rank v → u = v)
    {n : Nat} {st : List Nat} (trace : FinishTrace g keep rank n st) :
    FinishInv g keep rank n st := by
  induction trace with
  | beginScan =>
    exact ⟨by simp,by simp,fun _ _ _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | @seed n s _ hs ih =>
    refine ⟨by simpa using hs,by simp,?_,ih.past⟩
    intro u e hu lt leg hk
    exact Or.inl ((ih.swept u e hu lt leg hk).resolve_right (fun h => List.not_mem_nil h))
  | @push n x st e _ leg hk ih =>
    have hx := ih.vertices x (by simp)
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,ih.spine⟩,?_,ih.past⟩
    · intro u hu
      rcases List.mem_cons.mp hu with eq | tail
      · subst u
        exact root_step hx leg
      · exact ih.vertices u tail
    · intro a ha
      have one := keep_step leg hk
      rcases List.mem_cons.mp ha with eq | tail
      · subst a; exact one
      · exact keep_trans ((List.pairwise_cons.mp ih.spine).1 a tail) one
    · intro u f hu lt edge k
      exact (ih.swept u f hu lt edge k).imp_right (fun h => List.mem_cons.mpr (.inr h))
  | @pop n x st _ slot examined ih =>
    have hx := ih.vertices x (by simp)
    have covers : ∀ u e, RootReach g u → rank u ≤ n → Legal g u e → keep e = true →
        rank (g.targets e) < n ∨ g.targets e ∈ x::st := by
      intro u e hu le leg hk
      by_cases lt : rank u < n
      · exact ih.swept u e hu lt leg hk
      have eq := inj u x hu hx (by omega)
      subst u
      exact examined e leg hk
    refine ⟨fun u hu => ih.vertices u (List.mem_cons.mpr (.inr hu)),
      (List.pairwise_cons.mp ih.spine).2,?_,?_⟩
    · intro u e hu le leg hk
      rcases covers u e hu (by omega) leg hk with old | active
      · exact Or.inl (by omega)
      rcases List.mem_cons.mp active with eq | tail
      · exact Or.inl (by rw [eq,slot]; omega)
      · exact Or.inr tail
    · intro y u e hy ly hu le leg hk late
      by_cases old : rank y < n
      · exact ih.past y u e hy old hu le leg hk late
      have eq := inj y x hy hx (by omega)
      subst y
      rcases covers u e hu (by omega) leg hk with early | active
      · omega
      rcases List.mem_cons.mp active with same | tail
      · rw [same] at late
        omega
      · exact (List.pairwise_cons.mp ih.spine).1 _ tail

theorem finish_boundary {g : CSR} {keep : Row} {rank : Nat → Nat} {n : Nat}
    (inj : ∀ u v, RootReach g u → RootReach g v → rank u = rank v → u = v)
    (complete : ∀ u, RootReach g u → rank u < n)
    (trace : FinishTrace g keep rank n []) : PopBoundary g keep rank := by
  intro x u e hx hu le leg hk gt
  exact (finish_inv inj trace).past x u e hx (complete x hx) hu le leg hk gt

/-- Least closure computation for the reverse queue. The constructor
adds a vertex by following a real unpruned incoming edge of a member.
Termination of the worklist is represented separately by closedness. -/
inductive ReverseMember (g : CSR) (keep : Row) (pending : Nat → Prop) (s : Nat) :
    Nat → Prop where
  | seed : ReverseMember g keep pending s s
  | via {u e} : pending u → Legal g u e → keep e = true →
      ReverseMember g keep pending s (g.targets e) → ReverseMember g keep pending s u

theorem reverse_flood_iff {g : CSR} {keep : Row} {pending : Nat → Prop}
    (closed : ∀ u v, pending u → KeepReach g keep u v → pending v)
    {s u : Nat} (hu : pending u) :
    ReverseMember g keep pending s u ↔ KeepReach g keep u s := by
  constructor
  · intro h
    clear hu
    induction h with
    | seed => exact kept_refl _ _ _
    | via _ leg hk _ ih => exact keep_trans (keep_step leg hk) ih
  · rintro ⟨xs,walk,hk⟩
    induction xs generalizing u with
    | nil =>
      change u = s at walk
      subst u
      exact .seed
    | cons e es ih =>
      change Legal g u e ∧ Walk g (g.targets e) es s at walk
      have h := hk e (by simp)
      exact .via hu walk.1 h (ih (closed u _ hu (keep_step walk.1 h)) walk.2
        (fun f hf => hk f (List.mem_cons.mpr (.inr hf))))

/-- A reverse pass consumes pending seeds in decreasing finish order.
The shape of the certificate is a sequence of closed floods; the
conclusion that its computed labels are SCCs is proved below. -/
inductive ReversePass (g : CSR) (keep : Row) (rank label : Nat → Nat) :
    (Nat → Prop) → Prop where
  | empty {pending : Nat → Prop} :
      (∀ u, ¬ pending u) → ReversePass g keep rank label pending
  | flood {pending : Nat → Prop} {s : Nat} :
      pending s →
      (∀ u, pending u → u ≠ s → rank u < rank s) →
      (∀ u, pending u → ReverseMember g keep pending s u → label u = s) →
      ReversePass g keep rank label (fun u => pending u ∧ ¬ ReverseMember g keep pending s u) →
      ReversePass g keep rank label pending

theorem pass_partition {g : CSR} {keep : Row} {rank label : Nat → Nat}
    (boundary : PopBoundary g keep rank) {pending : Nat → Prop}
    (pass : ReversePass g keep rank label pending)
    (closed : ∀ u v, pending u → KeepReach g keep u v → pending v)
    (valid : ∀ u, pending u → RootReach g u) :
    (∀ u, pending u → pending (label u)) ∧
    (∀ u v, pending u → pending v → (label u = label v ↔ SameSCC g keep u v)) := by
  induction pass with
  | empty none =>
    exact ⟨fun u hu => False.elim (none u hu),fun u _ hu => False.elim (none u hu)⟩
  | @flood pending s seed last setLabel _ ih =>
    let rest := fun u => pending u ∧ ¬ ReverseMember g keep pending s u
    have cl : ∀ u v, rest u → KeepReach g keep u v → rest v := by
      intro u v hu uv
      have hv := closed u v hu.1 uv
      exact ⟨hv,fun h => hu.2 ((reverse_flood_iff closed hu.1).mpr
        (keep_trans uv ((reverse_flood_iff closed hv).mp h)))⟩
    obtain ⟨inRest,equal⟩ := ih cl (fun u h => valid u h.1)
    have assigned (u : Nat) (hu : pending u) :
        label u = s ↔ KeepReach g keep u s := by
      constructor
      · intro eq
        by_cases seen : ReverseMember g keep pending s u
        · exact (reverse_flood_iff closed hu).mp seen
        have no := (inRest u ⟨hu,seen⟩).2
        rw [eq] at no
        exact False.elim (no .seed)
      · exact fun h => setLabel u hu ((reverse_flood_iff closed hu).mpr h)
    constructor
    · intro u hu
      by_cases seen : ReverseMember g keep pending s u
      · rw [setLabel u hu seen]
        exact seed
      · exact (inRest u ⟨hu,seen⟩).1
    · intro u v hu hv
      by_cases us : KeepReach g keep u s
      · have su := reverse_seed rank boundary pending closed valid s last u hu us
        constructor
        · intro eq
          have vs := (assigned v hv).mp (eq.symm.trans ((assigned u hu).mpr us))
          have sv := reverse_seed rank boundary pending closed valid s last v hv vs
          exact ⟨keep_trans us sv,keep_trans vs su⟩
        · intro h
          exact ((assigned u hu).mpr us).trans
            ((assigned v hv).mpr (keep_trans h.2 us)).symm
      · by_cases vs : KeepReach g keep v s
        · constructor
          · intro eq
            exact False.elim (us ((assigned u hu).mp (eq.trans ((assigned v hv).mpr vs))))
          · intro h
            exact False.elim (us (keep_trans h.1 vs))
        · exact equal u v ⟨hu,fun h => us ((reverse_flood_iff closed hu).mp h)⟩
            ⟨hv,fun h => vs ((reverse_flood_iff closed hv).mp h)⟩

theorem root_kept {g : CSR} {keep : Row} (u v : Nat) (hu : RootReach g u)
    (path : KeepReach g keep u v) : RootReach g v := by
  obtain ⟨r,hr,xs,hx⟩ := hu
  obtain ⟨ys,hy,_⟩ := path
  exact ⟨r,hr,xs ++ ys,walk_append g xs ys r u v hx hy⟩

def kosarajuPartition {g : CSR} {keep : Row} {rank label : Nat → Nat} {n : Nat}
    (inj : ∀ u v, RootReach g u → RootReach g v → rank u = rank v → u = v)
    (complete : ∀ u, RootReach g u → rank u < n)
    (finish : FinishTrace g keep rank n [])
    (reversePass : ReversePass g keep rank label (RootReach g)) :
    FrozenPartition g keep :=
  ⟨label,(pass_partition (finish_boundary inj complete finish) reversePass
    root_kept (fun _ h => h)).2⟩

/-- An enumeration need only include labels with a nonempty internal row.
The captured rows are formed at entry, before sequential mask updates. -/
structure Round (g : CSR) (entry : Row) where
  partition : FrozenPartition g entry
  ids : List Nat
  rows : Nat → List Nat
  captured : ∀ c e, e ∈ rows c ↔ Internal g entry partition.label c e
  covers : ∀ c e, e ∈ rows c → c ∈ ids

structure ScanResult where
  accepted : Bool
  changed : Bool
  live : Row

def sweep (rows : Nat → List Nat) (required : List Row) (pairs : List (Row × Row))
    : List Nat → Row → ScanResult
  | [], live => ⟨false,false,live⟩
  | c::cs, live =>
    match classify (rows c) required pairs with
    | .skip => sweep rows required pairs cs live
    | .accept => ⟨true,false,live⟩
    | .cut =>
      let next := sweep rows required pairs cs (prunePairs (rows c) live pairs)
      ⟨next.accepted,true,next.live⟩

theorem sweep_subset (rows : Nat → List Nat) (required : List Row)
    (pairs : List (Row × Row)) (ids : List Nat) (live : Row) (e : Nat)
    (h : (sweep rows required pairs ids live).live e = true) : live e = true := by
  induction ids generalizing live with
  | nil => exact h
  | cons c cs ih =>
    rw [sweep] at h
    cases hd : classify (rows c) required pairs with
    | skip => rw [hd] at h; exact ih live h
    | accept => rw [hd] at h; exact h
    | cut =>
      rw [hd] at h
      exact prunePairs_subset (rows c) pairs live e (ih (prunePairs (rows c) live pairs) h)

theorem sweep_preserves {g : CSR} (shape : Shape g) {entry : Row} (round : Round g entry)
    (required : List Row) (pairs : List (Row × Row)) (r : Run g)
    (fair : AcceptRun r required pairs)
    (initial : ∀ e, Recurring r.edge e → entry e = true)
    (ids : List Nat) (live : Row)
    (kept : ∀ e, Recurring r.edge e → live e = true) :
    ∀ e, Recurring r.edge e → (sweep round.rows required pairs ids live).live e = true := by
  induction ids generalizing live with
  | nil => exact kept
  | cons c cs ih =>
    rw [sweep]
    cases classify (round.rows c) required pairs with
    | skip => exact ih live kept
    | accept => exact kept
    | cut =>
      exact ih (prunePairs (round.rows c) live pairs)
        (prunePairs_preserves shape r entry live round.partition c (round.rows c)
          (round.captured c) initial kept pairs fair.2)

theorem classify_cut (inside : List Nat) (required : List Row)
    (pairs : List (Row × Row)) (cut : classify inside required pairs = .cut) :
    ∃ p ∈ pairs, badPair inside p = true := by
  unfold classify at cut
  split at cut
  · cases cut
  split at cut
  · cases cut
  split at cut
  · rename_i h
    exact List.any_eq_true.mp h
  · cases cut

/-- Count only the first deletion in a round. No later scan can put
a removed edge back, even when multiple triggers use that same edge. -/
theorem sweep_decreases {g : CSR} {entry : Row} (round : Round g entry)
    (required : List Row) (pairs : List (Row × Row)) (ids : List Nat)
    (changed : (sweep round.rows required pairs ids entry).changed = true) :
    KeepCount (sweep round.rows required pairs ids entry).live g.edges <
      KeepCount entry g.edges := by
  induction ids with
  | nil => cases changed
  | cons c cs ih =>
    rw [sweep] at changed ⊢
    cases hd : classify (round.rows c) required pairs with
    | skip =>
      rw [hd] at changed
      exact ih changed
    | accept =>
      rw [hd] at changed
      cases changed
    | cut =>
      have untouched : ∀ e ∈ round.rows c, e < g.edges ∧ entry e = true := by
        intro e he
        obtain ⟨_,_,leg,k,_,_⟩ := (round.captured c e).mp he
        exact ⟨leg.2.1,k⟩
      have strict := prunePairs_strict (round.rows c) pairs entry g.edges
        untouched (classify_cut _ _ _ hd)
      have sub := count_mono
        (sweep round.rows required pairs cs (prunePairs (round.rows c) entry pairs)).live
        (prunePairs (round.rows c) entry pairs) g.edges
        (fun e _ h => sweep_subset round.rows required pairs cs
          (prunePairs (round.rows c) entry pairs) e h)
      exact Nat.lt_of_le_of_lt sub strict

theorem sweep_skips (rows : Nat → List Nat) (required : List Row)
    (pairs : List (Row × Row)) (ids : List Nat) (live : Row)
    (neg : (sweep rows required pairs ids live).accepted = false)
    (stable : (sweep rows required pairs ids live).changed = false) :
    ∀ c ∈ ids, classify (rows c) required pairs = .skip := by
  induction ids with
  | nil => simp
  | cons c cs ih =>
    rw [sweep] at neg stable
    cases hd : classify (rows c) required pairs with
    | accept => rw [hd] at neg; cases neg
    | cut => rw [hd] at stable; cases stable
    | skip =>
      rw [hd] at neg stable
      intro x hx
      rcases List.mem_cons.mp hx with same | rest
      · subst x; exact hd
      · exact ih neg stable x rest

theorem sweep_witness {g : CSR} {entry : Row} (round : Round g entry)
    (src : Nat → Nat) (index : SourceIndex g src) (required : List Row)
    (pairs : List (Row × Row)) (ids : List Nat) (live : Row)
    (ok : (sweep round.rows required pairs ids live).accepted = true) :
    ∃ w : Witness, replay g w required pairs = true := by
  induction ids generalizing live with
  | nil => cases ok
  | cons c cs ih =>
    rw [sweep] at ok
    cases hd : classify (round.rows c) required pairs with
    | skip => rw [hd] at ok; exact ih live ok
    | cut =>
      rw [hd] at ok
      exact ih (prunePairs (round.rows c) live pairs) ok
    | accept =>
      exact selected_witness round.partition c (round.rows c) src index
        (round.captured c) required pairs hd

theorem sweep_rejects {g : CSR} {entry : Row} (round : Round g entry)
    (required : List Row) (pairs : List (Row × Row))
    (neg : (sweep round.rows required pairs round.ids entry).accepted = false)
    (stable : (sweep round.rows required pairs round.ids entry).changed = false)
    (r : Run g) (preserved : ∀ e, Recurring r.edge e → entry e = true) :
    ¬ AcceptRun r required pairs := by
  intro fair
  obtain ⟨c,hc⟩ := support_component r entry round.partition preserved
  have incl : ∀ e, Recurring r.edge e → e ∈ round.rows c :=
    fun e he => (round.captured c e).mpr (hc e he)
  obtain ⟨n,h⟩ := finite_cutoff r.edge g.edges
  have mem := round.covers c _ (incl _ (h n (Nat.le_refl _) (r.legal n).2.1))
  exact support_not_skipped r required pairs fair (round.rows c) incl
    (sweep_skips _ _ _ _ _ neg stable c mem)

/-- Bounded outer iteration. None records exhaustion of the mathematical
termination bound, not a negative decision. -/
def iterate (g : CSR) (rounds : ∀ k, Round g k) (required : List Row)
    (pairs : List (Row × Row)) : Nat → Row → Option Bool
  | 0, _ => none
  | n+1, entry =>
    let round := rounds entry
    let result := sweep round.rows required pairs round.ids entry
    if result.accepted then some true
    else if result.changed then iterate g rounds required pairs n result.live
    else some false

theorem iterate_correct (g : CSR) (shape : Shape g) (src : Nat → Nat)
    (index : SourceIndex g src) (rounds : ∀ k, Round g k) (required : List Row)
    (pairs : List (Row × Row)) (fuel : Nat) (entry : Row)
    (enough : KeepCount entry g.edges < fuel)
    (safe : ∀ r : Run g, AcceptRun r required pairs →
      ∀ e, Recurring r.edge e → entry e = true) :
    ∃ answer, iterate g rounds required pairs fuel entry = some answer ∧
      (answer = true ↔ ∃ r : Run g, AcceptRun r required pairs) := by
  induction fuel generalizing entry with
  | zero => omega
  | succ n ih =>
    let round := rounds entry
    let result := sweep round.rows required pairs round.ids entry
    rw [iterate]
    change ∃ answer, (if result.accepted then some true else if result.changed then
      iterate g rounds required pairs n result.live else some false) = some answer ∧ _
    cases a : result.accepted with
    | true =>
      have witness := sweep_witness round src index required pairs round.ids entry a
      exact ⟨true,rfl,fun _ => (fair_lasso_iff g required pairs).mpr witness,fun _ => rfl⟩
    | false =>
      cases c : result.changed with
      | false =>
        refine ⟨false,rfl,?_,?_⟩
        · intro h; cases h
        · rintro ⟨r,fair⟩
          exact False.elim (sweep_rejects round required pairs a c r (safe r fair) fair)
      | true =>
        have smaller : KeepCount result.live g.edges < KeepCount entry g.edges :=
          sweep_decreases round required pairs round.ids c
        exact ih result.live (by omega) (fun r fair =>
          sweep_preserves shape round required pairs r fair (safe r fair)
            round.ids entry (safe r fair))

theorem count_true (n : Nat) : KeepCount (fun _ => true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [KeepCount,ih]

/-- The outer loop requires at most one more sweep than the number of
edges, independent of the number of Streett pairs. This result is generic
over a sound partition and internal-row enumeration for each mask. -/
theorem search_exact (g : CSR) (shape : Shape g) (src : Nat → Nat)
    (index : SourceIndex g src) (rounds : ∀ k, Round g k) (required : List Row)
    (pairs : List (Row × Row)) :
    ∃ answer, iterate g rounds required pairs (g.edges+1) (fun _ => true) = some answer ∧
      (answer = true ↔ ∃ r : Run g, AcceptRun r required pairs) :=
  iterate_correct g shape src index rounds required pairs _ _ (by rw [count_true]; omega)
    (fun _ _ _ _ => rfl)

/- No direct counterpart of the linked transpose buffers in the pinned
SRTL Components.lean search. Gr.source_unique transfers to unique_src;
here every edge also has a previous incoming edge or the sentinel m. -/
structure Rev where
  src : Nat → Nat
  first : Nat → Nat
  prev : Nat → Nat

def emptyRev (g : CSR) : Rev :=
  ⟨fun _ => 0,fun _ => g.edges,fun _ => g.edges⟩

def insertRev (g : CSR) (r : Rev) (u e : Nat) : Rev :=
  ⟨fun i => if i = e then u else r.src i,
   fun v => if v = g.targets e then e else r.first v,
   fun i => if i = e then r.first (g.targets e) else r.prev i⟩

/-- Newest edge first in the log. Reversing the sequence of row scans
makes this operation exactly the source's three writes per edge. -/
def buildRev (g : CSR) : List (Nat × Nat) → Rev
  | [] => emptyRev g
  | (u,e)::rest => insertRev g (buildRev g rest) u e

def incoming (g : CSR) (v : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (_,e)::rest =>
    if v = g.targets e then e :: incoming g v rest else incoming g v rest

inductive Chain (g : CSR) (prev : Nat → Nat) : Nat → List Nat → Prop where
  | stop : Chain g prev g.edges []
  | next {e es} : e < g.edges → Chain g prev (prev e) es → Chain g prev e (e::es)

theorem chain_fresh {g : CSR} {r : Rev} {x : Nat} {es : List Nat} (u e : Nat)
    (old : Chain g r.prev x es) (fresh : e ∉ es) :
    Chain g (insertRev g r u e).prev x es := by
  induction old with
  | stop => exact .stop
  | @next f fs lt _ ih =>
    have ne : f ≠ e := fun eq => fresh (List.mem_cons.mpr (.inl eq.symm))
    have tail := ih (fun h => fresh (List.mem_cons.mpr (.inr h)))
    apply Chain.next lt
    simpa [insertRev,ne] using tail

theorem incoming_exact (g : CSR) (v e : Nat) (log : List (Nat × Nat)) :
    e ∈ incoming g v log ↔ e ∈ log.map Prod.snd ∧ v = g.targets e := by
  induction log with
  | nil => simp [incoming]
  | cons a rest ih =>
    obtain ⟨u,f⟩ := a
    rw [incoming,List.map_cons]
    by_cases eq : e = f
    · subst f
      by_cases dest : v = g.targets e
      · simp [dest]
      · simp [dest,ih]
    · split <;> simp [eq,ih]

theorem buildRev_chains (g : CSR) (log : List (Nat × Nat))
    (legal : ∀ a ∈ log, Legal g a.1 a.2) (uniq : (log.map Prod.snd).Nodup) :
    ∀ v, Chain g (buildRev g log).prev ((buildRev g log).first v) (incoming g v log) := by
  induction log with
  | nil => exact fun _ => .stop
  | cons a rest ih =>
    obtain ⟨u,e⟩ := a
    rw [List.map_cons,List.nodup_cons] at uniq
    have old := ih (fun a ha => legal a (List.mem_cons.mpr (.inr ha))) uniq.2
    intro v
    have prior := chain_fresh u e (r := buildRev g rest) (old v)
      (fun h => uniq.1 ((incoming_exact g v e rest).mp h).1)
    rw [buildRev,incoming]
    by_cases eq : v = g.targets e
    · subst v
      rw [ite_eq_left rfl]
      have he := legal (u,e) (by simp)
      have head : (insertRev g (buildRev g rest) u e).first (g.targets e) = e := by
        simp [insertRev]
      rw [head]
      apply Chain.next he.2.1
      simpa [insertRev] using prior
    · rw [ite_eq_right eq]
      simpa [insertRev,eq] using prior

theorem buildRev_source (g : CSR) (log : List (Nat × Nat))
    (uniq : (log.map Prod.snd).Nodup) (u e : Nat) (member : (u,e) ∈ log) :
    (buildRev g log).src e = u := by
  induction log with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons a rest ih =>
    obtain ⟨v,f⟩ := a
    rw [List.map_cons,List.nodup_cons] at uniq
    rcases List.mem_cons.mp member with eq | h
    · cases eq
      simp [buildRev,insertRev]
    · have ne : e ≠ f := by
        intro eq
        have mem : e ∈ rest.map Prod.snd := List.mem_map.mpr ⟨(u,e),h,rfl⟩
        exact uniq.1 (eq ▸ mem)
      simpa [buildRev,insertRev,ne] using ih uniq.2 h

structure VisitedRows (g : CSR) (log : List (Nat × Nat)) : Prop where
  unique : (log.map Prod.snd).Nodup
  exact : ∀ u e, (u,e) ∈ log ↔ RootReach g u ∧ Legal g u e

theorem buildRev_index {g : CSR} {log : List (Nat × Nat)} (h : VisitedRows g log) :
    SourceIndex g (buildRev g log).src :=
  fun u e hr he => buildRev_source g log h.unique u e ((h.exact u e).mpr ⟨hr,he⟩)

theorem reverse_row {g : CSR} {log : List (Nat × Nat)} (h : VisitedRows g log) (v : Nat) :
    Chain g (buildRev g log).prev ((buildRev g log).first v) (incoming g v log) ∧
    ∀ e, e ∈ incoming g v log ↔ RootReach g ((buildRev g log).src e) ∧
      Legal g ((buildRev g log).src e) e ∧ g.targets e = v := by
  refine ⟨buildRev_chains g log (fun a ha => ((h.exact a.1 a.2).mp ha).2) h.unique v,?_⟩
  intro e
  rw [incoming_exact]
  constructor
  · rintro ⟨mem,eq⟩
    obtain ⟨⟨u,f⟩,pair,same⟩ := List.mem_map.mp mem
    change f = e at same
    subst f
    have good := (h.exact u e).mp pair
    rw [buildRev_index h u e good.1 good.2]
    exact ⟨good.1,good.2,eq.symm⟩
  · rintro ⟨hr,leg,eq⟩
    exact ⟨List.mem_map.mpr ⟨(_,e),(h.exact _ e).mpr ⟨hr,leg⟩,rfl⟩,eq.symm⟩

/-- Increasing row IDs. Filtering the universal range is extensionally
equal to the guarded half-open source range by legal_iff_row. -/
def rowEdges (g : CSR) (u : Nat) := (List.range g.edges).filter fun e => decide (Legal g u e)

theorem row_edges_exact (g : CSR) (u e : Nat) :
    e ∈ rowEdges g u ↔ Legal g u e := by
  simp only [rowEdges,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨h.2.1,h⟩⟩

theorem row_edges_nodup (g : CSR) (u : Nat) : (rowEdges g u).Nodup :=
  List.nodup_range.filter _

/-- Breadth-first admission. Processed rows are separated from the
unprocessed suffix in the queue. The source's reachable bit equals
membership of their concatenation. -/
def admitTargets (g : CSR) (done : List Nat) : List Nat → List Nat → List Nat
  | [], todo => todo
  | e::es, todo =>
    let t := g.targets e
    let next := if t ∈ done ++ todo then todo else todo ++ [t]
    admitTargets g done es next

theorem admissions (g : CSR) (done es todo : List Nat) (x : Nat) :
    x ∈ done ++ admitTargets g done es todo ↔
      x ∈ done ++ todo ∨ ∃ e ∈ es, g.targets e = x := by
  induction es generalizing todo with
  | nil => simp [admitTargets]
  | cons e es ih =>
    rw [admitTargets]
    rw [ih]
    by_cases old : g.targets e ∈ done ++ todo
    · rw [ite_eq_left old]
      constructor
      · rintro (h | ⟨f,h,eq⟩)
        · exact .inl h
        · exact .inr ⟨f,List.mem_cons.mpr (.inr h),eq⟩
      · rintro (h | ⟨f,h,eq⟩)
        · exact .inl h
        rcases List.mem_cons.mp h with same | rest
        · subst f; subst x; exact .inl old
        · exact .inr ⟨f,rest,eq⟩
    · rw [ite_eq_right old,← List.append_assoc,List.mem_append,List.mem_singleton]
      constructor
      · rintro ((h|eq)|⟨f,h,eq⟩)
        · exact .inl h
        · exact .inr ⟨e,by simp,eq.symm⟩
        · exact .inr ⟨f,List.mem_cons.mpr (.inr h),eq⟩
      · rintro (h | ⟨f,h,eq⟩)
        · exact .inl (.inl h)
        rcases List.mem_cons.mp h with same | rest
        · subst f; exact .inl (.inr eq.symm)
        · exact .inr ⟨f,rest,eq⟩

theorem admit_nodup (g : CSR) (done es todo : List Nat)
    (uniq : (done ++ todo).Nodup) :
    (done ++ admitTargets g done es todo).Nodup := by
  induction es generalizing todo with
  | nil => exact uniq
  | cons e es ih =>
    rw [admitTargets]
    apply ih
    split
    · exact uniq
    · rename_i fresh
      rw [← List.append_assoc]
      refine List.nodup_append.mpr ⟨uniq,by simp,?_⟩
      intro a ha b hb eq
      have h : b = g.targets e := by simpa using hb
      exact fresh ((eq.trans h) ▸ ha)

inductive QueueTrace (g : CSR) : List Nat → List Nat → Prop where
  | initial : QueueTrace g [] (List.range g.roots)
  | row {done u todo} : QueueTrace g done (u::todo) →
      QueueTrace g (done ++ [u]) (admitTargets g (done ++ [u]) (rowEdges g u) todo)

structure QueueInv (g : CSR) (done todo : List Nat) : Prop where
  uniq : (done ++ todo).Nodup
  roots : ∀ r, r < g.roots → r ∈ done ++ todo
  valid : ∀ u ∈ done ++ todo, RootReach g u
  closed : ∀ u ∈ done, ∀ e, Legal g u e → g.targets e ∈ done ++ todo

theorem queue_inv {g : CSR} {done todo : List Nat} (trace : QueueTrace g done todo) :
    QueueInv g done todo := by
  induction trace with
  | initial =>
    refine ⟨List.nodup_range,fun _ hr => List.mem_range.mpr hr,?_,by simp⟩
    intro r hr
    exact ⟨r,List.mem_range.mp hr,[],rfl⟩
  | @row done u todo _ ih =>
    have order : (done ++ [u]) ++ todo = done ++ (u::todo) := by simp
    have prior : u ∈ done ++ (u::todo) := by simp
    have reached := ih.valid u prior
    have mem (x : Nat) : x ∈ (done ++ [u]) ++
        admitTargets g (done ++ [u]) (rowEdges g u) todo ↔
        x ∈ done ++ (u::todo) ∨ ∃ e ∈ rowEdges g u, g.targets e = x := by
      rw [admissions,order]
    refine ⟨admit_nodup _ _ _ _ (by rw [order]; exact ih.uniq),?_,?_,?_⟩
    · exact fun r hr => (mem r).mpr (.inl (ih.roots r hr))
    · intro x hx
      rcases (mem x).mp hx with old | ⟨e,he,eq⟩
      · exact ih.valid x old
      · rw [← eq]
        exact root_step reached ((row_edges_exact g u e).mp he)
    · intro x hx e leg
      apply (mem _).mpr
      rcases List.mem_append.mp hx with old | same
      · exact .inl (ih.closed x old e leg)
      · have eq := List.mem_singleton.mp same
        subst x
        exact .inr ⟨e,(row_edges_exact g u e).mpr leg,rfl⟩

theorem queue_exact {g : CSR} {done : List Nat} (trace : QueueTrace g done []) (x : Nat) :
    x ∈ done ↔ RootReach g x := by
  have inv := queue_inv trace
  constructor
  · intro h
    exact inv.valid _ (List.mem_append.mpr (.inl h))
  · rintro ⟨r,hr,xs,path⟩
    have mem : r ∈ done := by simpa using inv.roots r hr
    clear hr
    induction xs generalizing r with
    | nil =>
      change r = x at path
      exact path ▸ mem
    | cons e es ih =>
      change Legal g r e ∧ Walk g (g.targets e) es x at path
      exact ih _ path.2 (by simpa using inv.closed r mem e path.1)

theorem root_bound {g : CSR} (shape : Shape g) (x : Nat)
    (h : RootReach g x) : x < g.vertices := by
  obtain ⟨r,hr,xs,path⟩ := h
  have b := Nat.lt_of_lt_of_le hr shape.1
  clear hr
  induction xs generalizing r with
  | nil =>
    change r = x at path
    exact path ▸ b
  | cons e es ih =>
    change Legal g r e ∧ Walk g (g.targets e) es x at path
    exact ih _ path.2 (shape.2.2.2.2 e path.1.2.1)

theorem queue_finishes {g : CSR} (shape : Shape g) (fuel : Nat)
    {done todo : List Nat} (trace : QueueTrace g done todo)
    (bound : g.vertices ≤ done.length + fuel) :
    ∃ final, QueueTrace g final [] := by
  induction fuel generalizing done todo with
  | zero =>
    have inv := queue_inv trace
    have sub : done ++ todo ⊆ List.range g.vertices :=
      fun _ h => List.mem_range.mpr (root_bound shape _ (inv.valid _ h))
    have le := inv.uniq.length_le_of_subset sub
    rw [List.length_append,List.length_range] at le
    have empty : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    exact ⟨done,trace⟩
  | succ n ih =>
    cases todo with
    | nil => exact ⟨done,trace⟩
    | cons u rest =>
      apply ih (QueueTrace.row trace)
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

def visits (g : CSR) : List Nat → List (Nat × Nat)
  | [] => []
  | u::us => (rowEdges g u).map (fun e => (u,e)) ++ visits g us

theorem visits_mem (g : CSR) (xs : List Nat) (u e : Nat) :
    (u,e) ∈ visits g xs ↔ u ∈ xs ∧ Legal g u e := by
  induction xs with
  | nil => simp [visits]
  | cons a xs ih =>
    rw [visits,List.mem_append,ih,List.mem_cons]
    constructor
    · rintro (first | ⟨tail,legal⟩)
      · obtain ⟨f,hf,eq⟩ := List.mem_map.mp first
        change (a,f) = (u,e) at eq
        cases eq
        exact ⟨.inl rfl,(row_edges_exact _ _ _).mp hf⟩
      · exact ⟨.inr tail,legal⟩
    · rintro ⟨same | mem,legal⟩
      · subst u
        exact .inl (List.mem_map.mpr ⟨e,(row_edges_exact _ _ _).mpr legal,rfl⟩)
      · exact .inr ⟨mem,legal⟩

theorem visits_unique (g : CSR) (shape : Shape g) (xs : List Nat) (nd : xs.Nodup) :
    ((visits g xs).map Prod.snd).Nodup := by
  induction xs with
  | nil => simp [visits]
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have eq : ((rowEdges g a).map (fun e => (a,e))).map Prod.snd = rowEdges g a := by
      simp [List.map_map,Function.comp_def]
    rw [visits,List.map_append,eq]
    refine List.nodup_append.mpr ⟨row_edges_nodup _ _,ih tail,?_⟩
    intro e he f hf same
    subst f
    obtain ⟨⟨v,x⟩,mem,eqx⟩ := List.mem_map.mp hf
    change x = e at eqx
    subst x
    have fact := (visits_mem g xs v e).mp mem
    have va := unique_src g shape fact.2 ((row_edges_exact g a e).mp he)
    exact fresh (va ▸ fact.1)

theorem reversed_unique (xs : List Nat) (nd : xs.Nodup) : xs.reverse.Nodup := by
  induction xs with
  | nil => simp
  | cons e es ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨ih tail,by simp,?_⟩
    intro a ha b hb eq
    have same := eq.trans (List.mem_singleton.mp hb)
    exact fresh (same ▸ List.mem_reverse.mp ha)

theorem visited_rows {g : CSR} (shape : Shape g) {done : List Nat}
    (trace : QueueTrace g done []) : VisitedRows g (visits g done).reverse := by
  have nd : done.Nodup := by simpa using (queue_inv trace).uniq
  constructor
  · rw [List.map_reverse]
    exact reversed_unique _ (visits_unique g shape done nd)
  · intro u e
    rw [List.mem_reverse,visits_mem,queue_exact trace u]

theorem transpose_total (g : CSR) (shape : Shape g) :
    ∃ done, QueueTrace g done [] ∧ VisitedRows g (visits g done).reverse ∧
      SourceIndex g (buildRev g (visits g done).reverse).src := by
  obtain ⟨done,h⟩ := queue_finishes shape g.vertices QueueTrace.initial (by simp)
  have rows := visited_rows shape h
  exact ⟨done,h,rows,buildRev_index rows⟩

/-- The nested scan in fair_cycle filters the outgoing slots of each
member by the kept bit and equality of the target label to the seed. -/
def collectInside (g : CSR) (keep : Row) (label : Nat → Nat) (c : Nat)
    (members : List Nat) : List Nat :=
  members.flatMap fun u =>
    (rowEdges g u).filter fun e => keep e && decide (label (g.targets e) = c)

theorem inside_exact {g : CSR} {keep : Row} {label : Nat → Nat} {c : Nat}
    (members : List Nat) (membership : ∀ u, u ∈ members ↔ RootReach g u ∧ label u = c)
    (e : Nat) :
    e ∈ collectInside g keep label c members ↔ Internal g keep label c e := by
  unfold collectInside
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,he⟩
    have member := (membership u).mp hu
    obtain ⟨leg,h⟩ := List.mem_filter.mp he
    rw [Bool.and_eq_true] at h
    exact ⟨u,member.1,(row_edges_exact g u e).mp leg,h.1,member.2,
      of_decide_eq_true h.2⟩
  · rintro ⟨u,hu,leg,k,lu,lt⟩
    refine ⟨u,(membership u).mpr ⟨hu,lu⟩,List.mem_filter.mpr ⟨(row_edges_exact g u e).mpr leg,?_⟩⟩
    rw [Bool.and_eq_true]
    exact ⟨k,decide_eq_true lt⟩

/-- A previous component can delete only edges whose source belongs to
its own block. Thus collecting a new block from the live mask is exactly
the same operation as collecting it from the entry mask. -/
theorem collect_unchanged (g : CSR) (entry live : Row) (label : Nat → Nat)
    (c : Nat) (members : List Nat)
    (unchanged : ∀ u ∈ members, ∀ e, Legal g u e → live e = entry e) :
    collectInside g live label c members = collectInside g entry label c members := by
  induction members with
  | nil => rfl
  | cons u us ih =>
    have eq : ((rowEdges g u).filter fun e => live e && decide (label (g.targets e) = c)) =
        ((rowEdges g u).filter fun e => entry e && decide (label (g.targets e) = c)) := by
      apply List.filter_congr
      intro e he
      rw [unchanged u (by simp) e ((row_edges_exact _ _ _).mp he)]
    have tail := ih (fun v h => unchanged v (List.mem_cons.mpr (.inr h)))
    unfold collectInside at tail ⊢
    rw [List.flatMap_cons,List.flatMap_cons,eq,tail]

theorem prunePairs_outside (inside : List Nat) (pairs : List (Row × Row))
    (live : Row) (e : Nat) (outside : e ∉ inside) :
    prunePairs inside live pairs e = live e := by
  induction pairs generalizing live with
  | nil => rfl
  | cons p ps ih =>
    rw [prunePairs,ih]
    split
    · simp [prune,outside]
    · rfl

theorem prune_foreign {g : CSR} (shape : Shape g) {entry : Row}
    (round : Round g entry) (c u e : Nat) (pairs : List (Row × Row))
    (live : Row) (foreign : round.partition.label u ≠ c) (leg : Legal g u e) :
    prunePairs (round.rows c) live pairs e = live e := by
  apply prunePairs_outside
  intro h
  obtain ⟨v,_,lv,_,label,_⟩ := (round.captured c e).mp h
  exact foreign (by rw [unique_src g shape leg lv]; exact label)

/- Refine the pop boundary using the actual unexamined CSR row suffix of
each active frame. Advancing a cursor removes the head of this suffix;
the separate discovery and skip constructors enforce the source guard. -/
abbrev Frame := Nat × List Nat

def stackIds (st : List Frame) : List Nat := st.map Prod.fst

def Seen (done : List Nat) (st : List Frame) (v : Nat) : Prop :=
  v ∈ done ∨ v ∈ stackIds st

def Covered (g : CSR) (k : Row) (done : List Nat) (st : List Frame) : Prop :=
  ∀ f ∈ st, ∀ e, Legal g f.1 e → k e = true → e ∈ f.2 ∨ Seen done st (g.targets e)

def Positioned (rank : Nat → Nat) (done : List Nat) : Prop :=
  ∀ i v, done[i]? = some v → rank v = i

theorem positioned_snoc {rank : Nat → Nat} {done : List Nat} {u : Nat}
    (endPos : Positioned rank (done ++ [u])) :
    Positioned rank done ∧ rank u = done.length := by
  constructor
  · intro i v hi
    apply endPos
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose,hi]
  · apply endPos
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp

theorem positioned_lt {rank : Nat → Nat} {done : List Nat} (pos : Positioned rank done)
    (v : Nat) (h : v ∈ done) : rank v < done.length := by
  have lt := List.idxOf_lt_length_of_mem h
  have eq : done[done.idxOf v]? = some v :=
    List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩
  rw [pos _ _ eq]
  exact lt

theorem positions {done : List Nat} (nd : done.Nodup) : Positioned (fun x => done.idxOf x) done := by
  intro i v hi
  have hv := List.mem_of_getElem? hi
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hi
  exact nd.eq_of_getElem_eq (List.idxOf_lt_length_of_mem hv) lt
    ((List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)).trans eq.symm)

inductive Cursor (g : CSR) (k : Row) : List Nat → List Frame → Prop where
  | initial : Cursor g k [] []
  | seed {done u} : Cursor g k done [] → RootReach g u → u ∉ done →
      Cursor g k done [(u,rowEdges g u)]
  | skip {done u e es st} : Cursor g k done ((u,e::es)::st) →
      (k e = false ∨ Seen done ((u,e::es)::st) (g.targets e)) →
      Cursor g k done ((u,es)::st)
  | push {done u e es st} : Cursor g k done ((u,e::es)::st) →
      Legal g u e → k e = true → ¬ Seen done ((u,e::es)::st) (g.targets e) →
      Cursor g k done ((g.targets e,rowEdges g (g.targets e))::(u,es)::st)
  | pop {done u st} : Cursor g k done ((u,[])::st) → Cursor g k (done ++ [u]) st

theorem cover_advance {g : CSR} {k : Row} {done : List Nat} {u e : Nat}
    {es : List Nat} {st : List Frame}
    (old : Covered g k done ((u,e::es)::st))
    {after : List Frame}
    (mono : ∀ v, Seen done ((u,e::es)::st) v → Seen done after v)
    (visited : k e = true → Seen done after (g.targets e))
    (f : Frame) (hf : f ∈ (u,es)::st)
    (i : Nat) (leg : Legal g f.1 i) (ki : k i = true) :
    i ∈ f.2 ∨ Seen done after (g.targets i) := by
  rcases List.mem_cons.mp hf with eq | tail
  · subst f
    rcases old (u,e::es) (by simp) i leg ki with left | seen
    · rcases List.mem_cons.mp left with same | rest
      · subst i
        exact .inr (visited ki)
      · exact .inl rest
    · exact .inr (mono _ seen)
  · exact (old f (List.mem_cons.mpr (.inr tail)) i leg ki).imp_right (mono _)

theorem cursor_covered {g : CSR} {k : Row} {done : List Nat} {st : List Frame}
    (trace : Cursor g k done st) : Covered g k done st := by
  induction trace with
  | initial => intro _ h; exact False.elim (List.not_mem_nil h)
  | @seed done u _ _ _ _ =>
    intro f hf i leg _
    have eq := List.mem_singleton.mp hf
    subst f
    exact .inl ((row_edges_exact g u i).mpr leg)
  | @skip done u e es st _ guard ih =>
    exact cover_advance ih (after := (u,es)::st) (fun _ h => h)
      (fun keep => guard.resolve_left (by simp [keep]))
  | @push done u e es st _ _ _ _ ih =>
    intro f hf i leg ki
    rcases List.mem_cons.mp hf with same | tail
    · subst f
      exact .inl ((row_edges_exact _ _ _).mpr leg)
    · apply cover_advance ih (after := (g.targets e,rowEdges g (g.targets e))::(u,es)::st)
        _ _ f tail i leg ki
      · intro v h
        exact h.imp_right (fun mem => List.mem_cons.mpr (.inr mem))
      · exact fun _ => .inr (List.mem_cons.mpr (.inl rfl))
  | @pop done u st _ ih =>
    intro f hf i leg ki
    rcases ih f (List.mem_cons.mpr (.inr hf)) i leg ki with left | seen
    · exact .inl left
    · right
      rcases seen with old | active
      · exact .inl (List.mem_append.mpr (.inl old))
      rcases List.mem_cons.mp active with same | rest
      · exact .inl (List.mem_append.mpr (.inr (List.mem_singleton.mpr same)))
      · exact .inr rest

theorem cursor_trace {g : CSR} {k : Row} {done : List Nat} {st : List Frame}
    (trace : Cursor g k done st) (rank : Nat → Nat) (pos : Positioned rank done) :
    FinishTrace g k rank done.length (stackIds st) := by
  induction trace with
  | initial => exact .beginScan
  | seed _ reach _ ih => exact .seed (ih pos) reach
  | skip _ _ ih => exact ih pos
  | push _ leg hk _ ih => exact .push (ih pos) leg hk
  | @pop done u st before ih =>
    obtain ⟨old,last⟩ := positioned_snoc pos
    rw [List.length_append,List.length_singleton]
    apply FinishTrace.pop (ih old) last
    intro e leg hk
    have seen := (cursor_covered before (u,[]) (by simp) e leg hk).resolve_left
      (fun h => List.not_mem_nil h)
    exact seen.imp_left (positioned_lt old _)

theorem cursor_unique {g : CSR} {k : Row} {done : List Nat} {st : List Frame}
    (trace : Cursor g k done st) : (done ++ stackIds st).Nodup := by
  induction trace with
  | initial => simp [stackIds]
  | @seed done u _ _ fresh ih =>
    have nd : done.Nodup := by simpa [stackIds] using ih
    change (done ++ [u]).Nodup
    refine List.nodup_append.mpr ⟨nd,by simp,?_⟩
    intro a ha b hb eq
    exact fresh ((eq.trans (List.mem_singleton.mp hb)) ▸ ha)
  | skip _ _ ih => exact ih
  | @push done u e es st _ _ _ fresh ih =>
    change (done ++ g.targets e :: u :: stackIds st).Nodup
    obtain ⟨hd,hs,dis⟩ := List.nodup_append.mp ih
    refine List.nodup_append.mpr ⟨hd,List.nodup_cons.mpr ⟨fun h => fresh (.inr h),hs⟩,?_⟩
    intro a ha b hb eq
    rcases List.mem_cons.mp hb with same | rest
    · exact fresh (.inl ((eq.trans same) ▸ ha))
    · exact dis a ha b rest eq
  | @pop done u st _ ih =>
    rw [List.append_assoc]
    exact ih

theorem cursor_boundary {g : CSR} {k : Row} {done : List Nat}
    (trace : Cursor g k done []) (complete : ∀ v, RootReach g v → v ∈ done) :
    PopBoundary g k (fun u => done.idxOf u) := by
  have nd : done.Nodup := by simpa [stackIds] using cursor_unique trace
  have pos := positions nd
  apply finish_boundary (n := done.length) _ _ (cursor_trace trace _ pos)
  · intro u v hu hv eq
    have iu := List.idxOf_lt_length_of_mem (complete u hu)
    have iv := List.idxOf_lt_length_of_mem (complete v hv)
    have atU : done[done.idxOf u]? = some u :=
      List.getElem?_eq_some_iff.mpr ⟨iu,List.getElem_idxOf iu⟩
    have atV : done[done.idxOf v]? = some v :=
      List.getElem?_eq_some_iff.mpr ⟨iv,List.getElem_idxOf iv⟩
    change done.idxOf u = done.idxOf v at eq
    rw [eq,atV] at atU
    exact (Option.some.inj atU).symm
  · exact fun u h => List.idxOf_lt_length_of_mem (complete u h)

/-- Every currently pending cursor slot still belongs to its own source
row. Thus advancing the cursor is safe without a separate supplied
certificate of legality for the next push. -/
theorem cursor_edges {g : CSR} {k : Row} {done : List Nat} {st : List Frame}
    (trace : Cursor g k done st) :
    ∀ f ∈ st, ∀ e ∈ f.2, Legal g f.1 e := by
  induction trace with
  | initial => simp
  | seed _ _ _ _ =>
    intro f hf e he
    have eq := List.mem_singleton.mp hf
    subst f
    exact (row_edges_exact _ _ _).mp he
  | @skip done u x xs st _ _ ih =>
    intro f hf e he
    rcases List.mem_cons.mp hf with eq | tail
    · subst f
      exact ih (u,x::xs) (by simp) e (List.mem_cons.mpr (.inr he))
    · exact ih f (List.mem_cons.mpr (.inr tail)) e he
  | @push done u x xs st _ _ _ _ ih =>
    intro f hf e he
    rcases List.mem_cons.mp hf with eq | tail
    · subst f
      exact (row_edges_exact _ _ _).mp he
    rcases List.mem_cons.mp tail with eq | rest
    · subst f
      exact ih (u,x::xs) (by simp) e (List.mem_cons.mpr (.inr he))
    · exact ih f (List.mem_cons.mpr (.inr rest)) e he
  | pop _ ih =>
    exact fun f hf => ih f (List.mem_cons.mpr (.inr hf))

theorem cursor_reachable {g : CSR} {k : Row} {done : List Nat} {st : List Frame}
    (trace : Cursor g k done st) : ∀ v, Seen done st v → RootReach g v := by
  induction trace with
  | initial => simp [Seen,stackIds]
  | @seed done u _ hu _ ih =>
    intro v hv
    rcases hv with old | fresh
    · exact ih v (.inl old)
    · have eq : v = u := List.mem_singleton.mp fresh
      exact eq.symm ▸ hu
  | skip _ _ ih => exact ih
  | @push done u e es st _ leg _ _ ih =>
    intro v hv
    rcases hv with old | active
    · exact ih v (.inl old)
    rcases List.mem_cons.mp active with same | rest
    · have eq : v = g.targets e := same
      rw [eq]
      exact root_step (ih u (.inr (List.mem_cons.mpr (.inl rfl)))) leg
    · exact ih v (.inr rest)
  | @pop done u st _ ih =>
    intro v hv
    apply ih
    rcases hv with finished | active
    · rcases List.mem_append.mp finished with old | same
      · exact .inl old
      · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp same)))
    · exact .inr (List.mem_cons.mpr (.inr active))

theorem cursor_size {g : CSR} (shape : Shape g) {k : Row} {done : List Nat}
    {st : List Frame} (trace : Cursor g k done st) :
    done.length + st.length ≤ g.vertices := by
  have sub : done ++ stackIds st ⊆ List.range g.vertices :=
    fun v h => List.mem_range.mpr (root_bound shape v (cursor_reachable trace v
      (List.mem_append.mp h)))
  have bound := (cursor_unique trace).length_le_of_subset sub
  simpa [stackIds] using bound

def remaining : List Frame → Nat
  | [] => 0
  | (_,es)::st => es.length + 1 + remaining st

/-- First coordinate bounds undiscovered vertices, the second unread
edge slots plus pending pops. Only discovery may increase the latter. -/
theorem drain_stack {g : CSR} (shape : Shape g) {k : Row} (fresh work : Nat)
    {done : List Nat} {st : List Frame} (trace : Cursor g k done st)
    (capacity : g.vertices ≤ done.length + st.length + fresh)
    (read : remaining st ≤ work) :
    ∃ final, Cursor g k final [] ∧ ∀ v, Seen done st v → v ∈ final := by
  induction fresh using Nat.strongRecOn generalizing work done st with
  | ind fresh outer =>
    induction work using Nat.strongRecOn generalizing done st with
    | ind work inner =>
      cases st with
      | nil =>
        exact ⟨done,trace,fun v h => h.resolve_right (fun hm => List.not_mem_nil hm)⟩
      | cons f st =>
        obtain ⟨u,es⟩ := f
        cases es with
        | nil =>
          have lt : remaining st < work := by simp only [remaining,List.length_nil] at read; omega
          have popped := Cursor.pop trace
          obtain ⟨last,doneTrace,mem⟩ := inner (remaining st) lt popped
            (by simp only [List.length_cons] at capacity
                simp only [List.length_append,List.length_cons,List.length_nil]
                omega) (Nat.le_refl _)
          refine ⟨last,doneTrace,?_⟩
          intro v hv
          apply mem
          rcases hv with old | active
          · exact .inl (List.mem_append.mpr (.inl old))
          rcases List.mem_cons.mp active with same | tail
          · exact .inl (List.mem_append.mpr (.inr (List.mem_singleton.mpr same)))
          · exact .inr tail
        | cons e es =>
          have leg : Legal g u e := cursor_edges trace (u,e::es) (by simp) e (by simp)
          by_cases guard : k e = false ∨ Seen done ((u,e::es)::st) (g.targets e)
          · have lt : remaining ((u,es)::st) < work := by
              simp only [remaining,List.length_cons] at read ⊢
              omega
            exact inner _ lt (st := (u,es)::st) (Cursor.skip trace guard) (by simpa only [List.length_cons] using capacity) (Nat.le_refl _)
          have keep : k e = true := by
            cases h : k e
            · exact False.elim (guard (.inl h))
            · rfl
          have push := Cursor.push trace leg keep (fun h => guard (.inr h))
          have bound := cursor_size shape push
          simp only [List.length_cons] at bound capacity
          have lt : fresh-1 < fresh := by omega
          obtain ⟨last,doneTrace,mem⟩ := outer (fresh-1) lt _ push
            (by simp only [List.length_cons]; omega) (Nat.le_refl _)
          exact ⟨last,doneTrace,fun v h => mem v
            (h.imp_right (fun hm => List.mem_cons.mpr (.inr hm)))⟩

theorem finish_seeds {g : CSR} (shape : Shape g) (k : Row) (seeds : List Nat)
    {done : List Nat} (run : Cursor g k done []) :
    ∃ final, Cursor g k final [] ∧ ∀ v, v ∈ done ∨ (v ∈ seeds ∧ RootReach g v) → v ∈ final := by
  induction seeds generalizing done with
  | nil => exact ⟨done,run,by simp⟩
  | cons u us ih =>
    by_cases start : RootReach g u ∧ u ∉ done
    · have beginSeed := Cursor.seed run start.1 start.2
      obtain ⟨mid,trace,sub⟩ := drain_stack shape g.vertices _ beginSeed
        (by omega) (Nat.le_refl _)
      obtain ⟨last,finished,mem⟩ := ih trace
      refine ⟨last,finished,?_⟩
      intro v hv
      apply mem
      rcases hv with old | ⟨seed,root⟩
      · exact .inl (sub v (.inl old))
      rcases List.mem_cons.mp seed with same | tail
      · exact .inl (sub v (.inr (List.mem_singleton.mpr same)))
      · exact .inr ⟨tail,root⟩
    · obtain ⟨last,finished,mem⟩ := ih run
      refine ⟨last,finished,?_⟩
      intro v hv
      apply mem
      rcases hv with old | ⟨seed,root⟩
      · exact .inl old
      rcases List.mem_cons.mp seed with same | tail
      · subst v
        exact .inl (Classical.byContradiction (fun h => start ⟨root,h⟩))
      · exact .inr ⟨tail,root⟩

theorem finish_total (g : CSR) (shape : Shape g) (k : Row) :
    ∃ done, Cursor g k done [] ∧ (∀ v, v ∈ done ↔ RootReach g v) ∧
      PopBoundary g k (fun u => done.idxOf u) := by
  obtain ⟨done,trace,mem⟩ := finish_seeds shape k (List.range g.vertices) Cursor.initial
  have full : ∀ v, RootReach g v → v ∈ done :=
    fun v h => mem v (.inr ⟨List.mem_range.mpr (root_bound shape v h),h⟩)
  exact ⟨done,trace,fun v => ⟨fun h => cursor_reachable trace v (.inl h),full v⟩,
    cursor_boundary trace full⟩

/-- Labelling a removed component cannot affect any later flood. -/
theorem reverse_relabel {g : CSR} {k : Row} {rank lab lab' : Nat → Nat}
    {pending : Nat → Prop} (pass : ReversePass g k rank lab pending)
    (same : ∀ u, pending u → lab' u = lab u) :
    ReversePass g k rank lab' pending := by
  induction pass with
  | empty none => exact .empty none
  | flood seed last setLabel _ ih =>
    exact .flood seed last
      (fun u hu visit => (same u hu).trans (setLabel u hu visit))
      (ih (fun u h => same u h.1))

theorem seed_fixed {g : CSR} {k : Row} {rank lab : Nat → Nat}
    {pending : Nat → Prop} (pass : ReversePass g k rank lab pending) :
    ∀ u, pending u → lab (lab u) = lab u := by
  induction pass with
  | empty none => exact fun u hu => False.elim (none u hu)
  | @flood pending s seed _ assign _ ih =>
    intro u hu
    by_cases visit : ReverseMember g k pending s u
    · rw [assign u hu visit]
      exact assign s seed .seed
    · exact ih u ⟨hu,visit⟩

/-- The decreasing index scan either skips an already assigned vertex
or removes precisely its reverse-reachable pending component. -/
theorem reverse_total (g : CSR) (k : Row) (rank : Nat → Nat)
    (n : Nat) (pending : Nat → Prop)
    (small : ∀ u, pending u → rank u < n)
    (inj : ∀ u v, pending u → pending v → rank u = rank v → u = v) :
    ∃ lab, ReversePass g k rank lab pending := by
  classical
  induction n generalizing pending with
  | zero => exact ⟨fun _ => g.vertices,.empty (fun u hu => Nat.not_lt_zero _ (small u hu))⟩
  | succ n ih =>
    by_cases hit : ∃ s, pending s ∧ rank s = n
    · obtain ⟨s,seed,slot⟩ := hit
      have last : ∀ u, pending u → u ≠ s → rank u < rank s := by
        intro u hu ne
        have h := small u hu
        have diff : rank u ≠ rank s := fun eq => ne (inj u s hu seed eq)
        omega
      let rest := fun u => pending u ∧ ¬ ReverseMember g k pending s u
      have less : ∀ u, rest u → rank u < n := by
        intro u h
        have ne : u ≠ s := by
          intro eq
          subst u
          exact h.2 .seed
        exact slot ▸ last u h.1 ne
      obtain ⟨tail,ok⟩ := ih rest less (fun u v hu hv => inj u v hu.1 hv.1)
      let lab := fun u => if ReverseMember g k pending s u then s else tail u
      refine ⟨lab,.flood seed last ?_ (reverse_relabel ok ?_)⟩
      · exact fun u _ h => ite_eq_left h
      · exact fun u h => ite_eq_right h.2
    · apply ih pending _ inj
      intro u hu
      have hi := small u hu
      have ne : rank u ≠ n := fun eq => hit ⟨u,hu,eq⟩
      omega

theorem finish_rank_inj {g : CSR} {k : Row} {done : List Nat}
    (_trace : Cursor g k done []) (full : ∀ v, v ∈ done ↔ RootReach g v)
    (u v : Nat) (hu : RootReach g u) (hv : RootReach g v)
    (same : done.idxOf u = done.idxOf v) : u = v := by
  have iu := List.idxOf_lt_length_of_mem ((full u).mpr hu)
  have iv := List.idxOf_lt_length_of_mem ((full v).mpr hv)
  have atU : done[done.idxOf u]? = some u :=
    List.getElem?_eq_some_iff.mpr ⟨iu,List.getElem_idxOf iu⟩
  have atV : done[done.idxOf v]? = some v :=
    List.getElem?_eq_some_iff.mpr ⟨iv,List.getElem_idxOf iv⟩
  rw [same,atV] at atU
  exact (Option.some.inj atU).symm

theorem kosaraju_total (g : CSR) (shape : Shape g) (k : Row) :
    ∃ done lab, Cursor g k done [] ∧ (∀ u, u ∈ done ↔ RootReach g u) ∧
      ReversePass g k (fun u => done.idxOf u) lab (RootReach g) ∧
      (∀ u, RootReach g u → RootReach g (lab u)) ∧
      (∀ u v, RootReach g u → RootReach g v →
        (lab u = lab v ↔ SameSCC g k u v)) := by
  obtain ⟨done,trace,full,boundary⟩ := finish_total g shape k
  obtain ⟨lab,pass⟩ := reverse_total g k (fun u => done.idxOf u) done.length (RootReach g)
    (fun u hu => List.idxOf_lt_length_of_mem ((full u).mpr hu))
    (finish_rank_inj trace full)
  exact ⟨done,lab,trace,full,pass,pass_partition boundary pass root_kept (fun _ h => h)⟩

theorem round_total (g : CSR) (shape : Shape g) (k : Row) : Nonempty (Round g k) := by
  obtain ⟨done,lab,_,full,pass,mapped,exactLabels⟩ := kosaraju_total g shape k
  let members := fun c => done.filter (fun u => decide (lab u = c))
  let ids := done.reverse.filter (fun u => decide (lab u = u))
  let rows := fun c => collectInside g k lab c (members c)
  have captured : ∀ c e, e ∈ rows c ↔ Internal g k lab c e := by
    intro c e
    apply inside_exact
    intro u
    simp only [members,List.mem_filter,decide_eq_true_eq,full]
  refine ⟨⟨⟨lab,exactLabels⟩,ids,rows,captured,?_⟩⟩
  intro c e he
  obtain ⟨u,hu,_,_,eq,_⟩ := (captured c e).mp he
  subst c
  exact List.mem_filter.mpr ⟨List.mem_reverse.mpr ((full _).mpr (mapped u hu)),
    decide_eq_true (seed_fixed pass u hu)⟩

/-- End-to-end totality and semantic accuracy for the mathematical search.
The source scan specifies *which* buffers and order it uses, so the
separate refinement of those imperative choices remains necessary. -/
theorem fair_search_total (g : CSR) (shape : Shape g) (required : List Row)
    (pairs : List (Row × Row)) :
    ∃ rounds : ∀ k, Round g k, ∃ answer,
      iterate g rounds required pairs (g.edges+1) (fun _ => true) = some answer ∧
      (answer = true ↔ ∃ r : Run g, AcceptRun r required pairs) ∧
      (answer = true ↔ ∃ w : Witness, replay g w required pairs = true) := by
  let rounds := fun k => Classical.choice (round_total g shape k)
  obtain ⟨done,_,_,index⟩ := transpose_total g shape
  obtain ⟨answer,run,iffRun⟩ := search_exact g shape _ index rounds required pairs
  exact ⟨rounds,answer,run,iffRun,iffRun.trans (fair_lasso_iff g required pairs)⟩

/-- Reverse flood on the transpose index. The filtered predecessor row
keeps precisely those slots whose source was unassigned on entry to this
flood. Admission additionally checks the queue to model assignments made
since the seed was chosen. -/
def predGraph (g : CSR) (log : List (Nat × Nat)) : CSR :=
  {g with targets := (buildRev g log).src}

def predSlots (g : CSR) (log : List (Nat × Nat)) (k : Row) (pending : Nat → Prop)
    [DecidablePred pending] (v : Nat) :=
  (incoming g v log).filter fun e => k e && decide (pending ((buildRev g log).src e))

theorem pred_exact {g : CSR} {log : List (Nat × Nat)} (rows : VisitedRows g log)
    (k : Row) (pending : Nat → Prop) [DecidablePred pending]
    (valid : ∀ u, pending u → RootReach g u) (u v : Nat) :
    (∃ e ∈ predSlots g log k pending v, (predGraph g log).targets e = u) ↔
      pending u ∧ ∃ e, Legal g u e ∧ k e = true ∧ g.targets e = v := by
  constructor
  · rintro ⟨e,mem,same⟩
    obtain ⟨slot,h⟩ := List.mem_filter.mp mem
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨_,leg,target⟩ := (reverse_row rows v).2 e |>.mp slot
    change (buildRev g log).src e = u at same
    subst u
    exact ⟨h.2,e,leg,h.1,target⟩
  · rintro ⟨hu,e,leg,he,target⟩
    have same := buildRev_index rows u e (valid u hu) leg
    refine ⟨e,List.mem_filter.mpr ⟨?_,?_⟩,same⟩
    · apply ((reverse_row rows v).2 e).mpr
      rw [same]
      exact ⟨valid u hu,leg,target⟩
    · simp [same,he,hu]

inductive FloodQueue (g : CSR) (log : List (Nat × Nat)) (k : Row)
    (pending : Nat → Prop) [DecidablePred pending] (s : Nat) :
    List Nat → List Nat → Prop where
  | seed : FloodQueue g log k pending s [] [s]
  | step {done v todo} : FloodQueue g log k pending s done (v::todo) →
      FloodQueue g log k pending s (done ++ [v])
        (admitTargets (predGraph g log) (done ++ [v]) (predSlots g log k pending v) todo)

structure FloodInv (g : CSR) (k : Row) (pending : Nat → Prop) (s : Nat)
    (done todo : List Nat) : Prop where
  unique : (done ++ todo).Nodup
  seed : s ∈ done ++ todo
  valid : ∀ v ∈ done ++ todo, pending v ∧ ReverseMember g k pending s v
  closed : ∀ v ∈ done, ∀ u e, pending u → Legal g u e → k e = true →
    g.targets e = v → u ∈ done ++ todo

theorem flood_inv {g : CSR} {log : List (Nat × Nat)} (rows : VisitedRows g log)
    {k : Row} {pending : Nat → Prop} [DecidablePred pending] {s : Nat}
    (valid : ∀ u, pending u → RootReach g u) (seed : pending s)
    {done todo : List Nat} (trace : FloodQueue g log k pending s done todo) :
    FloodInv g k pending s done todo := by
  induction trace with
  | seed =>
    refine ⟨by simp,by simp,?_,by simp⟩
    intro v hv
    have eq : v = s := List.mem_singleton.mp hv
    subst v
    exact ⟨seed,.seed⟩
  | @step done v todo _ ih =>
    have order : (done ++ [v]) ++ todo = done ++ (v::todo) := by simp
    have visited := (ih.valid v (by simp)).2
    have mem (u : Nat) : u ∈ (done ++ [v]) ++ admitTargets (predGraph g log)
        (done ++ [v]) (predSlots g log k pending v) todo ↔
        u ∈ done ++ (v::todo) ∨
        pending u ∧ ∃ e, Legal g u e ∧ k e = true ∧ g.targets e = v := by
      rw [admissions,order,pred_exact rows k pending valid u v]
    refine ⟨admit_nodup _ _ _ _ (by rw [order];exact ih.unique),
      (mem s).mpr (.inl ih.seed),?_,?_⟩
    · intro u hu
      rcases (mem u).mp hu with old | ⟨h,e,leg,ke,target⟩
      · exact ih.valid u old
      · exact ⟨h,.via h leg ke (by rw [target];exact visited)⟩
    · intro x hx u e h leg ke target
      apply (mem u).mpr
      rcases List.mem_append.mp hx with old | same
      · exact .inl (ih.closed x old u e h leg ke target)
      · exact .inr ⟨h,e,leg,ke,target.trans (List.mem_singleton.mp same)⟩

theorem flood_done {g : CSR} {log : List (Nat × Nat)} (rows : VisitedRows g log)
    {k : Row} {pending : Nat → Prop} [DecidablePred pending] {s : Nat}
    (valid : ∀ u, pending u → RootReach g u) (seed : pending s)
    {done : List Nat} (trace : FloodQueue g log k pending s done []) :
    ∀ u, u ∈ done ↔ ReverseMember g k pending s u := by
  have inv := flood_inv rows valid seed trace
  intro u
  constructor
  · intro h
    exact (inv.valid _ (List.mem_append.mpr (.inl h))).2
  · intro visit
    induction visit with
    | seed => simpa using inv.seed
    | @via u e hu he ke _ ih =>
      simpa using inv.closed _ ih u e hu he ke rfl

theorem flood_finishes {g : CSR} (shape : Shape g) {log : List (Nat × Nat)}
    (rows : VisitedRows g log) {k : Row} {pending : Nat → Prop} [DecidablePred pending]
    {s : Nat} (valid : ∀ u, pending u → RootReach g u) (seed : pending s)
    (fuel : Nat) {done todo : List Nat} (trace : FloodQueue g log k pending s done todo)
    (bound : g.vertices ≤ done.length + fuel) :
    ∃ members, FloodQueue g log k pending s members [] := by
  induction fuel generalizing done todo with
  | zero =>
    have inv := flood_inv rows valid seed trace
    have sub : done ++ todo ⊆ List.range g.vertices := fun v h =>
      List.mem_range.mpr (root_bound shape v (valid v (inv.valid v h).1))
    have le := inv.unique.length_le_of_subset sub
    rw [List.length_append,List.length_range] at le
    have empty : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    exact ⟨done,trace⟩
  | succ n ih =>
    cases todo with
    | nil => exact ⟨done,trace⟩
    | cons v rest =>
      apply ih (FloodQueue.step trace)
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

theorem concrete_flood {g : CSR} (shape : Shape g) {log : List (Nat × Nat)}
    (rows : VisitedRows g log) {k : Row} {pending : Nat → Prop} [DecidablePred pending]
    {s : Nat} (valid : ∀ u, pending u → RootReach g u) (seed : pending s)
    (closed : ∀ u v, pending u → KeepReach g k u v → pending v)
    (rank : Nat → Nat) (boundary : PopBoundary g k rank)
    (last : ∀ u, pending u → u ≠ s → rank u < rank s) :
    ∃ members, FloodQueue g log k pending s members [] ∧ members.Nodup ∧
      ∀ u, u ∈ members ↔ pending u ∧ SameSCC g k s u := by
  obtain ⟨members,trace⟩ := flood_finishes shape rows (k := k) valid seed g.vertices
    FloodQueue.seed (by simp)
  have inv := flood_inv rows valid seed trace
  refine ⟨members,trace,by simpa using inv.unique,?_⟩
  intro u
  constructor
  · intro mem
    have facts := inv.valid u (List.mem_append.mpr (.inl mem))
    exact ⟨facts.1,(reverse_component rank boundary pending closed valid s last u facts.1).mp
      ((reverse_flood_iff closed facts.1).mp facts.2)⟩
  · intro h
    exact (flood_done rows valid seed trace u).mpr ((reverse_flood_iff closed h.1).mpr h.2.2)

/-- Expose the difference between a snapshot proof and the Blood loop.
This scan reads the current mask for every component, even after earlier
components have changed it. Its result retains the actual selected list. -/
structure LiveResult where
  result : ScanResult
  selected : Option (Nat × List Nat)

def liveScan (g : CSR) (lab : Nat → Nat) (members : Nat → List Nat)
    (required : List Row) (pairs : List (Row × Row)) :
    List Nat → Row → LiveResult
  | [], live => ⟨⟨false,false,live⟩,none⟩
  | c::cs, live =>
    let inside := collectInside g live lab c (members c)
    match classify inside required pairs with
    | .skip => liveScan g lab members required pairs cs live
    | .accept => ⟨⟨true,false,live⟩,some (c,chooseEdges inside required pairs)⟩
    | .cut =>
      let next := liveScan g lab members required pairs cs (prunePairs inside live pairs)
      ⟨⟨next.result.accepted,true,next.result.live⟩,next.selected⟩

structure Layout {g : CSR} {entry : Row} (r : Round g entry) where
  members : Nat → List Nat
  exact : ∀ c u, u ∈ members c ↔ RootReach g u ∧ r.partition.label u = c
  order : r.ids.Nodup
  rows : ∀ c, r.rows c = collectInside g entry r.partition.label c (members c)

def FreshRows {g : CSR} {entry : Row} (r : Round g entry)
    (ids : List Nat) (live : Row) : Prop :=
  ∀ c ∈ ids, ∀ u e, r.partition.label u = c → Legal g u e → live e = entry e

theorem live_inside {g : CSR} {entry : Row} {r : Round g entry} (layout : Layout r)
    {c : Nat} {cs : List Nat} {live : Row} (fresh : FreshRows r (c::cs) live) :
    collectInside g live r.partition.label c (layout.members c) = r.rows c := by
  rw [layout.rows c]
  exact collect_unchanged g entry live r.partition.label c (layout.members c)
    (fun u hu e leg => fresh c (by simp) u e ((layout.exact c u).mp hu).2 leg)

theorem live_scan_exact {g : CSR} (shape : Shape g) {entry : Row} {r : Round g entry}
    (layout : Layout r) (required : List Row) (pairs : List (Row × Row))
    (ids : List Nat) (live : Row) (nd : ids.Nodup) (fresh : FreshRows r ids live) :
    let out := liveScan g r.partition.label layout.members required pairs ids live
    out.result = sweep r.rows required pairs ids live ∧
    (out.result.accepted = true → ∃ c ∈ ids,
      classify (r.rows c) required pairs = .accept ∧
      out.selected = some (c,chooseEdges (r.rows c) required pairs)) := by
  induction ids generalizing live with
  | nil => exact ⟨rfl,fun h => by cases h⟩
  | cons c cs ih =>
    obtain ⟨unique,rest⟩ := List.nodup_cons.mp nd
    have tail : FreshRows r cs live :=
      fun d hd => fresh d (List.mem_cons.mpr (.inr hd))
    dsimp only
    rw [liveScan,sweep]
    simp only [live_inside layout fresh]
    cases hd : classify (r.rows c) required pairs with
    | skip =>
      obtain ⟨eq,select⟩ := ih live rest tail
      refine ⟨eq,?_⟩
      intro h
      obtain ⟨d,mem,ok,pick⟩ := select h
      exact ⟨d,List.mem_cons.mpr (.inr mem),ok,pick⟩
    | accept => exact ⟨rfl,fun _ => ⟨c,by simp,hd,rfl⟩⟩
    | cut =>
      have clean : FreshRows r cs (prunePairs (r.rows c) live pairs) := by
        intro d hd' u e lab leg
        have foreign : r.partition.label u ≠ c := by
          intro eq
          exact unique ((lab.symm.trans eq) ▸ hd')
        exact (prune_foreign shape r c u e pairs live foreign leg).trans
          (tail d hd' u e lab leg)
      obtain ⟨eq,select⟩ := ih _ rest clean
      constructor
      · simp only [eq]
      · intro h
        obtain ⟨d,mem,ok,pick⟩ := select h
        exact ⟨d,List.mem_cons.mpr (.inr mem),ok,pick⟩

theorem layout_total (g : CSR) (shape : Shape g) (k : Row) :
    ∃ r : Round g k, Nonempty (Layout r) := by
  obtain ⟨done,lab,trace,full,pass,mapped,exactLabels⟩ := kosaraju_total g shape k
  let members := fun c => done.filter (fun u => decide (lab u = c))
  let ids := done.reverse.filter (fun u => decide (lab u = u))
  let rows := fun c => collectInside g k lab c (members c)
  have membership : ∀ c u, u ∈ members c ↔ RootReach g u ∧ lab u = c := by
    intro c u
    simp only [members,List.mem_filter,decide_eq_true_eq,full]
  have captured : ∀ c e, e ∈ rows c ↔ Internal g k lab c e :=
    fun c e => inside_exact (members c) (membership c) e
  have covers : ∀ c e, e ∈ rows c → c ∈ ids := by
    intro c e he
    obtain ⟨u,hu,_,_,eq,_⟩ := (captured c e).mp he
    subst c
    exact List.mem_filter.mpr ⟨List.mem_reverse.mpr ((full _).mpr (mapped u hu)),
      decide_eq_true (seed_fixed pass u hu)⟩
  have nd : done.Nodup := by simpa [stackIds] using cursor_unique trace
  exact ⟨⟨⟨lab,exactLabels⟩,ids,rows,captured,covers⟩,
    ⟨⟨members,membership,(reversed_unique done nd).filter _,fun _ => rfl⟩⟩⟩

/-- Re-read the mask after every cut, including within a round. -/
def liveIterate (g : CSR) (rounds : ∀ k, Round g k)
    (layouts : ∀ k, Layout (rounds k)) (required : List Row)
    (pairs : List (Row × Row)) : Nat → Row → Option Bool
  | 0, _ => none
  | n+1, entry =>
    let round := rounds entry
    let out := liveScan g round.partition.label (layouts entry).members required pairs round.ids entry
    if out.result.accepted then some true
    else if out.result.changed then liveIterate g rounds layouts required pairs n out.result.live
    else some false

theorem live_refines (g : CSR) (shape : Shape g) (rounds : ∀ k, Round g k)
    (layouts : ∀ k, Layout (rounds k)) (required : List Row)
    (pairs : List (Row × Row)) (fuel : Nat) (entry : Row) :
    liveIterate g rounds layouts required pairs fuel entry =
      iterate g rounds required pairs fuel entry := by
  induction fuel generalizing entry with
  | zero => rfl
  | succ n ih =>
    have eq := (live_scan_exact shape (layouts entry) required pairs
      (rounds entry).ids entry (layouts entry).order (fun _ _ _ _ _ _ => rfl)).1
    simp only [liveIterate,iterate,eq,ih]

theorem live_search_exact (g : CSR) (shape : Shape g) (rounds : ∀ k, Round g k)
    (layouts : ∀ k, Layout (rounds k)) (required : List Row) (pairs : List (Row × Row)) :
    ∃ answer,
      liveIterate g rounds layouts required pairs (g.edges+1) (fun _ => true) = some answer ∧
      (answer = true ↔ ∃ r : Run g, AcceptRun r required pairs) ∧
      (answer = true ↔ ∃ w : Witness, replay g w required pairs = true) := by
  obtain ⟨done,_,_,index⟩ := transpose_total g shape
  obtain ⟨answer,run,iffRun⟩ := search_exact g shape _ index rounds required pairs
  exact ⟨answer,(live_refines g shape rounds layouts required pairs _ _).trans run,
    iffRun,iffRun.trans (fair_lasso_iff g required pairs)⟩

theorem live_search_total (g : CSR) (shape : Shape g) (required : List Row)
    (pairs : List (Row × Row)) :
    ∃ rounds : ∀ k, Round g k, ∃ layouts : ∀ k, Layout (rounds k), ∃ answer,
      liveIterate g rounds layouts required pairs (g.edges+1) (fun _ => true) = some answer ∧
      (answer = true ↔ ∃ r : Run g, AcceptRun r required pairs) ∧
      (answer = true ↔ ∃ w : Witness, replay g w required pairs = true) := by
  let rounds := fun k => Classical.choose (layout_total g shape k)
  let layouts : ∀ k, Layout (rounds k) :=
    fun k => Classical.choice (Classical.choose_spec (layout_total g shape k))
  exact ⟨rounds,layouts,live_search_exact g shape rounds layouts required pairs⟩

/-- The reverse path recorded while unwinding parent/via. The bound set
allows extending the array as more vertices are discovered. -/
inductive BackTrace (g : CSR) (src parent : Nat → Nat) (stop allow : Nat → Prop)
    (seen : List Nat) : Nat → List Nat → Nat → Prop where
  | root {v} : stop v → BackTrace g src parent stop allow seen v [] v
  | step {v e es root} : v ∈ seen → ¬ stop v → parent v = e →
      g.targets e = v → Legal g (src e) e → allow e →
      BackTrace g src parent stop allow seen (src e) es root →
      BackTrace g src parent stop allow seen v (e::es) root

theorem back_sound {g : CSR} {src parent : Nat → Nat} {stop allow : Nat → Prop}
    {seen : List Nat} {v root : Nat} {es : List Nat}
    (trace : BackTrace g src parent stop allow seen v es root) :
    stop root ∧ Walk g root es.reverse v ∧ ∀ e ∈ es.reverse, allow e := by
  induction trace with
  | root h => exact ⟨h,rfl,by simp⟩
  | @step v e es root _ _ _ dest leg allowed _ ih =>
    rw [List.reverse_cons]
    refine ⟨ih.1,walk_append g es.reverse [e] root (src e) v ih.2.1 ⟨leg,dest⟩,?_⟩
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact ih.2.2 _ h
    · exact (List.mem_singleton.mp h).symm ▸ allowed

theorem back_extend {g : CSR} {src parent : Nat → Nat} {stop allow : Nat → Prop}
    {seen : List Nat} {v root : Nat} {es : List Nat}
    (trace : BackTrace g src parent stop allow seen v es root)
    (x e : Nat) (fresh : x ∉ seen) :
    BackTrace g src (fun u => if u = x then e else parent u) stop allow
      (seen ++ [x]) v es root := by
  induction trace with
  | root h => exact .root h
  | @step v f fs r mem more par dest leg allowed _ ih =>
    have diff : v ≠ x := fun h => fresh (h ▸ mem)
    exact .step (List.mem_append.mpr (.inl mem)) more (by simp [diff,par])
      dest leg allowed ih

def Forest (g : CSR) (src parent : Nat → Nat) (stop allow : Nat → Prop)
    (seen : List Nat) : Prop :=
  (∀ x, stop x → x ∈ seen) ∧
  ∀ v ∈ seen, ∃ es root, BackTrace g src parent stop allow seen v es root

def writeParents (g : CSR) (done : List Nat) :
    List Nat → List Nat → (Nat → Nat) → Nat → Nat
  | [], _, parent => parent
  | e::es, todo, parent =>
    let x := g.targets e
    if x ∈ done ++ todo then writeParents g done es todo parent
    else writeParents g done es (todo ++ [x]) (fun u => if u = x then e else parent u)

theorem parents_admit {g : CSR} {src : Nat → Nat} {stop allow : Nat → Prop}
    {done : List Nat} (es todo : List Nat) (parent : Nat → Nat)
    (forest : Forest g src parent stop allow (done ++ todo))
    (valid : ∀ e ∈ es, src e ∈ done ∧ Legal g (src e) e ∧ allow e) :
    Forest g src (writeParents g done es todo parent) stop allow
      (done ++ admitTargets g done es todo) := by
  induction es generalizing todo parent with
  | nil => exact forest
  | cons e es ih =>
    have rest := fun f (hf : f ∈ es) => valid f (List.mem_cons.mpr (.inr hf))
    obtain ⟨old,leg,allowed⟩ := valid e (by simp)
    by_cases h : g.targets e ∈ done ++ todo
    · simp only [writeParents,admitTargets,h,ite_true]
      exact ih _ _ forest rest
    · simp only [writeParents,admitTargets,h,ite_false]
      apply ih _ _ _ rest
      rw [← List.append_assoc]
      refine ⟨fun x hx => List.mem_append.mpr (.inl (forest.1 x hx)),?_⟩
      intro v hv
      rcases List.mem_append.mp hv with before | new
      · obtain ⟨xs,r,t⟩ := forest.2 v before
        exact ⟨xs,r,back_extend t _ e h⟩
      · have eq := List.mem_singleton.mp new
        subst v
        obtain ⟨xs,r,t⟩ := forest.2 _ (List.mem_append.mpr (.inl old))
        exact ⟨e::xs,r,.step hv (fun hs => h (forest.1 _ hs)) (by simp)
          rfl leg allowed (back_extend t _ e h)⟩

inductive ParentQueue (g : CSR) : List Nat → List Nat → (Nat → Nat) → Prop where
  | initial : ParentQueue g [] (List.range g.roots) (fun _ => g.edges)
  | row {done u todo parent} : ParentQueue g done (u::todo) parent →
      ParentQueue g (done ++ [u]) (admitTargets g (done ++ [u]) (rowEdges g u) todo)
        (writeParents g (done ++ [u]) (rowEdges g u) todo parent)

theorem parent_total {g : CSR} {done todo : List Nat} (trace : QueueTrace g done todo) :
    ∃ parent, ParentQueue g done todo parent := by
  induction trace with
  | initial => exact ⟨_,.initial⟩
  | row _ ih =>
    obtain ⟨parent,h⟩ := ih
    exact ⟨_,.row h⟩

theorem parent_exact {g : CSR} {src parent : Nat → Nat} {done todo : List Nat}
    (index : SourceIndex g src) (p : ParentQueue g done todo parent) :
    QueueTrace g done todo ∧ Forest g src parent (fun v => v < g.roots)
      (fun _ => True) (done ++ todo) := by
  induction p with
  | initial =>
    exact ⟨.initial,fun _ h => List.mem_range.mpr h,
      fun v hv => ⟨[],v,.root (List.mem_range.mp hv)⟩⟩
  | @row done u todo parent _ ih =>
    have reached := (queue_inv ih.1).valid u (by simp)
    refine ⟨.row ih.1,parents_admit _ _ _ ?_ ?_⟩
    · simpa only [List.append_assoc,List.singleton_append] using ih.2
    · intro e he
      have leg := (row_edges_exact g u e).mp he
      rw [index u e reached leg]
      exact ⟨by simp,leg,trivial⟩

theorem parent_prefix {g : CSR} {src parent : Nat → Nat} {done : List Nat}
    (index : SourceIndex g src) (p : ParentQueue g done [] parent)
    (v : Nat) (h : RootReach g v) :
    ∃ es r, BackTrace g src parent (fun u => u < g.roots) (fun _ => True)
      (done ++ []) v es r ∧ r < g.roots ∧ Walk g r es.reverse v := by
  obtain ⟨trace,forest⟩ := parent_exact index p
  obtain ⟨es,r,t⟩ := forest.2 v (List.mem_append.mpr (.inl ((queue_exact trace v).mpr h)))
  exact ⟨es,r,t,(back_sound t).1,(back_sound t).2.1⟩

/-- Restricted outgoing row for fair_link. The seed is already in the
queue, so admission skips it even though its via slot is still empty. -/
def linkRow {g : CSR} (c : Component g) (u : Nat) :=
  (rowEdges g u).filter (fun e => decide (e ∈ c.inside))

theorem link_row_exact {g : CSR} (c : Component g) (u e : Nat) :
    e ∈ linkRow c u ↔ Legal g u e ∧ e ∈ c.inside := by
  simp only [linkRow,List.mem_filter,row_edges_exact,decide_eq_true_eq]

inductive LinkQueue {g : CSR} (c : Component g) (start goal : Nat) :
    List Nat → List Nat → (Nat → Nat) → Prop where
  | seed : LinkQueue c start goal [] [start] (fun _ => g.edges)
  | row {done u todo via} : LinkQueue c start goal done (u::todo) via →
      goal ∉ done ++ (u::todo) →
      LinkQueue c start goal (done ++ [u])
        (admitTargets g (done ++ [u]) (linkRow c u) todo)
        (writeParents g (done ++ [u]) (linkRow c u) todo via)

structure LinkInv {g : CSR} (c : Component g) (start : Nat) (done todo : List Nat)
    (via : Nat → Nat) : Prop where
  unique : (done ++ todo).Nodup
  valid : ∀ v ∈ done ++ todo, v < g.vertices
  forest : Forest g c.src via (fun v => v = start) (fun e => e ∈ c.inside) (done ++ todo)
  closed : ∀ v ∈ done, ∀ e ∈ linkRow c v, g.targets e ∈ done ++ todo

theorem link_inv {g : CSR} (shape : Shape g) {c : Component g} {start goal : Nat}
    (bound : start < g.vertices) {done todo : List Nat} {via : Nat → Nat}
    (trace : LinkQueue c start goal done todo via) : LinkInv c start done todo via := by
  induction trace with
  | seed =>
    refine ⟨by simp,?_,⟨fun _ h => List.mem_singleton.mpr h,?_⟩,by simp⟩
    · intro v hv
      exact (List.mem_singleton.mp hv).symm ▸ bound
    · intro v hv
      exact ⟨[],v,.root (List.mem_singleton.mp hv)⟩
  | @row done u todo via _ _ ih =>
    have order : (done ++ [u]) ++ todo = done ++ (u::todo) := by simp
    have mem (x : Nat) : x ∈ (done ++ [u]) ++
        admitTargets g (done ++ [u]) (linkRow c u) todo ↔
        x ∈ done ++ (u::todo) ∨ ∃ e ∈ linkRow c u, g.targets e = x := by
      rw [admissions,order]
    refine ⟨admit_nodup _ _ _ _ (by rw [order];exact ih.unique),?_,?_,?_⟩
    · intro v hv
      rcases (mem v).mp hv with old | ⟨e,he,eq⟩
      · exact ih.valid _ old
      · rw [← eq]
        exact shape.2.2.2.2 e ((link_row_exact c u e).mp he).1.2.1
    · apply parents_admit
      · rw [order]
        exact ih.forest
      · intro e he
        obtain ⟨leg,inside⟩ := (link_row_exact c u e).mp he
        have origin := (c.edgeSound e inside).2.2
        exact ⟨by rw [unique_src g shape origin leg]; simp,origin,inside⟩
    · intro v hv e he
      apply (mem _).mpr
      rcases List.mem_append.mp hv with old | same
      · exact .inl (ih.closed _ old _ he)
      · have eq := List.mem_singleton.mp same
        subst v
        exact .inr ⟨e,he,rfl⟩

theorem link_closed {g : CSR} {c : Component g} {start goal : Nat}
    {done : List Nat} {via : Nat → Nat} (inv : LinkInv c start done [] via)
    (hs : c.member start) (hg : c.member goal) : goal ∈ done := by
  obtain ⟨xs,path,inside⟩ := c.link start goal hs hg
  have followLink : ∀ ys u, u ∈ done → Walk g u ys goal →
      (∀ e ∈ ys, e ∈ c.inside) → goal ∈ done := by
    intro ys
    induction ys with
    | nil =>
      intro u hu h _
      change u = goal at h
      exact h ▸ hu
    | cons e es ih =>
      intro u hu h allow
      have edge := (link_row_exact c u e).mpr ⟨h.1,allow e (by simp)⟩
      exact ih _ (by simpa using inv.closed u hu e edge) h.2
        (fun f hf => allow f (List.mem_cons.mpr (.inr hf)))
  exact followLink xs start (by simpa using inv.forest.1 start rfl) path inside

theorem link_finishes {g : CSR} (shape : Shape g) {c : Component g} {start goal : Nat}
    (bound : start < g.vertices) (hs : c.member start) (hg : c.member goal)
    (fuel : Nat) {done todo : List Nat} {via : Nat → Nat}
    (trace : LinkQueue c start goal done todo via) (limit : g.vertices ≤ done.length + fuel) :
    ∃ past future out, LinkQueue c start goal past future out ∧ goal ∈ past ++ future := by
  induction fuel generalizing done todo via with
  | zero =>
    have inv := link_inv shape bound trace
    have sub : done ++ todo ⊆ List.range g.vertices :=
      fun _ h => List.mem_range.mpr (inv.valid _ h)
    have le := inv.unique.length_le_of_subset sub
    rw [List.length_append,List.length_range] at le
    have empty : todo = [] := List.length_eq_zero_iff.mp (by omega)
    subst todo
    exact ⟨_,_,_,trace,List.mem_append.mpr (.inl (link_closed inv hs hg))⟩
  | succ n ih =>
    cases todo with
    | nil =>
      exact ⟨_,_,_,trace,List.mem_append.mpr
        (.inl (link_closed (link_inv shape bound trace) hs hg))⟩
    | cons u rest =>
      by_cases h : goal ∈ done ++ (u::rest)
      · exact ⟨_,_,_,trace,h⟩
      · apply ih (.row trace h)
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega

def LinkOutput {g : CSR} (c : Component g) (start goal : Nat) (path : List Nat) : Prop :=
  ∃ done todo via rev, LinkQueue c start goal done todo via ∧ goal ∈ done ++ todo ∧
    BackTrace g c.src via (fun v => v = start) (fun e => e ∈ c.inside)
      (done ++ todo) goal rev start ∧ path = rev.reverse

theorem link_total {g : CSR} (shape : Shape g) {c : Component g} {start goal : Nat}
    (bound : start < g.vertices) (hs : c.member start) (hg : c.member goal) :
    ∃ path, LinkOutput c start goal path := by
  obtain ⟨done,todo,via,trace,mem⟩ :=
    link_finishes shape bound hs hg g.vertices .seed (by simp)
  obtain ⟨rev,r,t⟩ := (link_inv shape bound trace).forest.2 goal mem
  have eq : r = start := (back_sound t).1
  subst r
  exact ⟨_,done,todo,via,rev,trace,mem,t,rfl⟩

theorem link_sound {g : CSR} {c : Component g} {start goal : Nat} {path : List Nat}
    (out : LinkOutput c start goal path) :
    Walk g start path goal ∧ ∀ e ∈ path, e ∈ c.inside := by
  obtain ⟨_,_,_,_,_,_,t,rfl⟩ := out
  exact (back_sound t).2

/-- The witness loop inserts a computed link before each selected edge,
then one last computed link back to the start. -/
inductive Emission {g : CSR} (c : Component g) (start : Nat) :
    Nat → List Nat → List Nat → Prop where
  | close {u path} : LinkOutput c u start path → Emission c start u [] path
  | take {u e es path tail} : LinkOutput c u (c.src e) path →
      Emission c start (g.targets e) es tail →
      Emission c start u (e::es) (path ++ (e::tail))

theorem emit_total {g : CSR} (shape : Shape g) {c : Component g} {start u : Nat}
    (hs : c.member start) (hu : c.member u) (bound : u < g.vertices)
    (chosen : List Nat) (sub : ∀ e ∈ chosen, e ∈ c.inside) :
    ∃ ws, Emission c start u chosen ws := by
  induction chosen generalizing u with
  | nil =>
    obtain ⟨path,h⟩ := link_total shape bound hu hs
    exact ⟨_,.close h⟩
  | cons e es ih =>
    obtain ⟨source,target,leg⟩ := c.edgeSound e (sub e (by simp))
    obtain ⟨path,h⟩ := link_total shape bound hu source
    obtain ⟨tail,t⟩ := ih target (shape.2.2.2.2 e leg.2.1)
      (fun f hf => sub f (List.mem_cons.mpr (.inr hf)))
    exact ⟨_,.take h t⟩

theorem emit_sound {g : CSR} {c : Component g} {start u : Nat} {chosen ws : List Nat}
    (trace : Emission c start u chosen ws) (sub : ∀ e ∈ chosen, e ∈ c.inside) :
    Walk g u ws start ∧ (∀ e ∈ chosen, e ∈ ws) ∧ (∀ e ∈ ws, e ∈ c.inside) := by
  induction trace with
  | close link => exact ⟨(link_sound link).1,by simp,(link_sound link).2⟩
  | @take u e es path tail link _ ih =>
    have he := sub e (by simp)
    obtain ⟨walk,inside⟩ := link_sound link
    obtain ⟨rest,visit,allowed⟩ := ih (fun f hf => sub f (List.mem_cons.mpr (.inr hf)))
    refine ⟨walk_append g path (e::tail) u (c.src e) start walk
      ⟨(c.edgeSound e he).2.2,rest⟩,?_,?_⟩
    · intro f hf
      exact List.mem_append.mpr (.inr (List.mem_cons.mpr
        ((List.mem_cons.mp hf).imp_right (visit f))))
    · intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact inside f h
      · rcases List.mem_cons.mp h with eq | mem
        · subst f
          exact he
        · exact allowed _ mem

def WitnessOutput {g : CSR} (c : Component g) (parent : Nat → Nat)
    (done chosen : List Nat) (w : Witness) : Prop :=
  ∃ e es rev r ws, chosen = e::es ∧
    BackTrace g c.src parent (fun v => v < g.roots) (fun _ => True)
      (done ++ []) (c.src e) rev r ∧
    Emission c (c.src e) (c.src e) chosen ws ∧
    w = ⟨true,true,r,rev.reverse,ws⟩

theorem witness_output_sound {g : CSR} {c : Component g} {parent : Nat → Nat}
    {done : List Nat} {w : Witness} (required : List Row) (pairs : List (Row × Row))
    (ok : classify c.inside required pairs = .accept)
    (out : WitnessOutput c parent done (chooseEdges c.inside required pairs) w) :
    replay g w required pairs = true := by
  obtain ⟨e,es,rev,r,ws,eq,t,emit,rfl⟩ := out
  obtain ⟨_,sub,req,resp⟩ := chosen_contract _ _ _ ok
  obtain ⟨root,stem,_⟩ := back_sound t
  obtain ⟨loopPath,visitsAll,inside⟩ := emit_sound emit sub
  have ne : ws ≠ [] := by
    have mem := visitsAll e (by rw [eq];simp)
    intro nil
    rw [nil] at mem
    exact List.not_mem_nil mem
  apply (replay_correct g _ required pairs).mpr
  refine ⟨⟨rfl,rfl,root,ne⟩,c.src e,stem,loopPath,?_,?_⟩
  · intro row hr
    obtain ⟨x,hx,hit⟩ := req row hr
    exact ⟨x,visitsAll _ hx,hit⟩
  · intro pair hp active
    obtain ⟨x,hx,hit⟩ := active
    obtain ⟨y,hy,taken⟩ := resp pair hp ⟨x,inside _ hx,hit⟩
    exact ⟨y,visitsAll _ hy,taken⟩

theorem witness_output_total {g : CSR} (shape : Shape g) {src parent : Nat → Nat}
    (index : SourceIndex g src) {done : List Nat} (queue : ParentQueue g done [] parent)
    {k : Row} (r : Round g k) (id : Nat) (required : List Row) (pairs : List (Row × Row))
    (ok : classify (r.rows id) required pairs = .accept) :
    let c := frozenComponent r.partition id (r.rows id) src index (r.captured id)
    ∃ w, WitnessOutput c parent done (chooseEdges (r.rows id) required pairs) w ∧
      replay g w required pairs = true ∧
      ∃ run : Run g, AcceptRun run required pairs ∧
        run.edge = playEdge g w ∧ run.vertex 0 = w.root := by
  let c := frozenComponent r.partition id (r.rows id) src index (r.captured id)
  let chosen := chooseEdges (r.rows id) required pairs
  obtain ⟨ne,sub,_,_⟩ := chosen_contract _ _ _ ok
  have head : ∃ e es, chosen = e::es := by
    change chosen ≠ [] at ne
    cases eq : chosen with
    | nil => exact False.elim (ne eq)
    | cons e es => exact ⟨e,es,rfl⟩
  obtain ⟨e,es,eq⟩ := head
  have mem : e ∈ chosen := by rw [eq];simp
  obtain ⟨hs,_,leg⟩ := c.edgeSound e (sub e mem)
  have reached : RootReach g (c.src e) := hs.1
  obtain ⟨rev,root,back,_,_⟩ := parent_prefix index queue _ reached
  obtain ⟨ws,emit⟩ := emit_total shape hs hs leg.1 chosen sub
  let w : Witness := ⟨true,true,root,rev.reverse,ws⟩
  have output : WitnessOutput c parent done chosen w := ⟨e,es,rev,root,ws,eq,back,emit,rfl⟩
  have sound := witness_output_sound required pairs ok output
  exact ⟨w,output,sound,replay_accepting_run_exact _ _ _ _ sound⟩

/-- Retain the accepting round and exact list handed to fair_witness,
including cases where previous rounds removed some edges. -/
def Dispatch {g : CSR} (rounds : ∀ k, Round g k)
    (layouts : ∀ k, Layout (rounds k)) (required : List Row) (pairs : List (Row × Row))
    (key : Row) (id : Nat) : Nat → Row → Prop
  | 0, _ => False
  | n+1, entry =>
    let r := rounds entry
    let out := liveScan g r.partition.label (layouts entry).members required pairs r.ids entry
    if out.result.accepted then
      key = entry ∧ id ∈ r.ids ∧ classify (r.rows id) required pairs = .accept ∧
        out.selected = some (id,chooseEdges (r.rows id) required pairs)
    else out.result.changed = true ∧
      Dispatch rounds layouts required pairs key id n out.result.live

theorem dispatch_iff {g : CSR} (shape : Shape g) (rounds : ∀ k, Round g k)
    (layouts : ∀ k, Layout (rounds k)) (required : List Row) (pairs : List (Row × Row))
    (fuel : Nat) (entry : Row) :
    liveIterate g rounds layouts required pairs fuel entry = some true ↔
      ∃ key id, Dispatch rounds layouts required pairs key id fuel entry ∧
        classify ((rounds key).rows id) required pairs = .accept := by
  induction fuel generalizing entry with
  | zero => simp [liveIterate,Dispatch]
  | succ n ih =>
    let r := rounds entry
    let out := liveScan g r.partition.label (layouts entry).members required pairs r.ids entry
    have outEq : liveScan g (rounds entry).partition.label (layouts entry).members required pairs (rounds entry).ids entry = out := rfl
    by_cases h : out.result.accepted = true
    · obtain ⟨id,mem,ok,pick⟩ := (live_scan_exact shape (layouts entry) required pairs
        r.ids entry (layouts entry).order (fun _ _ _ _ _ _ => rfl)).2 h
      constructor
      · intro _
        refine ⟨entry,id,?_,ok⟩
        simp only [Dispatch,outEq,h,ite_true]
        exact ⟨trivial,mem,ok,pick⟩
      · intro _
        simp only [liveIterate,outEq,h,ite_true]
    · by_cases changed : out.result.changed = true
      · simp [liveIterate,Dispatch,outEq,h,changed,ih]
      · simp [liveIterate,Dispatch,outEq,h,changed]

theorem live_witness_exact {g : CSR} (shape : Shape g) {src parent : Nat → Nat}
    (index : SourceIndex g src) {done : List Nat} (queue : ParentQueue g done [] parent)
    (rounds : ∀ k, Round g k) (layouts : ∀ k, Layout (rounds k))
    (required : List Row) (pairs : List (Row × Row)) :
    (∃ run : Run g, AcceptRun run required pairs) ↔
      ∃ key id w, Dispatch rounds layouts required pairs key id (g.edges+1) (fun _ => true) ∧
        classify ((rounds key).rows id) required pairs = .accept ∧
        WitnessOutput (frozenComponent (rounds key).partition id ((rounds key).rows id)
          src index ((rounds key).captured id)) parent done
          (chooseEdges ((rounds key).rows id) required pairs) w := by
  constructor
  · intro existsRun
    obtain ⟨answer,run,exactRun,_⟩ := live_search_exact g shape rounds layouts required pairs
    rw [exactRun.mpr existsRun] at run
    obtain ⟨key,id,send,ok⟩ := (dispatch_iff shape rounds layouts required pairs _ _).mp run
    obtain ⟨w,out,_,_⟩ :=
      witness_output_total shape index queue (rounds key) id required pairs ok
    exact ⟨key,id,w,send,ok,out⟩
  · rintro ⟨key,id,w,_,ok,out⟩
    have valid := witness_output_sound required pairs ok out
    obtain ⟨run,fair,_,_⟩ := replay_accepting_run_exact _ _ _ _ valid
    exact ⟨run,fair⟩

/-- Source return records. The invalid input and empty-root guards both
precede all graph indexing. For positive root counts, the negative return
requires a completed stable search. The positive return carries the
actual parent, selection and link traces, with no replay premise. -/
def emptyCycle (valid : Bool) : Witness := ⟨valid,false,0,[],[]⟩

def SearchOutput (g : CSR) (required : List Row) (pairs : List (Row × Row))
    (w : Witness) : Prop :=
  ∃ rounds : ∀ k, Round g k, ∃ layouts : ∀ k, Layout (rounds k),
    (liveIterate g rounds layouts required pairs (g.edges+1) (fun _ => true) = some false ∧
      w = emptyCycle true) ∨
    ∃ done parent, ParentQueue g done [] parent ∧
      ∃ index : SourceIndex g (buildRev g (visits g done).reverse).src, ∃ key id,
        Dispatch rounds layouts required pairs key id (g.edges+1) (fun _ => true) ∧
        classify ((rounds key).rows id) required pairs = .accept ∧
        WitnessOutput (frozenComponent (rounds key).partition id ((rounds key).rows id)
          (buildRev g (visits g done).reverse).src index ((rounds key).captured id))
          parent done (chooseEdges ((rounds key).rows id) required pairs) w

theorem output_total (g : CSR) (shape : Shape g) (required : List Row)
    (pairs : List (Row × Row)) : ∃ w, SearchOutput g required pairs w := by
  obtain ⟨rounds,layouts,answer,result,iffRun,_⟩ := live_search_total g shape required pairs
  cases answer with
  | false => exact ⟨_,rounds,layouts,.inl ⟨result,rfl⟩⟩
  | true =>
    obtain ⟨done,trace,_,index⟩ := transpose_total g shape
    obtain ⟨parent,queue⟩ := parent_total trace
    obtain ⟨key,id,w,send,ok,output⟩ :=
      (live_witness_exact shape index queue rounds layouts required pairs).mp (iffRun.mp rfl)
    exact ⟨w,rounds,layouts,.inr ⟨done,parent,queue,index,key,id,send,ok,output⟩⟩

theorem output_exact {g : CSR} (shape : Shape g) {required : List Row}
    {pairs : List (Row × Row)} {w : Witness} (out : SearchOutput g required pairs w) :
    w.valid = true ∧ (w.found = true ↔ ∃ run : Run g, AcceptRun run required pairs) ∧
    (w.found = true → replay g w required pairs = true) := by
  obtain ⟨rounds,layouts,negative | positive⟩ := out
  · obtain ⟨result,rfl⟩ := negative
    obtain ⟨answer,run,iffRun,_⟩ := live_search_exact g shape rounds layouts required pairs
    have eq : false = answer := Option.some.inj (result.symm.trans run)
    subst answer
    exact ⟨rfl,iffRun,fun h => by cases h⟩
  · obtain ⟨done,parent,queue,index,key,id,send,ok,output⟩ := positive
    have valid := witness_output_sound required pairs ok output
    have hdr := ((replay_correct g w required pairs).mp valid).1
    exact ⟨hdr.1,⟨fun _ => (fair_lasso_iff g required pairs).mpr ⟨w,valid⟩,
      fun _ => hdr.2.1⟩,fun _ => valid⟩

def FairCycleOutput (r : Raw) (w : Witness) : Prop :=
  if rawShape r then
    if r.roots = 0 then w = emptyCycle true
    else SearchOutput r.decode r.requiredRows r.streettPairs w
  else w = emptyCycle false

theorem fair_cycle_total (r : Raw) : ∃ w, FairCycleOutput r w := by
  unfold FairCycleOutput
  by_cases valid : rawShape r = true
  · simp only [valid,ite_true]
    by_cases zero : r.roots = 0
    · exact ⟨emptyCycle true,by simp [zero]⟩
    · simp only [zero,ite_false]
      exact output_total _ (raw_decode_shape r ((raw_shape_correct r).mp valid)) _ _
  · exact ⟨emptyCycle false,by simp [valid]⟩

theorem fair_cycle_exact {r : Raw} {w : Witness} (output : FairCycleOutput r w) :
    (w.valid = true ↔ RawWellFormed r) ∧
    (w.found = true ↔ RawWellFormed r ∧
      ∃ run : Run r.decode, AcceptRun run r.requiredRows r.streettPairs) ∧
    (w.found = true → replayRaw r w = true) := by
  unfold FairCycleOutput at output
  by_cases valid : rawShape r = true
  · have wf := (raw_shape_correct r).mp valid
    simp only [valid,ite_true] at output
    by_cases zero : r.roots = 0
    · simp only [zero,ite_true] at output
      subst w
      refine ⟨⟨fun _ => wf,fun _ => rfl⟩,⟨(fun h => by cases h),?_⟩,fun h => by cases h⟩
      rintro ⟨_,run,_⟩
      have root : run.vertex 0 < r.roots := run.root
      rw [zero] at root
      exact False.elim (Nat.not_lt_zero _ root)
    · simp only [zero,ite_false] at output
      obtain ⟨v,iffRun,sound⟩ := output_exact (raw_decode_shape r wf) output
      exact ⟨⟨fun _ => wf,fun _ => v⟩,⟨fun h => ⟨wf,iffRun.mp h⟩,
        fun h => iffRun.mpr h.2⟩,fun h => by simpa [replayRaw,valid] using sound h⟩
  · have bad : ¬ RawWellFormed r := fun h => valid ((raw_shape_correct r).mpr h)
    simp [valid] at output
    subst w
    simp [emptyCycle,bad]

/-- Cells for vertices outside the admission queue remain at sentinel m. -/
theorem write_unseen (g : CSR) (done es todo : List Nat) (parent : Nat → Nat)
    (v : Nat) (absent : v ∉ done ++ admitTargets g done es todo) :
    writeParents g done es todo parent v = parent v := by
  induction es generalizing todo parent with
  | nil => rfl
  | cons e es ih =>
    have diff : v ≠ g.targets e := by
      intro h
      exact absent ((admissions _ _ _ _ _).mpr (.inr ⟨e,by simp,h.symm⟩))
    by_cases h : g.targets e ∈ done ++ todo
    · simp only [writeParents,admitTargets,h,ite_true] at absent ⊢
      exact ih _ _ absent
    · simp only [writeParents,admitTargets,h,ite_false] at absent ⊢
      exact (ih (todo ++ [g.targets e]) (fun u => if u = g.targets e then e else parent u) absent).trans (by simp [diff])

theorem via_unseen {g : CSR} {c : Component g} {start goal : Nat}
    {done todo : List Nat} {via : Nat → Nat} (trace : LinkQueue c start goal done todo via)
    (v : Nat) (absent : v ∉ done ++ todo) : via v = g.edges := by
  induction trace with
  | seed => rfl
  | @row done u todo via _ _ ih =>
    rw [write_unseen _ _ _ _ _ _ absent]
    apply ih
    intro h
    apply absent
    apply (admissions _ _ _ _ _).mpr
    exact .inl (by simpa using h)

theorem via_guard {g : CSR} (shape : Shape g) {c : Component g} {start goal : Nat}
    (bound : start < g.vertices) {done todo : List Nat} {via : Nat → Nat}
    (trace : LinkQueue c start goal done todo via) (v : Nat) (diff : v ≠ start) :
    via v = g.edges ↔ v ∉ done ++ todo := by
  constructor
  · intro sentinel mem
    obtain ⟨es,r,t⟩ := (link_inv shape bound trace).forest.2 v mem
    cases t with
    | root h => exact diff h
    | step _ _ eq _ leg _ _ =>
      exact Nat.ne_of_lt leg.2.1 (eq.symm.trans sentinel)
  · exact via_unseen trace v

/-- Specialize the abstract link row to the keep and component tests.
When the source belongs to the selected component, its inside list
contains precisely those eligible slots. -/
theorem link_tests {g : CSR} {k : Row} (r : Round g k) (id : Nat)
    (src : Nat → Nat) (index : SourceIndex g src)
    (u e : Nat) (reach : RootReach g u) (member : r.partition.label u = id) :
    let c := frozenComponent r.partition id (r.rows id) src index (r.captured id)
    e ∈ linkRow c u ↔ Legal g u e ∧ k e = true ∧
      r.partition.label (g.targets e) = id := by
  dsimp only
  rw [link_row_exact]
  change (Legal g u e ∧ e ∈ r.rows id) ↔ _
  rw [r.captured]
  constructor
  · rintro ⟨leg,_,_,_,kept,_,dest⟩
    exact ⟨leg,kept,dest⟩
  · rintro ⟨leg,kept,dest⟩
    exact ⟨leg,u,reach,leg,kept,member,dest⟩

/-- Record every completed transpose queue, in decreasing DFS rank,
rather than choosing an arbitrary order for SCC members. -/
inductive QueuePass (g : CSR) (log : List (Nat × Nat)) (k : Row)
    (rank : Nat → Nat) : (Nat → Prop) → List Nat → (Nat → List Nat) → Prop where
  | empty {pending : Nat → Prop} : (∀ v, ¬ pending v) →
      QueuePass g log k rank pending [] (fun _ => [])
  | flood {pending : Nat → Prop} [DecidablePred pending] {s : Nat}
      {block ids : List Nat} {members : Nat → List Nat} :
      pending s → (∀ v, pending v → v ≠ s → rank v < rank s) →
      FloodQueue g log k pending s block [] →
      QueuePass g log k rank (fun v => pending v ∧ ¬ ReverseMember g k pending s v)
        ids members →
      QueuePass g log k rank pending (s::ids) (fun c => if c = s then block else members c)

theorem queue_pass_total {g : CSR} (shape : Shape g) {log : List (Nat × Nat)}
    (rows : VisitedRows g log) {k : Row} {rank lab : Nat → Nat} {pending : Nat → Prop}
    (pass : ReversePass g k rank lab pending) (valid : ∀ u, pending u → RootReach g u) :
    ∃ ids members, QueuePass g log k rank pending ids members ∧ ids.Nodup ∧
      (∀ c ∈ ids, pending c) ∧ (∀ v, pending v → lab v ∈ ids) ∧
      (∀ c, (members c).Nodup) ∧
      (∀ c v, v ∈ members c ↔ pending v ∧ lab v = c) := by
  classical
  induction pass with
  | empty none =>
    refine ⟨[],fun _ => [],.empty none,by simp,by simp,?_,by simp,?_⟩
    · exact fun v hv => False.elim (none v hv)
    · intro c v
      simp [none v]
  | @flood pending s seed last assign _ ih =>
    obtain ⟨ids,members,queue,nd,remain,listed,unique,exactRows⟩ :=
      ih (fun u h => valid u h.1)
    obtain ⟨block,trace⟩ := flood_finishes shape rows (k := k) valid seed g.vertices
      FloodQueue.seed (by simp)
    have blockEq := flood_done rows valid seed trace
    have unlisted : s ∉ ids := fun h => (remain s h).2 .seed
    have splitLabel (v : Nat) (hv : pending v) :
        lab v = s ↔ ReverseMember g k pending s v := by
      constructor
      · intro eq
        apply Classical.byContradiction
        intro h
        exact unlisted (eq ▸ listed v ⟨hv,h⟩)
      · exact assign v hv
    refine ⟨_,_,.flood seed last trace queue,List.nodup_cons.mpr ⟨unlisted,nd⟩,?_,?_,?_,?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with eq | h
      · exact eq.symm ▸ seed
      · exact (remain c h).1
    · intro v hv
      by_cases h : ReverseMember g k pending s v
      · exact List.mem_cons.mpr (.inl (assign v hv h))
      · exact List.mem_cons.mpr (.inr (listed v ⟨hv,h⟩))
    · intro c
      by_cases h : c = s
      · simpa [h] using (flood_inv rows valid seed trace).unique
      · simpa [h] using unique c
    · intro c v
      by_cases h : c = s
      · subst c
        simp only [ite_true,blockEq]
        constructor
        · intro seen
          have hv := ((flood_inv rows valid seed trace).valid v
            (List.mem_append.mpr (.inl ((blockEq _).mpr seen)))).1
          exact ⟨hv,assign v hv seen⟩
        · exact fun hv => (splitLabel v hv.1).mp hv.2
      · simp only [h,ite_false,exactRows]
        exact ⟨fun hv => ⟨hv.1.1,hv.2⟩,
          fun hv => ⟨⟨hv.1,fun seen => h (hv.2.symm.trans (assign v hv.1 seen))⟩,hv.2⟩⟩

def QueueLayout {g : CSR} {k : Row} {r : Round g k} (log : List (Nat × Nat))
    (layout : Layout r) : Prop :=
  ∃ done, Cursor g k done [] ∧ (∀ u, u ∈ done ↔ RootReach g u) ∧
    ReversePass g k (fun u => done.idxOf u) r.partition.label (RootReach g) ∧
    QueuePass g log k (fun u => done.idxOf u) (RootReach g) r.ids layout.members ∧
    ∀ c, (layout.members c).Nodup

theorem queue_layout_total {g : CSR} (shape : Shape g) {log : List (Nat × Nat)}
    (rows : VisitedRows g log) (k : Row) :
    ∃ r : Round g k, ∃ layout : Layout r, QueueLayout log layout := by
  obtain ⟨done,lab,trace,full,pass,_,exactLabels⟩ := kosaraju_total g shape k
  obtain ⟨ids,members,queue,nd,_,listed,unique,membership⟩ :=
    queue_pass_total shape rows pass (fun _ h => h)
  let inside := fun c => collectInside g k lab c (members c)
  have captured : ∀ c e, e ∈ inside c ↔ Internal g k lab c e :=
    fun c e => inside_exact (members c) (membership c) e
  have covers : ∀ c e, e ∈ inside c → c ∈ ids := by
    intro c e he
    obtain ⟨u,hu,_,_,eq,_⟩ := (captured c e).mp he
    exact eq ▸ listed u hu
  exact ⟨⟨⟨lab,exactLabels⟩,ids,inside,captured,covers⟩,
    ⟨members,membership,nd,fun _ => rfl⟩,done,trace,full,pass,queue,unique⟩

theorem queue_search_total (g : CSR) (shape : Shape g) (required : List Row)
    (pairs : List (Row × Row)) :
    ∃ done parent, ParentQueue g done [] parent ∧
      ∃ rounds : ∀ k, Round g k, ∃ layouts : ∀ k, Layout (rounds k),
        (∀ k, QueueLayout (visits g done).reverse (layouts k)) ∧
        ∃ answer, liveIterate g rounds layouts required pairs (g.edges+1) (fun _ => true) =
          some answer ∧ (answer = true ↔ ∃ run : Run g, AcceptRun run required pairs) ∧
          (answer = true ↔ ∃ w : Witness, replay g w required pairs = true) := by
  obtain ⟨done,trace,rows,_⟩ := transpose_total g shape
  obtain ⟨parent,queue⟩ := parent_total trace
  let rounds := fun k => Classical.choose (queue_layout_total shape rows k)
  let layouts : ∀ k, Layout (rounds k) := fun k =>
    Classical.choose (Classical.choose_spec (queue_layout_total shape rows k))
  exact ⟨done,parent,queue,rounds,layouts,
    fun k => Classical.choose_spec (Classical.choose_spec (queue_layout_total shape rows k)),
    live_search_exact g shape rounds layouts required pairs⟩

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
#print axioms play_chunk
#print axioms replay_accepting_run_exact
#print axioms replay_accepting_run
#print axioms fair_lasso_iff
#print axioms firstHit_sound
#print axioms chosen_contract
#print axioms selected_witness
#print axioms kept_refl
#print axioms first_exit
#print axioms reverse_seed
#print axioms reverse_component
#print axioms pending_after
#print axioms finish_inv
#print axioms finish_boundary
#print axioms reverse_flood_iff
#print axioms pass_partition
#print axioms root_kept
#print axioms sweep_subset
#print axioms sweep_preserves
#print axioms classify_cut
#print axioms sweep_decreases
#print axioms sweep_skips
#print axioms sweep_witness
#print axioms sweep_rejects
#print axioms iterate_correct
#print axioms count_true
#print axioms search_exact
#print axioms chain_fresh
#print axioms incoming_exact
#print axioms buildRev_chains
#print axioms buildRev_source
#print axioms buildRev_index
#print axioms reverse_row
#print axioms row_edges_exact
#print axioms row_edges_nodup
#print axioms admissions
#print axioms admit_nodup
#print axioms queue_inv
#print axioms queue_exact
#print axioms root_bound
#print axioms queue_finishes
#print axioms visits_mem
#print axioms visits_unique
#print axioms reversed_unique
#print axioms visited_rows
#print axioms transpose_total
#print axioms inside_exact
#print axioms collect_unchanged
#print axioms prunePairs_outside
#print axioms prune_foreign
#print axioms positioned_snoc
#print axioms positioned_lt
#print axioms positions
#print axioms cover_advance
#print axioms cursor_covered
#print axioms cursor_trace
#print axioms cursor_unique
#print axioms cursor_boundary
#print axioms cursor_edges
#print axioms cursor_reachable
#print axioms cursor_size
#print axioms drain_stack
#print axioms finish_seeds
#print axioms finish_total
#print axioms reverse_relabel
#print axioms seed_fixed
#print axioms reverse_total
#print axioms finish_rank_inj
#print axioms kosaraju_total
#print axioms round_total
#print axioms fair_search_total
#print axioms pred_exact
#print axioms flood_inv
#print axioms flood_done
#print axioms flood_finishes
#print axioms concrete_flood
#print axioms live_inside
#print axioms live_scan_exact
#print axioms layout_total
#print axioms live_refines
#print axioms live_search_exact
#print axioms live_search_total
#print axioms back_sound
#print axioms back_extend
#print axioms parents_admit
#print axioms parent_total
#print axioms parent_exact
#print axioms parent_prefix
#print axioms link_row_exact
#print axioms link_inv
#print axioms link_closed
#print axioms link_finishes
#print axioms link_total
#print axioms link_sound
#print axioms emit_total
#print axioms emit_sound
#print axioms witness_output_sound
#print axioms witness_output_total
#print axioms dispatch_iff
#print axioms live_witness_exact
#print axioms output_total
#print axioms output_exact
#print axioms fair_cycle_total
#print axioms fair_cycle_exact
#print axioms write_unseen
#print axioms via_unseen
#print axioms via_guard
#print axioms link_tests
#print axioms queue_pass_total
#print axioms queue_layout_total
#print axioms queue_search_total
end SanguineFairSearch
