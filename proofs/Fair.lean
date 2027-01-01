import Std

/-!
Sanguine-TL: the fair-cycle replay and pruning semantics of core/fair.blood.
Reference: SRTL verification/lean/Proofs/Replay.lean (Walk, fair_class_spec),
Proofs/Accept.lean (core_eventually, Persistent.safe), and
certification/Streett.lean (shift, eliminate).
This is a mathematical model of CSR rows and Boolean acceptance rows, not
a translation of Blood's buffers, DFS implementation, or machine arithmetic.
-/
namespace SanguineFair

abbrev Row := Nat → Bool

/-- The shape checks in fair_shape precede all graph operations in Blood.
A row here is a total function whose values outside the stored range are
irrelevant; the source representation must supply all in-range values. -/
structure CSR where
  vertices : Nat
  edges : Nat
  roots : Nat
  offsets : Nat → Nat
  targets : Nat → Nat

def Shape (g : CSR) : Prop :=
  g.roots ≤ g.vertices ∧ g.offsets 0 = 0 ∧
  g.offsets g.vertices = g.edges ∧
  (∀ i, i < g.vertices → g.offsets i ≤ g.offsets (i+1)) ∧
  ∀ e, e < g.edges → g.targets e < g.vertices

def Legal (g : CSR) (s e : Nat) : Prop :=
  s < g.vertices ∧ e < g.edges ∧
  g.offsets s ≤ e ∧ e < g.offsets (s+1)

/-- Exact modeled replay transition: the edge ID lies in the current CSR row.
For a shaped CSR, the explicit bounds are redundant but facilitate auditing. -/
instance (g : CSR) (s e : Nat) : Decidable (Legal g s e) := by
  unfold Legal
  infer_instance

def follow (g : CSR) : Nat → List Nat → Option Nat
  | s, [] => some s
  | s, e :: es => if Legal g s e then follow g (g.targets e) es else none

def Walk (g : CSR) : Nat → List Nat → Nat → Prop
  | s, [], t => s = t
  | s, e :: es, t => Legal g s e ∧ Walk g (g.targets e) es t

private theorem offsets_le (g : CSR) (shape : Shape g) (i k : Nat)
    (within : i + k ≤ g.vertices) : g.offsets i ≤ g.offsets (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := shape.2.2.2.1 (i+k) (by omega)
    exact Nat.le_trans hprev hstep

/-- The extra modeled edge bound follows from the row guard and fair_shape. -/
theorem legal_iff_row (g : CSR) (shape : Shape g) (s e : Nat) (hs : s < g.vertices) :
    Legal g s e ↔ g.offsets s ≤ e ∧ e < g.offsets (s+1) := by
  constructor
  · intro h
    exact h.2.2
  · intro h
    have he := offsets_le g shape (s+1) (g.vertices-(s+1)) (by omega)
    have heq : s+1 + (g.vertices-(s+1)) = g.vertices := by omega
    rw [heq, shape.2.2.1] at he
    exact ⟨hs,by omega,h⟩

theorem follow_correct (g : CSR) (xs : List Nat) (s t : Nat) :
    follow g s xs = some t ↔ Walk g s xs t := by
  induction xs generalizing s with
  | nil => simp [follow, Walk]
  | cons e es ih =>
    by_cases h : Legal g s e
    · simp [follow, Walk, h, ih]
    · simp [follow, Walk, h]

theorem walk_append (g : CSR) (xs ys : List Nat) (s m t : Nat)
    (h₁ : Walk g s xs m) (h₂ : Walk g m ys t) :
    Walk g s (xs ++ ys) t := by
  induction xs generalizing s with
  | nil =>
    change s = m at h₁
    subst s
    exact h₂
  | cons e es ih =>
    exact ⟨h₁.1, ih (g.targets e) h₁.2⟩

/-- Arbitrarily many repetitions preserve the legal edge sequence. -/
def repeatCycle (cycle : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 => cycle ++ repeatCycle cycle n

theorem walk_repeat (g : CSR) (cycle : List Nat) (s n : Nat)
    (closed : Walk g s cycle s) : Walk g s (repeatCycle cycle n) s := by
  induction n with
  | zero => rfl
  | succ n ih => exact walk_append g cycle (repeatCycle cycle n) s s s closed ih

def Hit (xs : List Nat) (r : Row) : Prop :=
  ∃ e, e ∈ xs ∧ r e = true

theorem hit_iff (xs : List Nat) (r : Row) :
    xs.any r = true ↔ Hit xs r := by
  induction xs with
  | nil => simp [Hit]
  | cons e es ih =>
    change (r e || es.any r) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with h | ⟨x,hx,hr⟩
      · exact ⟨e,List.mem_cons.mpr (Or.inl rfl),h⟩
      · exact ⟨x,List.mem_cons.mpr (Or.inr hx),hr⟩
    · intro ⟨x,hx,hr⟩
      rcases List.mem_cons.mp hx with eq | mem
      · subst x
        exact Or.inl hr
      · exact Or.inr ⟨x,mem,hr⟩

/-- A Streett pair is (enabled/trigger, taken/response).
Shape validation of the two equal-sized tables permits pairing their rows. -/
def Accepted (xs : List Nat) (required : List Row) (pairs : List (Row × Row)) : Prop :=
  (∀ r ∈ required, Hit xs r) ∧
  (∀ p ∈ pairs, Hit xs p.1 → Hit xs p.2)

def acceptanceCheck (xs : List Nat) (required : List Row) (pairs : List (Row × Row)) : Bool :=
  required.all (fun r => xs.any r) &&
  pairs.all (fun p => !(xs.any p.1) || xs.any p.2)

theorem acceptance_correct (xs : List Nat) (required : List Row) (pairs : List (Row × Row)) :
    acceptanceCheck xs required pairs = true ↔ Accepted xs required pairs := by
  simp only [acceptanceCheck, Bool.and_eq_true, List.all_eq_true, Accepted]
  constructor
  · intro h
    refine ⟨fun r hr => (hit_iff xs r).mp (h.1 r hr), ?_⟩
    intro p hp he
    have hh := h.2 p hp
    have he' := (hit_iff xs p.1).mpr he
    have ht : xs.any p.2 = true := by simpa [he'] using hh
    exact (hit_iff xs p.2).mp ht
  · intro h
    refine ⟨fun r hr => (hit_iff xs r).mpr (h.1 r hr), ?_⟩
    intro p hp
    cases he : xs.any p.1 with
    | false => simp
    | true =>
      have ht := (hit_iff xs p.2).mpr (h.2 p hp ((hit_iff xs p.1).mp he))
      simp [ht]

structure Witness where
  valid : Bool
  found : Bool
  root : Nat
  stem : List Nat
  cycle : List Nat

def Header (g : CSR) (w : Witness) : Prop :=
  w.valid = true ∧ w.found = true ∧ w.root < g.roots ∧ w.cycle ≠ []

instance (g : CSR) (w : Witness) : Decidable (Header g w) := by
  unfold Header
  infer_instance

def replay (g : CSR) (w : Witness) (required : List Row) (pairs : List (Row × Row)) : Bool :=
  if Header g w then
    match follow g w.root w.stem with
    | none => false
    | some s => decide (follow g s w.cycle = some s) &&
        acceptanceCheck w.cycle required pairs
  else false

def ReplaySpec (g : CSR) (w : Witness) (required : List Row) (pairs : List (Row × Row)) : Prop :=
  Header g w ∧ ∃ s, Walk g w.root w.stem s ∧ Walk g s w.cycle s ∧
    Accepted w.cycle required pairs

/-- Both directions of the replay check, for the modeled post-shape data. -/
theorem replay_correct (g : CSR) (w : Witness) (required : List Row) (pairs : List (Row × Row)) :
    replay g w required pairs = true ↔ ReplaySpec g w required pairs := by
  unfold replay ReplaySpec
  by_cases h : Header g w
  · rw [ite_eq_left h]
    cases hp : follow g w.root w.stem with
    | none =>
      constructor
      · intro bad
        cases bad
      · intro ⟨_,s,hs,_,_⟩
        have hh := (follow_correct g w.stem w.root s).mpr hs
        rw [hp] at hh
        cases hh
    | some s =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, acceptance_correct]
      constructor
      · intro ⟨hc,ha⟩
        exact ⟨h,s,(follow_correct g w.stem w.root s).mp hp,
          (follow_correct g w.cycle s s).mp hc,ha⟩
      · intro ⟨_,t,ht,hc,ha⟩
        have hh := (follow_correct g w.stem w.root t).mpr ht
        rw [hp] at hh
        have eq : s = t := Option.some.inj hh
        subst t
        exact ⟨(follow_correct g w.cycle s s).mpr hc,ha⟩
  · simp [h]

/-- Indexing relation for a finite sequence; used to specify the unrolled
infinite word without choosing a sentinel or partial array access. -/
def At : List Nat → Nat → Nat → Prop
  | [], _, _ => False
  | y :: _, 0, e => e = y
  | _ :: ys, i+1, e => At ys i e

theorem at_mem (xs : List Nat) (i e : Nat) (h : At xs i e) : e ∈ xs := by
  induction xs generalizing i with
  | nil => exact False.elim h
  | cons y ys ih =>
    cases i with
    | zero => exact List.mem_cons.mpr (Or.inl h)
    | succ i => exact List.mem_cons.mpr (Or.inr (ih i h))

theorem at_lt (xs : List Nat) (i e : Nat) (h : At xs i e) : i < xs.length := by
  induction xs generalizing i with
  | nil => exact False.elim h
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h' := ih i h
      simp only [List.length_cons]
      omega

theorem mem_at (xs : List Nat) (e : Nat) (h : e ∈ xs) : ∃ i, At xs i e := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    rcases List.mem_cons.mp h with he | hm
    · exact ⟨0, he⟩
    · obtain ⟨i, hi⟩ := ih hm
      exact ⟨i+1, hi⟩

/-- At each time, the finite stem occurs once, then the exact cycle repeats
forever. The cycle offset is bounded by the indexing relation At. -/
def Occurs (stem cycle : List Nat) (i e : Nat) : Prop :=
  At stem i e ∨ ∃ repetitions offset : Nat,
    i = stem.length + repetitions * cycle.length + offset ∧ At cycle offset e

def InfOften (p : Nat → Prop) : Prop := ∀ n, ∃ i, n ≤ i ∧ p i

def Recurs (stem cycle : List Nat) (r : Row) : Prop :=
  InfOften (fun i => ∃ e, Occurs stem cycle i e ∧ r e = true)

/-- Generalized Büchi/Streett scan over the nonempty cycle is exact for the
infinite repetition, including duplicate edge IDs and a nonempty stem. -/
theorem recurs_iff_hit (stem cycle : List Nat) (r : Row) (hne : cycle ≠ []) :
    Recurs stem cycle r ↔ Hit cycle r := by
  constructor
  · intro h
    obtain ⟨i,hi,e,ho,hr⟩ := h stem.length
    rcases ho with hp | ⟨_,j,_,hc⟩
    · have lt := at_lt stem i e hp
      omega
    · exact ⟨e,at_mem cycle j e hc,hr⟩
  · intro ⟨e,he,hr⟩ n
    obtain ⟨j,hj⟩ := mem_at cycle e he
    have pos : 0 < cycle.length := by
      cases cycle with
      | nil => exact False.elim (hne rfl)
      | cons _ _ => simp
    have bound : n ≤ n * cycle.length := by
      have le : 1 ≤ cycle.length := by omega
      have mul := Nat.mul_le_mul_left n le
      simpa using mul
    let i := stem.length + n * cycle.length + j
    refine ⟨i, ?_, e, Or.inr ⟨n,j,rfl,hj⟩,hr⟩
    dsimp [i]
    omega

def FairRun (stem cycle : List Nat) (required : List Row) (pairs : List (Row × Row)) : Prop :=
  (∀ r ∈ required, Recurs stem cycle r) ∧
  (∀ p ∈ pairs, Recurs stem cycle p.1 → Recurs stem cycle p.2)

theorem cycle_fair_iff (stem cycle : List Nat) (required : List Row)
    (pairs : List (Row × Row)) (hne : cycle ≠ []) :
    Accepted cycle required pairs ↔ FairRun stem cycle required pairs := by
  constructor
  · intro h
    refine ⟨fun r hr => (recurs_iff_hit stem cycle r hne).mpr (h.1 r hr), ?_⟩
    intro p hp he
    exact (recurs_iff_hit stem cycle p.2 hne).mpr
      (h.2 p hp ((recurs_iff_hit stem cycle p.1 hne).mp he))
  · intro h
    refine ⟨fun r hr => (recurs_iff_hit stem cycle r hne).mp (h.1 r hr), ?_⟩
    intro p hp he
    exact (recurs_iff_hit stem cycle p.2 hne).mp
      (h.2 p hp ((recurs_iff_hit stem cycle p.1 hne).mpr he))

theorem replay_sound (g : CSR) (w : Witness) (required : List Row) (pairs : List (Row × Row))
    (ok : replay g w required pairs = true) :
    w.root < g.roots ∧ w.cycle ≠ [] ∧
    (∃ s, Walk g w.root w.stem s ∧ Walk g s w.cycle s) ∧
    FairRun w.stem w.cycle required pairs := by
  obtain ⟨h,s,hp,hc,ha⟩ := (replay_correct g w required pairs).mp ok
  exact ⟨h.2.2.1,h.2.2.2,⟨s,hp,hc⟩,
    (cycle_fair_iff w.stem w.cycle required pairs h.2.2.2).mp ha⟩

/-- Every finite unrolling of the accepted lasso is a legal walk from a root. -/
theorem replay_unroll (g : CSR) (w : Witness) (required : List Row)
    (pairs : List (Row × Row)) (ok : replay g w required pairs = true) :
    ∃ s, ∀ n, Walk g w.root (w.stem ++ repeatCycle w.cycle n) s := by
  obtain ⟨_,s,hp,hc,_⟩ := (replay_correct g w required pairs).mp ok
  exact ⟨s,fun n => walk_append g w.stem (repeatCycle w.cycle n) w.root s s hp
    (walk_repeat g w.cycle s n hc)⟩

/-- Weak fairness encodes one required row (taken OR disabled) per class.
A disabled hit recurs precisely when the class is not continuously enabled
from some time onward; for a lasso the disjunction reduces to a cycle hit. -/
def weakRow (enabled taken : Row) : Row := fun e => taken e || !(enabled e)

def EventuallyContinuous (stem cycle : List Nat) (enabled : Row) : Prop :=
  ∃ n, ∀ i, n ≤ i → ∀ e, Occurs stem cycle i e → enabled e = true

theorem continuous_iff (stem cycle : List Nat) (enabled : Row) :
    EventuallyContinuous stem cycle enabled ↔
    ¬ Recurs stem cycle (fun e => !(enabled e)) := by
  classical
  constructor
  · intro ⟨n, hn⟩ recur
    obtain ⟨i,hi,e,hoe,hd⟩ := recur n
    have he := hn i hi e hoe
    simp [he] at hd
  · intro h
    apply Classical.byContradiction
    intro none
    apply h
    intro n
    apply Classical.byContradiction
    intro hn
    apply none
    refine ⟨n, ?_⟩
    intro i hi e hoe
    cases he : enabled e with
    | true => rfl
    | false => exact False.elim (hn ⟨i,hi,e,hoe,by simp [he]⟩)

theorem weak_row_correct (stem cycle : List Nat) (enabled taken : Row) (hne : cycle ≠ []) :
    Hit cycle (weakRow enabled taken) ↔
    (EventuallyContinuous stem cycle enabled → Recurs stem cycle taken) := by
  classical
  constructor
  · intro ⟨e,he,hr⟩ continuous
    have h := (continuous_iff stem cycle enabled).mp continuous
    have hr' : taken e = true ∨ (!(enabled e)) = true := by
      change (taken e || !(enabled e)) = true at hr
      rw [Bool.or_eq_true] at hr
      exact hr
    rcases hr' with ht | hd
    · exact (recurs_iff_hit stem cycle taken hne).mpr ⟨e,he,ht⟩
    · exact False.elim (h ((recurs_iff_hit stem cycle _ hne).mpr ⟨e,he,hd⟩))
  · intro h
    by_cases d : Recurs stem cycle (fun e => !(enabled e))
    · obtain ⟨e,he,hd⟩ := (recurs_iff_hit stem cycle _ hne).mp d
      exact ⟨e,he,by simp [weakRow,hd]⟩
    · obtain ⟨e,he,ht⟩ := (recurs_iff_hit stem cycle taken hne).mp
        (h ((continuous_iff stem cycle enabled).mpr d))
      exact ⟨e,he,by simp [weakRow,ht]⟩

/-- Safety of the Streett pruning rule (fair_cycle): if an accepting suffix
has no recurring response in a candidate component, its trigger cannot
recur. Thus there is a finite cutoff after which it avoids trigger edges.
This doesn't assume correctness of the concrete Kosaraju implementation. -/
theorem prune_safe (run : Nat → Nat) (trigger response : Row)
    (fair : InfOften (fun i => trigger (run i) = true) →
      InfOften (fun i => response (run i) = true))
    (absent : ∃ n, ∀ i, n ≤ i → response (run i) = false) :
    ∃ n, ∀ i, n ≤ i → trigger (run i) = false := by
  classical
  obtain ⟨k,hk⟩ := absent
  have noResponse : ¬ InfOften (fun i => response (run i) = true) := by
    intro h
    obtain ⟨i,hi,hr⟩ := h k
    rw [hk i hi] at hr
    cases hr
  apply Classical.byContradiction
  intro noCutoff
  apply noResponse
  apply fair
  intro n
  apply Classical.byContradiction
  intro noHit
  apply noCutoff
  refine ⟨n, ?_⟩
  intro i hi
  cases he : trigger (run i) with
  | false => rfl
  | true => exact False.elim (noHit ⟨i,hi,he⟩)

/-- Missing any required row on the entire suffix rules out a fair run;
finite stem occurrences of the row do not help. -/
theorem missing_required (run : Nat → Nat) (r : Row)
    (absent : ∃ n, ∀ i, n ≤ i → r (run i) = false) :
    ¬ InfOften (fun i => r (run i) = true) := by
  intro h
  obtain ⟨n,hn⟩ := absent
  obtain ⟨i,hi,hr⟩ := h n
  rw [hn i hi] at hr
  cases hr

/-- A semantic contract for a retained, reachable SCC.  The path premise
abstracts fair_link and the source premise abstracts CSR's reverse index.
Each path uses only retained internal edges. -/
structure Component (g : CSR) where
  member : Nat → Prop
  inside : List Nat
  src : Nat → Nat
  edgeSound : ∀ e ∈ inside, member (src e) ∧ member (g.targets e) ∧
    Legal g (src e) e
  link : ∀ u v, member u → member v → ∃ ws, Walk g u ws v ∧
    ∀ e ∈ ws, e ∈ inside

/-- The semantic witness construction visits each selected edge, links to
the next edge using only retained internal edges, and closes at the start. -/
theorem assemble (g : CSR) (c : Component g) (chosen : List Nat) (u v : Nat)
    (hu : c.member u) (hv : c.member v)
    (hchosen : ∀ e ∈ chosen, e ∈ c.inside) :
    ∃ ws, Walk g u ws v ∧ (∀ e ∈ chosen, e ∈ ws) ∧
      (∀ e ∈ ws, e ∈ c.inside) := by
  induction chosen generalizing u with
  | nil =>
    obtain ⟨ws, hw, hi⟩ := c.link u v hu hv
    exact ⟨ws,hw,by simp,hi⟩
  | cons e es ih =>
    have he := hchosen e (by simp)
    obtain ⟨hs,ht,legal⟩ := c.edgeSound e he
    obtain ⟨a,ha,hia⟩ := c.link u (c.src e) hu hs
    have hrest : ∀ x ∈ es, x ∈ c.inside :=
      fun x hx => hchosen x (List.mem_cons.mpr (Or.inr hx))
    obtain ⟨b,hb,hvisit,hib⟩ := ih (g.targets e) ht hrest
    have hstep : Walk g (c.src e) (e :: b) v := ⟨legal,hb⟩
    refine ⟨a ++ (e :: b), walk_append g a (e :: b) u (c.src e) v ha hstep, ?_, ?_⟩
    · intro x hx
      apply List.mem_append.mpr
      apply Or.inr
      rcases List.mem_cons.mp hx with eq | mem
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons.mpr (Or.inr (hvisit x mem))
    · intro x hx
      rcases List.mem_append.mp hx with ha' | hb'
      · exact hia x ha'
      · rcases List.mem_cons.mp hb' with eq | mem
        · subst x
          exact he
        · exact hib x mem

/-- Given the selection contract of fair_cycle (one required-row edge and
one response edge for each active pair, or an arbitrary internal edge if
nothing is selected), and the link/parent contracts, a replayable fair
cycle exists. The concrete implementation of these contracts is separate. -/
theorem component_witness (g : CSR) (c : Component g) (chosen : List Nat)
    (root start : Nat) (stem : List Nat) (required : List Row) (pairs : List (Row × Row))
    (hroot : root < g.roots) (hstem : Walk g root stem start)
    (hstart : c.member start) (hn : chosen ≠ [])
    (subset : ∀ e ∈ chosen, e ∈ c.inside)
    (requiredHit : ∀ r ∈ required, Hit chosen r)
    (responseHit : ∀ p ∈ pairs, Hit c.inside p.1 → Hit chosen p.2) :
    ∃ w : Witness, replay g w required pairs = true := by
  obtain ⟨ws,hw,hchosen,hinside⟩ :=
    assemble g c chosen start start hstart hstart subset
  have nonempty : ws ≠ [] := by
    intro eq
    cases chosen with
    | nil => exact hn rfl
    | cons x xs =>
      have hm := hchosen x (by simp)
      rw [eq] at hm
      exact List.not_mem_nil hm
  have accepted : Accepted ws required pairs := by
    constructor
    · intro r hr
      obtain ⟨e,he,h⟩ := requiredHit r hr
      exact ⟨e,hchosen e he,h⟩
    · intro p hp hit
      obtain ⟨e,he,h⟩ := hit
      obtain ⟨t,ht,htr⟩ := responseHit p hp ⟨e,hinside e he,h⟩
      exact ⟨t,hchosen t ht,htr⟩
  let w : Witness := ⟨true,true,root,stem,ws⟩
  refine ⟨w,(replay_correct g w required pairs).mpr ?_⟩
  exact ⟨⟨rfl,rfl,hroot,nonempty⟩,start,hstem,hw,accepted⟩

#print axioms SanguineFair.legal_iff_row
#print axioms SanguineFair.assemble
#print axioms SanguineFair.component_witness
#print axioms SanguineFair.follow_correct
#print axioms SanguineFair.walk_append
#print axioms SanguineFair.walk_repeat
#print axioms SanguineFair.replay_unroll
#print axioms SanguineFair.acceptance_correct
#print axioms SanguineFair.replay_correct
#print axioms SanguineFair.recurs_iff_hit
#print axioms SanguineFair.cycle_fair_iff
#print axioms SanguineFair.replay_sound
#print axioms SanguineFair.weak_row_correct
#print axioms SanguineFair.prune_safe
#print axioms SanguineFair.missing_required

end SanguineFair
