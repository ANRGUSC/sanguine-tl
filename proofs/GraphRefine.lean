import Std

/-!
Source-oriented graph primitives for core/graph.blood at
fc6cce4f9c3de88f3a391bb5a2eb62899ab6e1d2. The finite list map below
models successful, lawful Eq/Hash lookup, NOT the hash table runtime.
The append operations are normal-return Nat-indexed analogues of the
Blood Vec operations. Allocation, u64 representability, callbacks and a
formal source-to-model simulation remain separate obligations.

BfsPrefix and Returned model actual guard, callback and row-commit order.
finite_complete_graph proves existence of a complete return when the
nonempty initialized system has finitely many reachable states with all
limits disabled. return_with_cap provides normal-return existence for
a positive state limit. complete_rows, partial_rows, returned_shortest,
returned_replay and changed_replay_sound cover graph and witness semantics.

Closest checked source proofs in ANRGUSC/stateright-tl at
5b822db061c6e71be3a18e3ead3182fae04a688b, verification/lean/Proofs/:
Numbering.lean Numbered.ext/all (stable vector IDs), Product.lean
Covered.mono and explore_loop_spec (inductive processed prefix),
Replay.lean Walk.facts and follow_loop_spec (endpoint replay),
Rows.lean atom_row_loop_spec (indexed append) and Roots.lean safe_succ
(first violating index). The abstract product search does not itself
prove BFS layer minimality, repeated-slot fidelity or truncation here.
These use the specific queue, callback and refusal invariants below.
-/
namespace SanguineGraphRefine

variable {S A : Type}

/-- Total optional lookup: do not turn invalid indices into default values. -/
def at? : List S → Nat → Option S
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i+1 => at? xs i

/-- First position in the admission sequence, irrespective of hash collisions. -/
def findId [DecidableEq S] (s : S) : List S → Option Nat
  | [] => none
  | x :: xs => if s = x then some 0 else (findId s xs).map Nat.succ

theorem findId_none [DecidableEq S] (s : S) (xs : List S) :
    findId s xs = none ↔ s ∉ xs := by
  induction xs with
  | nil => simp [findId]
  | cons x xs ih =>
    by_cases h : s = x
    · simp [findId, h]
    · cases hq : findId s xs <;> simp [findId, h, hq] at * <;> assumption

theorem findId_at [DecidableEq S] (s : S) (xs : List S) (i : Nat)
    (h : findId s xs = some i) : at? xs i = some s ∧ i < xs.length := by
  induction xs generalizing i with
  | nil => simp [findId] at h
  | cons x xs ih =>
    by_cases he : s = x
    · subst x
      simp [findId] at h
      subst i
      simp [at?]
    · cases hq : findId s xs with
      | none => simp [findId, he, hq] at h
      | some j =>
        simp [findId, he, hq] at h
        subst i
        obtain ⟨ha, hb⟩ := ih j hq
        exact ⟨ha, by simp only [List.length_cons]; omega⟩

theorem at_append_left (xs ys : List S) (i : Nat) (h : i < xs.length) :
    at? (xs ++ ys) i = at? xs i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      exact ih i (by simp only [List.length_cons] at h; omega)

theorem at_append_new (xs : List S) (x : S) :
    at? (xs ++ [x]) xs.length = some x := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact ih

theorem findId_stable [DecidableEq S] (s : S) (xs ys : List S) (i : Nat)
    (h : findId s xs = some i) : findId s (xs ++ ys) = some i := by
  induction xs generalizing i with
  | nil => simp [findId] at h
  | cons x xs ih =>
    by_cases he : s = x
    · simpa [findId, he] using h
    · cases hq : findId s xs with
      | none => simp [findId, he, hq] at h
      | some j =>
        simp [findId, he, hq] at h
        have ht := ih j hq
        simp [findId, he, ht, h]

theorem findId_fresh [DecidableEq S] (s : S) (xs : List S)
    (h : findId s xs = none) : findId s (xs ++ [s]) = some xs.length := by
  induction xs with
  | nil => simp [findId]
  | cons x xs ih =>
    by_cases he : s = x
    · simp [findId, he] at h
    · cases hq : findId s xs with
      | none =>
        have ht := ih hq
        simp [findId, he, ht]
      | some j => simp [findId, he, hq] at h

/-- Inserting an unseen state assigns the prior length; otherwise reuse the ID. -/
def intern [DecidableEq S] (xs : List S) (s : S) : Nat × List S :=
  match findId s xs with
  | some i => (i, xs)
  | none => (xs.length, xs ++ [s])

theorem intern_lookup [DecidableEq S] (xs : List S) (s : S) :
    at? (intern xs s).2 (intern xs s).1 = some s ∧
    findId s (intern xs s).2 = some (intern xs s).1 ∧
    (intern xs s).1 < (intern xs s).2.length := by
  cases h : findId s xs with
  | none =>
    simp [intern, h, at_append_new, findId_fresh s xs h]
  | some i =>
    obtain ⟨ha,hb⟩ := findId_at s xs i h
    simp [intern, h, ha, hb]

theorem intern_prefix [DecidableEq S] (xs : List S) (s : S) :
    (intern xs s).2 = xs ∨ (intern xs s).2 = xs ++ [s] := by
  cases h : findId s xs <;> simp [intern, h]

theorem intern_preserves_old [DecidableEq S] (xs : List S) (s : S) (i : Nat)
    (h : i < xs.length) : at? (intern xs s).2 i = at? xs i := by
  rcases intern_prefix xs s with h₁ | h₂
  · rw [h₁]
  · rw [h₂]
    exact at_append_left xs [s] i h

theorem intern_unique [DecidableEq S] (xs : List S) (s : S) (nd : xs.Nodup) :
    (intern xs s).2.Nodup := by
  cases h : findId s xs with
  | some i => simpa [intern, h] using nd
  | none =>
    have hn := (findId_none s xs).mp h
    simp [intern, h, List.nodup_append, nd]
    intro a ha eq
    subst a
    exact hn ha

/-- The root loop tests equality BEFORE the state cap, so a duplicate at
exactly-full capacity is not a genuine cut. none denotes a refused root. -/
def admitRoot [DecidableEq S] (limit : Nat) (xs : List S) (s : S) : Option (List S) :=
  match findId s xs with
  | some _ => some xs
  | none => if limit ≠ 0 ∧ limit ≤ xs.length then none else some (xs ++ [s])

theorem root_duplicate [DecidableEq S] (limit : Nat) (xs : List S) (s : S)
    (h : s ∈ xs) : admitRoot limit xs s = some xs := by
  cases hq : findId s xs with
  | some i => simp [admitRoot, hq]
  | none => exact False.elim ((findId_none s xs).mp hq h)

theorem root_cut_exact [DecidableEq S] (limit : Nat) (xs : List S) (s : S) :
    admitRoot limit xs s = none ↔ s ∉ xs ∧ limit ≠ 0 ∧ limit ≤ xs.length := by
  cases hq : findId s xs with
  | some i =>
    have hm : s ∈ xs := by
      by_cases hp : s ∈ xs
      · exact hp
      · have hh := (findId_none s xs).mpr hp
        rw [hq] at hh
        cases hh
    simp [admitRoot, hq, hm]
  | none =>
    have hm := (findId_none s xs).mp hq
    by_cases cap : limit ≠ 0 ∧ limit ≤ xs.length <;> simp [admitRoot, hq, hm, cap]

/-- Budget bounds are inductive; exact equality of the current length to the
cap is allowed, and a zero cap means unlimited. -/
def Bounded (limit length : Nat) : Prop := limit = 0 ∨ length ≤ limit

theorem root_admission_bounded [DecidableEq S] (limit : Nat) (xs ys : List S) (s : S)
    (hb : Bounded limit xs.length) (h : admitRoot limit xs s = some ys) :
    Bounded limit ys.length ∧ ys.Nodup = xs.Nodup := by
  cases hq : findId s xs with
  | some i =>
    simp [admitRoot, hq] at h
    subst ys
    exact ⟨hb, rfl⟩
  | none =>
    by_cases cap : limit ≠ 0 ∧ limit ≤ xs.length
    · simp [admitRoot, hq, cap] at h
    · simp [admitRoot, hq, cap] at h
      subst ys
      have hn := (findId_none s xs).mp hq
      constructor
      · unfold Bounded at *
        by_cases z : limit = 0
        · exact Or.inl z
        · right
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
      · apply propext
        simp [List.nodup_append]
        intro _ a ha eq
        subst a
        exact hn ha

/-- End offsets arise by appending actual edge counts in nondecreasing
order. At initialization a single zero is the only boundary. -/
inductive OffsetLog : List Nat → Nat → Prop where
  | init : OffsetLog [0] 0
  | snoc {xs : List Nat} {last next : Nat} :
      OffsetLog xs last → last ≤ next → OffsetLog (xs ++ [next]) next

theorem offsets_nonempty {xs : List Nat} {n : Nat} (h : OffsetLog xs n) :
    xs ≠ [] := by
  cases h <;> simp

theorem offsets_final {xs : List Nat} {n : Nat} (h : OffsetLog xs n) :
    xs.getLast? = some n := by
  cases h <;> simp

/-- A ghost slot vector tracks the original callback slot, not compressed
CSR position. The Blood implementation stores this only for parent edges. -/
structure EdgeBuffer (A : Type) where
  offsets : List Nat
  targets : List Nat
  actions : List A
  slots : List Nat

def BufferOK (b : EdgeBuffer A) (last : Nat) : Prop :=
  OffsetLog b.offsets last ∧ last ≤ b.targets.length ∧
    b.targets.length = b.actions.length ∧ b.targets.length = b.slots.length

def newBuffer : EdgeBuffer A := ⟨[0], [], [], []⟩

theorem newBuffer_ok : BufferOK (newBuffer : EdgeBuffer A) 0 :=
  ⟨.init, Nat.le_refl _, rfl, rfl⟩

/-- Only successful admitted transitions append an edge. No offset is
committed until completion (possibly truncation) of the source row. -/
def emit (b : EdgeBuffer A) (t : Nat) (a : A) (j : Nat) : EdgeBuffer A :=
  { b with targets := b.targets ++ [t], actions := b.actions ++ [a],
           slots := b.slots ++ [j] }

theorem emit_ok (b : EdgeBuffer A) (last t : Nat) (a : A) (j : Nat)
    (h : BufferOK b last) : BufferOK (emit b t a j) last := by
  rcases h with ⟨ho,hl,ha,hs⟩
  unfold BufferOK emit
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact ⟨ho,by omega,by omega,by omega⟩

/-- The exact incoming edge ID is the pre-append length, even with duplicate
targets/actions or failed earlier callback slots. -/
theorem emit_at_new (b : EdgeBuffer A) (last t : Nat) (a : A) (j : Nat)
    (h : BufferOK b last) :
    at? (emit b t a j).targets b.targets.length = some t ∧
    at? (emit b t a j).actions b.targets.length = some a ∧
    at? (emit b t a j).slots b.targets.length = some j := by
  rcases h with ⟨_,_,ha,hs⟩
  unfold emit
  exact ⟨at_append_new b.targets t, by rw [ha]; exact at_append_new b.actions a,
     by rw [hs]; exact at_append_new b.slots j⟩

def closeRow (b : EdgeBuffer A) : EdgeBuffer A :=
  { b with offsets := b.offsets ++ [b.targets.length] }

theorem closeRow_ok (b : EdgeBuffer A) (last : Nat) (h : BufferOK b last) :
    BufferOK (closeRow b) b.targets.length := by
  obtain ⟨ho,hl,ha,hs⟩ := h
  exact ⟨.snoc ho hl, Nat.le_refl _, ha, hs⟩

/-- The final while loop adds empty rows until states.length+1 offsets.
A row of a partially expanded source is closed first; padding introduces
no fabricated target, action or slot. -/
def padRows : Nat → EdgeBuffer A → EdgeBuffer A
  | 0, b => b
  | k+1, b => padRows k (closeRow b)

theorem padding (k : Nat) (b : EdgeBuffer A) (h : BufferOK b b.targets.length) :
    BufferOK (padRows k b) b.targets.length ∧
    (padRows k b).offsets.length = b.offsets.length + k ∧
    (padRows k b).targets = b.targets ∧
    (padRows k b).actions = b.actions ∧ (padRows k b).slots = b.slots := by
  induction k generalizing b with
  | zero => exact ⟨h,by simp [padRows],rfl,rfl,rfl⟩
  | succ k ih =>
    let c := closeRow b
    have hc : BufferOK c c.targets.length := closeRow_ok b b.targets.length h
    obtain ⟨hok,hlen,ht,ha,hs⟩ := ih c hc
    change BufferOK (padRows k c) b.targets.length ∧
      (padRows k c).offsets.length = b.offsets.length + (k+1) ∧
      (padRows k c).targets = b.targets ∧ (padRows k c).actions = b.actions ∧
      (padRows k c).slots = b.slots
    have he : c.offsets.length = b.offsets.length + 1 := by simp [c, closeRow]
    exact ⟨hok,by omega,ht,ha,hs⟩

/-- Ghost ranks are attached to parent metadata in the mathematical table.
Blood records parent, incoming edge and original slot in aligned arrays. -/
structure ParentEntry where
  parent : Nat
  incoming : Nat
  slot : Nat
  rank : Nat

def ParentOK (roots : Nat) (entries : List ParentEntry) : Prop :=
  ∀ i e, at? entries i = some e →
    if i < roots then e.parent = i ∧ e.rank = 0
    else e.parent < i ∧ ∃ p, at? entries e.parent = some p ∧ e.rank = p.rank + 1

/-- Source path walks backwards and reverses. Appending on the recursive
return is equivalent to that reversal. Fuel is at least the initial ID+1;
the parent-decrease guard is tested, not assumed by the implementation. -/
def parentPath (entries : List ParentEntry) (roots : Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | fuel+1, i =>
    match at? entries i with
    | none => none
    | some e =>
      if i < roots then some [i]
      else if e.parent < i then
        (parentPath entries roots fuel e.parent).map (fun xs => xs ++ [i])
      else none

/-- Every adjacent pair of a constructed path matches the actual stored
parent, hence the incoming edge and slot can be linked by CSR invariants. -/
inductive ParentWalk (entries : List ParentEntry) (roots : Nat) :
    List Nat → Nat → Prop where
  | root {i e} : at? entries i = some e → i < roots →
      ParentWalk entries roots [i] i
  | step {i e xs} : at? entries i = some e → roots ≤ i →
      ParentWalk entries roots xs e.parent →
      ParentWalk entries roots (xs ++ [i]) i

theorem parent_path_exact (entries : List ParentEntry) (roots : Nat)
    (ok : ParentOK roots entries) (fuel : Nat) :
    ∀ i e, i < fuel → at? entries i = some e →
      ∃ xs, parentPath entries roots fuel i = some xs ∧
        ParentWalk entries roots xs i ∧ xs.length = e.rank + 1 := by
  induction fuel with
  | zero => intro i e hi; omega
  | succ fuel ih =>
    intro i e hi he
    have hvalid := ok i e he
    by_cases hr : i < roots
    · have hv : e.parent = i ∧ e.rank = 0 := by simpa [hr] using hvalid
      have hz := hv.2
      exact ⟨[i],by simp [parentPath, he, hr],.root he hr,by simp [hz]⟩
    · have hp : e.parent < i ∧ ∃ p, at? entries e.parent = some p ∧ e.rank = p.rank + 1 := by
        simpa [hr] using hvalid
      obtain ⟨p, hpget, hrank⟩ := hp.2
      obtain ⟨xs, hpath, hwalk, hlen⟩ := ih e.parent p (by omega) hpget
      refine ⟨xs ++ [i], ?_, .step he (by omega) hwalk, ?_⟩
      · simp [parentPath, he, hr, hp.1, hpath]
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega

theorem parent_walk_last {entries : List ParentEntry} {roots i : Nat} {xs : List Nat}
    (h : ParentWalk entries roots xs i) : xs.getLast? = some i := by
  cases h <;> simp

/-- Guard priority of source lines 75–97: failed model step skips;
successful step checks edge capacity before lookup; for unseen target
only, check depth and state capacities. -/
structure Limits where
  states : Nat
  edges : Nat
  depth : Nat

def full (limit used : Nat) : Bool := decide (limit ≠ 0 ∧ limit ≤ used)

inductive Decision (S : Type) where
  | skip
  | cutEdge
  | cutNew
  | old (i : Nat)
  | fresh (s : S)
  deriving DecidableEq

def classify [DecidableEq S] (lim : Limits) (xs : List S) (edgeCount level : Nat) :
    Option S → Decision S
  | none => .skip
  | some s =>
    if full lim.edges edgeCount then .cutEdge
    else match findId s xs with
      | some i => .old i
      | none =>
        if full lim.depth level || full lim.states xs.length
        then .cutNew else .fresh s

theorem failed_step_skips [DecidableEq S] (lim : Limits) (xs : List S)
    (edgeCount level : Nat) :
    classify lim xs edgeCount level none = .skip := rfl

theorem edge_cut_precedes_lookup [DecidableEq S] (lim : Limits) (xs : List S)
    (s : S) (edgeCount level : Nat) (h : full lim.edges edgeCount = true) :
    classify lim xs edgeCount level (some s) = .cutEdge := by
  simp [classify, h]

theorem old_at_depth_cap [DecidableEq S] (lim : Limits) (xs : List S) (s : S)
    (edgeCount level i : Nat) (he : full lim.edges edgeCount = false)
    (hi : findId s xs = some i) :
    classify lim xs edgeCount level (some s) = .old i := by
  simp [classify, he, hi]

theorem new_target_cut_exact [DecidableEq S] (lim : Limits) (xs : List S)
    (s : S) (edgeCount level : Nat) (he : full lim.edges edgeCount = false)
    (hi : findId s xs = none) :
    classify lim xs edgeCount level (some s) = .cutNew ↔
      full lim.depth level = true ∨ full lim.states xs.length = true := by
  cases hd : full lim.depth level <;> cases hs : full lim.states xs.length <;>
    simp [classify, he, hi, hd, hs]

theorem fresh_rank_bound (lim : Limits) (xsLength edgeCount level : Nat)
    (he : full lim.edges edgeCount = false)
    (hs : full lim.states xsLength = false)
    (hd : full lim.depth level = false) :
    Bounded lim.edges (edgeCount+1) ∧ Bounded lim.states (xsLength+1) ∧
      Bounded lim.depth (level+1) := by
  have next (limit used : Nat) (h : full limit used = false) : Bounded limit (used+1) := by
    by_cases hz : limit = 0
    · exact Or.inl hz
    · have hn : ¬ (limit ≤ used) := by simpa [full, hz] using h
      exact Or.inr (by omega)
  exact ⟨next lim.edges edgeCount he, next lim.states xsLength hs, next lim.depth level hd⟩

/-- A single normal successful edge append, including state ID, metadata,
slot and rank chosen by the preceding source guard. This is an explicit
local state update; the loop invariants must establish its precondition. -/
structure AdmissionBuffer (S A : Type) where
  states : List S
  entries : List ParentEntry
  edges : EdgeBuffer A

def addOld (b : AdmissionBuffer S A) (i : Nat) (a : A) (j : Nat) :
    AdmissionBuffer S A := { b with edges := emit b.edges i a j }

def addFresh (b : AdmissionBuffer S A) (head level : Nat) (s : S) (a : A) (j : Nat) :
    AdmissionBuffer S A :=
  let ent : ParentEntry := ⟨head, b.edges.targets.length, j, level+1⟩
  ⟨b.states ++ [s], b.entries ++ [ent], emit b.edges b.states.length a j⟩

theorem fresh_parent_metadata (b : AdmissionBuffer S A) (head level : Nat)
    (s : S) (a : A) (j : Nat) (align : b.states.length = b.entries.length) :
    at? (addFresh b head level s a j).states b.states.length = some s ∧
    at? (addFresh b head level s a j).entries b.states.length =
      some ⟨head, b.edges.targets.length, j, level+1⟩ := by
  constructor
  · exact at_append_new b.states s
  · unfold addFresh
    rw [align]
    exact at_append_new b.entries _

theorem fresh_buffer_ok (b : AdmissionBuffer S A) (last head level : Nat)
    (s : S) (a : A) (j : Nat) (align : b.states.length = b.entries.length)
    (h : BufferOK b.edges last) :
    BufferOK (addFresh b head level s a j).edges last ∧
      (addFresh b head level s a j).states.length = (addFresh b head level s a j).entries.length := by
  exact ⟨emit_ok b.edges last b.states.length a j h,
    by simp [addFresh, align]⟩

#print axioms edge_cut_precedes_lookup
#print axioms old_at_depth_cap
#print axioms new_target_cut_exact
#print axioms fresh_rank_bound
#print axioms fresh_parent_metadata
#print axioms fresh_buffer_ok

theorem at_some_lt (xs : List S) (i : Nat) (s : S) (h : at? xs i = some s) :
    i < xs.length := by
  induction xs generalizing i with
  | nil => simp [at?] at h
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi := ih i h
      simp only [List.length_cons]
      omega

/-- Every fresh state gets a parent carrying the source row's rank.
The old parent-chain facts survive admission, and the new entry establishes
the exact rank recurrence used by parent_path_exact. -/
theorem fresh_parents_ok (b : AdmissionBuffer S A) (roots head level : Nat)
    (s : S) (a : A) (j : Nat) (p : ParentEntry)
    (ok : ParentOK roots b.entries)
    (allRoots : roots ≤ b.entries.length)
    (hhead : at? b.entries head = some p) (hlevel : p.rank = level) :
    ParentOK roots (addFresh b head level s a j).entries := by
  let ent : ParentEntry := ⟨head, b.edges.targets.length, j, level+1⟩
  change ParentOK roots (b.entries ++ [ent])
  intro i e hi
  have hiBound := at_some_lt _ _ _ hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hiBound
  by_cases old : i < b.entries.length
  · have oldGet : at? b.entries i = some e := by
      rw [at_append_left b.entries [ent] i old] at hi
      exact hi
    have h := ok i e oldGet
    by_cases hr : i < roots
    · simpa [hr] using h
    · have hs : e.parent < i ∧ ∃ p, at? b.entries e.parent = some p ∧ e.rank = p.rank+1 := by
        simpa [hr] using h
      obtain ⟨q,hq,hRank⟩ := hs.2
      have getNew : at? (b.entries ++ [ent]) e.parent = some q := by
        rw [at_append_left b.entries [ent] e.parent (by omega)]
        exact hq
      simp only [ite_eq_right hr, hs.1, true_and]
      exact ⟨q,getNew,hRank⟩
  · have eq : i = b.entries.length := by omega
    subst i
    rw [at_append_new] at hi
    have eqe : ent = e := Option.some.inj hi
    subst e
    have hheadBound := at_some_lt _ _ _ hhead
    have hr : ¬ b.entries.length < roots := by omega
    have hget : at? (b.entries ++ [ent]) head = some p := by
      rw [at_append_left b.entries [ent] head hheadBound]
      exact hhead
    simp only [ite_eq_right hr]
    exact ⟨hheadBound,p,hget,by simp [ent,hlevel]⟩

/-- Every committed CSR boundary is bounded by its last edge count. -/
theorem offsets_bounded {xs : List Nat} {last : Nat} (h : OffsetLog xs last) :
    ∀ i a, at? xs i = some a → a ≤ last := by
  induction h with
  | init =>
    intro i a hi
    cases i with
    | zero =>
      change some 0 = some a at hi
      have ha : 0 = a := Option.some.inj hi
      omega
    | succ i => simp [at?] at hi
  | @snoc xs last next h hl ih =>
    intro i a hi
    have hb := at_some_lt _ _ _ hi
    simp only [List.length_append,List.length_cons,List.length_nil] at hb
    by_cases old : i < xs.length
    · rw [at_append_left xs [next] i old] at hi
      exact Nat.le_trans (ih i a hi) hl
    · have eq : i = xs.length := by omega
      subst i
      rw [at_append_new] at hi
      have ha := Option.some.inj hi
      omega

theorem offsets_monotone {xs : List Nat} {last : Nat} (h : OffsetLog xs last) :
    ∀ i j a b, i ≤ j → at? xs i = some a → at? xs j = some b → a ≤ b := by
  induction h with
  | init =>
    intro i j a b hij hi hj
    have hbi := at_some_lt _ _ _ hi
    have hbj := at_some_lt _ _ _ hj
    have ei : i = 0 := by simp at hbi; omega
    have ej : j = 0 := by simp at hbj; omega
    subst i
    subst j
    have eq : a = b := Option.some.inj (hi.symm.trans hj)
    omega
  | @snoc xs last next h hlo ih =>
    intro i j a b hij hi hj
    have hbj := at_some_lt _ _ _ hj
    simp only [List.length_append,List.length_cons,List.length_nil] at hbj
    by_cases oldj : j < xs.length
    · rw [at_append_left xs [next] i (by omega)] at hi
      rw [at_append_left xs [next] j oldj] at hj
      exact ih i j a b hij hi hj
    · have ej : j = xs.length := by omega
      subst j
      rw [at_append_new] at hj
      have eb := Option.some.inj hj
      by_cases oldi : i < xs.length
      · rw [at_append_left xs [next] i oldi] at hi
        have hb := offsets_bounded h i a hi
        omega
      · have ei : i = xs.length := by omega
        subst i
        rw [at_append_new] at hi
        have ea := Option.some.inj hi
        omega

#print axioms offsets_bounded
#print axioms offsets_monotone

#print axioms fresh_parents_ok

#print axioms parent_path_exact
#print axioms parent_walk_last

#print axioms intern_lookup
#print axioms intern_unique
#print axioms intern_preserves_old
#print axioms root_cut_exact
#print axioms root_admission_bounded
#print axioms emit_ok
#print axioms emit_at_new
#print axioms closeRow_ok
#print axioms padding

/-- Scan exactly the supplied original callback slots. A cut flags the
current row incomplete and stops at once, retaining its admitted prefix.
This is still a list-based source analogue, not native execution. -/
def scanSlots [DecidableEq S] (step : S → A → Option S) (lim : Limits)
    (source : S) (head level : Nat) : Nat → List A → AdmissionBuffer S A →
      Bool × AdmissionBuffer S A
  | _ , [], b => (true, b)
  | j, a :: rest, b =>
      match classify lim b.states b.edges.targets.length level (step source a) with
      | .skip => scanSlots step lim source head level (j+1) rest b
      | .cutEdge => (false, b)
      | .cutNew => (false, b)
      | .old i => scanSlots step lim source head level (j+1) rest (addOld b i a j)
      | .fresh t => scanSlots step lim source head level (j+1) rest
          (addFresh b head level t a j)

theorem scanSlots_ok [DecidableEq S] (step : S → A → Option S) (lim : Limits)
    (source : S) (head level last : Nat) (slots : List A) :
    ∀ j (b : AdmissionBuffer S A), BufferOK b.edges last →
      b.states.length = b.entries.length →
      BufferOK (scanSlots step lim source head level j slots b).2.edges last ∧
      (scanSlots step lim source head level j slots b).2.states.length =
      (scanSlots step lim source head level j slots b).2.entries.length := by
  induction slots with
  | nil => intro j b h ha; exact ⟨h,ha⟩
  | cons a rest ih =>
    intro j b h ha
    cases hd : classify lim b.states b.edges.targets.length level (step source a) with
    | skip =>
      simpa [scanSlots, hd] using ih (j+1) b h ha
    | cutEdge => simpa [scanSlots, hd] using And.intro h ha
    | cutNew => simpa [scanSlots, hd] using And.intro h ha
    | old i =>
      have he : BufferOK (addOld b i a j).edges last := emit_ok b.edges last i a j h
      have hal : (addOld b i a j).states.length = (addOld b i a j).entries.length := ha
      simpa [scanSlots, hd] using ih (j+1) (addOld b i a j) he hal
    | fresh t =>
      obtain ⟨he,hal⟩ := fresh_buffer_ok b last head level t a j ha h
      simpa [scanSlots, hd] using ih (j+1) (addFresh b head level t a j) he hal

/-- Independently of whether a cut occurred, the row end is committed once.
The subsequent padding loop can therefore use the resulting final edge count. -/
theorem scanSlots_close_ok [DecidableEq S] (step : S → A → Option S) (lim : Limits)
    (source : S) (head level last j : Nat) (slots : List A)
    (b : AdmissionBuffer S A) (h : BufferOK b.edges last)
    (ha : b.states.length = b.entries.length) :
    let out := (scanSlots step lim source head level j slots b).2
    BufferOK (closeRow out.edges) out.edges.targets.length ∧
      out.states.length = out.entries.length := by
  obtain ⟨hb,he⟩ := scanSlots_ok step lim source head level last slots j b h ha
  exact ⟨closeRow_ok _ _ hb,he⟩

#print axioms scanSlots_ok
#print axioms scanSlots_close_ok

/-- Prefix of old parent entries survives scanning any sequence of slots. -/
theorem scanSlots_prefix [DecidableEq S] (step : S → A → Option S) (lim : Limits)
    (source : S) (head level : Nat) (slots : List A) :
    ∀ j (b : AdmissionBuffer S A),
      b.entries.length ≤ (scanSlots step lim source head level j slots b).2.entries.length ∧
      ∀ i, i < b.entries.length →
        at? (scanSlots step lim source head level j slots b).2.entries i = at? b.entries i := by
  induction slots with
  | nil =>
    intro j b
    exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  | cons a rest ih =>
    intro j b
    cases hd : classify lim b.states b.edges.targets.length level (step source a) with
    | skip => simpa [scanSlots,hd] using ih (j+1) b
    | cutEdge => simp [scanSlots,hd]
    | cutNew => simp [scanSlots,hd]
    | old i => simpa [scanSlots,hd,addOld] using ih (j+1) (addOld b i a j)
    | fresh t =>
      let c := addFresh b head level t a j
      have hc : c.entries.length = b.entries.length + 1 := by simp [c,addFresh]
      obtain ⟨hb,hget⟩ := ih (j+1) c
      simp only [scanSlots,hd]
      change b.entries.length ≤ (scanSlots step lim source head level (j+1) rest c).2.entries.length ∧ _
      constructor
      · omega
      · intro i hi
        rw [hget i (by omega)]
        exact at_append_left _ _ i hi

/-- Scanning one row preserves the parent invariant and the source head's
rank lookup, including already-seen targets or a truncated slot sequence. -/
theorem scanSlots_parents [DecidableEq S] (step : S → A → Option S) (lim : Limits)
    (source : S) (head level roots : Nat) (slots : List A) :
    ∀ j (b : AdmissionBuffer S A) (p : ParentEntry),
      ParentOK roots b.entries → roots ≤ b.entries.length →
      at? b.entries head = some p → p.rank = level →
      ParentOK roots (scanSlots step lim source head level j slots b).2.entries := by
  induction slots with
  | nil => intro j b p ok _ _ _; exact ok
  | cons a rest ih =>
    intro j b p ok hr hh hl
    cases hd : classify lim b.states b.edges.targets.length level (step source a) with
    | skip => simpa [scanSlots,hd] using ih (j+1) b p ok hr hh hl
    | cutEdge => simpa [scanSlots,hd] using ok
    | cutNew => simpa [scanSlots,hd] using ok
    | old i =>
      simpa [scanSlots,hd,addOld] using ih (j+1) (addOld b i a j) p ok hr hh hl
    | fresh t =>
      let c := addFresh b head level t a j
      have hc := fresh_parents_ok b roots head level t a j p ok hr hh hl
      have hlen : c.entries.length = b.entries.length+1 := by simp [c,addFresh]
      have hget : at? c.entries head = some p := by
        change at? (b.entries ++ [_]) head = some p
        rw [at_append_left _ _ head (at_some_lt _ _ _ hh)]
        exact hh
      have hnext := ih (j+1) c p hc (by omega) hget hl
      simpa [scanSlots,hd,c] using hnext

#print axioms scanSlots_prefix
#print axioms scanSlots_parents

/-- While a row is open, offsets do not change. Each original slot
can append at most one edge, even when a cut stops the scan early. -/
theorem scanSlots_edge_count [DecidableEq S] (step : S → A → Option S) (lim : Limits)
    (source : S) (head level : Nat) (slots : List A) :
    ∀ j (b : AdmissionBuffer S A),
      let out := (scanSlots step lim source head level j slots b).2.edges
      out.offsets = b.edges.offsets ∧
      b.edges.targets.length ≤ out.targets.length ∧
      out.targets.length ≤ b.edges.targets.length + slots.length := by
  induction slots with
  | nil => intro j b; simp [scanSlots]
  | cons a rest ih =>
    intro j b
    cases hd : classify lim b.states b.edges.targets.length level (step source a) with
    | skip =>
      obtain ⟨ho,hlo,hhi⟩ := ih (j+1) b
      simp only [scanSlots,hd,List.length_cons]
      exact ⟨ho,hlo,by omega⟩
    | cutEdge => simp [scanSlots,hd]
    | cutNew => simp [scanSlots,hd]
    | old i =>
      let c := addOld b i a j
      obtain ⟨ho,hlo,hhi⟩ := ih (j+1) c
      have hlen : c.edges.targets.length = b.edges.targets.length + 1 := by
        simp [c,addOld,emit]
      simp only [scanSlots,hd,List.length_cons]
      change (scanSlots step lim source head level (j+1) rest c).2.edges.offsets = b.edges.offsets ∧
        b.edges.targets.length ≤ (scanSlots step lim source head level (j+1) rest c).2.edges.targets.length ∧
        (scanSlots step lim source head level (j+1) rest c).2.edges.targets.length ≤
          b.edges.targets.length + (rest.length+1)
      rw [hlen] at hlo hhi
      exact ⟨ho,by omega,by omega⟩
    | fresh t =>
      let c := addFresh b head level t a j
      obtain ⟨ho,hlo,hhi⟩ := ih (j+1) c
      have hlen : c.edges.targets.length = b.edges.targets.length + 1 := by
        simp [c,addFresh,emit]
      simp only [scanSlots,hd,List.length_cons]
      change (scanSlots step lim source head level (j+1) rest c).2.edges.offsets = b.edges.offsets ∧
        b.edges.targets.length ≤ (scanSlots step lim source head level (j+1) rest c).2.edges.targets.length ∧
        (scanSlots step lim source head level (j+1) rest c).2.edges.targets.length ≤
          b.edges.targets.length + (rest.length+1)
      rw [hlen] at hlo hhi
      exact ⟨ho,by omega,by omega⟩

#print axioms scanSlots_edge_count

/-- Root loop, including distinct-root budget truncation. The returned flag
only says the list was traversed; the explore-level empty-root gate is separate. -/
def seedStates [DecidableEq S] (limit : Nat) : List S → List S → Bool × List S
  | [] , xs => (true,xs)
  | s :: rest, xs =>
    match admitRoot limit xs s with
    | none => (false,xs)
    | some ys => seedStates limit rest ys

theorem roots_seed_bounded [DecidableEq S] (limit : Nat) (roots : List S) :
    ∀ xs, Bounded limit xs.length → xs.Nodup →
      Bounded limit (seedStates limit roots xs).2.length ∧
      (seedStates limit roots xs).2.Nodup := by
  induction roots with
  | nil => intro xs hb hn; exact ⟨hb,hn⟩
  | cons r rs ih =>
    intro xs hb hn
    cases h : admitRoot limit xs r with
    | none => simpa [seedStates,h] using And.intro hb hn
    | some ys =>
      obtain ⟨hy,hnodup⟩ := root_admission_bounded limit xs ys r hb h
      have hyNodup : ys.Nodup := Eq.mpr hnodup hn
      simpa [seedStates,h] using ih ys hy hyNodup

theorem root_admission_member [DecidableEq S] (limit : Nat) (xs ys : List S)
    (s : S) (h : admitRoot limit xs s = some ys) :
    ∀ t, t ∈ ys ↔ t ∈ xs ∨ t = s := by
  cases hf : findId s xs with
  | none =>
    by_cases hc : limit ≠ 0 ∧ limit ≤ xs.length
    · simp [admitRoot,hf,hc] at h
    · simp [admitRoot,hf,hc] at h
      subst ys
      intro t
      simp
  | some i =>
    simp [admitRoot,hf] at h
    subst ys
    have hm : s ∈ xs := by
      by_cases hn : s ∈ xs
      · exact hn
      · have hr := (findId_none s xs).mpr hn
        rw [hf] at hr
        cases hr
    intro t
    constructor
    · exact Or.inl
    · intro ht
      rcases ht with ht | ht
      · exact ht
      · simpa [ht] using hm

theorem roots_seed_member [DecidableEq S] (limit : Nat) (roots : List S) :
    ∀ xs (_hc : (seedStates limit roots xs).1 = true) t,
      t ∈ (seedStates limit roots xs).2 ↔ t ∈ xs ∨ t ∈ roots := by
  induction roots with
  | nil => intro xs hc t; simp [seedStates]
  | cons r rs ih =>
    intro xs hc t
    cases h : admitRoot limit xs r with
    | none => simp [seedStates,h] at hc
    | some ys =>
      have hy : (seedStates limit rs ys).1 = true := by simpa [seedStates,h] using hc
      have hr := ih ys hy t
      have hm := root_admission_member limit xs ys r h t
      simp only [seedStates,h,List.mem_cons]
      rw [hr,hm]
      constructor
      · intro hq
        rcases hq with hq | hq
        · rcases hq with hq | hq
          · exact Or.inl hq
          · exact Or.inr (Or.inl hq)
        · exact Or.inr (Or.inr hq)
      · intro hq
        rcases hq with hq | hq
        · exact Or.inl (Or.inl hq)
        · rcases hq with hq | hq
          · exact Or.inl (Or.inr hq)
          · exact Or.inr hq

#print axioms roots_seed_bounded
#print axioms root_admission_member
#print axioms roots_seed_member

/-- A root's parent is its own ID, and incoming/slot metadata are placeholders.
This materializes the same metadata as each successful distinct-root append. -/
def rootEntries (base : Nat) : Nat → List ParentEntry
  | 0 => []
  | n+1 => ⟨base,0,0,0⟩ :: rootEntries (base+1) n

theorem rootEntries_length (base n : Nat) : (rootEntries base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [rootEntries,ih]

theorem rootEntries_lookup (n : Nat) : ∀ base i, i < n →
    at? (rootEntries base n) i = some ⟨base+i,0,0,0⟩ := by
  induction n with
  | zero => intro base i h; omega
  | succ n ih =>
    intro base i h
    cases i with
    | zero => simp [at?,rootEntries]
    | succ i =>
      have hi := ih (base+1) i (by omega)
      have he : base + 1 + i = base + (i+1) := by omega
      simpa [rootEntries,at?,he] using hi

theorem rootEntries_ok (n : Nat) : ParentOK n (rootEntries 0 n) := by
  intro i e hi
  have hb := at_some_lt _ _ _ hi
  rw [rootEntries_length] at hb
  have h := rootEntries_lookup n 0 i hb
  rw [hi] at h
  have he := Option.some.inj h
  subst e
  simp [hb]

#print axioms rootEntries_length
#print axioms rootEntries_lookup
#print axioms rootEntries_ok

/- Stateright-TL 5b822db, verification/lean/Proofs/Product.lean,
   Covered.mono, Larger.trans, explore_loop_spec: retain earlier coverage
   across append, then extend the processed prefix by one row. Here coverage
   concerns actual action callbacks and admission to a BFS state vector.
   Cuts allow only the forward provenance implication. -/

def Enabled (step : S → A → Option S) (s : S) (acts : List A) (t : S) : Prop :=
  ∃ a ∈ acts, step s a = some t

structure RowProgress (step : S → A → Option S) (s : S) (acts : List A)
    (xs ys : List S) (ok : Bool) : Prop where
  keep : ∀ i, i < xs.length → at? ys i = at? xs i
  grow : xs.length ≤ ys.length
  sound : ∀ t ∈ ys, t ∈ xs ∨ Enabled step s acts t
  cover : ok = true → ∀ t, Enabled step s acts t → t ∈ ys

theorem RowProgress.stay (step : S → A → Option S) (s : S) (acts : List A)
    (xs : List S) : RowProgress step s acts xs xs false :=
  ⟨fun _ _ => rfl, Nat.le_refl _, fun _ h => Or.inl h, by simp⟩

theorem at_option (l : List S) (j : Nat) : at? l j = l[j]? := by
  induction l generalizing j with
  | nil => cases j <;> rfl
  | cons x l ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem RowProgress.members {step : S → A → Option S} {s : S} {acts : List A}
    {xs ys : List S} {ok : Bool} (h : RowProgress step s acts xs ys ok)
    (t : S) (ht : t ∈ xs) : t ∈ ys := by
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp ht
  have eq := h.keep i hi
  rw [at_option, at_option, List.getElem?_eq_getElem hi, hi'] at eq
  exact List.mem_of_getElem? eq

theorem RowProgress.cons {step : S → A → Option S} {s : S} {a : A} {acts : List A}
    {xs zs ys : List S} {ok : Bool}
    (h : RowProgress step s acts zs ys ok)
    (pre : ∀ i, i < xs.length → at? zs i = at? xs i)
    (size : xs.length ≤ zs.length)
    (trace : ∀ t ∈ zs, t ∈ xs ∨ step s a = some t)
    (seen : ∀ t, step s a = some t → t ∈ zs) :
    RowProgress step s (a :: acts) xs ys ok := by
  refine ⟨fun i hi => (h.keep i (Nat.lt_of_lt_of_le hi size)).trans (pre i hi),
    Nat.le_trans size h.grow, ?_, ?_⟩
  · intro t ht
    rcases h.sound t ht with hz | ⟨b,hb,he⟩
    · rcases trace t hz with hx | he
      · exact Or.inl hx
      · exact Or.inr ⟨a,List.mem_cons_self,he⟩
    · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,he⟩
  · intro ho t he
    obtain ⟨b,hb,hs⟩ := he
    rcases List.mem_cons.mp hb with rfl | hr
    · exact h.members t (seen t hs)
    · exact h.cover ho t ⟨b,hr,hs⟩

theorem scanSlots_progress [DecidableEq S] (step : S → A → Option S) (lim : Limits)
    (s : S) (head level : Nat) (acts : List A) :
    ∀ j (b : AdmissionBuffer S A),
      RowProgress step s acts b.states
        (scanSlots step lim s head level j acts b).2.states
        (scanSlots step lim s head level j acts b).1 := by
  induction acts with
  | nil =>
    intro j b
    exact ⟨fun _ _ => rfl,Nat.le_refl _,fun _ h => Or.inl h,by simp [Enabled]⟩
  | cons a rest ih =>
    intro j b
    cases hs : step s a with
    | none =>
      simp only [scanSlots, hs, classify]
      exact (ih (j+1) b).cons (fun _ _ => rfl) (Nat.le_refl _)
        (fun _ h => Or.inl h) (by simp [hs])
    | some t =>
      cases he : full lim.edges b.edges.targets.length with
      | true =>
        simpa [scanSlots,hs,classify,he] using RowProgress.stay step s (a::rest) b.states
      | false =>
        cases ht : findId t b.states with
        | some i =>
          have hm : t ∈ b.states := by
            apply Classical.byContradiction
            intro hn
            have hf := (findId_none t b.states).mpr hn
            rw [ht] at hf
            contradiction
          simp only [scanSlots,hs,classify,he,Bool.false_eq_true,ite_false,ht]
          apply (ih (j+1) (addOld b i a j)).cons (fun _ _ => rfl) (Nat.le_refl _)
            (fun _ h => Or.inl h)
          intro u hu
          rw [hs] at hu
          cases hu
          exact hm
        | none =>
          cases hc : (full lim.depth level || full lim.states b.states.length) with
          | true =>
            simpa [scanSlots,hs,classify,he,ht,hc] using RowProgress.stay step s (a::rest) b.states
          | false =>
            simp only [scanSlots,hs,classify,he,Bool.false_eq_true,ite_false,ht,hc]
            apply (ih (j+1) (addFresh b head level t a j)).cons
              (at_append_left b.states [t]) (by simp [addFresh])
            · intro u hu
              simp only [addFresh,List.mem_append,List.mem_singleton] at hu
              rcases hu with hu | hu
              · exact Or.inl hu
              · exact Or.inr (by rw [hu,hs])
            · intro u hu
              rw [hs] at hu
              cases hu
              simp [addFresh]

#print axioms at_option
#print axioms RowProgress.members
#print axioms RowProgress.stay
#print axioms RowProgress.cons
#print axioms scanSlots_progress

/-- Callback abstraction of explore, with original order and repeated slots. -/
structure Callbacks (S A : Type) where
  initial : List S
  actions : S → List A
  step : S → A → Option S

def Transition (m : Callbacks S A) (s t : S) : Prop :=
  Enabled m.step s (m.actions s) t

inductive Distance (m : Callbacks S A) : S → Nat → Prop where
  | root {s} : s ∈ m.initial → Distance m s 0
  | next {s t n} : Distance m s n → Transition m s t → Distance m t (n+1)

def seeded (xs : List S) : AdmissionBuffer S A :=
  ⟨xs,rootEntries 0 xs.length,newBuffer⟩

def commitRow (b : AdmissionBuffer S A) : AdmissionBuffer S A :=
  { b with edges := closeRow b.edges }

def rowLevel (head boundary level : Nat) : Nat :=
  if head = boundary then level+1 else level

def rowEnd (head boundary size : Nat) : Nat :=
  if head = boundary then size else boundary

/-- Successful prefixes only: the state cap may stop seeding and any guard
can stop a row. A complete graph requires the queue to be exhausted.
The counters after a row have the same update order as graph.blood:69–101.
No reachability, rank condition or closure is a constructor field. -/
inductive BfsPrefix [DecidableEq S] (m : Callbacks S A) (lim : Limits) :
    Nat → Nat → Nat → AdmissionBuffer S A → Prop where
  | start {xs} : m.initial ≠ [] → seedStates lim.states m.initial [] = (true,xs) →
      BfsPrefix m lim 0 xs.length 0 (seeded xs)
  | row {head boundary level b s c} :
      BfsPrefix m lim head boundary level b →
      at? b.states head = some s →
      scanSlots m.step lim s head (rowLevel head boundary level) 0 (m.actions s) b =
        (true,c) →
      BfsPrefix m lim (head+1) (rowEnd head boundary b.states.length)
        (rowLevel head boundary level) (commitRow c)

structure PrefixFacts (m : Callbacks S A) (head : Nat) (xs : List S) : Prop where
  bound : head ≤ xs.length
  roots : ∀ s ∈ m.initial, s ∈ xs
  reachable : ∀ s ∈ xs, ∃ n, Distance m s n
  processed : ∀ i, i < head → ∀ s, at? xs i = some s →
    ∀ t, Transition m s t → t ∈ xs

theorem at_member {xs : List S} {i : Nat} {s : S} (h : at? xs i = some s) :
    s ∈ xs := by
  rw [at_option] at h
  exact List.mem_of_getElem? h

theorem bfs_prefix_facts [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) : PrefixFacts m head b.states := by
  induction run with
  | @start xs _ hs =>
    have hmem : ∀ s, s ∈ xs ↔ s ∈ m.initial := by
      intro s
      have h := roots_seed_member lim.states m.initial [] (by rw [hs]) s
      simpa [hs] using h
    refine ⟨Nat.zero_le _,fun s hi => (hmem s).mpr hi,?_,?_⟩
    · intro s hi
      exact ⟨0,.root ((hmem s).mp hi)⟩
    · intro i hi; omega
  | @row head boundary level b s c _ hs hr ih =>
    have h := scanSlots_progress m.step lim s head (rowLevel head boundary level)
      (m.actions s) 0 b
    rw [hr] at h
    change RowProgress m.step s (m.actions s) b.states c.states true at h
    have headIn := at_some_lt _ _ _ hs
    change PrefixFacts m (head+1) c.states
    refine ⟨Nat.le_trans headIn h.grow,fun t ht => h.members t (ih.roots t ht),?_,?_⟩
    · intro t ht
      rcases h.sound t ht with old | edge
      · exact ih.reachable t old
      · obtain ⟨n,hn⟩ := ih.reachable s (at_member hs)
        exact ⟨n+1,.next hn edge⟩
    · intro i hi x hx t ht
      rw [h.keep i (by omega)] at hx
      by_cases old : i < head
      · exact h.members t (ih.processed i old x hx t ht)
      · have heq : i = head := by omega
        subst i
        rw [hs] at hx
        cases hx
        exact h.cover rfl t ht

/-- Closed queue implies exact reachability; the reverse implication is
induction on the caller's finite path, independent of its length. -/
theorem bfs_exact_reachability [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) (finished : b.states.length ≤ head)
    (t : S) : t ∈ b.states ↔ ∃ n, Distance m t n := by
  have facts := bfs_prefix_facts run
  refine ⟨facts.reachable t,?_⟩
  rintro ⟨n,path⟩
  induction path with
  | root h => exact facts.roots _ h
  | @next s t n _ edge ih =>
    obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp ih
    have get : at? b.states i = some s := by
      rw [at_option,List.getElem?_eq_getElem hi,hget]
    exact facts.processed i (by omega) s get t edge

#print axioms at_member
#print axioms bfs_prefix_facts
#print axioms bfs_exact_reachability

/-- All paths up to the current level have endpoints strictly before the
layer boundary. This is the missing lower bound for newly admitted targets:
a shorter competing path would already have triggered the old-state branch. -/
def Filled (m : Callbacks S A) (xs : List S) (bound level : Nat) : Prop :=
  ∀ s n, Distance m s n → n ≤ level → ∃ i, i < bound ∧ at? xs i = some s

theorem filled_next {m : Callbacks S A} {xs : List S} {head level : Nat}
    (p : PrefixFacts m head xs) (f : Filled m xs head level) :
    Filled m xs xs.length (level+1) := by
  intro t n path hn
  have hm : t ∈ xs := by
    cases path with
    | root h => exact p.roots _ h
    | @next s t d prev edge =>
      obtain ⟨i,hi,hs⟩ := f s d prev (by omega)
      exact p.processed i hi s hs t edge
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  exact ⟨i,hi,by rw [at_option,List.getElem?_eq_getElem hi,he]⟩

def Minimal (m : Callbacks S A) (s : S) (d : Nat) : Prop :=
  Distance m s d ∧ ∀ n, Distance m s n → d ≤ n

structure QueueFacts (m : Callbacks S A) (head boundary level : Nat)
    (xs : List S) (es : List ParentEntry) : Prop where
  align : xs.length = es.length
  lower : head ≤ boundary
  upper : boundary ≤ xs.length
  filled : Filled m xs boundary level
  rank : ∀ i, head ≤ i → ∀ e, at? es i = some e →
    e.rank = if i < boundary then level else level+1
  minimal : ∀ i s e, at? xs i = some s → at? es i = some e → Minimal m s e.rank
  unique : xs.Nodup

theorem queue_prepare {m : Callbacks S A} {xs : List S} {es : List ParentEntry}
    {head boundary level : Nat} (p : PrefixFacts m head xs)
    (q : QueueFacts m head boundary level xs es) (live : head < xs.length) :
    QueueFacts m head (rowEnd head boundary xs.length)
      (rowLevel head boundary level) xs es ∧ head < rowEnd head boundary xs.length := by
  by_cases h : head = boundary
  · subst boundary
    simp only [rowEnd,rowLevel,ite_true]
    refine ⟨⟨q.align,p.bound,Nat.le_refl _,filled_next p q.filled,?_,q.minimal,q.unique⟩,live⟩
    intro i hi e he
    have hi' := at_some_lt _ _ _ he
    have ha := q.align
    have hr := q.rank i hi e he
    simpa [show ¬ i < head by omega,show i < xs.length by omega] using hr
  · have := q.lower
    simp only [rowEnd,rowLevel,ite_eq_right h]
    exact ⟨q,by omega⟩

theorem queue_fresh {m : Callbacks S A} {head boundary level : Nat}
    {b : AdmissionBuffer S A} {s t : S} {a : A} {j : Nat}
    (q : QueueFacts m head boundary level b.states b.entries)
    (hs : Distance m s level) (edge : Transition m s t) (fresh : t ∉ b.states) :
    QueueFacts m head boundary level (addFresh b head level t a j).states
      (addFresh b head level t a j).entries := by
  let ent : ParentEntry := ⟨head,b.edges.targets.length,j,level+1⟩
  change QueueFacts m head boundary level (b.states ++ [t]) (b.entries ++ [ent])
  have ha := q.align
  have hb := q.upper
  refine ⟨by simp [ha],q.lower,by simp; omega,?_,?_,?_,?_⟩
  · intro x n path hn
    obtain ⟨i,hi,hx⟩ := q.filled x n path hn
    exact ⟨i,hi,by rw [at_append_left _ _ i (by omega),hx]⟩
  · intro i hi e he
    have hlt := at_some_lt _ _ _ he
    simp only [List.length_append,List.length_cons,List.length_nil] at hlt
    by_cases old : i < b.entries.length
    · rw [at_append_left _ _ _ old] at he
      exact q.rank i hi e he
    · have eq : i = b.entries.length := by omega
      subst i
      rw [at_append_new] at he
      cases he
      simp [ent,show ¬ b.entries.length < boundary by omega]
  · intro i x e hx he
    have hlt := at_some_lt _ _ _ he
    simp only [List.length_append,List.length_cons,List.length_nil] at hlt
    by_cases old : i < b.entries.length
    · rw [at_append_left _ _ _ old] at he
      rw [at_append_left _ _ _ (by omega)] at hx
      exact q.minimal i x e hx he
    · have eq : i = b.entries.length := by omega
      subst i
      rw [at_append_new] at he
      rw [← ha,at_append_new] at hx
      cases he
      cases hx
      refine ⟨.next hs edge,?_⟩
      intro n path
      change level+1 ≤ n
      by_cases short : n ≤ level
      · obtain ⟨i,_,hget⟩ := q.filled t n path short
        exact False.elim (fresh (at_member hget))
      · omega
  · simp [List.nodup_append,q.unique]
    intro x hx eq
    subst x
    exact fresh hx

/-- Fresh classification recovers the actual step value and failed lookup
without assuming anything about the contents of a finished row. -/
theorem fresh_observation [DecidableEq S] (lim : Limits) (xs : List S)
    (count level : Nat) (o : Option S) (t : S)
    (h : classify lim xs count level o = .fresh t) : o = some t ∧ t ∉ xs := by
  cases o with
  | none => simp [classify] at h
  | some x =>
    cases he : full lim.edges count with
    | true => simp [classify,he] at h
    | false =>
      cases hf : findId x xs with
      | some i => simp [classify,he,hf] at h
      | none =>
        cases hc : (full lim.depth level || full lim.states xs.length) with
        | true => simp [classify,he,hf,hc] at h
        | false =>
          have eq : x = t := by simpa [classify,he,hf,hc] using h
          subst t
          exact ⟨rfl,(findId_none x xs).mp hf⟩

theorem scanSlots_queue [DecidableEq S] (m : Callbacks S A) (lim : Limits)
    (s : S) (head boundary level : Nat) (hs : Distance m s level) (acts : List A) :
    ∀ j (b : AdmissionBuffer S A), (∀ a ∈ acts, a ∈ m.actions s) →
      QueueFacts m head boundary level b.states b.entries →
      QueueFacts m head boundary level
        (scanSlots m.step lim s head level j acts b).2.states
        (scanSlots m.step lim s head level j acts b).2.entries := by
  induction acts with
  | nil => intro j b _ q; exact q
  | cons a rest ih =>
    intro j b sub q
    have hsub : ∀ a ∈ rest, a ∈ m.actions s :=
      fun _ hm => sub _ (List.mem_cons_of_mem _ hm)
    cases hd : classify lim b.states b.edges.targets.length level (m.step s a) with
    | skip => simpa [scanSlots,hd] using ih (j+1) b hsub q
    | cutEdge => simpa [scanSlots,hd] using q
    | cutNew => simpa [scanSlots,hd] using q
    | old i => simpa [scanSlots,hd] using ih (j+1) (addOld b i a j) hsub q
    | fresh t =>
      obtain ⟨ht,hf⟩ := fresh_observation _ _ _ _ _ _ hd
      have edge : Transition m s t := ⟨a,sub a List.mem_cons_self,ht⟩
      have q' := queue_fresh (b:=b) (a:=a) (j:=j) q hs edge hf
      simpa [scanSlots,hd] using ih (j+1) (addFresh b head level t a j) hsub q'

#print axioms filled_next
#print axioms queue_prepare
#print axioms queue_fresh
#print axioms fresh_observation
#print axioms scanSlots_queue

theorem queue_seeded [DecidableEq S] {m : Callbacks S A} {limit : Nat} {xs : List S}
    (hs : seedStates limit m.initial [] = (true,xs)) :
    QueueFacts m 0 xs.length 0 xs (rootEntries 0 xs.length) := by
  have hm : ∀ s, s ∈ xs ↔ s ∈ m.initial := by
    intro s
    have h := roots_seed_member limit m.initial [] (by rw [hs]) s
    simpa [hs] using h
  have nd := (roots_seed_bounded limit m.initial [] (Or.inr (Nat.zero_le _))
    (by simp)).2
  rw [hs] at nd
  refine ⟨(rootEntries_length _ _).symm,Nat.zero_le _,Nat.le_refl _,?_,?_,?_,nd⟩
  · intro s n path hn
    cases path with
    | root hr =>
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((hm _).mpr hr)
      exact ⟨i,hi,by rw [at_option,List.getElem?_eq_getElem hi,he]⟩
    | next _ _ => omega
  · intro i _ e he
    have hi := at_some_lt _ _ _ he
    rw [rootEntries_length] at hi
    rw [rootEntries_lookup _ _ _ hi] at he
    cases he
    simp [hi]
  · intro i s e hx he
    have hi := at_some_lt _ _ _ hx
    rw [rootEntries_lookup _ _ _ hi] at he
    cases he
    exact ⟨.root ((hm s).mp (at_member hx)),fun _ _ => Nat.zero_le _⟩

theorem queue_head {m : Callbacks S A} {xs : List S} {es : List ParentEntry}
    {head boundary level : Nat} {s : S} (q : QueueFacts m head boundary level xs es)
    (lt : head < boundary) (hs : at? xs head = some s) :
    ∃ e, at? es head = some e ∧ e.rank = level ∧ Distance m s level := by
  have ha := q.align
  have hb := q.upper
  have he : head < es.length := by omega
  have get : at? es head = some es[head] := by
    rw [at_option,List.getElem?_eq_getElem he]
  have rank := q.rank head (Nat.le_refl _) _ get
  rw [ite_eq_left lt] at rank
  have path := (q.minimal head s _ hs get).1
  rw [rank] at path
  exact ⟨_,get,rank,path⟩

theorem bfs_queue [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) :
    QueueFacts m head boundary level b.states b.entries := by
  induction run with
  | @start xs _ hs => exact queue_seeded (m:=m) hs
  | @row head boundary level b s c prev hs hr ih =>
    obtain ⟨q,hlt⟩ := queue_prepare (bfs_prefix_facts prev) ih (at_some_lt _ _ _ hs)
    obtain ⟨_,_,_,path⟩ := queue_head q hlt hs
    have qr := scanSlots_queue m lim s head _ _ path (m.actions s) 0 b
      (fun _ h => h) q
    rw [hr] at qr
    exact ⟨qr.align,hlt,qr.upper,qr.filled,
      fun i hi => qr.rank i (by omega),qr.minimal,qr.unique⟩

def rootCount [DecidableEq S] (m : Callbacks S A) (lim : Limits) : Nat :=
  (seedStates lim.states m.initial []).2.length

theorem bfs_parents [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) :
    rootCount m lim ≤ b.entries.length ∧ ParentOK (rootCount m lim) b.entries := by
  induction run with
  | @start xs _ hs =>
    simp only [rootCount,hs,seeded,rootEntries_length]
    exact ⟨Nat.le_refl _,rootEntries_ok _⟩
  | @row head boundary level b s c prev hs hr ih =>
    obtain ⟨q,hlt⟩ := queue_prepare (bfs_prefix_facts prev) (bfs_queue prev)
      (at_some_lt _ _ _ hs)
    obtain ⟨e,he,rank,_⟩ := queue_head q hlt hs
    have h := scanSlots_parents m.step lim s head _ _ (m.actions s) 0 b e
      ih.2 ih.1 he rank
    have grow := (scanSlots_prefix m.step lim s head (rowLevel head boundary level)
      (m.actions s) 0 b).1
    rw [hr] at grow h
    exact ⟨Nat.le_trans ih.1 grow,h⟩

/-- Shortest transition count for every admitted ID, including the frontier. -/
theorem bfs_parent_shortest [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) (i : Nat) (s : S)
    (hs : at? b.states i = some s) :
    ∃ path d, parentPath b.entries (rootCount m lim) (i+1) i = some path ∧
      ParentWalk b.entries (rootCount m lim) path i ∧
      path.length = d+1 ∧ Minimal m s d := by
  have q := bfs_queue run
  have hi := at_some_lt _ _ _ hs
  rw [q.align] at hi
  have he : at? b.entries i = some b.entries[i] := by
    rw [at_option,List.getElem?_eq_getElem hi]
  obtain ⟨path,hp,hw,hl⟩ := parent_path_exact _ _ (bfs_parents run).2 (i+1) i _
    (Nat.lt_succ_self _) he
  exact ⟨path,_,hp,hw,hl,q.minimal i s _ hs he⟩

#print axioms queue_seeded
#print axioms queue_head
#print axioms bfs_queue
#print axioms bfs_parents
#print axioms bfs_parent_shortest

/-- Replay.lean:Walk.facts at Stateright-TL 5b822db tracks actual edge
endpoints. Blood additionally stores an original callback slot per child,
which need not equal the edge's offset because failed steps are skipped. -/
def Linked (m : Callbacks S A) (roots : Nat) (b : AdmissionBuffer S A) : Prop :=
  ∀ i s e, roots ≤ i → at? b.states i = some s → at? b.entries i = some e →
    ∃ p a, at? b.states e.parent = some p ∧
      at? b.edges.targets e.incoming = some i ∧
      at? b.edges.actions e.incoming = some a ∧
      at? b.edges.slots e.incoming = some e.slot ∧
      at? (m.actions p) e.slot = some a ∧ m.step p a = some s

theorem at_append_some {xs : List S} {i : Nat} {s : S}
    (ys : List S) (h : at? xs i = some s) : at? (xs ++ ys) i = some s := by
  rw [at_append_left _ _ _ (at_some_lt _ _ _ h),h]

theorem linked_old {m : Callbacks S A} {roots : Nat} {b : AdmissionBuffer S A}
    (h : Linked m roots b) (k : Nat) (a : A) (j : Nat) :
    Linked m roots (addOld b k a j) := by
  intro i s e hr hs he
  obtain ⟨p,x,hp,ht,ha,hj,hx,step⟩ := h i s e hr hs he
  exact ⟨p,x,hp,at_append_some [k] ht,at_append_some [a] ha,
    at_append_some [j] hj,hx,step⟩

theorem linked_fresh {m : Callbacks S A} {roots : Nat} {b : AdmissionBuffer S A}
    {last head j : Nat} {p t : S} {a : A}
    (h : Linked m roots b) (level : Nat)
    (ok : BufferOK b.edges last) (align : b.states.length = b.entries.length)
    (hp : at? b.states head = some p)
    (ha : at? (m.actions p) j = some a) (ht : m.step p a = some t) :
    Linked m roots (addFresh b head level t a j) := by
  intro i s e hr hs he
  by_cases old : i < b.states.length
  · change at? (b.states ++ [t]) i = some s at hs
    change at? (b.entries ++ [_]) i = some e at he
    rw [at_append_left _ _ _ old] at hs
    rw [at_append_left _ _ _ (by omega)] at he
    obtain ⟨q,x,hq,hi,hx,hj,hslot,hstep⟩ := h i s e hr hs he
    exact ⟨q,x,at_append_some [t] hq,at_append_some [b.states.length] hi,
      at_append_some [a] hx,at_append_some [j] hj,hslot,hstep⟩
  · have hb := at_some_lt _ _ _ hs
    simp only [addFresh,List.length_append,List.length_cons,List.length_nil] at hb
    have eq : i = b.states.length := by omega
    subst i
    obtain ⟨st,en⟩ := fresh_parent_metadata b head level t a j align
    rw [st] at hs
    rw [en] at he
    cases hs
    cases he
    obtain ⟨hit,act,slot⟩ := emit_at_new b.edges last b.states.length a j ok
    exact ⟨p,a,at_append_some [t] hp,hit,act,slot,ha,ht⟩

def SlotsAt (all : List A) (j : Nat) (rest : List A) : Prop :=
  ∀ i a, at? rest i = some a → at? all (j+i) = some a

theorem scanSlots_linked [DecidableEq S] (m : Callbacks S A) (lim : Limits)
    (s : S) (head level last roots : Nat) (acts : List A) :
    ∀ j (b : AdmissionBuffer S A), SlotsAt (m.actions s) j acts →
      at? b.states head = some s → BufferOK b.edges last →
      b.states.length = b.entries.length → Linked m roots b →
      Linked m roots (scanSlots m.step lim s head level j acts b).2 := by
  induction acts with
  | nil => intro j b _ _ _ _ h; exact h
  | cons a rest ih =>
    intro j b slots hs ok ha h
    have slot : at? (m.actions s) j = some a := slots 0 a rfl
    have tail : SlotsAt (m.actions s) (j+1) rest := by
      intro i x hx
      rw [show j+1+i = j+(i+1) by omega]
      exact slots (i+1) x hx
    cases hd : classify lim b.states b.edges.targets.length level (m.step s a) with
    | skip => simpa [scanSlots,hd] using ih (j+1) b tail hs ok ha h
    | cutEdge => simpa [scanSlots,hd] using h
    | cutNew => simpa [scanSlots,hd] using h
    | old i =>
      have g := ih (j+1) (addOld b i a j) tail hs (emit_ok _ _ i a j ok) ha
        (linked_old h i a j)
      simpa [scanSlots,hd] using g
    | fresh t =>
      have ht := (fresh_observation _ _ _ _ _ _ hd).1
      have hl := linked_fresh h level ok ha hs slot ht
      obtain ⟨ho,hb⟩ := fresh_buffer_ok b last head level t a j ha ok
      have g := ih (j+1) (addFresh b head level t a j) tail (at_append_some [t] hs)
        ho hb hl
      simpa [scanSlots,hd] using g

theorem bfs_linked [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) :
    BufferOK b.edges b.edges.targets.length ∧ Linked m (rootCount m lim) b := by
  induction run with
  | @start xs _ hs =>
    refine ⟨newBuffer_ok,?_⟩
    intro i s e hr hx _
    have hi := at_some_lt _ _ _ hx
    simp only [rootCount,hs] at hr
    change i < xs.length at hi
    omega
  | @row head boundary level b s c prev hs hr ih =>
    have ha := (bfs_queue prev).align
    have slots : SlotsAt (m.actions s) 0 (m.actions s) := by
      intro i a h
      simpa using h
    have hl := scanSlots_linked m lim s head (rowLevel head boundary level)
      _ _ (m.actions s) 0 b slots hs ih.1 ha ih.2
    have ho := scanSlots_close_ok m.step lim s head (rowLevel head boundary level)
      _ 0 (m.actions s) b ih.1 ha
    rw [hr] at hl ho
    exact ⟨ho.1,hl⟩

#print axioms at_append_some
#print axioms linked_old
#print axioms linked_fresh
#print axioms scanSlots_linked
#print axioms bfs_linked

theorem scanSlots_state_cap [DecidableEq S] (m : Callbacks S A) (lim : Limits)
    (s : S) (head level : Nat) (acts : List A) :
    ∀ j (b : AdmissionBuffer S A), Bounded lim.states b.states.length →
      Bounded lim.states (scanSlots m.step lim s head level j acts b).2.states.length := by
  induction acts with
  | nil => intro j b h; exact h
  | cons a rest ih =>
    intro j b h
    cases hd : classify lim b.states b.edges.targets.length level (m.step s a) with
    | skip => simpa [scanSlots,hd] using ih (j+1) b h
    | cutEdge => simpa [scanSlots,hd] using h
    | cutNew => simpa [scanSlots,hd] using h
    | old i => simpa [scanSlots,hd] using ih (j+1) (addOld b i a j) h
    | fresh t =>
      obtain ⟨ht,hf⟩ := fresh_observation _ _ _ _ _ _ hd
      have hn := (findId_none t b.states).mpr hf
      have he : full lim.edges b.edges.targets.length = false := by
        cases hx : full lim.edges b.edges.targets.length with
        | false => rfl
        | true => simp [classify,ht,hx] at hd
      have hs : full lim.states b.states.length = false := by
        cases hx : full lim.states b.states.length with
        | false => rfl
        | true => simp [classify,ht,he,hn,hx] at hd
      have hl : full lim.depth level = false := by
        cases hx : full lim.depth level with
        | false => rfl
        | true => simp [classify,ht,he,hn,hx] at hd
      have cap := (fresh_rank_bound _ _ _ _ he hs hl).2.1
      have hc : Bounded lim.states (addFresh b head level t a j).states.length := by
        simpa [addFresh] using cap
      simpa [scanSlots,hd] using ih (j+1) (addFresh b head level t a j) hc

theorem bfs_state_cap [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) : Bounded lim.states b.states.length := by
  induction run with
  | @start xs _ hs =>
    have h := (roots_seed_bounded lim.states m.initial [] (Or.inr (Nat.zero_le _))
      (by simp)).1
    rw [hs] at h
    exact h
  | @row head boundary level b s c _ _ hr ih =>
    have h := scanSlots_state_cap m lim s head (rowLevel head boundary level)
      (m.actions s) 0 b ih
    rw [hr] at h
    exact h

def padded (head : Nat) (b : AdmissionBuffer S A) : AdmissionBuffer S A :=
  { b with edges := padRows (b.states.length-head) b.edges }

/-- Normal exits of the abstract loop, including a refused root, a failed
action-row scan, and empty initialization. Each exit follows the guards of
core/graph.blood. The two truncated exits use the actual pinned row prefix. -/
inductive Returned [DecidableEq S] (m : Callbacks S A) (lim : Limits) :
    Bool → AdmissionBuffer S A → Prop where
  | empty : m.initial = [] → Returned m lim false (seeded [])
  | rootCut {xs} : seedStates lim.states m.initial [] = (false,xs) →
      Returned m lim false (padded 0 (seeded xs))
  | rowCut {head boundary level b s c} :
      BfsPrefix m lim head boundary level b → at? b.states head = some s →
      scanSlots m.step lim s head (rowLevel head boundary level) 0 (m.actions s) b =
        (false,c) → Returned m lim false (padded (head+1) (commitRow c))
  | done {head boundary level b} :
      BfsPrefix m lim head boundary level b → b.states.length ≤ head →
      Returned m lim true (padded head b)

def QueueBound [DecidableEq S] (m : Callbacks S A) (lim : Limits) (n : Nat) : Prop :=
  ∀ head boundary level b, BfsPrefix m lim head boundary level b → b.states.length ≤ n

theorem finish_prefix [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {n : Nat} (bound : QueueBound m lim n) (fuel : Nat) :
    ∀ head boundary level b, BfsPrefix m lim head boundary level b →
      n ≤ head + fuel → ∃ ok out, Returned m lim ok out := by
  induction fuel with
  | zero =>
    intro head boundary level b r hf
    have hb := bound _ _ _ _ r
    exact ⟨true,_,.done r (by omega)⟩
  | succ fuel ih =>
    intro head boundary level b r hf
    by_cases h : head < b.states.length
    · have hs : at? b.states head = some b.states[head] := by
        rw [at_option,List.getElem?_eq_getElem h]
      cases hr : scanSlots m.step lim b.states[head] head
          (rowLevel head boundary level) 0 (m.actions b.states[head]) b with
      | mk ok c =>
        cases ok with
        | false => exact ⟨false,_,.rowCut r hs hr⟩
        | true => exact ih _ _ _ _ (.row r hs hr) (by omega)
    · exact ⟨true,_,.done r (by omega)⟩

theorem return_exists [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {n : Nat} (bound : QueueBound m lim n) : ∃ ok out, Returned m lim ok out := by
  by_cases empty : m.initial = []
  · exact ⟨false,_,.empty empty⟩
  · cases hs : seedStates lim.states m.initial [] with
    | mk ok xs =>
      cases ok with
      | false => exact ⟨false,_,.rootCut hs⟩
      | true => exact finish_prefix bound n _ _ _ _ (.start empty hs) (by omega)

theorem return_with_cap [DecidableEq S] (m : Callbacks S A) (lim : Limits)
    (finite : lim.states ≠ 0) : ∃ ok out, Returned m lim ok out := by
  apply return_exists (n:=lim.states)
  intro head boundary level b r
  exact (bfs_state_cap r).resolve_left finite

theorem returned_reachability [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} (r : Returned m lim true b) (s : S) :
    s ∈ b.states ↔ ∃ n, Distance m s n := by
  cases r with
  | done run h => exact bfs_exact_reachability run h s

#print axioms scanSlots_state_cap
#print axioms bfs_state_cap
#print axioms finish_prefix
#print axioms return_exists
#print axioms return_with_cap
#print axioms returned_reachability

/-- Even if initialization stops early, every admitted state is an actual
root. The converse fails on precisely such truncated initializations. -/
theorem seed_subset [DecidableEq S] (limit : Nat) (roots : List S) :
    ∀ xs t, t ∈ (seedStates limit roots xs).2 → t ∈ xs ∨ t ∈ roots := by
  induction roots with
  | nil => intro xs t ht; exact Or.inl ht
  | cons r rs ih =>
    intro xs t ht
    cases h : admitRoot limit xs r with
    | none => exact Or.inl (by simpa [seedStates,h] using ht)
    | some ys =>
      simp only [seedStates,h] at ht
      rcases ih ys t ht with old | later
      · rcases (root_admission_member limit xs ys r h t).mp old with prev | current
        · exact Or.inl prev
        · exact Or.inr (List.mem_cons.mpr (Or.inl current))
      · exact Or.inr (List.mem_cons_of_mem _ later)

structure PathFacts (m : Callbacks S A) (r : Nat) (b : AdmissionBuffer S A) : Prop where
  align : b.states.length = b.entries.length
  parents : ParentOK r b.entries
  minimal : ∀ i s e, at? b.states i = some s → at? b.entries i = some e → Minimal m s e.rank
  linked : Linked m r b
  buffer : BufferOK b.edges b.edges.targets.length
  unique : b.states.Nodup

theorem padded_facts {m : Callbacks S A} {r : Nat} {b : AdmissionBuffer S A}
    (h : PathFacts m r b) (head : Nat) : PathFacts m r (padded head b) := by
  obtain ⟨ok,_,ht,ha,hj⟩ := padding (b.states.length-head) b.edges h.buffer
  refine ⟨h.align,h.parents,h.minimal,?_,?_,h.unique⟩
  · intro i s e hr hs he
    obtain ⟨p,a,hp,hi,hx,hslot,hcall,hstep⟩ := h.linked i s e hr hs he
    refine ⟨p,a,hp,?_,?_,?_,hcall,hstep⟩
    · simp only [padded,ht,hi]
    · simp only [padded,ha,hx]
    · simp only [padded,hj,hslot]
  · simp only [padded,ht]
    exact ok

theorem seed_facts [DecidableEq S] (m : Callbacks S A) (lim : Limits) :
    PathFacts m (rootCount m lim) (seeded (seedStates lim.states m.initial []).2) := by
  let xs := (seedStates lim.states m.initial []).2
  have nd := (roots_seed_bounded lim.states m.initial [] (Or.inr (Nat.zero_le _))
    (by simp)).2
  change PathFacts m xs.length (seeded xs)
  refine ⟨(rootEntries_length _ _).symm,rootEntries_ok _,?_,?_,newBuffer_ok,nd⟩
  · intro i s e hs he
    change at? xs i = some s at hs
    change at? (rootEntries 0 xs.length) i = some e at he
    have hi := at_some_lt _ _ _ hs
    rw [rootEntries_lookup _ _ _ hi] at he
    cases he
    have hm := seed_subset lim.states m.initial [] s (at_member hs)
    have hr : s ∈ m.initial := hm.resolve_left (by simp)
    exact ⟨.root hr,fun _ _ => Nat.zero_le _⟩
  · intro i s e hr hs _
    change at? xs i = some s at hs
    have := at_some_lt _ _ _ hs
    omega

theorem row_facts [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A} {s : S}
    (run : BfsPrefix m lim head boundary level b) (hs : at? b.states head = some s) :
    PathFacts m (rootCount m lim) (commitRow (scanSlots m.step lim s head
      (rowLevel head boundary level) 0 (m.actions s) b).2) := by
  obtain ⟨q,hlt⟩ := queue_prepare (bfs_prefix_facts run) (bfs_queue run)
    (at_some_lt _ _ _ hs)
  obtain ⟨e,he,rank,path⟩ := queue_head q hlt hs
  have parent := bfs_parents run
  have hmeta := bfs_linked run
  have qr := scanSlots_queue m lim s head _ _ path (m.actions s) 0 b (fun _ h => h) q
  have hp := scanSlots_parents m.step lim s head _ _ (m.actions s) 0 b e
    parent.2 parent.1 he rank
  have slots : SlotsAt (m.actions s) 0 (m.actions s) := by
    intro i a h
    simpa using h
  have link := scanSlots_linked m lim s head (rowLevel head boundary level)
    _ _ (m.actions s) 0 b slots hs hmeta.1 q.align hmeta.2
  have ok := scanSlots_close_ok m.step lim s head (rowLevel head boundary level)
    _ 0 (m.actions s) b hmeta.1 q.align
  exact ⟨qr.align,hp,qr.minimal,link,ok.1,qr.unique⟩

theorem return_facts [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} {ok : Bool} (r : Returned m lim ok b) :
    PathFacts m (rootCount m lim) b := by
  cases r with
  | empty h =>
    have facts := seed_facts m lim
    simpa only [h,seedStates] using facts
  | rootCut hs =>
    have facts := seed_facts m lim
    rw [hs] at facts
    exact padded_facts facts _
  | rowCut run hs cut =>
    have facts := row_facts run hs
    rw [cut] at facts
    exact padded_facts facts _
  | done run _ =>
    have q := bfs_queue run
    have h := bfs_linked run
    exact padded_facts ⟨q.align,(bfs_parents run).2,q.minimal,h.2,h.1,q.unique⟩ _

/-- Includes cut root loops and cuts during any row. The parent metadata
is linked to real transitions even when the verdict must be inconclusive. -/
theorem returned_shortest [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} {ok : Bool} (r : Returned m lim ok b)
    (i : Nat) (s : S) (hs : at? b.states i = some s) :
    Linked m (rootCount m lim) b ∧
    ∃ path d, parentPath b.entries (rootCount m lim) (i+1) i = some path ∧
      ParentWalk b.entries (rootCount m lim) path i ∧
      path.length = d+1 ∧ Minimal m s d := by
  have q := return_facts r
  have hi := at_some_lt _ _ _ hs
  rw [q.align] at hi
  have he : at? b.entries i = some b.entries[i] := by
    rw [at_option,List.getElem?_eq_getElem hi]
  obtain ⟨path,hp,hw,hl⟩ := parent_path_exact _ _ q.parents (i+1) i _
    (Nat.lt_succ_self _) he
  exact ⟨q.linked,path,_,hp,hw,hl,q.minimal i s _ hs he⟩

#print axioms seed_subset
#print axioms padded_facts
#print axioms seed_facts
#print axioms row_facts
#print axioms return_facts
#print axioms returned_shortest

/-- Remove one witness in a finite enumeration. The enumeration need not
be duplicate-free and may include unreachable states. -/
theorem remove_witness {x : S} {ys : List S} (hm : x ∈ ys) :
    ∃ zs : List S, ys.length = zs.length + 1 ∧ ∀ y ∈ ys, y ≠ x → y ∈ zs := by
  induction ys with
  | nil => simp at hm
  | cons a ys ih =>
    rcases List.mem_cons.mp hm with eq | tail
    · subst a
      refine ⟨ys,rfl,?_⟩
      intro y hy ne
      exact (List.mem_cons.mp hy).resolve_left ne
    · obtain ⟨zs,hl,keep⟩ := ih tail
      refine ⟨a :: zs,by simp [hl],?_⟩
      intro y hy ne
      rcases List.mem_cons.mp hy with he | ht
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem _ (keep y ht ne)

theorem size_of_enumeration (xs ys : List S) (nd : xs.Nodup)
    (incl : ∀ s ∈ xs, s ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨zs,len,keep⟩ := remove_witness (incl x List.mem_cons_self)
    have sub : ∀ y ∈ xs, y ∈ zs := by
      intro y hy
      apply keep y (incl y (List.mem_cons_of_mem _ hy))
      intro eq
      subst y
      exact fresh hy
    have h := ih zs unique sub
    rw [List.length_cons,len]
    omega

/-- With finite reachable states, a normal return exists even with all
three limits disabled. This does not assume the result was already closed. -/
theorem return_with_finite_reach [DecidableEq S] (m : Callbacks S A) (lim : Limits)
    (universeStates : List S)
    (finite : ∀ s n, Distance m s n → s ∈ universeStates) :
    ∃ ok out, Returned m lim ok out := by
  apply return_exists (n:=universeStates.length)
  intro head boundary level b run
  apply size_of_enumeration _ _ (bfs_queue run).unique
  intro s hs
  obtain ⟨n,path⟩ := (bfs_prefix_facts run).reachable s hs
  exact finite s n path

/-- A disabled limit can never by itself stop root seeding. -/
theorem seed_unbounded [DecidableEq S] (roots : List S) :
    ∀ xs, (seedStates 0 roots xs).1 = true := by
  induction roots with
  | nil => intro xs; rfl
  | cons r rs ih =>
    intro xs
    cases h : admitRoot 0 xs r with
    | none =>
      have cut := (root_cut_exact 0 xs r).mp h
      simp at cut
    | some ys => simpa [seedStates,h] using ih ys

def unlimited : Limits := ⟨0,0,0⟩

theorem scan_unbounded [DecidableEq S] (m : Callbacks S A) (s : S)
    (head level : Nat) (acts : List A) :
    ∀ j b, (scanSlots m.step unlimited s head level j acts b).1 = true := by
  induction acts with
  | nil => intro j b; rfl
  | cons a rest ih =>
    intro j b
    cases hs : m.step s a with
    | none => simpa [scanSlots,hs,classify] using ih (j+1) b
    | some t =>
      cases ht : findId t b.states with
      | none =>
        simpa [scanSlots,hs,classify,unlimited,full,ht] using
          ih (j+1) (addFresh b head level t a j)
      | some i =>
        simpa [scanSlots,hs,classify,unlimited,full,ht] using
          ih (j+1) (addOld b i a j)

theorem unlimited_complete [DecidableEq S] {m : Callbacks S A}
    (init : m.initial ≠ []) {ok : Bool} {out : AdmissionBuffer S A}
    (r : Returned m unlimited ok out) : ok = true := by
  cases r with
  | empty h => exact False.elim (init h)
  | rootCut hs =>
    have h := seed_unbounded m.initial []
    change seedStates 0 m.initial [] = _ at hs
    rw [hs] at h
    contradiction
  | @rowCut head boundary level b s c _ _ hr =>
    have h := scan_unbounded m s head (rowLevel head boundary level) (m.actions s) 0 b
    rw [hr] at h
    contradiction
  | done _ _ => rfl

theorem finite_complete_graph [DecidableEq S] (m : Callbacks S A)
    (init : m.initial ≠ []) (universeStates : List S)
    (finite : ∀ s n, Distance m s n → s ∈ universeStates) :
    ∃ b, Returned m unlimited true b ∧ ∀ s, s ∈ b.states ↔ ∃ n, Distance m s n := by
  obtain ⟨ok,b,r⟩ := return_with_finite_reach m unlimited universeStates finite
  have ho := unlimited_complete init r
  subst ok
  exact ⟨b,r,returned_reachability r⟩

#print axioms remove_witness
#print axioms size_of_enumeration
#print axioms return_with_finite_reach
#print axioms seed_unbounded
#print axioms scan_unbounded
#print axioms unlimited_complete
#print axioms finite_complete_graph

/-- The three arrays and the admitted states are append-only during any
row scan. Product.lean:Larger.trans and Stands.mono at 5b822db carry
the same shape of argument, but preserve leaf IDs rather than slot IDs. -/
structure Preserves (b c : AdmissionBuffer S A) : Prop where
  state : ∀ i x, at? b.states i = some x → at? c.states i = some x
  target : ∀ i x, at? b.edges.targets i = some x → at? c.edges.targets i = some x
  action : ∀ i x, at? b.edges.actions i = some x → at? c.edges.actions i = some x
  slot : ∀ i x, at? b.edges.slots i = some x → at? c.edges.slots i = some x

theorem Preserves.refl (b : AdmissionBuffer S A) : Preserves b b :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

theorem Preserves.trans {b c d : AdmissionBuffer S A}
    (h : Preserves b c) (g : Preserves c d) : Preserves b d :=
  ⟨fun i x e => g.state i x (h.state i x e),
   fun i x e => g.target i x (h.target i x e),
   fun i x e => g.action i x (h.action i x e),
   fun i x e => g.slot i x (h.slot i x e)⟩

theorem scan_preserves [DecidableEq S] (m : Callbacks S A) (lim : Limits)
    (s : S) (head level : Nat) (acts : List A) :
    ∀ j b, Preserves b (scanSlots m.step lim s head level j acts b).2 := by
  induction acts with
  | nil => intro j b; exact Preserves.refl _
  | cons a rest ih =>
    intro j b
    cases hd : classify lim b.states b.edges.targets.length level (m.step s a) with
    | skip => simpa [scanSlots,hd] using ih (j+1) b
    | cutEdge => simpa [scanSlots,hd] using Preserves.refl b
    | cutNew => simpa [scanSlots,hd] using Preserves.refl b
    | old i =>
      have pre : Preserves b (addOld b i a j) :=
        ⟨fun _ _ h => h,fun _ _ h => at_append_some [i] h,
        fun _ _ h => at_append_some [a] h,fun _ _ h => at_append_some [j] h⟩
      simpa [scanSlots,hd] using pre.trans (ih (j+1) _)
    | fresh t =>
      have pre : Preserves b (addFresh b head level t a j) :=
        ⟨fun _ _ h => at_append_some [t] h,
        fun _ _ h => at_append_some [b.states.length] h,
        fun _ _ h => at_append_some [a] h,fun _ _ h => at_append_some [j] h⟩
      simpa [scanSlots,hd] using pre.trans (ih (j+1) _)

def ObservedEdge (b : AdmissionBuffer S A) (k j : Nat) (a : A) (t : S) : Prop :=
  ∃ i, at? b.edges.targets k = some i ∧ at? b.states i = some t ∧
    at? b.edges.actions k = some a ∧ at? b.edges.slots k = some j

theorem ObservedEdge.mono {b c : AdmissionBuffer S A} {k j : Nat} {a : A} {t : S}
    (h : ObservedEdge b k j a t) (p : Preserves b c) : ObservedEdge c k j a t := by
  obtain ⟨i,hi,ht,ha,hj⟩ := h
  exact ⟨i,p.target _ _ hi,p.state _ _ ht,p.action _ _ ha,p.slot _ _ hj⟩

/-- Ordered CSR segment. A failed callback consumes only an action slot;
success consumes one slot and precisely one edge, even under repeated
actions. Truncation is allowed only at a successful callback. -/
inductive Segment (m : Callbacks S A) (s : S) (out : AdmissionBuffer S A) :
    Nat → Nat → List A → Nat → Bool → Prop where
  | done {k j} : Segment m s out k j [] k true
  | skip {k j a rest hi ok} : m.step s a = none →
      Segment m s out k (j+1) rest hi ok → Segment m s out k j (a::rest) hi ok
  | take {k j a rest hi ok t} : m.step s a = some t → ObservedEdge out k j a t →
      Segment m s out (k+1) (j+1) rest hi ok → Segment m s out k j (a::rest) hi ok
  | cut {k j a rest t} : m.step s a = some t → Segment m s out k j (a::rest) k false

theorem Segment.mono {m : Callbacks S A} {s : S} {b c : AdmissionBuffer S A}
    {k j hi : Nat} {acts : List A} {ok : Bool}
    (h : Segment m s b k j acts hi ok) (pre : Preserves b c) :
    Segment m s c k j acts hi ok := by
  induction h with
  | done => exact .done
  | skip hs _ ih => exact .skip hs ih
  | take hs edge _ ih => exact .take hs (edge.mono pre) ih
  | cut hs => exact .cut hs

#print axioms Preserves.refl
#print axioms Preserves.trans
#print axioms scan_preserves
#print axioms ObservedEdge.mono
#print axioms Segment.mono

theorem scan_segment [DecidableEq S] (m : Callbacks S A) (lim : Limits)
    (s : S) (head level last : Nat) (acts : List A) :
    ∀ j b, BufferOK b.edges last →
      let r := scanSlots m.step lim s head level j acts b
      Segment m s r.2 b.edges.targets.length j acts r.2.edges.targets.length r.1 := by
  induction acts with
  | nil => intro j b _; exact .done
  | cons a rest ih =>
    intro j b ok
    cases hs : m.step s a with
    | none =>
      simp only [scanSlots,hs,classify]
      exact .skip hs (ih (j+1) b ok)
    | some t =>
      cases he : full lim.edges b.edges.targets.length with
      | true =>
        simp only [scanSlots,hs,classify,he,ite_true]
        exact .cut hs
      | false =>
        cases ht : findId t b.states with
        | some i =>
          let c := addOld b i a j
          have hbuf : BufferOK c.edges last := emit_ok _ _ i a j ok
          have hit : ObservedEdge c b.edges.targets.length j a t := by
            obtain ⟨target,action,slot⟩ := emit_at_new b.edges last i a j ok
            exact ⟨i,target,(findId_at _ _ _ ht).1,action,slot⟩
          have pre := scan_preserves m lim s head level rest (j+1) c
          have len : c.edges.targets.length = b.edges.targets.length+1 := by
            simp [c,addOld,emit]
          have tail := ih (j+1) c hbuf
          dsimp only at tail
          rw [len] at tail
          simp only [scanSlots,hs,classify,he,Bool.false_eq_true,ite_false,ht]
          exact .take hs (hit.mono pre) tail
        | none =>
          cases hc : (full lim.depth level || full lim.states b.states.length) with
          | true =>
            simp only [scanSlots,hs,classify,he,Bool.false_eq_true,ite_false,ht,hc,ite_true]
            exact .cut hs
          | false =>
            let c := addFresh b head level t a j
            have hbuf : BufferOK c.edges last := emit_ok _ _ b.states.length a j ok
            have hit : ObservedEdge c b.edges.targets.length j a t := by
              obtain ⟨target,action,slot⟩ := emit_at_new b.edges last b.states.length a j ok
              exact ⟨b.states.length,target,at_append_new b.states t,action,slot⟩
            have pre := scan_preserves m lim s head level rest (j+1) c
            have len : c.edges.targets.length = b.edges.targets.length+1 := by
              simp [c,addFresh,emit]
            have tail := ih (j+1) c hbuf
            dsimp only at tail
            rw [len] at tail
            simp only [scanSlots,hs,classify,he,Bool.false_eq_true,ite_false,ht,hc]
            exact .take hs (hit.mono pre) tail

#print axioms scan_segment

def RowAt (m : Callbacks S A) (b : AdmissionBuffer S A) (i : Nat) (ok : Bool) : Prop :=
  ∃ s lo hi, at? b.states i = some s ∧ at? b.edges.offsets i = some lo ∧
    at? b.edges.offsets (i+1) = some hi ∧ Segment m s b lo 0 (m.actions s) hi ok

structure RowsDone (m : Callbacks S A) (b : AdmissionBuffer S A) (head : Nat) : Prop where
  count : b.edges.offsets.length = head+1
  last : at? b.edges.offsets head = some b.edges.targets.length
  exactRows : ∀ i, i < head → RowAt m b i true

theorem row_preserve {m : Callbacks S A} {b c : AdmissionBuffer S A}
    {i : Nat} {ok : Bool} (h : RowAt m b i ok) (pre : Preserves b c)
    (offs : ∀ j x, at? b.edges.offsets j = some x → at? c.edges.offsets j = some x) :
    RowAt m c i ok := by
  obtain ⟨s,lo,hi,hs,hlo,hhi,seg⟩ := h
  exact ⟨s,lo,hi,pre.state _ _ hs,offs _ _ hlo,offs _ _ hhi,seg.mono pre⟩

theorem rows_append [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b c : AdmissionBuffer S A} {s : S} {head level : Nat} {ok : Bool}
    (done : RowsDone m b head) (buf : BufferOK b.edges b.edges.targets.length)
    (hs : at? b.states head = some s)
    (scan : scanSlots m.step lim s head level 0 (m.actions s) b = (ok,c)) :
    (commitRow c).edges.offsets.length = head+2 ∧
    at? (commitRow c).edges.offsets (head+1) = some c.edges.targets.length ∧
    (∀ i, i < head → RowAt m (commitRow c) i true) ∧
    RowAt m (commitRow c) head ok := by
  have pre := scan_preserves m lim s head level (m.actions s) 0 b
  have same := (scanSlots_edge_count m.step lim s head level (m.actions s) 0 b).1
  have seg := scan_segment m lim s head level _ (m.actions s) 0 b buf
  rw [scan] at pre same seg
  change c.edges.offsets = b.edges.offsets at same
  have off : (commitRow c).edges.offsets = b.edges.offsets ++ [c.edges.targets.length] := by
    simp [commitRow,closeRow,same]
  have keep : ∀ j x, at? b.edges.offsets j = some x →
      at? (commitRow c).edges.offsets j = some x := by
    intro j x h
    rw [off]
    exact at_append_some _ h
  have last : at? (commitRow c).edges.offsets (head+1) = some c.edges.targets.length := by
    rw [off,← done.count]
    exact at_append_new _ _
  have grow : Preserves b (commitRow c) :=
    ⟨pre.state,pre.target,pre.action,pre.slot⟩
  refine ⟨by simp [off,done.count],last,
    fun i hi => row_preserve (done.exactRows i hi) grow keep,?_⟩
  exact ⟨s,b.edges.targets.length,c.edges.targets.length,grow.state _ _ hs,
    keep _ _ done.last,last,Segment.mono seg
      (show Preserves c (commitRow c) from ⟨fun _ _ h => h,fun _ _ h => h,
        fun _ _ h => h,fun _ _ h => h⟩)⟩

theorem bfs_rows [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) : RowsDone m b head := by
  induction run with
  | start _ _ => exact ⟨rfl,rfl,fun _ h => by omega⟩
  | @row head boundary level b s c prev hs hr ih =>
    obtain ⟨count,last,earlier,new⟩ := rows_append ih (bfs_linked prev).1 hs hr
    refine ⟨count,last,?_⟩
    intro i hi
    by_cases h : i < head
    · exact earlier i h
    · have eq : i = head := by omega
      subst i
      exact new

theorem complete_rows [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} (r : Returned m lim true b) :
    RowsDone m b b.states.length := by
  cases r with
  | @done head boundary level b run done =>
    have hd := (bfs_prefix_facts run).bound
    have eq : b.states.length = head := by omega
    have pad : padded head b = b := by simp [padded,eq,padRows]
    rw [pad,eq]
    exact bfs_rows run

#print axioms row_preserve
#print axioms rows_append
#print axioms bfs_rows
#print axioms complete_rows

theorem pad_preserve (n : Nat) (b : EdgeBuffer A) :
    ∀ i x, at? b.offsets i = some x → at? (padRows n b).offsets i = some x := by
  induction n generalizing b with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro i x h
    exact ih (closeRow b) i x (at_append_some [b.targets.length] h)

theorem pad_suffix (n : Nat) (b : EdgeBuffer A) :
    ∀ k, k < n → at? (padRows n b).offsets (b.offsets.length+k) = some b.targets.length := by
  induction n generalizing b with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      exact pad_preserve n (closeRow b) _ _ (at_append_new b.offsets b.targets.length)
    | succ k =>
      have len : b.offsets.length+(k+1) = (closeRow b).offsets.length+k := by
        simp only [closeRow,List.length_append,List.length_cons,List.length_nil]
        omega
      rw [len]
      exact ih (closeRow b) k (by omega)

theorem padded_rows {m : Callbacks S A} {b : AdmissionBuffer S A} {head : Nat}
    (count : b.edges.offsets.length = head+1)
    (last : at? b.edges.offsets head = some b.edges.targets.length)
    (bound : head ≤ b.states.length)
    (h : BufferOK b.edges b.edges.targets.length) :
    let out := padded head b
    out.edges.offsets.length = out.states.length+1 ∧
    (∀ i ok, RowAt m b i ok → RowAt m out i ok) ∧
    ∀ j, head ≤ j → j ≤ out.states.length →
      at? out.edges.offsets j = some out.edges.targets.length := by
  let n := b.states.length-head
  obtain ⟨_,hlen,ht,ha,hj⟩ := padding n b.edges h
  have pre : Preserves b (padded head b) := by
    refine ⟨fun _ _ h => h,?_,?_,?_⟩
    · intro i x hx
      change at? (padRows n b.edges).targets i = some x
      rw [ht,hx]
    · intro i x hx
      change at? (padRows n b.edges).actions i = some x
      rw [ha,hx]
    · intro i x hx
      change at? (padRows n b.edges).slots i = some x
      rw [hj,hx]
  refine ⟨?_,fun _ _ row => row_preserve row pre (pad_preserve n b.edges),?_⟩
  · change (padRows n b.edges).offsets.length = b.states.length+1
    rw [hlen]
    unfold n
    omega
  · intro j hlow hhigh
    change j ≤ b.states.length at hhigh
    change at? (padRows n b.edges).offsets j = some (padRows n b.edges).targets.length
    rw [ht]
    by_cases eq : j = head
    · subst j
      exact pad_preserve _ _ _ _ last
    · have hj' : j = b.edges.offsets.length + (j-(head+1)) := by omega
      have hk : j-(head+1) < n := by unfold n; omega
      rw [hj']
      exact pad_suffix n b.edges (j-(head+1)) hk

def PaddedFrom (b : AdmissionBuffer S A) (head : Nat) : Prop :=
  ∀ j, head ≤ j → j ≤ b.states.length →
    at? b.edges.offsets j = some b.edges.targets.length

theorem partial_rows [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} (r : Returned m lim false b) :
    b.edges.offsets.length = b.states.length+1 ∧
    (PaddedFrom b 0 ∨ ∃ head, head < b.states.length ∧
      (∀ i, i < head → RowAt m b i true) ∧ RowAt m b head false ∧
        PaddedFrom b (head+1)) := by
  cases r with
  | empty _ =>
    refine ⟨rfl,Or.inl ?_⟩
    intro j _ hj
    change j ≤ 0 at hj
    have eq : j = 0 := by omega
    subst j
    rfl
  | @rootCut xs _ =>
    have p := padded_rows (m:=m) (b:=seeded xs) (head:=0) rfl rfl
      (Nat.zero_le _) newBuffer_ok
    exact ⟨p.1,Or.inl p.2.2⟩
  | @rowCut head boundary level b s c run hs cut =>
    obtain ⟨count,last,prior,row⟩ := rows_append (bfs_rows run) (bfs_linked run).1 hs cut
    have bounds := scanSlots_progress m.step lim s head (rowLevel head boundary level)
      (m.actions s) 0 b
    rw [cut] at bounds
    have hb : head < c.states.length := Nat.lt_of_lt_of_le (at_some_lt _ _ _ hs) bounds.grow
    have facts := row_facts run hs
    rw [cut] at facts
    obtain ⟨len,keep,endPad⟩ := padded_rows (m:=m) (b:=commitRow c) (head:=head+1)
      count last hb facts.buffer
    exact ⟨len,Or.inr ⟨head,hb,fun i hi => keep i true (prior i hi),
      keep head false row,endPad⟩⟩

#print axioms pad_preserve
#print axioms pad_suffix
#print axioms padded_rows
#print axioms partial_rows

/- Source-level replay model of graph.blood:149–177. Analogues of
   Replay.lean:Walk.append and follow_loop_spec (Stateright-TL 5b822db).
   Re-evaluate both slot and callback against the supplied model. No check
   of the ghost rank or ghost edge slot is made by the replay routine. -/
def replayOne [DecidableEq S] [DecidableEq A] (m : Callbacks S A)
    (b : AdmissionBuffer S A) (prev cur : Nat) : Bool :=
  match at? b.states prev, at? b.states cur, at? b.entries cur with
  | some p, some s, some e =>
    match at? b.edges.targets e.incoming, at? b.edges.actions e.incoming,
      at? (m.actions p) e.slot with
    | some dest, some act, some a =>
      decide (dest = cur) && decide (a = act) && decide (m.step p a = some s)
    | _, _, _ => false
  | _, _, _ => false

def replayTail [DecidableEq S] [DecidableEq A] (m : Callbacks S A)
    (b : AdmissionBuffer S A) (prev : Nat) : List Nat → Bool
  | [] => true
  | cur :: rest => replayOne m b prev cur && replayTail m b cur rest

def replayIds [DecidableEq S] [DecidableEq A] (m : Callbacks S A)
    (b : AdmissionBuffer S A) : List Nat → Bool
  | [] => false
  | root :: rest =>
    match at? b.states root with
    | none => false
    | some s => decide (s ∈ m.initial) && replayTail m b root rest

theorem replayTail_snoc [DecidableEq S] [DecidableEq A] (m : Callbacks S A)
    (b : AdmissionBuffer S A) (ids : List Nat) (prev last cur : Nat)
    (endId : (prev::ids).getLast? = some last) :
    replayTail m b prev (ids ++ [cur]) =
      (replayTail m b prev ids && replayOne m b last cur) := by
  induction ids generalizing prev with
  | nil =>
    have he : prev = last := by simpa using endId
    subst prev
    simp [replayTail]
  | cons x xs ih =>
    have hi : (x::xs).getLast? = some last := by simpa using endId
    simp only [List.cons_append,replayTail,ih x hi,Bool.and_assoc]

theorem replayIds_snoc [DecidableEq S] [DecidableEq A] (m : Callbacks S A)
    (b : AdmissionBuffer S A) (ids : List Nat) (last cur : Nat)
    (endId : ids.getLast? = some last) :
    replayIds m b (ids ++ [cur]) = (replayIds m b ids && replayOne m b last cur) := by
  cases ids with
  | nil => simp at endId
  | cons x xs =>
    cases hs : at? b.states x with
    | none => simp [replayIds,hs]
    | some s => simp [replayIds,hs,replayTail_snoc m b xs x last cur endId,Bool.and_assoc]

theorem replay_walk [DecidableEq S] [DecidableEq A] {m : Callbacks S A}
    {r : Nat} {b : AdmissionBuffer S A}
    (facts : PathFacts m r b) {path : List Nat} {i : Nat}
    (walk : ParentWalk b.entries r path i) : replayIds m b path = true := by
  induction walk with
  | @root i e he hr =>
    have hi := at_some_lt _ _ _ he
    rw [← facts.align] at hi
    have get : at? b.states i = some b.states[i] := by
      rw [at_option,List.getElem?_eq_getElem hi]
    have zero := facts.parents i e he
    rw [ite_eq_left hr] at zero
    have path := (facts.minimal i _ e get he).1
    rw [zero.2] at path
    have root : b.states[i] ∈ m.initial := by
      cases path with
      | root h => exact h
    simp [replayIds,get,root,replayTail]
  | @step i e ids he hr walk ih =>
    have hi := at_some_lt _ _ _ he
    rw [← facts.align] at hi
    have get : at? b.states i = some b.states[i] := by
      rw [at_option,List.getElem?_eq_getElem hi]
    obtain ⟨p,a,hp,ht,ha,_,hslot,hstep⟩ := facts.linked i _ e hr get he
    rw [replayIds_snoc m b ids e.parent i (parent_walk_last walk),ih]
    simp [replayOne,hp,get,he,ht,ha,hslot,hstep]

theorem returned_replay [DecidableEq S] [DecidableEq A] {m : Callbacks S A}
    {lim : Limits} {b : AdmissionBuffer S A} {ok : Bool} (r : Returned m lim ok b)
    (i : Nat) (s : S) (hs : at? b.states i = some s) :
    ∃ path d, parentPath b.entries (rootCount m lim) (i+1) i = some path ∧
      replayIds m b path = true ∧ path.length = d+1 ∧ Minimal m s d := by
  obtain ⟨_,path,d,hp,hw,hl,hd⟩ := returned_shortest r i s hs
  exact ⟨path,d,hp,replay_walk (return_facts r) hw,hl,hd⟩

#print axioms replayTail_snoc
#print axioms replayIds_snoc
#print axioms replay_walk
#print axioms returned_replay

/-- The replaying model can differ from the exploring model. Acceptance
still certifies a real transition in the replaying model. -/
theorem replayOne_sound [DecidableEq S] [DecidableEq A] {m : Callbacks S A}
    {b : AdmissionBuffer S A} {prev cur : Nat} {p : S}
    (hp : at? b.states prev = some p) (ok : replayOne m b prev cur = true) :
    ∃ t, at? b.states cur = some t ∧ Transition m p t := by
  cases hs : at? b.states cur with
  | none => simp [replayOne,hp,hs] at ok
  | some t =>
    cases he : at? b.entries cur with
    | none => simp [replayOne,hp,hs,he] at ok
    | some e =>
      cases ht : at? b.edges.targets e.incoming with
      | none => simp [replayOne,hp,hs,he,ht] at ok
      | some dest =>
        cases ha : at? b.edges.actions e.incoming with
        | none => simp [replayOne,hp,hs,he,ht,ha] at ok
        | some act =>
          cases hj : at? (m.actions p) e.slot with
          | none => simp [replayOne,hp,hs,he,ht,ha,hj] at ok
          | some a =>
            simp [replayOne,hp,hs,he,ht,ha,hj] at ok
            exact ⟨t,rfl,a,at_member hj,ok.2⟩

theorem replayTail_sound [DecidableEq S] [DecidableEq A] (m : Callbacks S A)
    (b : AdmissionBuffer S A) (ids : List Nat) :
    ∀ prev p n, at? b.states prev = some p → Distance m p n →
      replayTail m b prev ids = true →
      ∃ i s, (prev::ids).getLast? = some i ∧ at? b.states i = some s ∧
        Distance m s (n+ids.length) := by
  induction ids with
  | nil =>
    intro prev p n hp path _
    exact ⟨prev,p,by simp,hp,path⟩
  | cons cur rest ih =>
    intro prev p n hp path ok
    simp only [replayTail,Bool.and_eq_true] at ok
    obtain ⟨t,ht,step⟩ := replayOne_sound hp ok.1
    obtain ⟨i,s,last,hs,dist⟩ := ih cur t (n+1) ht (.next path step) ok.2
    refine ⟨i,s,by simpa using last,hs,?_⟩
    rw [List.length_cons,show n+(rest.length+1) = n+1+rest.length by omega]
    exact dist

theorem changed_replay_sound [DecidableEq S] [DecidableEq A] (m : Callbacks S A)
    (b : AdmissionBuffer S A) (ids : List Nat) (ok : replayIds m b ids = true) :
    ∃ i s, ids.getLast? = some i ∧ at? b.states i = some s ∧
      Distance m s (ids.length-1) := by
  cases ids with
  | nil => simp [replayIds] at ok
  | cons root rest =>
    cases h : at? b.states root with
    | none => simp [replayIds,h] at ok
    | some p =>
      simp [replayIds,h] at ok
      simpa using replayTail_sound m b rest root p 0 h (.root ok.1) ok.2

#print axioms replayOne_sound
#print axioms replayTail_sound
#print axioms changed_replay_sound

/-- Discovery-order scan of graph.blood:108–129. The first failing
state ID must minimize transition count across all reachable violations.
The stored order matters when several states fail at the same depth. -/
def OrderedRanks (es : List ParentEntry) : Prop :=
  ∀ i j e f, i ≤ j → at? es i = some e → at? es j = some f → e.rank ≤ f.rank

def AllBelow (es : List ParentEntry) (bound : Nat) : Prop :=
  ∀ i e, at? es i = some e → e.rank ≤ bound

theorem ranked_append (es : List ParentEntry) (x : ParentEntry)
    (order : OrderedRanks es) (bound : AllBelow es x.rank) :
    OrderedRanks (es ++ [x]) ∧ AllBelow (es ++ [x]) x.rank := by
  have new : ∀ i e, at? (es ++ [x]) i = some e → es.length ≤ i → e = x := by
    intro i e h hi
    have hb := at_some_lt _ _ _ h
    simp only [List.length_append,List.length_cons,List.length_nil] at hb
    have eq : i = es.length := by omega
    subst i
    rw [at_append_new] at h
    exact (Option.some.inj h).symm
  have all : AllBelow (es ++ [x]) x.rank := by
    intro i e he
    by_cases h : i < es.length
    · rw [at_append_left _ _ _ h] at he
      exact bound i e he
    · rw [new i e he (by omega)]
      exact Nat.le_refl _
  refine ⟨?_,all⟩
  intro i j e f le he hf
  by_cases h : j < es.length
  · rw [at_append_left _ _ _ h] at hf
    rw [at_append_left _ _ _ (by omega)] at he
    exact order i j e f le he hf
  · rw [new j f hf (by omega)]
    exact all i e he

theorem scan_ordered [DecidableEq S] (m : Callbacks S A) (lim : Limits)
    (s : S) (head level : Nat) (acts : List A) :
    ∀ j (b : AdmissionBuffer S A), OrderedRanks b.entries → AllBelow b.entries (level+1) →
      OrderedRanks (scanSlots m.step lim s head level j acts b).2.entries := by
  induction acts with
  | nil => intro j b order _; exact order
  | cons a rest ih =>
    intro j b order bound
    cases hd : classify lim b.states b.edges.targets.length level (m.step s a) with
    | skip => simpa [scanSlots,hd] using ih (j+1) b order bound
    | cutEdge => simpa [scanSlots,hd] using order
    | cutNew => simpa [scanSlots,hd] using order
    | old i => simpa [scanSlots,hd] using ih (j+1) (addOld b i a j) order bound
    | fresh t =>
      obtain ⟨ord,hi⟩ := ranked_append b.entries
        ⟨head,b.edges.targets.length,j,level+1⟩ order bound
      simpa [scanSlots,hd] using ih (j+1) (addFresh b head level t a j) ord hi

theorem bfs_ordered [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) : OrderedRanks b.entries := by
  induction run with
  | @start xs _ _ =>
    change OrderedRanks (rootEntries 0 xs.length)
    intro i j e f _ he hf
    have hi := at_some_lt _ _ _ he
    have hj := at_some_lt _ _ _ hf
    rw [rootEntries_length] at hi hj
    rw [rootEntries_lookup _ _ _ hi] at he
    rw [rootEntries_lookup _ _ _ hj] at hf
    cases he
    cases hf
    exact Nat.le_refl _
  | @row head boundary level b s c prev hs hr ih =>
    obtain ⟨q,hlt⟩ := queue_prepare (bfs_prefix_facts prev) (bfs_queue prev)
      (at_some_lt _ _ _ hs)
    obtain ⟨e,he,rank,_⟩ := queue_head q hlt hs
    have bound : AllBelow b.entries (rowLevel head boundary level + 1) := by
      intro i x hx
      by_cases hi : i ≤ head
      · have h := ih i head x e hi hx he
        omega
      · rw [q.rank i (by omega) x hx]
        split <;> omega
    have order := scan_ordered m lim s head _ (m.actions s) 0 b ih bound
    rw [hr] at order
    exact order

theorem complete_ordered [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} (r : Returned m lim true b) : OrderedRanks b.entries := by
  cases r with
  | done run _ =>
    have ord := bfs_ordered run
    exact ord

#print axioms ranked_append
#print axioms scan_ordered
#print axioms bfs_ordered
#print axioms complete_ordered
#print axioms findId_none
#print axioms findId_at
#print axioms at_append_left
#print axioms at_append_new
#print axioms findId_stable
#print axioms findId_fresh
#print axioms intern_prefix
#print axioms root_duplicate
#print axioms offsets_nonempty
#print axioms offsets_final
#print axioms newBuffer_ok
#print axioms failed_step_skips
#print axioms at_some_lt

def firstMatch (test : S → Bool) : List S → Option Nat
  | [] => none
  | s :: rest => if test s then some 0 else (firstMatch test rest).map Nat.succ

theorem first_none (test : S → Bool) (xs : List S) :
    firstMatch test xs = none ↔ ∀ s ∈ xs, test s = false := by
  induction xs with
  | nil => simp [firstMatch]
  | cons x xs ih =>
    cases h : test x with
    | true => simp [firstMatch,h]
    | false => simp [firstMatch,h,ih]

theorem first_some (test : S → Bool) (xs : List S) (i : Nat)
    (h : firstMatch test xs = some i) :
    (∃ s, at? xs i = some s ∧ test s = true) ∧
    ∀ j t, at? xs j = some t → test t = true → i ≤ j := by
  induction xs generalizing i with
  | nil => simp [firstMatch] at h
  | cons x xs ih =>
    cases hx : test x with
    | true =>
      have hi : 0 = i := by simpa [firstMatch,hx] using h
      subst i
      exact ⟨⟨x,rfl,hx⟩,fun _ _ _ _ => Nat.zero_le _⟩
    | false =>
      cases hg : firstMatch test xs with
      | none => simp [firstMatch,hx,hg] at h
      | some k =>
        have hi : k+1 = i := by simpa [firstMatch,hx,hg] using h
        subst i
        obtain ⟨⟨s,hs,ok⟩,least⟩ := ih k hg
        refine ⟨⟨s,hs,ok⟩,?_⟩
        intro j t ht yes
        cases j with
        | zero =>
          have eq : x = t := Option.some.inj ht
          subst t
          rw [hx] at yes
          contradiction
        | succ j => exact Nat.succ_le_succ (least j t ht yes)

inductive SearchAnswer where
  | inconclusive
  | absent
  | witness (id : Nat)
  deriving DecidableEq

/-- test is equality with the target for reach; for invariant it reports
that checking the current state with a cleared failures vector yielded a
nonempty vector. No callback evaluation on incomplete results. -/
def searchStates (complete : Bool) (test : S → Bool) (b : AdmissionBuffer S A) :
    SearchAnswer :=
  if complete then
    match firstMatch test b.states with
    | none => .absent
    | some id => .witness id
  else .inconclusive

theorem search_incomplete (test : S → Bool) (b : AdmissionBuffer S A) :
    searchStates false test b = .inconclusive := rfl

theorem search_absent [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} (r : Returned m lim true b) (test : S → Bool) :
    searchStates true test b = .absent ↔ ∀ t n, Distance m t n → test t = false := by
  have eq : searchStates true test b = .absent ↔ firstMatch test b.states = none := by
    cases h : firstMatch test b.states <;> simp [searchStates,h]
  rw [eq,first_none]
  constructor
  · intro h t n path
    exact h t ((returned_reachability r t).mpr ⟨n,path⟩)
  · intro h t ht
    obtain ⟨n,path⟩ := (returned_reachability r t).mp ht
    exact h t n path

theorem search_shortest [DecidableEq S] [DecidableEq A]
    {m : Callbacks S A} {lim : Limits} {b : AdmissionBuffer S A}
    (r : Returned m lim true b) (test : S → Bool) (i : Nat)
    (h : searchStates true test b = .witness i) :
    ∃ s path d, at? b.states i = some s ∧ test s = true ∧
      parentPath b.entries (rootCount m lim) (i+1) i = some path ∧
      replayIds m b path = true ∧ path.length = d+1 ∧ Minimal m s d ∧
      ∀ t n, Distance m t n → test t = true → d ≤ n := by
  have hit : firstMatch test b.states = some i := by
    cases he : firstMatch test b.states with
    | none => simp [searchStates,he] at h
    | some j =>
      have eq : j = i := by simpa [searchStates,he] using h
      rw [eq]
  obtain ⟨⟨s,hs,yes⟩,first⟩ := first_some _ _ _ hit
  obtain ⟨path,d,hp,hw,hl,minimal⟩ := returned_replay r i s hs
  refine ⟨s,path,d,hs,yes,hp,hw,hl,minimal,?_⟩
  intro t n dist ok
  obtain ⟨j,hj,ht⟩ := List.mem_iff_getElem.mp ((returned_reachability r t).mpr ⟨n,dist⟩)
  have hget : at? b.states j = some t := by rw [at_option,List.getElem?_eq_getElem hj,ht]
  have order := first j t hget ok
  have facts := return_facts r
  have align := facts.align
  have bi : i < b.entries.length := by omega
  have bj : j < b.entries.length := by omega
  have ei : at? b.entries i = some b.entries[i] := by rw [at_option,List.getElem?_eq_getElem bi]
  have ej : at? b.entries j = some b.entries[j] := by rw [at_option,List.getElem?_eq_getElem bj]
  have lo := minimal.2 _ (facts.minimal _ _ _ hs ei).1
  have mid := complete_ordered r i j _ _ order ei ej
  have hi := (facts.minimal _ _ _ hget ej).2 n dist
  exact Nat.le_trans lo (Nat.le_trans mid hi)

#print axioms first_none
#print axioms first_some
#print axioms search_incomplete
#print axioms search_absent
#print axioms search_shortest

/-- A stopped root pass first refused an absent root, at full capacity. -/
theorem root_refusal [DecidableEq S] (limit : Nat) (roots xs ys : List S)
    (h : seedStates limit roots xs = (false,ys)) :
    ∃ t ∈ roots, t ∉ ys ∧ limit ≠ 0 ∧ limit ≤ ys.length := by
  induction roots generalizing xs with
  | nil => simp [seedStates] at h
  | cons x rest ih =>
    cases hx : admitRoot limit xs x with
    | none =>
      have eq : xs = ys := by simpa [seedStates,hx] using h
      subst ys
      exact ⟨x,List.mem_cons_self,(root_cut_exact limit xs x).mp hx⟩
    | some zs =>
      have tail : seedStates limit rest zs = (false,ys) := by simpa [seedStates,hx] using h
      obtain ⟨t,ht,refused⟩ := ih zs tail
      exact ⟨t,List.mem_cons_of_mem _ ht,refused⟩

def Refused (m : Callbacks S A) (lim : Limits) (s : S) (level : Nat)
    (b : AdmissionBuffer S A) (slot : Nat) : Prop :=
  ∃ a t, at? (m.actions s) slot = some a ∧ m.step s a = some t ∧
    (full lim.edges b.edges.targets.length = true ∨
      (full lim.edges b.edges.targets.length = false ∧ t ∉ b.states ∧
      (full lim.depth level = true ∨ full lim.states b.states.length = true)))

theorem immediate_refusal [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {s : S} {level j : Nat} {b : AdmissionBuffer S A} {a : A}
    (ha : at? (m.actions s) j = some a)
    (cut : classify lim b.states b.edges.targets.length level (m.step s a) = .cutEdge ∨
      classify lim b.states b.edges.targets.length level (m.step s a) = .cutNew) :
    Refused m lim s level b j := by
  cases hs : m.step s a with
  | none => simp [hs,classify] at cut
  | some t =>
    refine ⟨a,t,ha,hs,?_⟩
    cases he : full lim.edges b.edges.targets.length with
    | true => exact Or.inl rfl
    | false =>
      cases hf : findId t b.states with
      | some i => simp [hs,classify,he,hf] at cut
      | none =>
        refine Or.inr ⟨rfl,(findId_none _ _).mp hf,?_⟩
        cases hd : full lim.depth level <;> cases hu : full lim.states b.states.length <;>
          simp [hs,classify,he,hf,hd,hu] at cut ⊢

theorem scan_refusal [DecidableEq S] (m : Callbacks S A) (lim : Limits) (s : S)
    (head level : Nat) (acts : List A) (out : AdmissionBuffer S A) :
    ∀ j b, SlotsAt (m.actions s) j acts →
      scanSlots m.step lim s head level j acts b = (false,out) →
      ∃ k, j ≤ k ∧ Refused m lim s level out k := by
  induction acts with
  | nil => intro j b _ h; simp [scanSlots] at h
  | cons a rest ih =>
    intro j b slots scan
    have slot : at? (m.actions s) j = some a := slots 0 a rfl
    have tail : SlotsAt (m.actions s) (j+1) rest := by
      intro i x hx
      rw [show j+1+i = j+(i+1) by omega]
      exact slots (i+1) x hx
    have later : ∀ c, scanSlots m.step lim s head level (j+1) rest c = (false,out) →
        ∃ k, j ≤ k ∧ Refused m lim s level out k := by
      intro c h
      obtain ⟨k,hk,ref⟩ := ih (j+1) c tail h
      exact ⟨k,by omega,ref⟩
    cases hd : classify lim b.states b.edges.targets.length level (m.step s a) with
    | skip => exact later b (by simpa [scanSlots,hd] using scan)
    | old i => exact later (addOld b i a j) (by simpa [scanSlots,hd] using scan)
    | fresh t =>
      exact later (addFresh b head level t a j) (by simpa [scanSlots,hd] using scan)
    | cutEdge =>
      have eq : b = out := by simpa [scanSlots,hd] using scan
      subst out
      exact ⟨j,Nat.le_refl _,immediate_refusal slot (Or.inl hd)⟩
    | cutNew =>
      have eq : b = out := by simpa [scanSlots,hd] using scan
      subst out
      exact ⟨j,Nat.le_refl _,immediate_refusal slot (Or.inr hd)⟩

#print axioms root_refusal
#print axioms immediate_refusal
#print axioms scan_refusal

/-- Partial is justified by an actual failed guard, or by empty model
initialization. The edge count is that of the final returned prefix.
The callback at the reported slot is enabled in the original model. -/
theorem partial_cause [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} (r : Returned m lim false b) :
    m.initial = [] ∨
    (∃ t ∈ m.initial, t ∉ b.states ∧ lim.states ≠ 0 ∧ lim.states ≤ b.states.length) ∨
    ∃ head s level slot, at? b.states head = some s ∧
      Minimal m s level ∧ RowAt m b head false ∧ Refused m lim s level b slot := by
  cases r with
  | empty h => exact Or.inl h
  | rootCut h => exact Or.inr (Or.inl (root_refusal _ _ _ _ h))
  | @rowCut head boundary level b s c run hs cut =>
    let lev := rowLevel head boundary level
    obtain ⟨q,hlt⟩ := queue_prepare (bfs_prefix_facts run) (bfs_queue run)
      (at_some_lt _ _ _ hs)
    obtain ⟨e,he,rank,_⟩ := queue_head q hlt hs
    have minimal := q.minimal head s e hs he
    rw [rank] at minimal
    have slots : SlotsAt (m.actions s) 0 (m.actions s) := by
      intro i a h
      simpa using h
    obtain ⟨slot,_,ref⟩ := scan_refusal m lim s head lev (m.actions s) c 0 b slots cut
    obtain ⟨count,last,_,row⟩ := rows_append (bfs_rows run) (bfs_linked run).1 hs cut
    have pre := scan_preserves m lim s head lev (m.actions s) 0 b
    unfold lev at pre
    rw [cut] at pre
    have hget : at? c.states head = some s := pre.state _ _ hs
    have bound := at_some_lt _ _ _ hget
    have facts := row_facts run hs
    rw [cut] at facts
    have p := padded_rows (m:=m) (b:=commitRow c) (head:=head+1) count last
      bound facts.buffer
    refine Or.inr (Or.inr ⟨head,s,lev,slot,hget,minimal,p.2.1 head false row,?_⟩)
    have ht := (padding ((commitRow c).states.length-(head+1)) (commitRow c).edges
      facts.buffer).2.2.1
    unfold Refused
    simp only [padded,ht]
    exact ref

#print axioms partial_cause

def RankBudget (lim : Limits) (es : List ParentEntry) : Prop :=
  ∀ i e, at? es i = some e → Bounded lim.depth e.rank

structure AdmissionCaps (lim : Limits) (b : AdmissionBuffer S A) : Prop where
  states : Bounded lim.states b.states.length
  edges : Bounded lim.edges b.edges.targets.length
  depth : RankBudget lim b.entries

theorem not_full_next {limit used : Nat} (h : full limit used = false) :
    Bounded limit (used+1) := by
  by_cases hz : limit = 0
  · exact Or.inl hz
  · have hn : ¬ limit ≤ used := by simpa [full,hz] using h
    exact Or.inr (by omega)

theorem scan_caps [DecidableEq S] (m : Callbacks S A) (lim : Limits)
    (s : S) (head level : Nat) (acts : List A) :
    ∀ j (b : AdmissionBuffer S A), AdmissionCaps lim b →
      AdmissionCaps lim (scanSlots m.step lim s head level j acts b).2 := by
  induction acts with
  | nil => intro j b h; exact h
  | cons a rest ih =>
    intro j b h
    cases hd : classify lim b.states b.edges.targets.length level (m.step s a) with
    | skip => simpa [scanSlots,hd] using ih (j+1) b h
    | cutEdge => simpa [scanSlots,hd] using h
    | cutNew => simpa [scanSlots,hd] using h
    | old i =>
      have he : full lim.edges b.edges.targets.length = false := by
        cases hx : full lim.edges b.edges.targets.length with
        | false => rfl
        | true => cases hs : m.step s a <;> simp [classify,hs,hx] at hd
      have edge : Bounded lim.edges (addOld b i a j).edges.targets.length := by
        simpa [addOld,emit] using not_full_next he
      have next := ih (j+1) (addOld b i a j) ⟨h.states,edge,h.depth⟩
      simpa [scanSlots,hd] using next
    | fresh t =>
      obtain ⟨ht,hf⟩ := fresh_observation _ _ _ _ _ _ hd
      have hn := (findId_none t b.states).mpr hf
      have he : full lim.edges b.edges.targets.length = false := by
        cases hx : full lim.edges b.edges.targets.length with
        | false => rfl
        | true => simp [classify,ht,hx] at hd
      have hs : full lim.states b.states.length = false := by
        cases hx : full lim.states b.states.length with
        | false => rfl
        | true => simp [classify,ht,he,hn,hx] at hd
      have hl : full lim.depth level = false := by
        cases hx : full lim.depth level with
        | false => rfl
        | true => simp [classify,ht,he,hn,hx] at hd
      obtain ⟨edge,state,depth⟩ := fresh_rank_bound _ _ _ _ he hs hl
      have caps : AdmissionCaps lim (addFresh b head level t a j) := by
        refine ⟨by simpa [addFresh] using state,by simpa [addFresh,emit] using edge,?_⟩
        intro i e hi
        have hb := at_some_lt _ _ _ hi
        simp only [addFresh,List.length_append,List.length_cons,List.length_nil] at hb
        simp only [addFresh] at hi
        by_cases old : i < b.entries.length
        · rw [at_append_left _ _ _ old] at hi
          exact h.depth _ _ hi
        · have eq : i = b.entries.length := by omega
          subst i
          rw [at_append_new] at hi
          cases hi
          exact depth
      simpa [scanSlots,hd] using ih (j+1) (addFresh b head level t a j) caps

theorem seeded_caps (lim : Limits) (xs : List S) (h : Bounded lim.states xs.length) :
    AdmissionCaps lim (seeded xs : AdmissionBuffer S A) := by
  refine ⟨h,Or.inr (Nat.zero_le _),?_⟩
  intro i e he
  change at? (rootEntries 0 xs.length) i = some e at he
  have hi := at_some_lt _ _ _ he
  rw [rootEntries_length] at hi
  rw [rootEntries_lookup _ _ _ hi] at he
  cases he
  exact Or.inr (Nat.zero_le _)

theorem bfs_caps [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) : AdmissionCaps lim b := by
  induction run with
  | @start xs _ hs =>
    have h := (roots_seed_bounded lim.states m.initial [] (Or.inr (Nat.zero_le _))
      (by simp)).1
    rw [hs] at h
    exact seeded_caps lim xs h
  | @row head boundary level b s c _ _ hr ih =>
    have h := scan_caps m lim s head (rowLevel head boundary level) (m.actions s) 0 b ih
    rw [hr] at h
    exact ⟨h.states,h.edges,h.depth⟩

theorem padded_caps {b : AdmissionBuffer S A} {lim : Limits}
    (h : AdmissionCaps lim b) (ok : BufferOK b.edges b.edges.targets.length)
    (head : Nat) : AdmissionCaps lim (padded head b) := by
  refine ⟨h.states,?_,h.depth⟩
  have ht := (padding (b.states.length-head) b.edges ok).2.2.1
  simp only [padded,ht]
  exact h.edges

theorem returned_caps [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} {ok : Bool} (r : Returned m lim ok b) :
    AdmissionCaps lim b := by
  cases r with
  | empty _ => exact seeded_caps _ [] (Or.inr (Nat.zero_le _))
  | @rootCut xs hs =>
    have h := (roots_seed_bounded lim.states m.initial [] (Or.inr (Nat.zero_le _))
      (by simp)).1
    rw [hs] at h
    exact padded_caps (seeded_caps lim xs h) newBuffer_ok _
  | @rowCut head boundary level b s c run _ hr =>
    have h := scan_caps m lim s head (rowLevel head boundary level) (m.actions s) 0 b
      (bfs_caps run)
    have buf := scanSlots_close_ok m.step lim s head (rowLevel head boundary level)
      _ 0 (m.actions s) b (bfs_linked run).1 (bfs_queue run).align
    rw [hr] at h buf
    exact padded_caps (b:=commitRow c) ⟨h.states,h.edges,h.depth⟩ buf.1 _
  | done run _ => exact padded_caps (bfs_caps run) (bfs_linked run).1 _

#print axioms not_full_next
#print axioms scan_caps
#print axioms seeded_caps
#print axioms bfs_caps
#print axioms padded_caps
#print axioms returned_caps

/-- Ordered list of each value's first occurrence after the already
admitted prefix. Independent of the state limit and of findId. -/
def firstOccurrences [DecidableEq S] : List S → List S → List S
  | [], _ => []
  | x :: rest, seen =>
    if x ∈ seen then firstOccurrences rest seen
    else x :: firstOccurrences rest (seen ++ [x])

theorem seed_order [DecidableEq S] (limit : Nat) (roots : List S) :
    ∀ xs, let res := seedStates limit roots xs
          ∃ tail, xs ++ firstOccurrences roots xs = res.2 ++ tail ∧
            (res.1 = true ↔ tail = []) := by
  induction roots with
  | nil => intro xs; exact ⟨[],rfl,by simp [seedStates]⟩
  | cons x rest ih =>
    intro xs
    by_cases hx : x ∈ xs
    · have hAdmitted := root_duplicate limit xs x hx
      simpa only [seedStates,hAdmitted,firstOccurrences,ite_eq_left hx] using ih xs
    · have lookup := (findId_none x xs).mpr hx
      by_cases fullState : limit ≠ 0 ∧ limit ≤ xs.length
      · have stop : admitRoot limit xs x = none :=
          (root_cut_exact limit xs x).mpr ⟨hx,fullState⟩
        refine ⟨x :: firstOccurrences rest (xs ++ [x]),?_⟩
        simp [firstOccurrences,hx,seedStates,stop]
      · have hAdmitted : admitRoot limit xs x = some (xs ++ [x]) := by
          simp [admitRoot,lookup,fullState]
        simpa [seedStates,hAdmitted,firstOccurrences,hx,List.append_assoc] using ih (xs ++ [x])

theorem roots_at_front [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {head boundary level : Nat} {b : AdmissionBuffer S A}
    (run : BfsPrefix m lim head boundary level b) :
    rootCount m lim = (firstOccurrences m.initial []).length ∧
    ∀ i, i < rootCount m lim → at? b.states i = at? (firstOccurrences m.initial []) i := by
  induction run with
  | @start xs _ hs =>
    obtain ⟨tail,ordered,finished⟩ := seed_order lim.states m.initial []
    rw [hs] at ordered finished
    have hnil := finished.mp rfl
    have eq : firstOccurrences m.initial [] = xs := by simpa [hnil] using ordered
    simp [seeded,rootCount,hs,eq]
  | @row head boundary level b s c prev hs hr ih =>
    have h := scanSlots_progress m.step lim s head (rowLevel head boundary level)
      (m.actions s) 0 b
    rw [hr] at h
    have bound := (bfs_parents prev).1
    have align := (bfs_queue prev).align
    exact ⟨ih.1,fun i hi => (h.keep i (by omega)).trans (ih.2 i hi)⟩

#print axioms seed_order
#print axioms roots_at_front

/-- Bounds are required for successful native storage. In particular the
offset array includes its sentinel, so merely bounding states is too weak.
Native allocation success is external to this mathematical model. -/
def Fits64 (n : Nat) : Prop := n < 18446744073709551616

structure StorageFits (m : Callbacks S A) (b : AdmissionBuffer S A) : Prop where
  statesOffset : Fits64 (b.states.length+1)
  edges : Fits64 b.edges.targets.length
  initials : Fits64 m.initial.length
  callbacks : ∀ s ∈ b.states, Fits64 (m.actions s).length

theorem word_readback (n : Nat) (hn : Fits64 n) : (UInt64.ofNat n).toNat = n := by
  change n % 18446744073709551616 = n
  exact Nat.mod_eq_of_lt hn

theorem parent_rank_index (es : List ParentEntry) (roots : Nat)
    (h : ParentOK roots es) (i : Nat) (e : ParentEntry) (he : at? es i = some e) :
    e.rank ≤ i := by
  induction i using Nat.strongRecOn generalizing e with
  | ind i ih =>
    have localRank := h i e he
    by_cases hr : i < roots
    · rw [ite_eq_left hr] at localRank
      rw [localRank.2]
      exact Nat.zero_le _
    · rw [ite_eq_right hr] at localRank
      obtain ⟨earlier,p,hp,rank⟩ := localRank
      have hbound := ih e.parent earlier p hp
      omega

theorem stored_index_bounds [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} {ok : Bool} (r : Returned m lim ok b)
    (storage : StorageFits m b) (i : Nat) (e : ParentEntry)
    (he : at? b.entries i = some e) :
    Fits64 i ∧ Fits64 (i+1) ∧ Fits64 e.parent ∧ Fits64 e.rank ∧ Fits64 (e.rank+1) ∧
    (rootCount m lim ≤ i → Fits64 e.incoming ∧ Fits64 (e.incoming+1) ∧
      Fits64 e.slot ∧ Fits64 (e.slot+1)) := by
  have facts := return_facts r
  have hi := at_some_lt _ _ _ he
  rw [← facts.align] at hi
  have rank := parent_rank_index _ _ facts.parents i e he
  have parent := facts.parents i e he
  have hp : e.parent ≤ i := by
    split at parent
    · exact Nat.le_of_eq parent.1
    · exact Nat.le_of_lt parent.1
  have hs := storage.statesOffset
  unfold Fits64 at hs ⊢
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro nonroot
  have get : at? b.states i = some b.states[i] := by
    rw [at_option,List.getElem?_eq_getElem hi]
  obtain ⟨p,a,hp',ht,_,_,hslot,_⟩ := facts.linked i _ e nonroot get he
  have incoming := at_some_lt _ _ _ ht
  have slot := at_some_lt _ _ _ hslot
  have edgeBound := storage.edges
  have actionBound := storage.callbacks p (at_member hp')
  unfold Fits64 at edgeBound actionBound
  exact ⟨by omega,by omega,by omega,by omega⟩

def checkedPath (b : AdmissionBuffer S A) (r i : Nat) : List Nat :=
  if b.states.length ≤ i ∨ b.entries.length ≤ i then []
  else (parentPath b.entries r (i+1) i).getD []

theorem invalid_path (b : AdmissionBuffer S A) (r i : Nat)
    (h : b.states.length ≤ i ∨ b.entries.length ≤ i) : checkedPath b r i = [] := by
  simp [checkedPath,h]

theorem valid_path_replays [DecidableEq S] [DecidableEq A] {m : Callbacks S A}
    {lim : Limits} {b : AdmissionBuffer S A} {ok : Bool} (r : Returned m lim ok b)
    (i : Nat) (s : S) (hs : at? b.states i = some s) :
    let path := checkedPath b (rootCount m lim) i
    replayIds m b path = true ∧ Minimal m s (path.length-1) := by
  obtain ⟨path,d,hp,replay,hl,minimal⟩ := returned_replay r i s hs
  have hi := at_some_lt _ _ _ hs
  have align := (return_facts r).align
  have valid : ¬ (b.states.length ≤ i ∨ b.entries.length ≤ i) := by omega
  have eq : checkedPath b (rootCount m lim) i = path := by
    simp [checkedPath,valid,hp]
  simpa [eq,hl,replay] using minimal

#print axioms word_readback
#print axioms parent_rank_index
#print axioms stored_index_bounds
#print axioms invalid_path
#print axioms valid_path_replays

/-- Reconstruct g.depth from the last metadata entry. This readout starts
at zero and agrees with every native update: an old target, skipped step,
cut, commit or padding leaves entries unchanged, while addFresh sets it
to the new layer. -/
def reportedDepth (b : AdmissionBuffer S A) : Nat :=
  match at? b.entries (b.entries.length-1) with
  | none => 0
  | some e => e.rank

theorem depth_seed (xs : List S) :
    reportedDepth (seeded xs : AdmissionBuffer S A) = 0 := by
  unfold reportedDepth
  simp only [seeded,rootEntries_length]
  cases xs.length with
  | zero => rfl
  | succ n => rw [rootEntries_lookup _ _ _ (show n+1-1 < n+1 by omega)]

theorem depth_fresh (b : AdmissionBuffer S A) (head level : Nat) (t : S) (a : A)
    (j : Nat) : reportedDepth (addFresh b head level t a j) = level+1 := by
  simp [reportedDepth,addFresh,at_append_new]

theorem depth_old (b : AdmissionBuffer S A) (i : Nat) (a : A) (j : Nat) :
    reportedDepth (addOld b i a j) = reportedDepth b := rfl

theorem depth_maximum [DecidableEq S] {m : Callbacks S A} {lim : Limits}
    {b : AdmissionBuffer S A} (r : Returned m lim true b) :
    (∀ s ∈ b.states, ∃ n, Minimal m s n ∧ n ≤ reportedDepth b) ∧
    (b.states ≠ [] → ∃ s ∈ b.states, Minimal m s (reportedDepth b)) := by
  have f := return_facts r
  have align := f.align
  by_cases zero : b.states = []
  · simp [zero]
  · have pos : 0 < b.states.length := List.length_pos_iff.mpr zero
    let k := b.entries.length-1
    have hk : k < b.entries.length := by unfold k; omega
    have ks : k < b.states.length := by omega
    have last : at? b.entries k = some b.entries[k] := by
      rw [at_option,List.getElem?_eq_getElem hk]
    have val : reportedDepth b = b.entries[k].rank := by
      unfold reportedDepth
      change (match at? b.entries k with | none => 0 | some e => e.rank) = _
      rw [last]
    rw [val]
    constructor
    · intro s hs
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hs
      have get : at? b.states i = some s := by rw [at_option,List.getElem?_eq_getElem hi,he]
      have bi : i < b.entries.length := by omega
      have ei : at? b.entries i = some b.entries[i] := by
        rw [at_option,List.getElem?_eq_getElem bi]
      exact ⟨_,f.minimal _ _ _ get ei,complete_ordered r i k _ _ (by unfold k; omega) ei last⟩
    · intro _
      have get : at? b.states k = some b.states[k] := by
        rw [at_option,List.getElem?_eq_getElem ks]
      exact ⟨_,at_member get,f.minimal k _ _ get last⟩

#print axioms depth_seed
#print axioms depth_fresh
#print axioms depth_old
#print axioms depth_maximum
end SanguineGraphRefine
