import Std

/-!
Source-oriented graph primitives for core/graph.blood at
fc6cce4f9c3de88f3a391bb5a2eb62899ab6e1d2. The finite list map below
models successful, lawful Eq/Hash lookup, NOT the hash table runtime.
The append operations are normal-return Nat-indexed analogues of the
Blood Vec operations. Allocation, u64 representability, callbacks and a
formal source-to-model simulation remain separate obligations.

These are local transition proofs, not yet an end-to-end BFS theorem.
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
    · cases hq : findId s xs <;> simp [findId, h, hq] at *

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
    simp [intern, h, List.nodup_append, nd, hn]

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
      by_contra hn
      have hh := (findId_none s xs).mpr hn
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
        simp [List.nodup_append, hn]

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

#print axioms intern_lookup
#print axioms intern_unique
#print axioms intern_preserves_old
#print axioms root_cut_exact
#print axioms root_admission_bounded
#print axioms emit_ok
#print axioms emit_at_new
#print axioms closeRow_ok
#print axioms padding
end SanguineGraphRefine
