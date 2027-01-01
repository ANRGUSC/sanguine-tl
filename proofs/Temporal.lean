import Std

/-!
Sanguine's mathematical LTL tableau and CTL* shared-product obligations.
The recurrences and justice polarities are those of core/ltl.blood (`ltl_eval`,
`ltl_justice`). The basin invariant and quantifier polarity correspond to
core/star.blood (`star_basins`, `star_path`, `ctl_star`).

Related checked proofs in Stateright-TL (temporal branch):
verification/lean/Proofs/Tableau.lean (`LocalAt`, `Unmet`),
verification/lean/Proofs/BranchStar.lean (bottom-up quantification), and
verification/lean/Proofs/SharedStar.lean (shared product rows).
These statements model unbounded mathematical time and predicate streams;
they do not certify Blood's bit packing, postorder validation, enumeration,
CSR implementation, or the correctness of the accepting-cycle oracle.
-/
namespace SanguineTemporal

abbrev Stream := Nat → Prop

def Until (a b : Stream) (i : Nat) : Prop :=
  ∃ j, i ≤ j ∧ b j ∧ ∀ k, i ≤ k → k < j → a k

def InfOften (a : Stream) : Prop := ∀ i, ∃ j, i ≤ j ∧ a j

def MuLocal (a b z : Stream) : Prop :=
  ∀ i, z i ↔ b i ∨ (a i ∧ z (i + 1))

def MuJustice (b z : Stream) : Prop := InfOften (fun j => ¬ z j ∨ b j)

/-- Finite back-propagation of a reached goal through the tableau recurrence. -/
private theorem propagate (a b z : Stream) (recurrence : MuLocal a b z)
    (d : Nat) (i : Nat) (hit : b (i + d))
    (guard : ∀ k, i ≤ k → k < i + d → a k) : z i := by
  induction d generalizing i with
  | zero =>
    exact (recurrence i).2 (Or.inl (by simpa using hit))
  | succ d ih =>
    apply (recurrence i).2
    refine Or.inr ⟨guard i (by omega) (by omega), ?_⟩
    apply ih (i + 1)
    · have eq : i + 1 + d = i + (d + 1) := by omega
      rw [eq]
      exact hit
    · intro k hk hlt
      exact guard k (by omega) (by omega)

/-- The local recurrence and recurring justice select exactly the least
solution, not a spurious infinitely postponed eventuality. -/
theorem muCorrect (a b z : Stream) (recurrence : MuLocal a b z)
    (justice : MuJustice b z) (i : Nat) : z i ↔ Until a b i := by
  classical
  constructor
  · intro start
    by_cases h : Until a b i
    · exact h
    · exfalso
      have invariant : ∀ d, z (i + d) ∧ ∀ k, i ≤ k → k < i + d → a k := by
        intro d
        induction d with
        | zero =>
          refine ⟨by simpa using start, ?_⟩
          intro k hk hlt
          omega
        | succ d ih =>
          have noHit : ¬ b (i + d) := fun hit =>
            h ⟨i + d, by omega, hit, ih.2⟩
          have step := ((recurrence (i + d)).1 ih.1).resolve_left noHit
          refine ⟨by simpa [Nat.add_assoc] using step.2, ?_⟩
          intro k hk hlt
          by_cases before : k < i + d
          · exact ih.2 k hk before
          · have eq : k = i + d := by omega
            rw [eq]
            exact step.1
      obtain ⟨j, hj, accept⟩ := justice i
      have eq : i + (j - i) = j := by omega
      have inv := invariant (j - i)
      rw [eq] at inv
      rcases accept with nz | hit
      · exact nz inv.1
      · exact h ⟨j, hj, hit, inv.2⟩
  · rintro ⟨j, hj, hit, guard⟩
    have eq : i + (j - i) = j := by omega
    apply propagate a b z recurrence (j - i) i
    · rw [eq]; exact hit
    · rw [eq]; exact guard


/-- Actual strong-until truth values satisfy both the recurrence and the
justice requirement, supplying the semantic valuation for product coverage. -/
theorem untilLocal (a b : Stream) : MuLocal a b (Until a b) := by
  intro i
  constructor
  · rintro ⟨j, hj, hb, guard⟩
    by_cases eq : j = i
    · exact Or.inl (eq ▸ hb)
    · refine Or.inr ⟨guard i (by omega) (by omega), j, by omega, hb, ?_⟩
      intro k hk hlt
      exact guard k (by omega) hlt
  · intro h
    rcases h with hb | ⟨ha, j, hj, hb, guard⟩
    · exact ⟨i, by omega, hb, fun k hk hlt => by omega⟩
    · refine ⟨j, by omega, hb, ?_⟩
      intro k hk hlt
      by_cases eq : k = i
      · exact eq.symm ▸ ha
      · exact guard k (by omega) hlt

theorem untilJustice (a b : Stream) : MuJustice b (Until a b) := by
  classical
  intro i
  by_cases h : Until a b i
  · obtain ⟨j, hj, hb, _⟩ := h
    exact ⟨j, hj, Or.inr hb⟩
  · exact ⟨i, by omega, Or.inl h⟩

/-- Exact greatest-solution recurrence of G/R. The row used by the product
is z OR NOT b, i.e. acceptance when the dual least obligation is discharged. -/
def Release (a b : Stream) (i : Nat) : Prop :=
  ¬ Until (fun k => ¬ a k) (fun k => ¬ b k) i

def NuLocal (a b z : Stream) : Prop :=
  ∀ i, z i ↔ b i ∧ (a i ∨ z (i + 1))

def NuJustice (b z : Stream) : Prop := InfOften (fun j => z j ∨ ¬ b j)

theorem nuCorrect (a b z : Stream) (recurrence : NuLocal a b z)
    (justice : NuJustice b z) (i : Nat) : z i ↔ Release a b i := by
  classical
  have dual : MuLocal (fun k => ¬ a k) (fun k => ¬ b k) (fun k => ¬ z k) := by
    intro k
    change ¬ z k ↔ ¬ b k ∨ (¬ a k ∧ ¬ z (k + 1))
    constructor
    · intro nz
      by_cases hb : b k
      · refine Or.inr ⟨?_, ?_⟩
        · intro ha
          exact nz ((recurrence k).2 ⟨hb, Or.inl ha⟩)
        · intro hn
          exact nz ((recurrence k).2 ⟨hb, Or.inr hn⟩)
      · exact Or.inl hb
    · intro hn hz
      obtain ⟨hb, hrest⟩ := (recurrence k).1 hz
      rcases hn with nb | ⟨na, nn⟩
      · exact nb hb
      · rcases hrest with ha | hn
        · exact na ha
        · exact nn hn
  have fair : MuJustice (fun k => ¬ b k) (fun k => ¬ z k) := by
    intro k
    obtain ⟨j, hj, h⟩ := justice k
    exact ⟨j, hj, h.elim (fun hz => Or.inl (fun nz => nz hz)) Or.inr⟩
  have result := muCorrect _ _ _ dual fair i
  change (¬ z i ↔ Until (fun k => ¬ a k) (fun k => ¬ b k) i) at result
  unfold Release
  constructor
  · intro hz h
    exact (result.2 h) hz
  · intro h
    apply Classical.byContradiction
    intro nz
    exact h (result.1 nz)

/-- W has the same local recurrence as U, but a greater-solution justice
row (z OR NOT a). Its dual is strong until with guard NOT b and goal
NOT b AND NOT a; this accounts for the distinct W row in ltl_justice. -/
def WeakUntil (a b : Stream) (i : Nat) : Prop :=
  ¬ Until (fun k => ¬ b k) (fun k => ¬ b k ∧ ¬ a k) i

theorem weakUntilCorrect (a b z : Stream) (recurrence : MuLocal a b z)
    (justice : InfOften (fun j => z j ∨ ¬ a j)) (i : Nat) :
    z i ↔ WeakUntil a b i := by
  classical
  have dual : MuLocal (fun k => ¬ b k) (fun k => ¬ b k ∧ ¬ a k) (fun k => ¬ z k) := by
    intro k
    change ¬ z k ↔ (¬ b k ∧ ¬ a k) ∨ (¬ b k ∧ ¬ z (k + 1))
    constructor
    · intro nz
      have nb : ¬ b k := fun hb => nz ((recurrence k).2 (Or.inl hb))
      by_cases ha : a k
      · exact Or.inr ⟨nb, fun hn => nz ((recurrence k).2 (Or.inr ⟨ha, hn⟩))⟩
      · exact Or.inl ⟨nb, ha⟩
    · intro h hz
      rcases (recurrence k).1 hz with hb | ⟨ha, hn⟩
      · rcases h with ⟨nb, _⟩ | ⟨nb, _⟩
        · exact nb hb
        · exact nb hb
      · rcases h with ⟨_, na⟩ | ⟨_, nn⟩
        · exact na ha
        · exact nn hn
  have fair : MuJustice (fun k => ¬ b k ∧ ¬ a k) (fun k => ¬ z k) := by
    intro k
    obtain ⟨j, hj, h⟩ := justice k
    refine ⟨j, hj, ?_⟩
    by_cases hz : z j
    · exact Or.inl (fun nz => nz hz)
    · have nb : ¬ b j := fun hb => hz ((recurrence j).2 (Or.inl hb))
      exact Or.inr ⟨nb, h.resolve_left hz⟩
  have result := muCorrect _ _ _ dual fair i
  change (¬ z i ↔ Until (fun k => ¬ b k) (fun k => ¬ b k ∧ ¬ a k) i) at result
  unfold WeakUntil
  constructor
  · intro hz h
    exact (result.2 h) hz
  · intro h
    apply Classical.byContradiction
    intro nz
    exact h (result.1 nz)

/-- Specialization of the exact recurrences and justice rows for F and G. -/
theorem eventuallyCorrect (a z : Stream)
    (recurrence : ∀ i, z i ↔ a i ∨ z (i + 1)) (justice : MuJustice a z) (i : Nat) :
    z i ↔ ∃ j, i ≤ j ∧ a j := by
  have ml : MuLocal (fun _ => True) a z := by
    intro k
    simpa using recurrence k
  have h := muCorrect _ _ _ ml justice i
  constructor
  · intro hz
    obtain ⟨j, hj, ha, _⟩ := h.1 hz
    exact ⟨j, hj, ha⟩
  · rintro ⟨j, hj, ha⟩
    exact h.2 ⟨j, hj, ha, fun _ _ _ => True.intro⟩

theorem globallyCorrect (a z : Stream)
    (recurrence : ∀ i, z i ↔ a i ∧ z (i + 1)) (justice : NuJustice a z) (i : Nat) :
    z i ↔ ∀ j, i ≤ j → a j := by
  classical
  have nl : NuLocal (fun _ => False) a z := by
    intro k
    simpa using recurrence k
  have h := nuCorrect _ _ _ nl justice i
  constructor
  · intro hz j hj
    apply Classical.byContradiction
    intro na
    exact h.1 hz ⟨j, hj, na, fun _ _ _ => id⟩
  · intro all
    apply h.2
    rintro ⟨j, hj, na, _⟩
    exact na (all j hj)

/-! Shared CTL* product: predecessor closure and fresh accepting cycles. -/
section Basins
variable {V : Type}

inductive Reach (edge : V → V → Prop) : V → V → Prop where
  | refl (v : V) : Reach edge v v
  | prepend {u v w : V} : edge u v → Reach edge v w → Reach edge u w

def PredClosed (edge : V → V → Prop) (marked : V → Prop) : Prop :=
  ∀ u v, edge u v → marked v → marked u

def Basin (edge : V → V → Prop) (seed : V) (v : V) : Prop := Reach edge v seed

theorem basinClosed (edge : V → V → Prop) (seed : V) :
    PredClosed edge (Basin edge seed) := by
  intro u v h hm
  exact .prepend h hm

theorem reachMarked {edge : V → V → Prop} {marked : V → Prop}
    (closed : PredClosed edge marked) {u v : V} (path : Reach edge u v) :
    marked v → marked u := by
  induction path with
  | refl _ => exact id
  | prepend e _ ih =>
    intro h
    exact closed _ _ e (ih h)

/-- `accepting` describes vertices on an accepting closed walk. A finite
prefix does not affect the infinite acceptance obligations. -/
def Accepts (edge : V → V → Prop) (accepting : V → Prop) (v : V) : Prop :=
  ∃ c, Reach edge v c ∧ accepting c

def addBasin (edge : V → V → Prop) (marked : V → Prop) (seed : V) (v : V) : Prop :=
  marked v ∨ Basin edge seed v

theorem addBasinInvariant (edge : V → V → Prop) (marked accepting : V → Prop)
    (closed : PredClosed edge marked) (sound : ∀ v, marked v → Accepts edge accepting v)
    (seed : V) (hs : accepting seed) :
    PredClosed edge (addBasin edge marked seed) ∧
    ∀ v, addBasin edge marked seed v → Accepts edge accepting v := by
  constructor
  · intro u v he hv
    rcases hv with old | new
    · exact Or.inl (closed u v he old)
    · exact Or.inr (Reach.prepend he new)
  · intro v hv
    rcases hv with old | new
    · exact sound v old
    · exact ⟨seed, new, hs⟩

/-- An unmarked root admitting acceptance necessarily reaches an unmarked
accepting cycle vertex. Thus a fresh-cycle search may not miss that root. -/
theorem freshCycle (edge : V → V → Prop) (marked accepting : V → Prop)
    (closed : PredClosed edge marked) (v : V) (miss : ¬ marked v)
    (hit : Accepts edge accepting v) :
    ∃ c, Reach edge v c ∧ accepting c ∧ ¬ marked c := by
  obtain ⟨c, path, hc⟩ := hit
  exact ⟨c, path, hc, fun hm => miss (reachMarked closed path hm)⟩

/-- Mutual reachability on a closed walk means no cycle can be partially
marked by predecessor-closed reverse basins. -/
theorem cycleUniform {edge : V → V → Prop} {marked : V → Prop}
    (closed : PredClosed edge marked) {u v : V}
    (uv : Reach edge u v) (vu : Reach edge v u) : marked u ↔ marked v :=
  ⟨reachMarked closed vu, reachMarked closed uv⟩

/-- Once an exhaustive fresh-cycle search fails, the rows are exact at all
candidate roots. Completeness of that search is the explicit `none` premise. -/
theorem basinsCorrect (edge : V → V → Prop) (root marked accepting : V → Prop)
    (closed : PredClosed edge marked) (sound : ∀ v, marked v → Accepts edge accepting v)
    (none : ¬ ∃ r c, root r ∧ Reach edge r c ∧ accepting c ∧ ¬ marked c) :
    ∀ r, root r → (marked r ↔ Accepts edge accepting r) := by
  classical
  intro r hr
  refine ⟨sound r, ?_⟩
  intro hit
  apply Classical.byContradiction
  intro miss
  obtain ⟨c, hc, ha, hm⟩ := freshCycle edge marked accepting closed r miss hit
  exact none ⟨r, c, hr, hc, ha, hm⟩
end Basins

/-- The product searches for a *violation* of its argument. For an
existential quantifier star_path negates its argument first; for a universal
quantifier it does not. This is the row rule `found.labels[s] == existential`. -/
theorem quantifierPolarity {Run : Type} (admitted holds : Run → Prop)
    (existsHit forallHit : Bool)
    (ex : existsHit = true ↔ ∃ r, admitted r ∧ ¬ ¬ holds r)
    (all : forallHit = true ↔ ∃ r, admitted r ∧ ¬ holds r) :
    ((existsHit == true) = true ↔ ∃ r, admitted r ∧ holds r) ∧
    ((forallHit == false) = true ↔ ∀ r, admitted r → holds r) := by
  classical
  constructor
  · have eqTrue : (existsHit == true) = true ↔ existsHit = true := by
      cases existsHit <;> decide
    rw [eqTrue]
    constructor
    · intro hit
      obtain ⟨r, hr, hnn⟩ := ex.1 hit
      exact ⟨r, hr, Classical.byContradiction hnn⟩
    · rintro ⟨r, hr, hh⟩
      exact ex.2 ⟨r, hr, fun nh => nh hh⟩
  · have eqFalse : (forallHit == false) = true ↔ forallHit ≠ true := by
      cases forallHit <;> decide
    rw [eqFalse]
    constructor
    · intro noHit r hr
      apply Classical.byContradiction
      intro nh
      exact noHit (all.2 ⟨r, hr, nh⟩)
    · intro every h
      obtain ⟨r, hr, nh⟩ := all.1 h
      exact nh (every r hr)

#print axioms muCorrect
#print axioms untilLocal
#print axioms untilJustice
#print axioms nuCorrect
#print axioms weakUntilCorrect
#print axioms eventuallyCorrect
#print axioms globallyCorrect
#print axioms addBasinInvariant
#print axioms freshCycle
#print axioms cycleUniform
#print axioms basinsCorrect
#print axioms quantifierPolarity
end SanguineTemporal
