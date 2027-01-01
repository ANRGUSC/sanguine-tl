import Std

/-!
Semantic model of the local LTL optimizer. Vertices are the stored reachable
states. The caller supplies all completion edges and a legal first edge
at every vertex. Parallel edges may have distinct action/slot identifiers.
-/
namespace Planner

structure Edge (S A : Type) where
  src : S
  action : Option A
  dst : S

structure Graph (S A : Type) where
  root : S → Prop
  inhabited : ∃ s, root s
  legal : Edge S A → Prop
  first : S → Edge S A
  source : ∀ s, (first s).src = s
  allowed : ∀ s, legal (first s)
  vertices : List S
  cover : ∀ s, s ∈ vertices

variable {S A : Type}

inductive Reach (g : Graph S A) : S → Prop where
  | start {s : S} : g.root s → Reach g s
  | step (e : Edge S A) : Reach g e.src → g.legal e → Reach g e.dst

abbrev Run (S A : Type) := Nat → Edge S A

def Walk (g : Graph S A) (p : Run S A) : Prop :=
  ∀ n, g.legal (p n) ∧ (p (n+1)).src = (p n).dst

def Execution (g : Graph S A) (p : Run S A) : Prop :=
  g.root (p 0).src ∧ Walk g p

def Lasso (p : Run S A) : Prop :=
  ∃ i j : Nat, i < j ∧ ∀ k, p (i+k) = p (j+k)

private theorem repeatIn (xs : List S) (u : Nat → S)
    (h : ∀ n, u n ∈ xs) : ∃ i j, i < j ∧ u i = u j := by
  induction xs generalizing u with
  | nil => exact False.elim (List.not_mem_nil (h 0))
  | cons x xs ih =>
    by_cases hx : ∃ i, u i = x
    · obtain ⟨i, hi⟩ := hx
      by_cases hy : ∃ j, i < j ∧ u j = x
      · obtain ⟨j, hj, hje⟩ := hy
        exact ⟨i, j, hj, hi.trans hje.symm⟩
      · have rest : ∀ n : Nat, u (i+1+n) ∈ xs := by
          intro n
          apply (List.mem_cons.mp (h (i+1+n))).resolve_left
          intro he
          exact hy ⟨i+1+n, by omega, he⟩
        obtain ⟨a, b, hab, he⟩ := ih (fun n => u (i+1+n)) rest
        exact ⟨i+1+a, i+1+b, by omega, he⟩
    · apply ih u
      intro n
      exact (List.mem_cons.mp (h n)).resolve_left (fun he => hx ⟨n, he⟩)

private def prepend (e : Edge S A) (p : Run S A) : Run S A
  | 0 => e
  | n+1 => p n

private theorem prependLasso (e : Edge S A) {p : Run S A} (hp : Lasso p) :
    Lasso (prepend e p) := by
  obtain ⟨i,j,hij,h⟩ := hp
  refine ⟨i+1,j+1,by omega,?_⟩
  intro k
  rw [show i+1+k = i+k+1 by omega, show j+1+k = j+k+1 by omega]
  exact h k

private theorem prependWalk {g : Graph S A} {e : Edge S A} {p : Run S A}
    (ok : g.legal e) (link : (p 0).src = e.dst) (hp : Walk g p) :
    Walk g (prepend e p) := by
  intro n
  cases n with
  | zero => exact ⟨ok, link⟩
  | succ n => exact hp n

/-- Follow the first successor. Repetition of a vertex forces repetition
of the entire deterministic suffix, including edge labels. -/
theorem firstLasso (g : Graph S A) (s : S) :
    ∃ p : Run S A, (p 0).src = s ∧ Walk g p ∧ Lasso p := by
  let v : Nat → S := Nat.rec (motive := fun _ => S) s (fun _ x => (g.first x).dst)
  let p : Run S A := fun n => g.first (v n)
  refine ⟨p, g.source s, ?_, ?_⟩
  · intro n
    exact ⟨g.allowed (v n), g.source (v (n+1))⟩
  · obtain ⟨i,j,hij,h⟩ := repeatIn g.vertices v (fun n => g.cover (v n))
    refine ⟨i,j,hij,?_⟩
    intro k
    change g.first (v (i+k)) = g.first (v (j+k))
    apply congrArg g.first
    induction k with
    | zero => exact h
    | succ k ih => exact congrArg (fun x => (g.first x).dst) ih

private theorem prefixToRoot (g : Graph S A) {s : S} (reach : Reach g s)
    (p : Run S A) (src : (p 0).src = s) (hp : Walk g p) (hl : Lasso p) :
    ∃ q n, Execution g q ∧ Lasso q ∧ ∀ k, q (n+k) = p k := by
  induction reach generalizing p with
  | start hr => exact ⟨p, 0, ⟨by rw [src]; exact hr, hp⟩, hl, fun k => by rw [Nat.zero_add]⟩
  | step e _ ok ih =>
    obtain ⟨q, n, hq, lq, h⟩ :=
      ih (prepend e p) rfl (prependWalk ok src hp) (prependLasso e hl)
    refine ⟨q, n+1, hq, lq, ?_⟩
    intro k
    rw [show n+1+k = n+(k+1) by omega]
    exact h (k+1)

/-- Keep the actual offending edge, even if a parallel edge would be safe. -/
theorem extendEdge (g : Graph S A) (e : Edge S A) (reach : Reach g e.src)
    (ok : g.legal e) :
    ∃ p n, Execution g p ∧ Lasso p ∧ p n = e ∧ (g.root e.src → n = 0) := by
  obtain ⟨tail, link, walk, loop⟩ := firstLasso g e.dst
  have hw := prependWalk ok link walk
  have hl := prependLasso e loop
  by_cases hr : g.root e.src
  · exact ⟨prepend e tail, 0, ⟨hr, hw⟩, hl, rfl, fun _ => rfl⟩
  · obtain ⟨p, n, hp, lp, h⟩ := prefixToRoot g reach (prepend e tail) rfl hw hl
    exact ⟨p,n,hp,lp,h 0,fun r => False.elim (hr r)⟩

inductive Local (S A : Type) where
  | bit : Bool → Local S A
  | state : (S → Bool) → Local S A
  | step : (Edge S A → Bool) → Local S A
  | neg : Local S A → Local S A
  | both : Local S A → Local S A → Local S A
  | either : Local S A → Local S A → Local S A

def eval (e : Edge S A) : Local S A → Bool
  | .bit b => b
  | .state f => f e.src
  | .step f => f e
  | .neg x => !(eval e x)
  | .both x y => eval e x && eval e y
  | .either x y => eval e x || eval e y

def usesStep : Local S A → Bool
  | .bit _ => false
  | .state _ => false
  | .step _ => true
  | .neg x => usesStep x
  | .both x y => usesStep x || usesStep y
  | .either x y => usesStep x || usesStep y

theorem stateOnly (x : Local S A) (a b : Edge S A) (same : a.src = b.src)
    (h : usesStep x = false) : eval a x = eval b x := by
  induction x with
  | bit _ => rfl
  | state f => exact congrArg f same
  | step _ => cases h
  | neg x ih => simp only [eval, ih h]
  | both x y ix iy =>
    have hh : usesStep x = false ∧ usesStep y = false := by simpa [usesStep] using h
    simp only [eval, ix hh.1, iy hh.2]
  | either x y ix iy =>
    have hh : usesStep x = false ∧ usesStep y = false := by simpa [usesStep] using h
    simp only [eval, ix hh.1, iy hh.2]

inductive Scope where
  | initial
  | always
  | never

def Holds (m : Scope) (x : Local S A) (p : Run S A) : Prop :=
  match m with
  | .initial => eval (p 0) x = true
  | .always => ∀ i, eval (p i) x = true
  | .never => ¬ ∃ i, eval (p i) x = true

def Good (m : Scope) (b : Bool) : Prop :=
  match m with
  | .never => b ≠ true
  | _ => b = true

def Selected (g : Graph S A) (m : Scope) (s : S) : Prop :=
  m = .initial → g.root s

def EdgesPass (g : Graph S A) (m : Scope) (x : Local S A) : Prop :=
  ∀ e, g.legal e → Selected g m e.src → Good m (eval e x)

def Scan (g : Graph S A) (m : Scope) (x : Local S A) : Prop :=
  if usesStep x then EdgesPass g m x
  else ∀ s, Selected g m s → Good m (eval ⟨s, none, s⟩ x)

theorem scansEdges (g : Graph S A) (m : Scope) (x : Local S A) :
    Scan g m x ↔ EdgesPass g m x := by
  unfold Scan
  cases hx : usesStep x with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    constructor
    · intro h e _ sel
      rw [stateOnly x e ⟨e.src, none, e.src⟩ rfl hx]
      exact h e.src sel
    · intro h s sel
      rw [stateOnly x ⟨s, none, s⟩ (g.first s) (g.source s).symm hx]
      exact h (g.first s) (g.allowed s) (by rw [g.source]; exact sel)

theorem scanSound {g : Graph S A} {m : Scope} {x : Local S A}
    (h : Scan g m x) (p : Run S A) (hp : Execution g p) : Holds m x p := by
  have he := (scansEdges g m x).mp h
  cases m with
  | initial => exact he (p 0) (hp.2 0).1 (fun _ => hp.1)
  | always => exact fun n => he (p n) (hp.2 n).1 (fun eq => nomatch eq)
  | never =>
    intro ex
    obtain ⟨n,hn⟩ := ex
    exact he (p n) (hp.2 n).1 (fun eq => nomatch eq) hn

/-- Passing every ultimately periodic execution already suffices for the scan. -/
theorem scanComplete (g : Graph S A) (closed : ∀ s, Reach g s)
    (m : Scope) (x : Local S A)
    (h : ∀ p, Execution g p → Lasso p → Holds m x p) : Scan g m x := by
  apply (scansEdges g m x).mpr
  intro e ok sel
  obtain ⟨p,n,hp,lp,hit,atRoot⟩ := extendEdge g e (closed e.src) ok
  have hm := h p hp lp
  rw [← hit]
  cases m with
  | initial =>
    rw [atRoot (sel rfl)]
    exact hm
  | always => exact hm n
  | never => exact fun yes => hm ⟨n, yes⟩

theorem lassoRefutation (g : Graph S A) (closed : ∀ s, Reach g s)
    (m : Scope) (x : Local S A) (bad : ¬Scan g m x) :
    ∃ p, Execution g p ∧ Lasso p ∧ ¬Holds m x p := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply scanComplete g closed m x
  intro p hp lp
  exact Classical.byContradiction (fun h => no ⟨p,hp,lp,h⟩)

theorem scanCorrect (g : Graph S A) (closed : ∀ s, Reach g s)
    (m : Scope) (x : Local S A) :
    Scan g m x ↔ ∀ p, Execution g p → Holds m x p := by
  exact ⟨fun h => scanSound h, fun h => scanComplete g closed m x (fun p hp _ => h p hp)⟩

/-- The fallback can report an incomplete result. Soundness places no
requirement on the reason for declining a decision. -/
inductive Verdict where
  | verified
  | violated
  | unknown

abbrev Fair (S A : Type) := Run S A → Prop

def Admitted (g : Graph S A) (fs : List (Fair S A)) (p : Run S A) : Prop :=
  Execution g p ∧ ∀ f ∈ fs, f p

def Sound (g : Graph S A) (fs : List (Fair S A)) (m : Scope)
    (x : Local S A) (v : Verdict) : Prop :=
  match v with
  | .verified => (∃ p, Admitted g fs p) ∧ ∀ p, Admitted g fs p → Holds m x p
  | .violated => ∃ p, Admitted g fs p ∧ Lasso p ∧ ¬Holds m x p
  | .unknown => True

/-- Specification-level dispatcher for eligible local queries on complete
graphs. Fallback also represents a rejected classification or exhausted budget. -/
noncomputable def dispatch (g : Graph S A) (fs : List (Fair S A))
    (m : Scope) (x : Local S A) (fallback : Verdict) : Verdict := by
  classical
  exact match fs with
  | [] => if Scan g m x then .verified else .violated
  | _ :: _ => fallback

theorem fairGuard (g : Graph S A) (f : Fair S A) (fs : List (Fair S A))
    (m : Scope) (x : Local S A) (fallback : Verdict) :
    dispatch g (f :: fs) m x fallback = fallback := rfl

theorem dispatchSound (g : Graph S A) (closed : ∀ s, Reach g s)
    (fs : List (Fair S A)) (m : Scope) (x : Local S A) (fallback : Verdict)
    (sound : fs ≠ [] → Sound g fs m x fallback) :
    Sound g fs m x (dispatch g fs m x fallback) := by
  classical
  cases fs with
  | cons f fs => exact sound (by simp)
  | nil =>
    by_cases h : Scan g m x
    · have result : dispatch g [] m x fallback = .verified := by simp [dispatch, h]
      rw [result]
      obtain ⟨s, hs⟩ := g.inhabited
      obtain ⟨p, src, walk, _⟩ := firstLasso g s
      have ex : Execution g p := ⟨by rw [src]; exact hs, walk⟩
      exact ⟨⟨p, ex, by simp⟩, fun q hq => scanSound h q hq.1⟩
    · have result : dispatch g [] m x fallback = .violated := by simp [dispatch, h]
      rw [result]
      obtain ⟨p, hp, lp, fail⟩ := lassoRefutation g closed m x h
      exact ⟨p, ⟨hp, by simp⟩, lp, fail⟩

theorem noFairRun (g : Graph S A) (fs : List (Fair S A))
    (m : Scope) (x : Local S A) (v : Verdict)
    (empty : ¬ ∃ p, Admitted g fs p) (sound : Sound g fs m x v) :
    v = .unknown := by
  cases v with
  | unknown => rfl
  | verified => exact False.elim (empty sound.1)
  | violated =>
    obtain ⟨p,hp,_⟩ := sound
    exact False.elim (empty ⟨p,hp⟩)

/-- Weak fairness with an explicit enabledness predicate, as allowed by
SRTL. A class continuously enabled from some index must recur. -/
def weak (enabled : S → Prop) (taken : Edge S A → Prop) (p : Run S A) : Prop :=
  (∃ i, ∀ j, i ≤ j → enabled (p j).src) →
    ∀ i, ∃ j, i ≤ j ∧ taken (p j)

private def twin : Graph Bool Unit where
  root := fun _ => True
  inhabited := ⟨true, trivial⟩
  legal := fun e => e.dst = e.src
  first := fun s => ⟨s, none, s⟩
  source := fun _ => rfl
  allowed := fun _ => rfl
  vertices := [false,true]
  cover := by intro s; cases s <;> simp

private def avoidFalse : Fair Bool Unit :=
  weak (fun b => b = false) (fun _ => False)

/-- Two self-looping roots. Both are reachable, one is bad. The unmatched
obligation at that root makes its only behavior unfair. -/
theorem fairnessCounterexample :
    (∀ s, Reach twin s) ∧
    ¬Scan twin .always (.state id) ∧
    Sound twin [avoidFalse] .always (.state id) .verified := by
  refine ⟨fun _ => .start trivial, ?_, ?_⟩
  · intro h
    have hbad := (scansEdges twin .always (.state id)).mp h
      ⟨false, none, false⟩ rfl (fun eq => nomatch eq)
    change false = true at hbad
    cases hbad
  · constructor
    · let p : Run Bool Unit := fun _ => ⟨true,none,true⟩
      refine ⟨p, ⟨trivial, fun _ => ⟨rfl,rfl⟩⟩, ?_⟩
      intro f mem
      have eq : f = avoidFalse := by simpa using mem
      subst f
      intro continuous
      obtain ⟨i,hi⟩ := continuous
      have impossible : true = false := hi i (Nat.le_refl i)
      cases impossible
    · intro p hp
      have wf : weak (fun b => b = false) (fun _ => False) p :=
        hp.2 avoidFalse (by simp)
      have fixed : ∀ n, (p n).src = (p 0).src := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          have same : (p n).dst = (p n).src := (hp.1.2 n).1
          exact (hp.1.2 n).2.trans (same.trans ih)
      intro n
      change (p n).src = true
      rw [fixed n]
      cases h : (p 0).src with
      | true => rfl
      | false =>
        obtain ⟨_,_,impossible⟩ := wf ⟨0,fun j _ => (fixed j).trans h⟩ 0
        exact False.elim impossible

#print axioms Planner.stateOnly
#print axioms Planner.extendEdge
#print axioms Planner.scanCorrect
#print axioms Planner.lassoRefutation
#print axioms Planner.fairGuard
#print axioms Planner.dispatchSound
#print axioms Planner.noFairRun
#print axioms Planner.fairnessCounterexample

end Planner
