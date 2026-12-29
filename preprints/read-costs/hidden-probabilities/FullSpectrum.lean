import Truncate

/-! Order of the two quantifiers: one policy for every word, or one
policy for each finite collection of words.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical

variable (J : Window) {k N : ℕ} {S T : Type} [Fintype S] [Fintype T]
  {p : Policy A Y S} {r : Policy A Y T}

/-- A finite horizon tests all words up to and including N.
The comparison machines are always exact and tight through 15. -/
def AllDepths (p : Policy A Y S) : Prop :=
  J.Realizes p ∧ (∀ N x, toDepth N p x ↔
    if N ≤ 15 then (0 ≤ x ∧ x ≤ 1/21) else J.closure x) ∧
  ∃ C : ℕ, ∀ N x, J.closure x →
    ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T), letI := ft
      Optimal q 15 ∧ SameTo N p q ∧ hidden q = x ∧ Fintype.card T = C + 756*N

/-- After any padding of length eight the tag selects the same signal. -/
def Binary (p : Policy A Y S) : Prop :=
  ∀ (i j : A) (u : Word5), u.length = 8 → ∀ (w : Word5) (d : A) (y : Y),
    p.read (root++(([i,j]++u)++w)) d y =
      Output.binary (J.responseLaw i j (kernelValue w)) y

theorem build_binary {q : Policy A Y T} (p : Policy A Y S) (hr : Optimal q 15)
    (a : J.Fits (hidden q) k) : J.Binary (J.build p q a) := by
  intro i j u hu w d y
  unfold build
  rw [(Splice.new_observations p _ root _).2 d y,
    Output.late_read _ _ (tail_good hr) i j u hu]
  exact congrArg (fun r => Output.binary r y) (J.exact_signal a i j w)

theorem binary_depths (base : FixedTraces) (nonempty : ∃ x, J.inside x) :
    ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T), letI := ft
      J.Binary p ∧ J.AllDepths p := by
  obtain ⟨R,ft,p,hp,hf⟩ := base
  letI := ft
  have pick (x : ℚ) (hl : 0 ≤ x) (hu : x ≤ 1/21) :
      ∃ q : Policy A Y R, Optimal q 15 ∧ hidden q = x := by
    obtain ⟨q,hq,_,he,_⟩ := hf x 0 hl hu le_rfl (by linarith only [hl])
    exact ⟨q,hq,he⟩
  have pick' (x : ℚ) (hx : J.inside x) :
      ∃ q : Policy A Y R, Optimal q 15 ∧ hidden q = x :=
    pick x (J.lo.trans hx.1) (hx.2.1.trans J.hi)
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨r,hr,rfl⟩ := pick' _ hx
  obtain ⟨k,a⟩ := J.feasible_depth hx
  have he := J.build_realizes hp hr pick' a
  refine ⟨_,inferInstance,_,J.build_binary p hr a,he,?_,Fintype.card R + 360*Fintype.card R + 6089,?_⟩
  case refine_2 =>
    intro N y hy
    obtain ⟨r',hr',rfl⟩ := pick _ (J.lo.trans hy.1) (hy.2.trans J.hi)
    obtain ⟨q,hq,hs,hh⟩ := J.bounded_size N hp hr hr' a hy
    exact ⟨_,inferInstance,q,hq,hs,hh,size _ _ _⟩
  intro N y
  split
  · rename_i hn
    constructor
    · rintro ⟨T,ft',q,hq,_,rfl⟩
      letI := ft'
      obtain ⟨hl,hu,_⟩ := compressed_bound (by decide) hq.1 hq.2.1 hq.2.2
      exact ⟨hl,hu⟩
    rintro ⟨hl,hu⟩
    obtain ⟨q,hq,hy⟩ := pick _ hl hu
    exact ⟨R,ft,q,hq,short_same he.1 hq hn,hy⟩
  rename_i hn
  constructor
  · rintro ⟨T,ft',q,hq,hs,rfl⟩
    letI := ft'
    exact J.finite_limits he.2.1 hq (by omega) hs
  intro hy
  obtain ⟨q,hq,rfl⟩ := pick _ (J.lo.trans hy.1) (hy.2.trans J.hi)
  obtain ⟨m,hm⟩ := J.bounded_size N hp hr hq a hy
  exact ⟨_,inferInstance,m,hm⟩

theorem all_depths (base : FixedTraces) (nonempty : ∃ x, J.inside x) :
    ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T), letI := ft
      J.AllDepths p := by
  obtain ⟨T,ft,p,_,he⟩ := J.binary_depths base nonempty
  exact ⟨T,ft,p,he⟩

theorem simultaneous_closure (hp : J.AllDepths p) (x : ℚ) :
    (∀ n, toDepth n p x) ↔ J.closure x := by
  constructor
  · intro h
    simpa using (hp.2.1 16 x).mp (h 16)
  intro h n
  apply (hp.2.1 n x).mpr
  split
  · exact ⟨J.lo.trans h.1,h.2.trans J.hi⟩
  exact h

theorem every_triple (hp : J.Realizes p) (u x v : ℚ) (a b : Bool) :
    onClass p u x v a b ↔
      J.inside x ∧ 0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ v ∧ v ≤ 1/7 + 2*x ∧
        (a = true → u < 2/3) ∧ (b = true → v < 1/7 + 2*x) := by
  rw [class_constraints hp.1,hp.2.2.1]

def openTop : Window := ⟨0,1/21,false,true,le_rfl,by decide +kernel,le_rfl⟩
def openBottom : Window := ⟨0,1/21,true,false,le_rfl,by decide +kernel,le_rfl⟩

theorem missing_top (base : FixedTraces) :
    ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T), letI := ft
      Optimal p 15 ∧ (∀ n, toDepth n p (1/21)) ∧ ¬ possible p (1/21) ∧
        (∀ x, possible p x ↔ 0 ≤ x ∧ x < 1/21) := by
  obtain ⟨T,ft,p,hp⟩ := openTop.all_depths base ⟨0,by unfold inside openTop; decide +kernel⟩
  letI := ft
  refine ⟨T,ft,p,hp.1.1,(openTop.simultaneous_closure hp _).mpr ⟨by decide +kernel,le_rfl⟩,?_,?_⟩
  · rw [hp.1.2.2.1]
    exact fun h => (lt_irrefl _) (h.2.2.2 rfl)
  intro x
  rw [hp.1.2.2.1]
  exact ⟨fun h => ⟨h.1,h.2.2.2 rfl⟩,
    fun h => ⟨h.1,h.2.le,fun h => Bool.false_ne_true h |>.elim,fun _ => h.2⟩⟩

theorem missing_bottom (base : FixedTraces) :
    ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T), letI := ft
      Optimal p 15 ∧ (∀ n, toDepth n p 0) ∧ ¬ possible p 0 ∧
        (∀ x, possible p x ↔ 0 < x ∧ x ≤ 1/21) := by
  obtain ⟨T,ft,p,hp⟩ := openBottom.all_depths base ⟨1/21,by unfold inside openBottom; decide +kernel⟩
  letI := ft
  refine ⟨T,ft,p,hp.1.1,(openBottom.simultaneous_closure hp _).mpr
    ⟨le_rfl,by decide +kernel⟩,?_,?_⟩
  · rw [hp.1.2.2.1]
    exact fun h => (lt_irrefl _) (h.2.2.1 rfl)
  intro x
  rw [hp.1.2.2.1]
  exact ⟨fun h => ⟨h.2.2.1 rfl,h.2.1⟩,
    fun h => ⟨h.1.le,h.2,fun _ => h.1,fun h => Bool.false_ne_true h |>.elim⟩⟩

end
end CF6753.Shadow.Window
