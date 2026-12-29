import Endpoint

/-! Classification of attainable intervals and the state bound.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical
variable (J : Window) {k k' : ℕ} {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
  {p : Policy A Y S} {r : Policy A Y T} {r' : Policy A Y U}

abbrev New (S T : Type) (k : ℕ) :=
  Splice.States root S (Output.States T (Phase k))

def build (p : Policy A Y S) (r : Policy A Y T) (a : J.Fits (hidden r) k) :
    Policy A Y (New S T k) :=
  Splice.combined p ((J.controller a).extend (tailPolicy r)) root

theorem size (S T : Type) [Fintype S] [Fintype T] (n : ℕ) :
    Fintype.card (New S T n) = Fintype.card S + 360 * Fintype.card T + 6089 + 756*n := by
  rw [show Fintype.card (New S T n) =
      Fintype.card (Fin root.length ⊕ S ⊕ Output.States T (Phase n)) from rfl,
    Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Output.card,Phase.card,
    show root.length = 5 from rfl]
  ring

theorem build_optimal (hp : Optimal p 15) (hr : Optimal r 15)
    (a : J.Fits (hidden r) k) : Optimal (J.build p r a) 15 :=
  combine hp (Output.preserves_good _ _ (tail_good hr))

theorem build_hidden (p : Policy A Y S) (r : Policy A Y T)
    (a : J.Fits (hidden r) k) : hidden (J.build p r a) = hidden r :=
  (new_trace _ _).trans ((J.controller a).preserves_twice (tailPolicy r))

theorem build_matches (p : Policy A Y S) (hr : Optimal r 15)
    (a : J.Fits (hidden r) k) : J.matchesLaw (J.build p r a) := by
  intro i j w
  unfold stopped build
  rw [List.append_assoc,← List.append_assoc [i,j] pad w]
  obtain ⟨sk,rd⟩ := Splice.new_observations p ((J.controller a).extend (tailPolicy r))
    root (([i,j]++pad)++w)
  rw [Policy.answer,sk,rd,← Policy.answer,pad,Output.response _ _ (tail_good hr)]
  exact J.exact_signal a _ _ _

theorem build_same (hp : Optimal p 15) (hr : Optimal r 15) (hr' : Optimal r' 15)
    (a : J.Fits (hidden r) k) (a' : J.Fits (hidden r') k') :
    Same (J.build p r a) (J.build p r' a') := by
  apply combine_same hp
  apply Output.same_signal (tail_good hr) (tail_good hr')
  intro i j w
  exact (J.exact_signal a i j w).trans (J.exact_signal a' i j w).symm

/-- All terminal observations agree at every length. Only exactness and
the excess objective are restricted to the first fifteen positions. -/
def Realizes (p : Policy A Y S) : Prop :=
  Optimal p 15 ∧ J.matchesLaw p ∧ (∀ x, possible p x ↔ J.inside x) ∧
  ∃ N : ℕ, ∀ k x, J.Fits x k →
    ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T),
      letI := ft
      Optimal q 15 ∧ Same p q ∧ hidden q = x ∧ Fintype.card T = N + 756*k

theorem build_realizes {R : Type} [Fintype R] {p r : Policy A Y R}
    (hp : Optimal p 15) (hr : Optimal r 15)
    (pick : ∀ x : ℚ, J.inside x → ∃ q : Policy A Y R, Optimal q 15 ∧ hidden q = x)
    (a : J.Fits (hidden r) k) : J.Realizes (J.build p r a) := by
  have ht := J.build_optimal hp hr a
  have hm := J.build_matches p hr a
  refine ⟨ht,hm,?_,Fintype.card R + 360*Fintype.card R + 6089,?_⟩
  · intro y
    constructor
    · rintro ⟨T,ft',q,hq,hs,rfl⟩
      letI := ft'
      exact J.necessary (J.inherit_law hm hs) (equal_optimal ht hq hs)
    intro hy
    obtain ⟨r',hr',rfl⟩ := pick _ hy
    obtain ⟨k',a'⟩ := J.feasible_depth hy
    exact ⟨New R R k',inferInstance,_,(J.build_optimal hp hr' a').1,
      J.build_same hp hr hr' a a',J.build_hidden p r' a'⟩
  intro k' y a'
  obtain ⟨r',hr',rfl⟩ := pick y (J.member a')
  exact ⟨New R R k',inferInstance,_,J.build_optimal hp hr' a',
    J.build_same hp hr hr' a a',J.build_hidden p r' a', size _ _ _⟩

theorem realize (base : FixedTraces) (nonempty : ∃ x, J.inside x) :
    ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T), letI := ft
      J.Realizes p := by
  obtain ⟨R,ft,p,hp,hf⟩ := base
  letI := ft
  have pick (x : ℚ) (hx : J.inside x) :
      ∃ q : Policy A Y R, Optimal q 15 ∧ hidden q = x := by
    have hl := J.lo.trans hx.1
    have hu := hx.2.1.trans J.hi
    obtain ⟨q,hq,_,he,_⟩ := hf x 0 hl hu le_rfl (by linarith only [hl])
    exact ⟨q,hq,he⟩
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨r,hr,rfl⟩ := pick _ hx
  obtain ⟨k,a⟩ := J.feasible_depth hx
  exact ⟨_,inferInstance,_,J.build_realizes hp hr pick a⟩

theorem classifications (base : FixedTraces) :
    (∃ (T : Type) (ft : Fintype T) (p : Policy A Y T), letI := ft
       J.Realizes p) ↔ ∃ x, J.inside x := by
  constructor
  · rintro ⟨T,ft,p,hp,hm,_⟩
    letI := ft
    exact ⟨_,J.necessary hm hp⟩
  exact J.realize base

theorem size_lower (h : J.Realizes p) (hr : r.legal) (hs : Same p r) :
    (J.upperOpen = true →
      hidden r < J.h - (1/21*(scale (Fintype.card T))^2/2)^2) ∧
    (J.lowerOpen = true →
      J.l+2*(1/21*(scale (2*Fintype.card T))^2/4)^2 < hidden r) :=
  J.quantitative (J.inherit_law h.2.1 hs) (equal_optimal h.1 hr hs)

end
end CF6753.Shadow.Window
