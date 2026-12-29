import Window

/-! The two observable tests of the endpoints.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical
variable (J : Window) {k : ℕ} {x : ℚ}

theorem affine_rate (x d : ℚ) (l : Tag) (r : ℚ) :
    J.rate x l (r-d) = J.rate x l (0-d) +
      (J.rate x l (1-d)-J.rate x l (0-d))*r := by
  rcases l with ⟨_|a,_|b⟩
  · simp [rate]
  · simp [rate]
  · simp only [rate,top,div_eq_mul_inv]
    split <;> ring
  simp only [rate,bottom,div_eq_mul_inv]
  split
  · split <;> ring
  ring

def controller (a : J.Fits x k) : Output (Phase k) where
  start := Phase.start k
  next := Phase.update
  prob s l w := J.rate x l (Phase.score s w-Phase.bias k)
  range s l := J.unit_rate a _ (Phase.score_bound s)
  progress s l i u := by
    have h := Phase.derivative s i u
    rw [J.affine_rate x _ l (Phase.score s (i::u)),← h,← Draw.avg_linear]
    exact congrArg (Phase.update s i).avg (funext fun t => J.affine_rate x _ l _)

theorem exact_signal (a : J.Fits x k) (i j : A) (w : Word5) :
    (J.controller a).signal x i j w = J.responseLaw i j (kernelValue w) := by
  simp only [Output.signal,controller,Phase.begin_score,add_sub_cancel_left]
  exact J.mean ⟨(J.member a).1,(J.member a).2.1⟩ _ _ _

def pad : Word5 := List.replicate 8 0

variable {S T : Type} [Fintype S] [Fintype T] {p : Policy A Y S} {q : Policy A Y T}

/-- A test of only one answer on one family of words. -/
def matchesLaw (p : Policy A Y S) : Prop :=
  ∀ i j w, stopped p (pad++w) 0 (out 0) i j = J.responseLaw i j (kernelValue w)

theorem inherit_law (hp : J.matchesLaw p) (h : Same p q) : J.matchesLaw q := by
  intro i j w
  rw [← hp,stopped,stopped,Policy.answer,Policy.answer,(h _).1,(h _).2]

theorem reference (hp : J.matchesLaw p) (w : Word5) :
    stopped p (pad++w) 0 (out 0) 1 1 = 0 ∧
    1-stopped p (pad++w) 0 (out 0) 0 0 = J.top (kernelValue w) ∧
    readFloor p (pad++w) 0 (out 0) = J.bottom (kernelValue w) := by
  unfold matchesLaw at hp
  simp only [readFloor,hp,responseLaw,if_pos rfl,if_true,
    show (1 : A) ≠ 0 by decide,if_false]
  refine ⟨True.intro,?_,?_⟩ <;> ring

theorem limits (hp : J.matchesLaw p) (ht : Optimal p 15) : J.l ≤ hidden p ∧ hidden p ≤ J.h := by
  obtain ⟨hz,hu,hl⟩ := J.reference hp []
  have h0 : kernelValue [] = 0 := by decide +kernel
  rw [h0,bottom,mul_zero,sub_zero] at hl
  rw [h0,top,mul_zero,add_zero] at hu
  exact ⟨hl.ge.trans (floor_bound (by decide) ht _ _ _ hz),
    le_trans (observable_limit ht.1 _ _ _ hz) hu.le⟩

theorem grid_law (hp : J.matchesLaw p) (u v : List Bool) :
    ReadsGrid p 0 (out 0) J.h (slope J.upperOpen) u v ∧
    TestsFloor p 0 (out 0) J.l (slope J.lowerOpen) u v := by
  have he : leftWord u++writeBits v = pad++message u v := by
    simp [leftWord,pad,message]
  obtain ⟨hz,hu,hl⟩ := J.reference hp (message u v)
  rw [message_value] at hu hl
  rw [ReadsGrid,TestsFloor,List.append_assoc,List.append_assoc,he]
  exact ⟨⟨hz,hu⟩,hz,hl⟩

/-- Approaching either open end requires unboundedly many states.
The witness word lengths in the two tests are 2n+19 and 4n+19. -/
theorem quantitative (hp : J.matchesLaw p) (ht : Optimal p 15) :
    (J.upperOpen = true →
      hidden p < J.h - (1/21*(scale (Fintype.card S))^2/2)^2) ∧
    (J.lowerOpen = true →
      J.l+2*(1/21*(scale (2*Fintype.card S))^2/4)^2 < hidden p) := by
  constructor
  · intro h
    apply grid_gap (a := 0) (y := out 0) ht.1 (by decide +kernel)
      (by decide +kernel) _ le_rfl
    intro u v _ _
    have hr := (J.grid_law hp u v).1
    rw [h] at hr
    exact hr
  intro h
  apply lower_grid_gap (by decide) (a := 0) (y := out 0) ht (by decide +kernel)
    (by decide +kernel) _ le_rfl
  intro u v _ _
  have hr := (J.grid_law hp u v).2
  rw [h] at hr
  exact hr

theorem necessary (hp : J.matchesLaw p) (ht : Optimal p 15) : J.inside (hidden p) := by
  obtain ⟨h0,h1⟩ := J.limits hp ht
  obtain ⟨h2,h3⟩ := J.quantitative hp ht
  exact ⟨h0,h1,fun h => lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (by decide) (sq_nonneg _))) (h3 h),
    fun h => lt_of_lt_of_le (h2 h) (sub_le_self _ (sq_nonneg _))⟩

end
end CF6753.Shadow.Window
