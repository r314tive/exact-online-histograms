import Capacity

/-!
Two replacement layers. Every weight below is an unconditional
subprobability until the row is explicitly normalized.
Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Shadow
open Finset PrivateCoin Stitch ObservedSplit
noncomputable section
open scoped Classical

variable {S : Type} [Fintype S] {p : Policy A Y S} {x : ℚ} (e : Space p x)

def commonRow : Row A Y S where
  stopSkip y := x * point (out 0) y
  stopRead b y := (1/6-x) * point (out b) y
  goSkip := e.neither
  goRead := e.second

def residual (a : A) : Row A Y S where
  stopSkip y := p.skip [a] y - (commonRow e).stopSkip y
  stopRead b y := p.read [a] b y - (commonRow e).stopRead b y
  goSkip := e.first a
  goRead b t := p.reach [a,b] t -
    (e.neither t + e.second b t + e.first a t)

theorem common_ok : (commonRow e).balanced (1/6) := by
  refine ⟨fun y => mul_nonneg e.lo ((point_dist _).1 y),
    fun b y => mul_nonneg (by linarith only [e.hi]) ((point_dist _).1 y),
    e.npos,e.spos,?_,?_,?_⟩
  all_goals simp only [commonRow,← mul_sum,(point_dist _).2,mul_one,e.nsum,e.ssum]
  all_goals intros; ring

theorem suffix_coordinates (hp : Good p) (a : A) :
    p.skip [a] (out 0) = (if a = 0 then 2/7 else 1/21) ∧
    ∀ b : A, p.read [a] b (out b) = (if a = 0 then 5/7 else 5/21) := by
  have he := hp.2.1 [a] (by simp)
  have hs := (Policy.tight_iff hp.1 he).mp (hp.2.2 _ (by simp))
  refine ⟨(hs _).trans (coordinates a).1,fun b => ?_⟩
  exact (eq_sub_of_add_eq' (he b (out b))).trans
    ((congrArg (after [a,b] (out b) - ·) (hs (out b))).trans ((coordinates a).2 b))

theorem common_mass (hp : Good p) (a : A) :
    (∑ y, p.skip [a] y) = 2/7 ∧ ∀ b, (∑ y, p.read [a] b y) = 5/7 := by
  have h := (hp.2.2 [a] (by simp)).trans (next_cost a)
  refine ⟨?_,fun b => (Policy.cost_read hp.1 _ b).symm.trans h⟩
  unfold Policy.cost at h
  linarith

theorem residual_law (hp : Good p) (a : A) :
    TwoRows.Table (23/42+x) (residual e a).stopRead := by
  constructor
  · intro b y
    change 0 ≤ p.read [a] b y - (1/6-x) * point (out b) y
    by_cases h : y = out b
    · subst y
      rw [point,if_pos rfl,(suffix_coordinates hp a).2 b]
      split <;> linarith only [e.lo,e.hi]
    rw [point,if_neg h,mul_zero,sub_zero]
    exact (table hp.1 [a]).pos _ _
  · intro b
    simp only [residual,commonRow,sum_sub_distrib,(common_mass hp a).2,
      ← mul_sum,(point_dist _).2]
    ring

theorem residual_ok (hp : Good p) (a : A) : (residual e a).balanced (5/6) := by
  have h := residual_law e hp a
  refine ⟨?_,h.pos,e.fpos a,
    fun b t => sub_nonneg.mpr (e.room a b t),?_,?_,?_⟩
  · intro y
    change 0 ≤ p.skip [a] y - x * point (out 0) y
    by_cases ht : y = out 0
    · subst y
      rw [point,if_pos rfl,(suffix_coordinates hp a).1]
      split <;> linarith only [e.lo,e.hi]
    rw [point,if_neg ht,mul_zero,sub_zero]
    exact (balanced hp.1 _).1 y
  · simp only [residual,commonRow,sum_sub_distrib,e.fsum,(common_mass hp a).1,
      ← mul_sum,(point_dist _).2]
    ring
  · intro b
    rw [h.mass b]
    simp only [residual,commonRow,sum_sub_distrib,sum_add_distrib,
      (Policy.reach_dist hp.1 _).2,e.nsum,e.fsum,e.ssum]
    ring
  · intro b
    rw [h.mass b]
    simp only [residual,commonRow,sum_sub_distrib,e.fsum,(common_mass hp a).1,
      ← mul_sum,(point_dist _).2]
    ring


structure Choice (v : ℚ) where
  θ : ℚ
  lo : 0 ≤ θ
  hi : θ ≤ 1
  q : A → Bool → A → Y → ℚ
  law : ∀ a i, TwoRows.Table (23/42+x) (q a i)
  average : ∀ a b y, θ * q a true b y + (1-θ) * q a false b y = (residual e a).stopRead b y
  diff : ∀ i, |q 1 i 0 (out 0) - q 1 i 1 (out 1)| = v
  sum : ∀ i, q 1 i 0 (out 0) + q 1 i 1 (out 1) = 1/7 + 2*x

theorem choose (hp : Good p) {v : ℚ} (hv : 0 ≤ v) (hu : v ≤ 1/7 + 2*x) :
    Nonempty (Choice e v) := by
  let r := (residual e 1).stopRead
  have hr (b : A) : r b (out b) = 1/14 + x := by
    change p.read [1] b (out b) - (1/6-x) * point (out b) (out b) = _
    rw [point,if_pos rfl,(suffix_coordinates hp 1).2 b,if_neg (by decide)]
    ring
  have hi : v ∈ TwoRows.Interval (23/42+x) (r 0 (out 0)) (r 1 (out 1)) := by
    rw [hr,hr]
    unfold TwoRows.Interval
    rw [sub_self,abs_zero]
    exact ⟨hv,le_min (by linarith only [hu]) (by linarith only [hu,e.hi])⟩
  have ht : TwoRows.Table (23/42+x) r := residual_law e hp 1
  obtain ⟨θ,f,g,hθ,kθ,hf,hg,hm,sf,sg,df,dg⟩ := TwoRows.realize ht
    (Or.inl (show (0:A) ≠ 1 by decide)) hi
  rw [hr,hr,show (1:ℚ)/14+x+(1/14+x) = 1/7+2*x by ring] at sf sg
  refine ⟨⟨θ,hθ,kθ,fun a i => if a = 1 then (if i then f else g) else
    (residual e a).stopRead,?_,?_,?_,?_⟩⟩
  · intro a i
    dsimp only
    split
    · split
      · exact hf
      · exact hg
    exact residual_law e hp a
  · intro a b y
    by_cases h : a = 1
    · subst a
      exact hm _ _
    simp only [if_neg h]
    ring
  · rintro (_|_)
    · exact dg
    · exact df
  · rintro (_|_)
    · exact sg
    · exact sf

variable {v : ℚ} (c : Choice e v)

def privateRow (a : A) (i : Bool) : Row A Y S :=
  {residual e a with stopRead := c.q a i}

theorem private_ok (hp : Good p) (a : A) (i : Bool) :
    (privateRow e c a i).balanced (5/6) := by
  obtain ⟨sk,_,gs,gr,hs,hr,ht⟩ := residual_ok e hp a
  refine ⟨sk,(c.law a i).pos,gs,gr,hs,?_,?_⟩
  · intro b
    exact ((c.law a i).mass b).trans (((residual_law e hp a).mass b).symm.trans (hr b))
  · intro b
    simp only [privateRow,(c.law a i).mass,← (residual_law e hp a).mass b]
    exact ht b

end
end CF6753.Shadow
