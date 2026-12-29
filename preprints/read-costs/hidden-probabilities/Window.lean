import Tail

/-! Any nonempty rational interval inside [0,1/21], with independent
choices of boundary inclusion. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow

structure Window where
  l : ℚ
  h : ℚ
  lowerOpen : Bool
  upperOpen : Bool
  lo : 0 ≤ l
  ord : l ≤ h
  hi : h ≤ 1/21

namespace Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical

variable (J : Window)
def slope (b : Bool) : ℚ := if b then 1/21 else 0
theorem slope_range (b : Bool) : 0 ≤ slope b ∧ slope b ≤ 1/21 := by
  revert b
  decide +kernel

def closure (x : ℚ) : Prop := J.l ≤ x ∧ x ≤ J.h

def inside (x : ℚ) : Prop :=
  J.l ≤ x ∧ x ≤ J.h ∧ (J.lowerOpen = true → J.l < x) ∧ (J.upperOpen = true → x < J.h)

def Fits (x : ℚ) (k : ℕ) : Prop :=
  slope J.lowerOpen * Phase.bias k ≤ x-J.l ∧ slope J.upperOpen * Phase.bias k ≤ J.h-x

theorem member {x : ℚ} {k : ℕ} (a : J.Fits x k) : J.inside x := by
  obtain ⟨hl,hu⟩ := a
  have hn := (Phase.bias_bounds k).1
  refine ⟨sub_nonneg.mp ((mul_nonneg (slope_range _).1 hn.le).trans hl),
    sub_nonneg.mp ((mul_nonneg (slope_range _).1 hn.le).trans hu),?_,?_⟩
  · intro h
    rw [h] at hl
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by decide +kernel) hn) hl)
  · intro h
    rw [h] at hu
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by decide +kernel) hn) hu)

theorem small_bias {e : ℚ} (he : 0 < e) {k : ℕ} (hk : e.den ≤ k) :
    Phase.bias k ≤ e := by
  have hn : (1:ℚ) ≤ (e.num : ℚ) := by
    have hn' : 1 ≤ e.num := Rat.num_pos.mpr he
    exact_mod_cast hn'
  have hd : (e.den:ℚ) ≤ 4^k := by
    have h : e.den ≤ 4^k := hk.trans (Nat.lt_pow_self (by decide)).le
    exact_mod_cast h
  have hd' := (Nat.cast_pos (α := ℚ)).mpr e.den_pos
  exact le_trans (div_le_div₀ (by linarith only [hn]) hn hd' hd) (Rat.num_div_den _).le

theorem fit_slope {e : ℚ} (b : Bool) (he : 0 ≤ e) (h : b = true → 0 < e)
    {k : ℕ} (hk : e.den ≤ k) : slope b * Phase.bias k ≤ e := by
  cases b
  · simpa only [slope,Bool.false_eq_true,if_false,zero_mul]
  exact le_trans (mul_le_of_le_one_left (Phase.bias_bounds k).1.le (by decide +kernel))
    (small_bias (h rfl) hk)

theorem feasible_depth {x : ℚ} (h : J.inside x) : ∃ k, J.Fits x k := by
  refine ⟨max (x-J.l).den (J.h-x).den,?_,?_⟩
  · exact fit_slope _ (sub_nonneg.mpr h.1) (fun ho => sub_pos.mpr (h.2.2.1 ho)) (le_max_left _ _)
  · exact fit_slope _ (sub_nonneg.mpr h.2.1) (fun ho => sub_pos.mpr (h.2.2.2 ho)) (le_max_right _ _)

def top (z : ℚ) := J.h + slope J.upperOpen*z
def bottom (z : ℚ) := J.l - slope J.lowerOpen*z

/-- Only recorded letters are consulted. -/
def rate (x : ℚ) (l : Tag) (r : ℚ) : ℚ :=
  match l with
  | (none,none) => 0
  | (none,some b) => if b = 0 then 1 else 0
  | (some a,none) => if a = 0 then 1-(J.top r-x)/(2/7-x) else 0
  | (some a,some b) =>
      if b = 0 then (if a = 0 then 1 else (x-J.bottom r)/(23/42+x)) else 0

def responseLaw (a b : A) (z : ℚ) : ℚ :=
  if a = 0 then (if b = 0 then 1-J.top z else 2/7-J.top z)
  else if b = 0 then 1/6-J.bottom z else 0

theorem mean {x : ℚ} (h : J.closure x) (a b : A) (z : ℚ) :
    Output.markMean x a b (fun l => J.rate x l z) = J.responseLaw a b z := by
  have hl := J.lo.trans h.1
  have hu := h.2.trans J.hi
  have hs : (2:ℚ)/7-x ≠ 0 := by linarith only [hu]
  have hr : (23:ℚ)/42+x ≠ 0 := by linarith only [hl]
  have hs' : (2/7-x) * (1-(J.top z-x)/(2/7-x)) = 2/7-x-(J.top z-x) := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hs]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp only [Output.markMean,rate,responseLaw,ha,hb,if_false,if_true,hs',mul_div_cancel₀ _ hr] <;> ring

theorem rate_bound {x d : ℚ} (a : J.closure x) (hd : 0 ≤ d)
    (bl : slope J.lowerOpen*d ≤ x-J.l) (bu : slope J.upperOpen*d ≤ J.h-x)
    (l : Tag) {z : ℚ}
    (h : 0 ≤ z ∧ z ≤ 2) :
    0 ≤ J.rate x l (z-d) ∧ J.rate x l (z-d) ≤ 1 := by
  have hl := J.lo.trans a.1
  have hu := a.2.trans J.hi
  have hs : 0 < (2:ℚ)/7-x := by linarith only [hu]
  have hr : 0 < (23:ℚ)/42+x := by linarith only [hl]
  have le (b : Bool) : slope b*z ≤ 2/21 :=
    le_trans (mul_le_mul (slope_range b).2 h.2 h.1 (by decide +kernel)) (by decide +kernel)
  have he (b : Bool) := mul_nonneg (slope_range b).1 hd
  have s0 : J.top (z-d)-x ≥ 0 := by
    unfold top
    linarith only [bu,mul_nonneg (slope_range J.upperOpen).1 h.1]
  have s1 : J.top (z-d)-x ≤ 2/7-x := by
    unfold top
    linarith only [le J.upperOpen,he J.upperOpen,J.hi]
  have r0 : x-J.bottom (z-d) ≥ 0 := by
    unfold bottom
    linarith only [bl,mul_nonneg (slope_range J.lowerOpen).1 h.1]
  have r1 : x-J.bottom (z-d) ≤ 23/42+x := by
    unfold bottom
    linarith only [le J.lowerOpen,he J.lowerOpen,J.lo]
  rcases l with ⟨_|i,_|j⟩
  · exact ⟨le_rfl,zero_le_one⟩
  · rw [rate]
    split <;> decide +kernel
  · rw [rate]
    split
    · exact ⟨sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by rwa [one_mul])),
        sub_le_self _ (div_nonneg s0 hs.le)⟩
    exact ⟨le_rfl,zero_le_one⟩
  rw [rate]
  split
  · split
    · exact ⟨zero_le_one,le_rfl⟩
    exact ⟨div_nonneg r0 hr.le,(div_le_iff₀ hr).mpr (by rwa [one_mul])⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem unit_rate {x : ℚ} {k : ℕ} (a : J.Fits x k) (l : Tag) {z : ℚ}
    (h : 0 ≤ z ∧ z ≤ 2) :
    0 ≤ J.rate x l (z-Phase.bias k) ∧ J.rate x l (z-Phase.bias k) ≤ 1 :=
  J.rate_bound ⟨(J.member a).1,(J.member a).2.1⟩ (Phase.bias_bounds k).1.le a.1 a.2 l h

end
end Window
end CF6753.Shadow
