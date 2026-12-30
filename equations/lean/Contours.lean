import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace CubicGrid

/- An interval intermediate value proof, using only order completeness.
   Kept local to avoid any hypothesis that an inverse branch was continuous. -/
def OnSeg (l r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x, l ≤ x → x ≤ r → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, l ≤ y → y ≤ r → |y-x| < δ → |f y-f x| < ε

variable {l r : ℝ} {f g : ℝ → ℝ}

theorem segConst (a : ℝ) : OnSeg l r (fun _ => a) := by
  intro x _ _ ε he
  refine ⟨1, zero_lt_one, ?_⟩
  intro y _ _ _
  simpa only [sub_self, abs_zero] using he

theorem segId : OnSeg l r (fun x => x) := by
  intro x _ _ ε he
  exact ⟨ε, he, fun _ _ _ a => a⟩

theorem OnSeg.add (hf : OnSeg l r f) (hg : OnSeg l r g) :
    OnSeg l r (fun x => f x + g x) := by
  intro x hxl hxr ε he
  obtain ⟨p,hp,H⟩ := hf x hxl hxr (ε/2) (by linarith)
  obtain ⟨q,hq,K⟩ := hg x hxl hxr (ε/2) (by linarith)
  refine ⟨min p q, lt_min hp hq, ?_⟩
  intro y hyl hyr hy
  have a := H y hyl hyr (lt_min_iff.mp hy).1
  have b := K y hyl hyr (lt_min_iff.mp hy).2
  rw [show f y + g y - (f x + g x) = (f y-f x)+(g y-g x) by ring]
  exact lt_of_le_of_lt (abs_add _ _) (by linarith)

theorem OnSeg.neg (hf : OnSeg l r f) : OnSeg l r (fun x => -f x) := by
  intro x hxl hxr ε he
  obtain ⟨p,hp,H⟩ := hf x hxl hxr ε he
  refine ⟨p,hp,?_⟩
  intro y hyl hyr hy
  rw [show -f y - -f x = -(f y-f x) by ring, abs_neg]
  exact H y hyl hyr hy

theorem OnSeg.sub (hf : OnSeg l r f) (hg : OnSeg l r g) :
    OnSeg l r (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem OnSeg.mul (hf : OnSeg l r f) (hg : OnSeg l r g) :
    OnSeg l r (fun x => f x * g x) := by
  intro x hxl hxr ε he
  have fp : 0 < |f x| + 1 := by linarith [abs_nonneg (f x)]
  have gp : 0 < |g x| + 1 := by linarith [abs_nonneg (g x)]
  obtain ⟨p,hp,H⟩ := hf x hxl hxr (ε/2 / (|g x| + 1)) (div_pos (by linarith) gp)
  obtain ⟨q,hq,K⟩ := hg x hxl hxr (min 1 (ε/2 / (|f x| + 1)))
     (lt_min zero_lt_one (div_pos (by linarith) fp))
  refine ⟨min p q, lt_min hp hq, ?_⟩
  intro y hyl hyr hy
  have a := (lt_div_iff₀ gp).mp (H y hyl hyr (lt_min_iff.mp hy).1)
  have ⟨h,b⟩ := lt_min_iff.mp (K y hyl hyr (lt_min_iff.mp hy).2)
  have c := (lt_div_iff₀ fp).mp b
  have gy : |g y| ≤ |g x| + 1 := by linarith [abs_sub_abs_le_abs_sub (g y) (g x)]
  have h₁ := (mul_le_mul_of_nonneg_left gy (abs_nonneg (f y-f x))).trans_lt a
  have h₂ : |g y-g x| * |f x| < ε / 2 := by linarith [abs_nonneg (g y-g x)]
  rw [show f y * g y - f x * g x = (f y-f x)*g y + (g y-g x)*f x by ring]
  apply lt_of_le_of_lt (abs_add _ _)
  rw [abs_mul, abs_mul]
  linarith

theorem interiorZero (hlr : l ≤ r) (hf : OnSeg l r f) (hl : f l < 0) (hr : 0 < f r) :
    ∃ t : ℝ, l < t ∧ t < r ∧ f t = 0 := by
  let S := {x : ℝ | l ≤ x ∧ x ≤ r ∧ f x ≤ 0}
  have sl : l ∈ S := ⟨le_rfl,hlr,hl.le⟩
  have ne : S.Nonempty := ⟨l,sl⟩
  have b : BddAbove S := ⟨r, fun _ hx => hx.2.1⟩
  let z := sSup S
  have lz : l ≤ z := le_csSup b sl
  have zr : z ≤ r := csSup_le ne (fun _ hx => hx.2.1)
  have root : f z = 0 := by
    rcases lt_trichotomy (f z) 0 with h|h|h
    · obtain ⟨p,hp,H⟩ := hf z lz zr (-f z) (by linarith)
      have dz : z < r := lt_of_le_of_ne zr (by intro eq; rw [eq] at h; linarith)
      obtain ⟨t,zt,ht⟩ := exists_between (lt_min dz (show z < z+p by linarith))
      obtain ⟨tr,tp⟩ := lt_min_iff.mp ht
      have hh := (abs_lt.mp (H t (lz.trans zt.le) tr.le (abs_lt.mpr (by constructor <;> linarith)))).2
      have st : t ∈ S := ⟨lz.trans zt.le,tr.le,by linarith⟩
      exact False.elim (not_le.mpr zt (le_csSup b st))
    · exact h
    · obtain ⟨p,hp,H⟩ := hf z lz zr (f z) h
      obtain ⟨t,st,zt⟩ := exists_lt_of_lt_csSup ne (show z-p < z by linarith)
      have tz : t ≤ z := le_csSup b st
      have hh := (abs_lt.mp (H t st.1 st.2.1 (abs_lt.mpr (by constructor <;> linarith)))).1
      linarith [st.2.2]
  exact ⟨z,lt_of_le_of_ne lz (by intro eq;rw [eq] at hl;linarith),
    lt_of_le_of_ne zr (by intro eq;rw [eq] at root;linarith),root⟩

end CubicGrid
