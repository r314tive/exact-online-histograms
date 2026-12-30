import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Fixed-length codes for weighted bit strings with the sum known to the
decoder. A finite, integer version of the variance lower bound on the
largest atom. No hypothesis that the coding map is a coordinate projection.
-/
namespace HistogramSpread
open Finset

theorem diameter (s : Finset ℤ) (h : s.Nonempty) :
    (s.card : ℤ) ≤ s.max' h - s.min' h + 1 := by
  let f (z : ℤ) := (z-s.min' h).toNat
  have within : ∀ x ∈ s, f x ∈ range (s.max' h-s.min' h+1).toNat := by
    intro x hx
    have hu : x ≤ s.max' h := s.le_max' x hx
    have hl : s.min' h ≤ x := s.min'_le x hx
    rw [mem_range]
    unfold f
    omega
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy he
    have hl : s.min' h ≤ x := s.min'_le x hx
    have hm : s.min' h ≤ y := s.min'_le y hy
    unfold f at he
    omega
  have ht := card_le_card_of_injOn f within inj
  rw [card_range] at ht
  have hpos := card_pos.mpr h
  omega

theorem spread (s : Finset ℤ) (c : ℤ) :
    (s.card:ℤ)^3 - s.card ≤ 3 * ∑ x ∈ s, (2*x-c)^2 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let u := s.min' h
      let v := s.max' h
      have hu : u ∈ s := min'_mem s h
      have hv : v ∈ s := max'_mem s h
      have hdiam : (s.card:ℤ) ≤ v-u+1 := diameter s h
      by_cases he : v=u
      · have hc : s.card = 1 := by have := card_pos.mpr h; omega
        rw [hc]
        norm_num
        have hs : 0 ≤ ∑ x ∈ s, (2*x-c)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
        linarith
      · have h1 := card_erase_add_one hu
        have hmem : v ∈ s.erase u := mem_erase.mpr ⟨he,hv⟩
        have h2 := card_erase_add_one hmem
        let t := (s.erase u).erase v
        have ht : t ⊂ s := (erase_ssubset hmem).trans (erase_ssubset hu)
        have hc : (s.card:ℤ) = (t.card:ℤ)+2 := by unfold t; omega
        have hdist : ((t.card:ℤ)+1)^2 ≤ (v-u)^2 := by
          have hp : (0:ℤ) ≤ t.card := by omega
          nlinarith
        have hend : 2*((t.card:ℤ)+1)^2 ≤ (2*v-c)^2+(2*u-c)^2 := by
          nlinarith [sq_nonneg (v+u-c)]
        rw [← sum_erase_add s _ hu, ← sum_erase_add (s.erase u) _ hmem,hc]
        change ((t.card:ℤ)+2)^3 - ((t.card:ℤ)+2) ≤ 3 * ((∑ x ∈ t, (2*x-c)^2)
          + (2*v-c)^2 + (2*u-c)^2)
        linarith [ih t ht]
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem envelope (s : Finset ℤ) (c : ℤ) (k : ℕ) :
    (3*(k:ℤ)^2-1)*s.card-2*(k:ℤ)^3 ≤ 3 * ∑ x ∈ s, (2*x-c)^2 := by
  refine le_trans ?_ (spread s c)
  have hn : 0 ≤ (s.card:ℤ) + 2*k := by omega
  linarith [mul_nonneg (sq_nonneg ((s.card:ℤ)-k)) hn]

theorem code {Ω Z : Type} [Fintype Ω] [Fintype Z] [DecidableEq Z]
    (T : Ω → ℤ) (g : Ω → Z)
    (inj : ∀ x y, g x = g y → T x = T y → x=y)
    (c : ℤ) (k : ℕ) (rate : Fintype.card Ω = k * Fintype.card Z) :
    (k:ℤ)^2 * Fintype.card Ω ≤ Fintype.card Ω + 3 * ∑ x, (2*T x-c)^2 := by
  let group (z : Z) := univ.filter (fun x => g x=z)
  have local_bound (z : Z) :
      (3*(k:ℤ)^2-1) * (∑ _x ∈ group z, (1:ℤ)) - 2*(k:ℤ)^3 ≤
        3 * ∑ x ∈ group z, (2*T x-c)^2 := by
    have h : Set.InjOn T ↑(group z) := by
      intro x hx y hy he
      exact inj x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    have aux := envelope ((group z).image T) c k
    rw [card_image_iff.mpr h, sum_image h] at aux
    simpa using aux
  have hc := sum_le_sum (s:=univ) (fun z _ => local_bound z)
  unfold group at hc
  rw [sum_sub_distrib,← mul_sum,← mul_sum _ _ (3:ℤ),sum_fiberwise,sum_fiberwise] at hc
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  have hr : (Fintype.card Ω:ℤ) = k * (Fintype.card Z:ℤ) := by exact_mod_cast rate
  rw [hr] at hc ⊢
  linarith


variable {ι : Type} [DecidableEq ι]

def flip (i : ι) (x : ι → Bool) (j : ι) : Bool :=
  if j = i then !(x j) else x j

noncomputable def flipAt (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun := flip i
  invFun := flip i
  left_inv := by
    intro x
    funext j
    by_cases h : j=i <;> simp [flip,h]
  right_inv := by
    intro x
    funext j
    by_cases h : j=i <;> simp [flip,h]

def amt (a : ℤ) (x : Bool) : ℤ := if x then a else 0
def sign (a : ℤ) (x : Bool) : ℤ := 2*amt a x - a

variable [Fintype ι]

theorem cross (w : ι → ℤ) (i j : ι) (hne : j ≠ i) :
    ∑ x : ι → Bool, sign (w i) (x i) * sign (w j) (x j) = 0 := by
  let f (x : ι → Bool) := sign (w i) (x i) * sign (w j) (x j)
  have he (x : ι → Bool) : f (flipAt i x) = -f x := by
    change sign (w i) (flip i x i) * sign (w j) (flip i x j) = -f x
    have hh : sign (w i) (!(x i)) = -sign (w i) (x i) := by
      cases x i <;> simp [sign,amt] <;> ring
    simp [f,flip,hne,hh]
  have h := (flipAt i).sum_comp f
  simp only [he,sum_neg_distrib] at h
  change ∑ x, f x = 0
  omega

noncomputable def weighted (w : ι → ℤ) (x : ι → Bool) := ∑ i, amt (w i) (x i)
noncomputable def center (w : ι → ℤ) := ∑ i, w i

theorem squares (w : ι → ℤ) :
    ∑ x : ι → Bool, (2*weighted w x-center w)^2 =
       (Fintype.card (ι → Bool):ℤ) * ∑ i, (w i)^2 := by
  let d (x : ι → Bool) (i : ι) := sign (w i) (x i)
  have diag (x : ι → Bool) (i : ι) : d x i * d x i = (w i)^2 := by
    unfold d
    cases x i <;> simp [sign,amt] <;> ring
  have one (i j : ι) :
      ∑ x, d x i * d x j = if j=i then (Fintype.card (ι → Bool):ℤ) * (w i)^2 else 0 := by
    by_cases hh : j=i
    · subst j
      simp [diag]
    · rw [if_neg hh]
      exact cross _ _ _ hh
  have expand (x : ι → Bool) :
      (2*weighted w x-center w)^2 = ∑ i, ∑ j, d x i * d x j := by
    have he : 2*weighted w x-center w = ∑ i, d x i := by
      simp [weighted,center,d,sign,mul_sum,sum_sub_distrib]
    rw [he,sq,sum_mul]
    simp only [mul_sum]
  simp only [expand]
  rw [sum_comm]
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]
  simp [one]

/-- Every code using the same fixed tag alphabet for every possible
integer sum obeys the bound, even if the encoder sees that sum. -/
theorem arbitrary {Z : Type} [Fintype Z] [DecidableEq Z] (w : ι → ℤ)
    (g : (ι → Bool) → Z)
    (inj : ∀ x y, g x = g y → weighted w x = weighted w y → x=y)
    (k : ℕ) (rate : Fintype.card (ι → Bool) = k * Fintype.card Z) :
    (k:ℤ)^2 ≤ 1 + 3 * ∑ i, (w i)^2 := by
  have hc := code (weighted w) g inj (center w) k rate
  rw [squares] at hc
  have hp : (0:ℤ) < Fintype.card (ι → Bool) := by
    exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_right (by linarith) hp

theorem fixed_bits {tag saved : ℕ} (w : ι → ℤ)
    (g : (ι → Bool) → (Fin tag → Bool))
    (inj : ∀ x y, g x = g y → weighted w x = weighted w y → x=y)
    (rate : Fintype.card ι = saved + tag) :
    (4:ℤ)^saved ≤ 1 + 3 * ∑ i, (w i)^2 := by
  have e : Fintype.card (ι → Bool) = 2^saved * Fintype.card (Fin tag → Bool) := by
    simp [Fintype.card_fun,rate,pow_add]
  have h := arbitrary w g inj _ e
  rw [show (4:ℤ)=(2:ℤ)^2 by decide, ← pow_mul, mul_comm 2 saved, pow_mul]
  simpa using h

theorem block (a : ℤ) (n : ℕ) :
    3 * (∑ j ∈ range n, (a*2^j)^2) = a^2 * (4^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,mul_pow,← pow_mul,
        mul_comm n 2,pow_mul,show (2:ℤ)^2=4 by decide,pow_succ]
    ring

#print axioms diameter
#print axioms spread
#print axioms code
#print axioms cross
#print axioms squares
#print axioms arbitrary
#print axioms fixed_bits
#print axioms block

end HistogramSpread
