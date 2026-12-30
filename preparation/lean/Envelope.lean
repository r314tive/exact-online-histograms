import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The lower-bound calculation after projecting an optimal-read policy onto
its masses. The passage to these finite rows is justified in the note.
No equivalence of policies and abstract rows is asserted in this file.
All masses are in units of 1 / choose (K+3) K. The type I excludes j.
-/
namespace Preparation
open Finset
variable {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype I]

omit [IsStrictOrderedRing F] [Fintype I] in
/-- At the cancelled diagonal, any prepared submeasure vanishes. -/
theorem cancelled (f : I → I → F) (prepared : I → F)
    (diag : ∀ g, f g g = 0)
    (hn : ∀ g, 0 ≤ prepared g)
    (fits : ∀ c g, prepared g ≤ f c g) : ∀ g, prepared g = 0 := by
  intro g
  exact le_antisymm ((fits g g).trans_eq (diag g)) (hn g)

/-- An n-by-n array whose diagonal vanishes has n-1 off-diagonal cells per
column. No assumptions of row symmetry or conditional independence. -/
theorem rowCount (f : I → I → F) (z : I → F) (base d : F)
    (diag : ∀ i, f i i = 0)
    (need : ∀ c, ((Fintype.card I : F) - 1)*base + d ≤ ∑ g, f c g)
    (cap : ∀ c g, c ≠ g → f c g ≤ base + z g) :
    (Fintype.card I : F)*d ≤ ((Fintype.card I : F) - 1)*(∑ g, z g) := by
  classical
  have slice (c : I) : d + z c ≤ ∑ g, z g := by
    have row : (∑ g, (f c g + if c = g then base + z c else 0)) ≤
        ∑ g, (base + z g) := by
      refine Finset.sum_le_sum ?_
      intro g _
      by_cases hg : c = g
      · subst g
        simp [diag]
      · simp only [if_neg hg, add_zero]
        exact cap c g hg
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true,
        card_univ, Finset.sum_const, nsmul_eq_mul] at row
    linarith only [row,need c]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun c _ => slice c)
  simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, nsmul_eq_mul] at total
  linarith only [total]

/-- Counts needed in the one-hole case. The bound is used for K=3..6.
For larger K the untruncated right-hand side is negative. -/
theorem hiddenArithmetic (K j other u : F) (rest : other ≤ 4 + K*(K-1)/2)
    (atJ : j ≤ 1) (mass : u + j + other = (K+2)*(K+3)/3) :
    (K-2) + (K-1)*(6-K)/6 ≤ u := by
  linarith only [rest,atJ,mass]

/-- All paths skipping b, evaluated at c≠j. The quantities hidden and seen
are prepared contributions at U_g on the skipped and complementary events. -/
theorem oneHidden (K : F) (hk : (Fintype.card I : F) = K - 1)
    (f : I → I → F) (j other hidden seen : I → F)
    (mass : ∀ c, (∑ g, f c g) + j c + other c = (K+2)*(K+3)/3)
    (atJ : ∀ c, j c ≤ 1)
    (rest : ∀ c, other c ≤ 4 + K*(K-1)/2)
    (diag : ∀ g, f g g = 0)
    (hn : ∀ g, 0 ≤ hidden g)
    (fits : ∀ c g, hidden g ≤ f c g)
    (cap : ∀ c g, c ≠ g → f c g + seen g ≤ 3) :
    (K-1)*((K-1)*(6-K)/6) ≤ (K-2)*(∑ g, (2 - (hidden g + seen g))) := by
  have h := cancelled f hidden diag hn fits
  have hc : ∀ c g, c ≠ g → f c g ≤ 1 + (2 - (hidden g + seen g)) := by
    intro c g cg
    rw [h g]
    linarith only [cap c g cg]
  have hn' : ∀ c, ((Fintype.card I : F) - 1)*1 + (K-1)*(6-K)/6 ≤ ∑ g, f c g := by
    intro c
    rw [hk]
    linarith only [hiddenArithmetic K (j c) (other c) _ (rest c) (atJ c) (mass c)]
  have total := rowCount f (fun g => 2 - (hidden g + seen g)) 1 _ diag hn' hc
  rw [hk, show K - 1 - 1 = K - 2 by ring] at total
  exact total

/-- All-distinct initial word, two equal incoming symbols. The two
single-observation histories have the same list of available coordinates. -/
theorem twoSingles (K : F) (hk : (Fintype.card I : F) = K - 1)
    (f g : I → I → F) (seen : I → F)
    (df : ∀ i, f i i = 0) (dg : ∀ i, g i i = 0)
    (sf : ∀ c, (K-1)*(K+3)/3 ≤ (∑ i, f c i) + K*(K-1)/2)
    (sg : ∀ c, (K-1)*(K+3)/3 ≤ (∑ i, g c i) + K*(K-1)/2)
    (cap : ∀ c i, c ≠ i → f c i + g c i + seen i ≤ 2) :
    (K-1)*(2*((K-1)*(6-K)/6)) ≤ (K-2)*(∑ i, (2 - seen i)) := by
  have need : ∀ c, ((Fintype.card I : F)-1)*0 + 2*((K-1)*(6-K)/6) ≤
      ∑ i, (f c i + g c i) := by
    intro c
    rw [Finset.sum_add_distrib]
    linarith only [sf c, sg c]
  have total := rowCount (fun c i => f c i + g c i) (fun i => 2 - seen i) 0 _
    (by intro i; simp [df,dg]) need
    (by intro c i ci; change f c i + g c i ≤ 0 + (2 - seen i); linarith only [cap c i ci])
  rw [hk, show K - 1 - 1 = K - 2 by ring] at total
  exact total

/-- Convert a row price to the actual unconditional deficit, allowing
nonnegative losses elsewhere. -/
theorem divideBound {K D price row loss : F} (ak : 2<K) (ad : 0<D)
    (eq : (K-1)*price ≤ (K-2)*row) (h : row ≤ D*loss) :
    (K-1)*price/((K-2)*D) ≤ loss := by
  rw [div_le_iff₀ (mul_pos (sub_pos.mpr ak) ad)]
  calc
    _ ≤ (K-2)*row := eq
    _ ≤ (K-2)*(D*loss) := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ak.le)
    _ = _ := by ring

/-- Row deficit after the price has been assigned to each column. -/
def spare (z : I → F) (d : F) (i : I) := (∑ g, z g) - d - z i

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem spare_total (z : I → F) (d : F) :
    (∑ i, spare z d i) =
      ((Fintype.card I : F) - 1)*(∑ g, z g) - (Fintype.card I : F)*d := by
  simp only [spare, sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_univ]
  ring

/-- All shortfall in a row fits in the unused allowance at its diagonal. -/
theorem spare_budget (f : I → I → F) (z : I → F) (base d : F)
    (diag : ∀ i, f i i = 0)
    (need : ∀ c, ((Fintype.card I : F) - 1)*base + d ≤ ∑ g, f c g)
    (cap : ∀ c g, c ≠ g → f c g ≤ base + z g) (i : I) :
    0 ≤ spare z d i ∧ ∀ j, i ≠ j → base + z j - f i j ≤ spare z d i := by
  classical
  let r (g : I) := base + z g - f i g - if i = g then base + z i else 0
  have rn (g : I) : 0 ≤ r g := by
    by_cases h : i=g
    · subst g
      simp [r,diag]
    · simp only [r, if_neg h, sub_zero]
      exact sub_nonneg.mpr (cap i g h)
  have bd : (∑ g, r g) ≤ spare z d i := by
    simp only [r,spare,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      nsmul_eq_mul,card_univ,Finset.sum_ite_eq,mem_univ,if_true]
    linarith only [need i]
  constructor
  · exact (sum_nonneg (fun g _ => rn g)).trans bd
  · intro j hij
    have hj : r j ≤ ∑ g, r g :=
      single_le_sum (f := r) (fun g _ => rn g) (mem_univ j)
    simpa only [r,if_neg hij,sub_zero] using hj.trans bd

/-- Sharp one-sided stability bounds in terms of the excess e over the
price. The number t is d/(n-1). The actual sampling cases have n≥2. -/
theorem stability (f : I → I → F) (z : I → F) (base d t e : F)
    (diag : ∀ i, f i i = 0)
    (need : ∀ c, ((Fintype.card I : F) - 1)*base + d ≤ ∑ g, f c g)
    (cap : ∀ c g, c ≠ g → f c g ≤ base + z g)
    (price : ((Fintype.card I : F)-1)*t = d)
    (excess : (∑ g, z g) = (Fintype.card I : F)*t + e) :
    (∀ g, t - ((Fintype.card I : F)-2)*e ≤ z g ∧ z g ≤ t+e) ∧
    (∀ i g, i ≠ g → base + t - ((Fintype.card I : F)-2)*e ≤ f i g ∧
                    f i g ≤ base+t+e) := by
  classical
  have hn (i : I) := (spare_budget f z base d diag need cap i).1
  have val (i : I) : spare z d i = t + e - z i := by
    unfold spare
    rw [excess]
    linarith only [price]
  have total : (∑ i, spare z d i) = ((Fintype.card I : F)-1)*e := by
    rw [spare_total,excess,← price]
    ring
  have high (g : I) : z g ≤ t+e := by linarith only [val g,hn g]
  constructor
  · intro g
    have bound : spare z d g ≤ ∑ i, spare z d i :=
      single_le_sum (f := spare z d) (fun i _ => hn i) (mem_univ g)
    exact ⟨by linarith only [val g,total,bound],high g⟩
  · intro i g ig
    have b : (∑ j ∈ ({i,g} : Finset I), spare z d j) ≤ ∑ j, spare z d j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hn j)
    rw [sum_pair ig] at b
    have lo := (spare_budget f z base d diag need cap i).2 g ig
    exact ⟨by linarith only [lo,val g,b,total], by linarith only [high g,cap i g ig]⟩

/-- Equality forces each off-diagonal mass, even without symmetry. -/
theorem rigid (f : I → I → F) (z : I → F) (base d t : F)
    (diag : ∀ i, f i i = 0)
    (need : ∀ c, ((Fintype.card I : F) - 1)*base + d ≤ ∑ g, f c g)
    (cap : ∀ c g, c ≠ g → f c g ≤ base + z g)
    (price : ((Fintype.card I : F)-1)*t = d)
    (equal : (∑ g, z g) = (Fintype.card I : F)*t) :
    (∀ g, z g = t) ∧ (∀ i g, i ≠ g → f i g = base+t) := by
  obtain ⟨hz,hf⟩ := stability f z base d t 0 diag need cap price (by simpa using equal)
  simp only [mul_zero,sub_zero,add_zero] at hz hf
  exact ⟨fun g => le_antisymm (hz g).2 (hz g).1,
         fun i g h => le_antisymm (hf i g h).2 (hf i g h).1⟩

#print axioms spare_total
#print axioms spare_budget
#print axioms stability
#print axioms rigid

#print axioms cancelled
#print axioms rowCount
#print axioms hiddenArithmetic
#print axioms oneHidden
#print axioms twoSingles
#print axioms divideBound
end Preparation
