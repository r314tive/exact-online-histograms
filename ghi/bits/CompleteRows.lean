import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
Sharp fixed whole-coordinate erasure bound on a single integer fibre.
Weights need not be powers of two. Identities concern reconstruction
from one exact integer sum and the visible coordinates only.
-/

namespace HistogramRows
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def total (a x : ι → ℤ) := ∑ i, a i * x i

def box (lo hi x : ι → ℤ) : Prop := ∀ i, lo i ≤ x i ∧ x i ≤ hi i

def inner (a lo hi x : ι → ℤ) : Prop :=
  ∀ i j, lo i + a j ≤ x i ∧ x i + a j ≤ hi i

def recovers (a lo hi x : ι → ℤ) (E : Finset ι) : Prop :=
  ∀ y z, box lo hi y → box lo hi z → total a y = total a x →
     total a z = total a x → (∀ i, i ∉ E → y i = z i) → y = z

def move (a x : ι → ℤ) (i j k : ι) : ℤ :=
  x k + (if k=i then a j else 0) - (if k=j then a i else 0)

theorem exchange (a x : ι → ℤ) (i j : ι) :
    total a (move a x i j) = total a x := by
  simp [total, move, mul_add, mul_sub, mul_ite, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem margin {a lo hi x : ι → ℤ} (ha : ∀ i, 0 < a i)
    (hx : inner a lo hi x) : box lo hi x := by
  intro i
  have:=hx i i
  have:=ha i
  omega

theorem pair_collision {a lo hi x : ι → ℤ} {E : Finset ι} {i j : ι}
    (ha : ∀ k, 0 < a k) (hx : inner a lo hi x)
    (hiE : i ∈ E) (hjE : j ∈ E) (hij : i ≠ j) :
    ¬ recovers a lo hi x E := by
  intro ok
  have hbox : box lo hi (move a x i j) := by
    intro k
    have := hx k i
    have := hx k j
    have := ha i
    have := ha j
    unfold move
    split_ifs <;> omega
  have outside : ∀ k, k ∉ E → move a x i j k = x k := by
    intro k h
    simp [move, show k ≠ i by rintro rfl; contradiction,
        show k ≠ j by rintro rfl; contradiction]
  have e := congrFun (ok _ _ hbox (margin ha hx) (exchange _ _ _ _) rfl outside) i
  have := ha j
  simp [move,hij] at e
  omega

theorem line {a lo hi x : ι → ℤ} {E : Finset ι}
    (ha : ∀ i, 0 < a i) (hE : E.card ≤ 1) :
    recovers a lo hi x E := by
  intro y z _ _ hy hz outside
  funext i
  by_cases h : i ∈ E
  · have eq : ∑ j ∈ Finset.univ.erase i, a j * y j =
          ∑ j ∈ Finset.univ.erase i, a j * z j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      rw [outside j (fun hjE => hji (Finset.card_le_one.mp hE j hjE i h))]
    have e := hy.trans hz.symm
    unfold total at e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => a j * z j) (Finset.mem_univ i),eq] at e
    exact mul_left_cancel₀ (ne_of_gt (ha i)) (add_right_cancel e)
  · exact outside i h

theorem criterion {a lo hi x : ι → ℤ} {E : Finset ι}
    (ha : ∀ i, 0 < a i) (hx : inner a lo hi x) :
    recovers a lo hi x E ↔ E.card ≤ 1 := by
  refine ⟨?_, line ha⟩
  intro ok
  exact Finset.card_le_one.mpr (fun _ hi _ hj =>
    Classical.byContradiction (fun h => pair_collision ha hx hi hj h ok))

def savings (a lo hi x : ι → ℤ) (bits : ι → ℕ) (forced : Finset ι) : Set ℕ :=
  {n | ∃ E, forced ⊆ E ∧ recovers a lo hi x E ∧ (∑ i ∈ E, bits i) = n}

theorem longest {a lo hi x : ι → ℤ} {bits : ι → ℕ}
    (ha : ∀ i, 0 < a i) (hx : inner a lo hi x)
    (j : ι) (best : ∀ i, bits i ≤ bits j) :
    IsGreatest (savings a lo hi x bits ∅) (bits j) := by
  refine ⟨⟨{j},Finset.empty_subset _,line ha (by simp),by simp⟩,?_⟩
  rintro n ⟨E,_,ok,rfl⟩
  have hE := (criterion ha hx).1 ok
  rcases Nat.eq_zero_or_pos E.card with h|h
  · simp [Finset.card_eq_zero.mp h]
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (le_antisymm hE h)
    simpa using best i

theorem fixed {a lo hi x : ι → ℤ} (bits : ι → ℕ)
    (ha : ∀ i, 0 < a i) (hx : inner a lo hi x) (j : ι) :
    IsGreatest (savings a lo hi x bits {j}) (bits j) := by
  refine ⟨⟨{j},Finset.Subset.refl _,line ha (by simp),by simp⟩,?_⟩
  rintro n ⟨E,he,ok,rfl⟩
  have hE := (criterion ha hx).1 ok
  have eq : E = {j} := (Finset.eq_of_subset_of_card_le he (by simpa using hE)).symm
  simp [eq]

#print axioms exchange
#print axioms pair_collision
#print axioms line
#print axioms criterion
#print axioms longest
#print axioms fixed

end HistogramRows
