import Mark

/-!
For m at least two, the advantage G is the product of all counts divided
by their maximum. Marking one occurrence of every letter leaves an
ordinary multinomial sample with the same probabilities.
-/
namespace Draws.Stability
open Finset
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {x y : Counts A}

def peak (x : Counts A) := (univ.image x).max' (univ_nonempty.image _)

omit [DecidableEq A] in
theorem below (x : Counts A) (a : A) : x a ≤ peak x :=
  le_max' _ _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)

omit [DecidableEq A] in
theorem attained (x : Counts A) : ∃ a, x a = peak x := by
  obtain ⟨a,_,h⟩ := mem_image.mp (max'_mem _ (univ_nonempty.image x))
  exact ⟨a,h⟩

omit [DecidableEq A] in
theorem peak_le {z : ℕ} (h : ∀ a, x a ≤ z) : peak x ≤ z := by
  obtain ⟨a,ha⟩ := attained x
  exact ha ▸ h a

theorem product_peak (x : Counts A) : gain x * peak x = ∏ a, x a := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := attained x
    rw [← hi,← prod_erase_mul _ _ (mem_univ i)]
    exact Nat.mul_le_mul_right _ (gain_le x i)
  · obtain ⟨i,hi⟩ := hit x
    rw [← hi,← prod_erase_mul _ _ (mem_univ i)]
    exact Nat.mul_le_mul_left _ (below x i)

def inversePeak (x : Counts A) : ℚ := 1 / (peak x : ℚ)

def reduced (x : Counts A) : ℚ := 1 / ((peak x : ℚ)+1)

theorem reward_eq (hm : 2 ≤ Fintype.card A) :
    reward A ℚ = marked univ inversePeak := by
  funext x
  simp only [reward,marked,inversePeak,← Nat.cast_prod,← product_peak,Nat.cast_mul]
  by_cases h : peak x = 0
  · let i := Classical.arbitrary A
    obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card hm i
    have hg := missing_zero hj (Nat.eq_zero_of_le_zero ((below x i).trans_eq h))
    simp [hg]
  · have hh : (peak x:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
    rw [mul_assoc,mul_one_div,div_self hh,mul_one]

omit [DecidableEq A] in
theorem add_one (x : Counts A) : peak (fun a => x a + 1) = peak x + 1 := by
  apply le_antisymm (peak_le fun a => Nat.succ_le_succ (below x a))
  obtain ⟨a,ha⟩ := attained x
  rw [← ha]
  exact below (fun b => x b + 1) a

theorem translate (p : A → ℚ) (n : ℕ) (x : Counts A) :
    mean p n inversePeak (fun a => x a+1) = mean p n reduced x := by
  induction n generalizing x with
  | zero => simp [mean,inversePeak,reduced,add_one]
  | succ n ih =>
    rw [mean,mean]
    apply sum_congr rfl
    intro i _
    have hb : bump (fun a => x a+1) i = (fun a => bump x i a + 1) := by
      funext a
      exact Nat.add_right_comm _ _ _
    rw [hb,ih]

theorem occupancy (hm : 2 ≤ Fintype.card A) (p : A → ℚ) (n : ℕ) :
    mean p (n+Fintype.card A) (reward A ℚ) 0 =
      rise n (Fintype.card A) * (∏ i, p i) * mean p n reduced 0 := by
  have hh : advance (0 : Counts A) univ = (fun a => (0 : Counts A) a + 1) := by
    funext a; simp [advance]
  rw [reward_eq hm,← card_univ,all_marks p _ n univ 0 (fun _ _ => rfl),hh,translate]

end Draws.Stability
