import Centers

/-! Numbers of completions which use every label, and the conditional
probability of an already seen label at the next step. -/
namespace Draws.Conditioned

def ways (m : ℕ) : ℕ → ℕ → ℚ
  | 0,j => if j=m then 1 else 0
  | k+1,j => j*ways m k j + ((m-j:ℕ):ℚ)*ways m k (j+1)

def chance (m k j : ℕ) := j * ways m k j / ways m (k+1) j

theorem ways_nonneg (m k j : ℕ) : 0 ≤ ways m k j := by
  induction k generalizing j with
  | zero => rw [ways]; split <;> simp
  | succ k ih =>
    rw [ways]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih _))
      (mul_nonneg (Nat.cast_nonneg _) (ih _))

theorem few {m k j : ℕ} (h : j+k<m) : ways m k j = 0 := by
  induction k generalizing j with
  | zero => rw [ways,if_neg (by omega)]
  | succ k ih => rw [ways,ih (by omega),ih (by omega),mul_zero,mul_zero,add_zero]

theorem enough {m k j : ℕ} (hm : 0 < m) (hj : j ≤ m) (h : m ≤ j+k) :
    0 < ways m k j := by
  induction k generalizing j with
  | zero => rw [ways,if_pos (by omega)]; exact zero_lt_one
  | succ k ih =>
    rw [ways]
    rcases hj.eq_or_lt with he|hl
    · subst j
      refine add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hm) (ih le_rfl (by omega))) ?_
      exact mul_nonneg (Nat.cast_nonneg _) (ways_nonneg _ _ _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (ways_nonneg _ _ _))
        (mul_pos (Nat.cast_pos.mpr (by omega)) (ih (by omega) (by omega)))

theorem fraction {m k j : ℕ} (hm : 0 < m) (hj : j ≤ m) (h : m ≤ j+(k+1)) :
    0 ≤ chance m k j ∧ chance m k j ≤ 1 := by
  have hd := enough hm hj h
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℚ) j) (ways_nonneg m k j)
  refine ⟨div_nonneg hn hd.le,(div_le_iff₀ hd).mpr ?_⟩
  rw [one_mul,ways]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (ways_nonneg _ _ _))

theorem again {m k j : ℕ} (hm : 0 < m) (hj : j ≤ m) (h : m ≤ j+(k+1)) :
    ways m (k+1) j * chance m k j = j * ways m k j :=
  mul_div_cancel₀ _ (enough hm hj h).ne'

theorem discovery {m k j : ℕ} (hm : 0 < m) (hj : j ≤ m) (h : m ≤ j+(k+1)) :
    ways m (k+1) j * (1-chance m k j) = ((m-j:ℕ):ℚ) * ways m k (j+1) := by
  rw [mul_sub,mul_one,again hm hj h,ways]
  ring

theorem no_open {m : ℕ} (hm : 0 < m) (k : ℕ) : chance m k m = 1 := by
  have ht := discovery (j:=m) (k:=k) hm le_rfl (by omega)
  simp only [Nat.sub_self,Nat.cast_zero,zero_mul] at ht
  have hd := enough (j:=m) (k:=k+1) hm le_rfl (by omega)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hd.ne')).symm

theorem no_repeat {m k j : ℕ} (h : ¬(0 < j ∧ m ≤ j+k)) : chance m k j = 0 := by
  by_cases hj : j=0
  · simp [chance,hj]
  rw [chance,few (by omega : j+k<m),mul_zero,zero_div]

end Draws.Conditioned
