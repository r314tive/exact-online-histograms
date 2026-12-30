import Conditional

/-! Conditional comparison for the sampling envelope, at every horizon. -/
namespace Draws.Conditioned
open Finset Path Stability CF6753
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

theorem perm_gain (σ : Equiv.Perm A) (z : Counts A) :
    gain (fun i => z (σ i)) = gain z := by
  have hm (a : A) : missing (fun i => z (σ i)) a = missing z (σ a) := by
    unfold missing
    refine prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · exact fun _ hi => mem_erase.mpr ⟨σ.injective.ne (mem_erase.mp hi).1,mem_univ _⟩
    · exact fun _ _ _ _ h => σ.injective h
    · intro j hj
      obtain ⟨i,rfl⟩ := σ.surjective j
      exact ⟨i,mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (congrArg σ h),mem_univ _⟩,rfl⟩
    · exact fun _ _ => rfl
  apply le_antisymm
  · obtain ⟨j,hj⟩ := hit z
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [← hj,← hm]
    exact gain_le _ _
  · obtain ⟨i,hi⟩ := hit (fun a => z (σ a))
    rw [← hi,hm]
    exact gain_le _ _

variable {m : ℕ} [NeZero m] {n k : ℕ} {p : Fin m → ℚ} {φ : ℚ → ℚ}

def grade (m : ℕ) [NeZero m] (n : ℕ) : Grade (Fin m) where
  inc k x := increment m (n-k) (gain x)
  nn := by
    intro k x; unfold increment; split
    · exact le_rfl
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  invariant := by
    intro k i j x
    rw [show gain (flipAt i j x) = gain x from perm_gain (Equiv.swap i j) x]
  increasing := by
    intro k i j x y h; unfold increment; split
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.gain_le) (Nat.cast_nonneg _)

theorem grade_silent (hm : 2 ≤ m) (n : ℕ) : silent (grade m n) := by
  intro k z a h
  obtain ⟨i,hi⟩ := Fintype.exists_ne_of_one_lt_card
    (by simpa using hm : 1 < Fintype.card (Fin m)) a
  simp [grade,increment,missing_zero hi h]

theorem grade_invariant (m : ℕ) [NeZero m] (n : ℕ) : invariant (grade m n) := by
  intro k z σ
  exact congrArg (increment m (n-k)) (perm_gain σ z)

theorem walk_earned (hm : 2 ≤ m) (hφ : φ 0=0) (p : Fin m → ℚ)
    (w : Input m) (h : w.length+k=n) :
    walk (grade m n) p (score φ) k (hist w) (earned margin w) =
      avg p k (fun v => φ (gainThrough v)) w := by
  induction k generalizing w with
  | zero =>
    have hu : (grade m n).inc 0 (hist w) = margin w := by
      rw [← h,margin_eq hm]; rfl
    rw [walk,hu,score,avg]
    change covered (hist w) * φ (gainThrough w) = φ (gainThrough w)
    by_cases hc : ∀ i, 0 < hist w i
    · rw [cover_one hc,one_mul]
    push_neg at hc
    obtain ⟨i,hi⟩ := hc
    rw [incomplete hm w (i:=i) (Nat.eq_zero_of_le_zero hi),hφ,mul_zero]
  | succ k ih =>
    rw [walk,avg]
    apply sum_congr rfl
    intro a _
    rw [← ih (w++[a]) (by rw [List.length_append,List.length_singleton]; omega),
        extend,credit hm]
    have he : n-(k+1)=w.length := by omega
    simp only [grade,he]

theorem walk_utility (hm : 2 ≤ m) (hφ : φ 0=0) (hs : ∑ i, p i=1) (n : ℕ) :
    walk (grade m n) p (score φ) n 0 0 = utility p (n+1) margin φ := by
  have hx : hist ([] : Input m) = 0 := by ext; simp [hist]
  have h₀ : earned margin ([] : Input m) = 0 := by simp [earned]
  rw [utility,ignore_last hs]
  simpa only [hx,h₀] using walk_earned hm hφ p (k:=n) [] (by simp : [].length+n=n)

theorem utility_cover (hm : 2 ≤ m) (hn : m ≤ n) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i=1) (hφ : Monotone φ) (hz : φ 0=0) :
    utility p (n+1) margin φ * mean (fair (Fin m) ℚ) n covered 0 ≤
      utility (fair (Fin m) ℚ) (n+1) margin φ * mean p n covered 0 := by
  rw [← walk_utility hm hz hs,← walk_utility hm hz fair_mass]
  exact conditioned (grade m n) (grade_silent hm n) (grade_invariant m n)
    hp (by simpa using hn) hφ

theorem tail_cover (hm : 2 ≤ m) (hn : m ≤ n) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i=1) {t : ℚ} (ht : 0 < t) :
    tailPr p (n+1) margin t * mean (fair (Fin m) ℚ) n covered 0 ≤
      tailPr (fair (Fin m) ℚ) (n+1) margin t * mean p n covered 0 :=
  utility_cover hm hn hp hs (hit_mono t) (if_neg (not_le.mpr ht))

end Draws.Conditioned
