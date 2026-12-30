import Reading

/-!
Finite checked arithmetic for a uniform source. The program that proposes
the rational values is outside the proof. Only direct children are used.
-/
namespace Draws.Five
open Finset
abbrev A := Fin 5
abbrev X := Counts A

def price (n : ℕ) : ℚ := if n < 5 then 0 else 1 / ((n+1).choose 5 : ℚ)

def future (n r : ℕ) (x : X) : ℚ :=
  ∑ k ∈ range r, price (n+k) * mean (fair A ℚ) k (reward A ℚ) x

theorem origin (d : ℕ) : envelope (fair A ℚ) d = future 0 d 0 := by
  apply sum_congr rfl
  intro k _
  simp only [part,price,Fintype.card_fin,Nat.zero_add]
  split <;> ring

theorem next (n r : ℕ) (x : X) :
    future n (r+1) x = price n * reward A ℚ x +
      (∑ i, future (n+1) r (bump x i)) / 5 := by
  rw [future,sum_range_succ',add_comm]
  simp only [future,mean,step]
  rw [sum_comm (s := univ) (t := range r),sum_div]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [mul_sum,sum_div,show n+1+k = n+(k+1) by omega]
  apply sum_congr rfl
  intro i _
  rw [show fair A ℚ i = 1/5 by simp [fair,A]]
  ring

theorem flip (i j : A) (n r : ℕ) (x : X) :
    future n r (flipAt i j x) = future n r x := by
  apply sum_congr rfl
  intro k _
  rw [← mean_swap reward_sym]
  rfl

theorem child {n r : ℕ} {x y : X} {v : ℚ} {i : A} (j : A)
    (h : future n r y = v) (he : flipAt i j (bump x i) = y) :
    future n r (bump x i) = v := by
  rw [← flip i j,he,h]

theorem close {n r : ℕ} {x : X} {a b c d e v : ℚ}
    (h₀ : future (n+1) r (bump x 0) = a) (h₁ : future (n+1) r (bump x 1) = b)
    (h₂ : future (n+1) r (bump x 2) = c) (h₃ : future (n+1) r (bump x 3) = d)
    (h₄ : future (n+1) r (bump x 4) = e)
    (hs : price n * reward A ℚ x + (a+b+c+d+e)/5 = v) :
    future n (r+1) x = v := by
  rw [next,Fin.sum_univ_five,h₀,h₁,h₂,h₃,h₄,hs]

theorem last {n : ℕ} {x : X} {v : ℚ}
    (hs : price n * reward A ℚ x = v) : future n 1 x = v := by
  simpa only [future,sum_range_one,Nat.add_zero,mean] using hs

end Draws.Five
