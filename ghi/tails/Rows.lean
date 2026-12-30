import Distribution

namespace Draws.Distribution
open Finset Draws.Path Draws.Five

theorem packed_flip (i j : A) (r n : ℕ) (x : X) :
    packed r n (flipAt i j x) = packed r n x := by
  induction r generalizing n x with
  | zero => rfl
  | succ r ih =>
    rw [packed,packed,weight,weight,gain_flip]
    congr 1
    have hh := Equiv.sum_comp (Equiv.swap i j)
      (fun a => packed r (n+1) (bump (flipAt i j x) a))
    rw [← hh]
    exact sum_congr rfl fun a _ => by rw [← swap_bump,ih]

theorem descend {r n : ℕ} {x y : X} {v : ℕ} {i : A} (j : A)
    (h : packed r n y = v) (he : flipAt i j (bump x i) = y) :
    packed r n (bump x i) = v := by
  rw [← packed_flip i j,he,h]

theorem join {n r : ℕ} {x : X} {a b c d e g : ℕ}
    (h₀ : packed r (n+1) (bump x 0) = a) (h₁ : packed r (n+1) (bump x 1) = b)
    (h₂ : packed r (n+1) (bump x 2) = c) (h₃ : packed r (n+1) (bump x 3) = d)
    (h₄ : packed r (n+1) (bump x 4) = e) (hw : weight n x = g) :
    packed (r+1) n x = (a+b+c+d+e) <<< (35*g) := by
  rw [packed,Fin.sum_univ_five,h₀,h₁,h₂,h₃,h₄,hw]

theorem leaf {n g : ℕ} {x : X} (hw : weight n x = g) :
    packed 1 n x = 5 <<< (35*g) := by
  rw [packed,Fin.sum_univ_five,hw]
  rfl

end Draws.Distribution
