import CF6753.Model

/-! Any triangular family of observable tests separates at least as many
private states. The proof uses elementary pivot elimination over the rationals. -/
namespace CF6753.Space
open Finset
variable {A Y S : Type}

def Separated {n : ℕ} (u : Finset S) (x q : Fin n → S → ℚ) : Prop :=
  ∀ i j, j ≤ i → ((∑ s ∈ u, x j s * q i s) = 0 ↔ j ≠ i)

theorem triangular (u : Finset S) {n : ℕ} (x q : Fin n → S → ℚ)
    (h : Separated u x q) : n ≤ u.card := by
  classical
  induction n generalizing u with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have nz : (∑ s ∈ u, x 0 s * q 0 s) ≠ 0 :=
      fun he => ((h 0 0 le_rfl).mp he) rfl
    obtain ⟨p,hp,hx⟩ := exists_ne_zero_of_sum_ne_zero nz
    have pivot : x 0 p ≠ 0 := left_ne_zero_of_mul hx
    let row (j : Fin n) (s : S) := x j.succ s - (x j.succ p / x 0 p) * x 0 s
    let test (i : Fin n) := q i.succ
    have hu : Separated (u.erase p) row test := by
      intro i j hji
      have hz := (h i.succ 0 (Fin.zero_le _)).mpr (Fin.succ_ne_zero i).symm
      have z : row j p = 0 := by simp [row, div_mul_cancel₀ _ pivot]
      have remove := sum_erase_add _ (fun s => row j s * test i s) hp
      simp only [z, zero_mul, add_zero] at remove
      rw [remove]
      simp only [row, test, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, hz, mul_zero,
        sub_zero]
      rw [h i.succ j.succ (Fin.succ_le_succ_iff.mpr hji)]
      simp
    have hk := ih (u.erase p) row test hu
    rw [card_erase_of_mem hp] at hk
    have hm := Finset.card_pos.mpr ⟨p,hp⟩
    omega

variable [Fintype S]
def future (p : Policy A Y S) (a : A) (y : Y) : List A → S → ℚ
  | [], s => (p.step s).stopSkip y + (p.step s).stopRead a y
  | b::u, s => ∑ t, ((p.step s).goSkip t + (p.step s).goRead b t) * future p a y u t

theorem observe (p : Policy A Y S) (a : A) (y : Y) (w u : List A) :
    (∑ s, p.reach w s * future p a y u s) = p.answer (w ++ u) a y := by
  induction u generalizing w with
  | nil => simp only [future, mul_add, sum_add_distrib, List.append_nil, Policy.answer,
      Policy.read, Policy.skip]
  | cons b u ih =>
    rw [show w ++ b :: u = w ++ [b] ++ u by simp, ← ih, Policy.reach_snoc]
    simp only [future, Policy.advance, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

#print axioms triangular
#print axioms observe
end CF6753.Space
