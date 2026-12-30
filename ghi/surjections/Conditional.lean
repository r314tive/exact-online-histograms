import ChangeLaw

/-!
For any silent additive grade which favours balance, the uniform source
maximises every increasing terminal utility given coverage. Clearing both
normalising constants extends the result to laws of smaller support.
-/
namespace Draws.Conditioned
open Finset Stability
variable {A : Type} [DecidableEq A] [Fintype A] (b : Grade A)

theorem mass (p : A → ℚ) (k : ℕ) (z : Counts A) (t : ℚ) :
    walk b p (fun _ _ => 1) k z t = mean p k covered z := by
  induction k generalizing z t with
  | zero => rw [walk,mul_one]; rfl
  | succ k ih => simp only [walk,mean,step,ih]

variable [Nonempty A] {k : ℕ} {p : A → ℚ} {φ : ℚ → ℚ}

theorem count_mass (hb : silent b) (hk : Fintype.card A ≤ k) :
    ways (Fintype.card A) k 0 =
      (Fintype.card A:ℚ)^k * mean (fair A ℚ) k covered 0 := by
  have he := unweighted b hb (fun _ _ => 1) k
  rw [count_fair,mass,unit_value b k ∅ 0 0 (by simpa using hk),mul_one] at he
  exact he.symm

omit [Fintype A] [Nonempty A] in
theorem score_better (hφ : Monotone φ) : Better (A:=A) (score φ) :=
  ⟨fun _ _ _ _ => rfl,fun ht => hφ ht,fun _ => le_rfl⟩

theorem conditioned (hb : silent b) (hi : invariant b) (hp : ∀ a, 0 ≤ p a)
    (hk : Fintype.card A ≤ k) (hφ : Monotone φ) :
    walk b p (score φ) k 0 0 * mean (fair A ℚ) k covered 0 ≤
      walk b (fair A ℚ) (score φ) k 0 0 * mean p k covered 0 := by
  letI : Fintype (Equiv.Perm A) := permSpace A
  let w := ways (Fintype.card A) k 0
  have hn : Fintype.card A ≤ (∅ : Finset A).card+k := by simpa using hk
  have ha := association b (score_better hφ) (tilted_better hp) k
    (s:=∅) (x:=0) (fun _ _ => rfl) 0 hn
  have aux {a c e : ℚ} (h : a*c ≤ e) : w*a*(w*c) ≤ w*(w*e) := by
    calc
      _ = w*w*(a*c) := by ring
      _ ≤ w*w*e := mul_le_mul_of_nonneg_left h (mul_self_nonneg _)
      _ = _ := mul_assoc _ _ _
  have hx := aux ha
  have hy : (fun (_ : ℚ) (x : Counts A) => -tilt p x) =
      both (score (fun _ => 1)) (fun _ x => -tilt p x) := by
    funext t x; exact (one_mul _).symm
  unfold w at hx
  rw [← unweighted b hb,← unweighted b hb,← unweighted b hb,
      count_fair,unlabel b hi,hy,unlabel b hi] at hx
  have hu : walk b p (score (fun _ => 1)) k 0 0 = mean p k covered 0 :=
    mass b p k 0 0
  rw [hu,count_mass b hb hk] at hx
  have he : 0 < (Fintype.card (Equiv.Perm A):ℚ) * (Fintype.card A:ℚ)^k :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  apply le_of_mul_le_mul_left _ he
  linarith only [hx]

end Draws.Conditioned
