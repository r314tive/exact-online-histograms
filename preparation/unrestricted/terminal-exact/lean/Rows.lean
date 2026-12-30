import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
A finite-dimensional rank obstruction without a rank oracle. The sets
of row and label indices may be strict subsets of arbitrary types.
Coefficients need not be nonnegative for these lemmas.
-/
namespace ExactWidth.Rows
variable {F I J K M : Type*} [Field F]

def mix (s : Finset I) (w : I → F) (R : I → J → F) (j : J) : F :=
  ∑ i ∈ s, w i * R i j

def Independent (s : Finset I) (t : Finset J) (R : I → J → F) : Prop :=
  ∀ w : I → F, (∀ j ∈ t, mix s w R j = 0) → ∀ i ∈ s, w i = 0

theorem shuffle (s : Finset I) (t : Finset J) (a : I → F) (B : I → J → F)
    (L : J → K → F) (k : K) :
    mix t (mix s a B) L k = mix s a (fun i => mix t (B i) L) k := by
  simp only [mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem subtract (s : Finset I) (a b : I → F) (c : F) (R : I → J → F) (j : J) :
    mix s (fun i => a i - c*b i) R j = mix s a R j - c * mix s b R j := by
  simp only [mix, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

theorem step [DecidableEq I] {s : Finset I} {t : Finset J} {R : I → J → F}
    {i : I} (hi : i ∈ s) (h : Independent s t R) (u : I → F) :
    Independent (s.erase i) t (fun p j => R p j - u p * R i j) := by
  intro w hw
  let c := ∑ p ∈ s.erase i, w p * u p
  let a := fun p => if p = i then -c else w p
  have ha : ∀ j ∈ t, mix s a R j = 0 := by
    intro j hj
    have H := hw j hj
    simp only [mix, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul] at H
    unfold mix
    rw [← Finset.sum_erase_add _ _ hi]
    have eqw : ∀ p ∈ s.erase i, a p * R p j = w p * R p j := by
      intro p hp
      dsimp [a]
      rw [if_neg (Finset.mem_erase.mp hp).1]
    rw [Finset.sum_congr rfl eqw]
    simp only [a, if_true, neg_mul, ← sub_eq_add_neg]
    exact H
  intro p hp
  have e := h a ha p (Finset.mem_erase.mp hp).2
  simpa only [a, if_neg (Finset.mem_erase.mp hp).1] using e

theorem discard [DecidableEq J] {s : Finset I} {t : Finset J} {R : I → J → F}
    {j : J} (h : Independent s t R) (zero : ∀ i ∈ s, R i j = 0) :
    Independent s (t.erase j) R := by
  intro w hw
  apply h w
  intro k hk
  by_cases e : k = j
  · subst k
    unfold mix
    exact Finset.sum_eq_zero fun i hi => by rw [zero i hi, mul_zero]
  · exact hw _ (Finset.mem_erase.mpr ⟨e,hk⟩)

theorem size {s : Finset I} {t : Finset J} {R : I → J → F}
    (h : Independent s t R) : s.card ≤ t.card := by
  classical
  induction t using Finset.induction_on generalizing s R with
  | empty =>
    have null : s = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro i hi
      have z := h (fun _ => 1) (by simp) i hi
      exact one_ne_zero z
    simp [null]
  | @insert j t hj ih =>
    rw [Finset.card_insert_of_not_mem hj]
    by_cases hz : ∀ i ∈ s, R i j = 0
    · have h' := discard h hz
      rw [Finset.erase_insert hj] at h'
      exact Nat.le_succ_of_le (ih h')
    push_neg at hz
    obtain ⟨i,hi,hu⟩ := hz
    let u := fun p => R p j / R i j
    have H := step hi h u
    have z : ∀ p ∈ s.erase i, R p j - u p * R i j = 0 := by
      intro p _
      dsimp [u]
      rw [div_mul_cancel₀ _ hu, sub_self]
    have h' := discard (j := j) H z
    rw [Finset.erase_insert hj] at h'
    have size' := ih h'
    rw [Finset.card_erase_of_mem hi] at size'
    omega

theorem pullback {s : Finset I} {t : Finset J} {c : Finset K}
    {B : I → J → F} {L : J → K → F}
    (h : Independent s c (fun i => mix t (B i) L)) : Independent s t B := by
  intro w hw
  apply h w
  intro k _
  rw [← shuffle]
  unfold mix
  apply Finset.sum_eq_zero
  intro j hj
  rw [show (∑ i ∈ s, w i * B i j) = 0 from hw j hj, zero_mul]

theorem obstruction {s : Finset I} {t : Finset J} {c : Finset K}
    {B : I → J → F} {L : J → K → F}
    (h : Independent s c (fun i => mix t (B i) L)) (r : J → F)
    (ker : ∀ k ∈ c, mix t r L k = 0)
    (nonzero : ∃ j ∈ t, r j ≠ 0) : s.card + 1 ≤ t.card := by
  classical
  obtain ⟨j,hj,hz⟩ := nonzero
  let D := fun i m => B i m - (B i j / r j) * r m
  have he : Independent s c (fun i => mix t (D i) L) := by
    intro w hw
    apply h w
    intro k hk
    have eq : ∀ i, mix t (D i) L k = mix t (B i) L k := by
      intro i
      unfold D
      rw [subtract, ker k hk, mul_zero, sub_zero]
    simpa only [eq] using (show (∑ i ∈ s, w i * mix t (D i) L k) = 0 from hw k hk)
  have he' := pullback he
  have zerocol : ∀ i ∈ s, D i j = 0 := by
    intro i _
    dsimp [D]
    rw [div_mul_cancel₀ _ hz, sub_self]
  have rr := size (discard he' zerocol)
  have hp := Finset.card_pos.mpr ⟨j,hj⟩
  rw [Finset.card_erase_of_mem hj] at rr
  omega

/-- A new output row expressed at the centre by fixed rows costs an extra
label if it differs at the endpoints while its transition row stays fixed.
The centre may be any point where the given affine dependence holds. -/
theorem switching {s : Finset I} {t : Finset J} {c : Finset K}
    {B : I → J → F} {L R P : J → K → F}
    (h : Independent s c (fun i => mix t (B i) L))
    (base : Finset M) (constant : M → J → F) (a : M → F) (x : J → F)
    (centre : ∀ k ∈ c, mix t x L k = mix base a (fun i => mix t (constant i) L) k)
    (agree : ∀ i ∈ base, ∀ k ∈ c, mix t (constant i) R k = mix t (constant i) P k)
    (different : ∃ k ∈ c, mix t x R k ≠ mix t x P k) :
    s.card + 1 ≤ t.card := by
  let z := mix base a constant
  let r := fun j => x j - 1 * z j
  apply obstruction h r
  · intro k hk
    unfold r z
    rw [subtract, one_mul, shuffle, centre k hk, sub_self]
  by_contra hn
  push_neg at hn
  have he : ∀ j ∈ t, x j = z j := by
    intro j hj
    have d := hn j hj
    unfold r at d
    rwa [one_mul, sub_eq_zero] at d
  have eq : ∀ W : J → K → F, ∀ k, mix t x W k =
      mix base a (fun i => mix t (constant i) W) k := by
    intro W k
    rw [← shuffle]
    exact Finset.sum_congr rfl fun j hj => congrArg (· * W j k) (he j hj)
  obtain ⟨k,hk,hne⟩ := different
  apply hne
  rw [eq R, eq P]
  exact Finset.sum_congr rfl fun i hi => congrArg (a i * ·) (agree i hi k hk)

#print axioms shuffle
#print axioms subtract
#print axioms step
#print axioms discard
#print axioms size
#print axioms pullback
#print axioms obstruction
#print axioms switching
end ExactWidth.Rows
