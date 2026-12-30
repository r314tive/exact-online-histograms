import Equalize

/-!
The advantage at a fixed prefix, before division by the number of samples.
All comparisons of counts are in the natural numbers.
-/
namespace Draws
open Finset
variable {A R : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Field R]
  [LinearOrder R] [IsStrictOrderedRing R]

def missing (x : Counts A) (a : A) := ∏ b ∈ univ.erase a, x b

def gain (x : Counts A) : ℕ := (univ.image (missing x)).min' (univ_nonempty.image _)

def reward (A R : Type) [Fintype A] [DecidableEq A] [Nonempty A] [Field R] : Pay A R :=
  fun x => (gain x : R)

theorem gain_le (x : Counts A) (a : A) : gain x ≤ missing x a :=
  min'_le _ _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩)

theorem hit (x : Counts A) : ∃ a, missing x a = gain x := by
  obtain ⟨a,_,h⟩ := mem_image.mp (min'_mem _ (univ_nonempty.image (missing x)))
  exact ⟨a,h⟩

omit [Nonempty A] in
theorem missing_flip (i j a : A) (x : Counts A) :
    missing (flipAt i j x) a = missing x (Equiv.swap i j a) := by
  unfold missing
  refine prod_bij (fun b _ => Equiv.swap i j b) ?_ ?_ ?_ ?_
  · intro b hb
    exact mem_erase.mpr ⟨(Equiv.swap i j).injective.ne (mem_erase.mp hb).1,mem_univ _⟩
  · exact fun _ _ _ _ h => (Equiv.swap i j).injective h
  · intro b hb
    obtain ⟨z,rfl⟩ := (Equiv.swap i j).surjective b
    exact ⟨z,mem_erase.mpr ⟨fun h => (mem_erase.mp hb).1 (congrArg _ h),mem_univ _⟩,rfl⟩
  · exact fun _ _ => rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem reward_sym : Symmetric (reward A R) := by
  intro i j x
  have he : gain (flipAt i j x) = gain x := by
    apply le_antisymm
    · obtain ⟨a,ha⟩ := hit x
      obtain ⟨b,rfl⟩ := (Equiv.swap i j).surjective a
      rw [← ha,← missing_flip]
      exact gain_le _ _
    · obtain ⟨a,ha⟩ := hit (flipAt i j x)
      rw [← ha,missing_flip]
      exact gain_le _ _
  exact congrArg Nat.cast he

omit [Fintype A] [Nonempty A] in
theorem isolate (s : Finset A) (i j : A) (hij : i ≠ j) (x : Counts A) :
    (∏ a ∈ s, x a) =
      (if i ∈ s then x i else 1) * (if j ∈ s then x j else 1) *
        ∏ a ∈ (s.erase i).erase j, x a := by
  rw [mul_assoc]
  have h : (if j ∈ s then x j else 1) * ∏ a ∈ (s.erase i).erase j, x a =
            ∏ a ∈ s.erase i, x a := by
    by_cases hj : j ∈ s
    · rw [if_pos hj,mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm,hj⟩)]
    · rw [if_neg hj,one_mul,erase_eq_of_not_mem (fun hh => hj (mem_erase.mp hh).2)]
  rw [h]
  by_cases hi : i ∈ s
  · rw [if_pos hi,mul_prod_erase _ _ hi]
  · rw [if_neg hi,one_mul,erase_eq_of_not_mem hi]

omit [Fintype A] [Nonempty A] in
theorem double_prod (s : Finset A) (i j a b : A) (hij : i ≠ j)
    (ha : a = i ∨ a = j) (hb : b = i ∨ b = j) (x : Counts A) :
    (∏ k ∈ s, bump (bump x a) b k) =
      (if i ∈ s then bump (bump x a) b i else 1) *
      (if j ∈ s then bump (bump x a) b j else 1) *
        ∏ k ∈ (s.erase i).erase j, x k := by
  rw [isolate s i j hij]
  congr 1
  apply prod_congr rfl
  intro k hk
  simp only [mem_erase] at hk
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [bump,hk.1,hk.2.1]

omit [Fintype A] [Nonempty A] in
theorem prod_curve (s : Finset A) (i j : A) (hij : i ≠ j) (x : Counts A) :
    (∏ a ∈ s, bump (bump x i) i a) + (∏ a ∈ s, bump (bump x j) j a) ≤
    2 * ∏ a ∈ s, bump (bump x i) j a := by
  rw [double_prod _ _ _ i i hij (.inl rfl) (.inl rfl),
      double_prod _ _ _ j j hij (.inr rfl) (.inr rfl),
      double_prod _ _ _ i j hij (.inl rfl) (.inr rfl),
      ← add_mul,← mul_assoc]
  apply Nat.mul_le_mul_right
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [bump,hij,hij.symm,hi,hj] <;> nlinarith

theorem gain_curve (x : Counts A) (i j : A) (hij : i ≠ j) :
    gain (bump (bump x i) i) + gain (bump (bump x j) j) ≤ 2*gain (bump (bump x i) j) := by
  obtain ⟨a,ha⟩ := hit (bump (bump x i) j)
  rw [← ha]
  exact (Nat.add_le_add (gain_le _ a) (gain_le _ a)).trans (prod_curve _ _ _ hij x)

theorem reward_concave : PairConcave (reward A R) := by
  intro i j x hij
  rw [bend,sub_nonpos]
  unfold reward
  exact_mod_cast gain_curve x i j hij

theorem missing_zero {x : Counts A} {i j : A} (hij : i ≠ j) (h : x j = 0) : gain x = 0 := by
  have he : missing x i = 0 := prod_eq_zero (mem_erase.mpr ⟨hij.symm,mem_univ _⟩) h
  exact Nat.eq_zero_of_le_zero ((gain_le x i).trans he.le)

theorem reward_strict : CoverBend (reward A R) := by
  intro i j hij
  let x := mark (others i j)
  have hi : gain (bump (bump x i) i) = 0 := missing_zero hij (by
    simp [bump,x,mark,others,hij.symm])
  have hj : gain (bump (bump x j) j) = 0 := missing_zero hij.symm (by
    simp [bump,x,mark,others,hij])
  have hx : bump (bump x i) j = fun _ => 1 := by
    funext a
    by_cases ha : a = i
    · subst a; simp [x,mark,others,bump,hij]
    by_cases hb : a = j
    · subst a; simp [x,mark,others,bump,hij.symm]
    simp [x,mark,others,bump,ha,hb]
  obtain ⟨a,ha⟩ := hit (bump (bump x i) j)
  change bend _ i j x < 0
  unfold bend reward
  rw [hi,hj,← ha,hx]
  simp [missing]

end Draws
