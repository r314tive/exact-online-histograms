import LawPaths

/-! Relabelling the discovery set and the repetition counts together. -/
namespace Draws.Conditioned
open Finset Path
variable {A : Type} [DecidableEq A] [Fintype A] {s : Finset A} {x : Counts A}
  {i j : A} {f : Prize A} (b : Grade A)

def turn (i j : A) (s : Finset A) := s.image (Equiv.swap i j)

omit [Fintype A] in
theorem turn_mem (i j a : A) (s : Finset A) :
    a ∈ turn i j s ↔ Equiv.swap i j a ∈ s := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rwa [Equiv.swap_apply_self]
  · intro h
    exact mem_image.mpr ⟨_,h,Equiv.swap_apply_self _ _ _⟩

omit [Fintype A] in
theorem turn_size (i j : A) (s : Finset A) : (turn i j s).card = s.card :=
  card_image_of_injective _ (Equiv.swap i j).injective

omit [Fintype A] in
theorem turn_unmoved (h : i ∈ s ↔ j ∈ s) : turn i j s = s := by
  ext a
  rw [turn_mem]
  by_cases hi : a=i
  · subst a; rw [Equiv.swap_apply_left]; exact h.symm
  by_cases hj : a=j
  · subst a; rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem turn_full (i j : A) (s : Finset A) : turn i j s = univ ↔ s=univ := by
  constructor
  · intro h
    apply eq_univ_of_card
    rw [← turn_size i j s,h,card_univ]
  · rintro rfl; exact turn_unmoved (by simp)

theorem turn_out (i j : A) (s : Finset A) : (turn i j s)ᶜ = turn i j sᶜ := by
  ext
  simp only [turn_mem,mem_compl]

omit [Fintype A] in
theorem turn_extra (i j a : A) (s : Finset A) :
    insert (Equiv.swap i j a) (turn i j s) = turn i j (insert a s) := by
  rw [turn,turn,image_insert]

omit [Fintype A] in
theorem center_turn (i j : A) (s : Finset A) (g : A → ℚ) :
    center (turn i j s) g = center s (fun a => g (Equiv.swap i j a)) := by
  rw [center,center,turn_size,turn,sum_image]
  exact (Equiv.swap i j).injective.injOn

theorem update_turn (i j : A) (k : ℕ) (s : Finset A) (x : Counts A) (t : ℚ) :
    update b k (turn i j s) (flipAt i j x) t = update b k s x t := by
  have he : fill (flipAt i j x) = flipAt i j (fill x) := rfl
  simp only [update,turn_full,he,b.invariant]

theorem sym_value (hf : Sym f) (i j : A) (k : ℕ) (s : Finset A) (x : Counts A) (t : ℚ) :
    value b f k (turn i j s) (flipAt i j x) t = value b f k s x t := by
  induction k generalizing s x t with
  | zero =>
    rw [value,value,update_turn]
    exact hf i j (fill x) _
  | succ k ih =>
    rw [value,value,turn_size]
    congr 1
    · simp only [repeats,update_turn,center_turn,← swap_bump,ih]
    · simp only [opens,turn_out,center_turn,turn_extra,ih]

theorem sym_tie (hf : Sym f) (hi : i ∈ s) (hj : j ∈ s)
    (hx : x i = x j) (k : ℕ) (t : ℚ) :
    value b f k s (bump x i) t = value b f k s (bump x j) t := by
  have he := sym_value b hf i j k s (bump x i) t
  rw [turn_unmoved (iff_of_true hi hj),swap_bump,flip_equal hx,Equiv.swap_apply_left] at he
  exact he.symm

theorem sym_new (hf : Sym f) (hx : valid s x) (hi : i ∉ s) (hj : j ∉ s) (k : ℕ) (t : ℚ) :
    value b f k (insert i s) x t = value b f k (insert j s) x t := by
  have he := sym_value b hf i j k (insert i s) x t
  rw [← turn_extra,turn_unmoved (iff_of_false hi hj),Equiv.swap_apply_left,
    flip_equal ((hx i hi).trans (hx j hj).symm)] at he
  exact he.symm

theorem opens_eq (hf : Sym f) (hx : valid s x) (hi : i ∉ s) (k : ℕ) (t : ℚ) :
    opens (value b f k) s x t = value b f k (insert i s) x t :=
  center_eq ⟨i,mem_compl.mpr hi⟩
    (fun _ hj => sym_new b hf hx (mem_compl.mp hj) hi k t)

end Draws.Conditioned
