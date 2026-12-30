import Four

set_option autoImplicit false
noncomputable section
namespace CubicGrid

/-- This extra equation has total degree four but each exponent is at most three. -/
def J (x y z : ℝ) : ℝ :=
  (1-x)*z^3 + (y^2-3*x*y)*z^2 + (y^2-1+3*x-2*x*y-3*x*y^2+2*x^2)*z - x*y*(y+1)

set_option maxHeartbeats 1400000 in
theorem fiberRoots {x y z : ℝ} (a : G x = 0) (b : G y = 0) (c : J x y z = 0) :
    G z = 0 := by
  have P : z^2+z+1 ≠ 0 := by nlinarith only [sq_nonneg (2*z+1)]
  have Q : z^2+1 ≠ 0 := by nlinarith only [sq_nonneg z]
  have nz : (2:ℝ) ≠ 0 := by norm_num
  have nt : (4:ℝ) ≠ 0 := by norm_num
  have nr : (-2:ℝ) ≠ 0 := by norm_num
  rw [show G z = z*(z-1)*(z+1) by unfold G;ring,mul_eq_zero,mul_eq_zero]
  rcases gRoots a with rfl|rfl|rfl <;> rcases gRoots b with rfl|rfl|rfl
  · rw [show J (-1) (-1) z = 2*z*z*(z-1) by unfold J;ring] at c
    simp only [mul_eq_zero,nz,false_or,or_self] at c
    exact Or.inl c
  · rw [show J (-1) 0 z = 2*z*(z-1)*(z+1) by unfold J;ring] at c
    simpa only [mul_eq_zero,nz,false_or] using c
  · rw [show J (-1) 1 z = 2*(z+1)*(z^2+z+1) by unfold J;ring] at c
    exact Or.inr ((mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_right P)).resolve_left nz)
  · rw [show J 0 (-1) z = z*z*(z+1) by unfold J;ring] at c
    simp only [mul_eq_zero,or_self] at c
    exact Or.imp_left Or.inl c
  · rw [show J 0 0 z = z*(z-1)*(z+1) by unfold J;ring] at c
    simpa only [mul_eq_zero] using c
  · rw [show J 0 1 z = z*z*(z+1) by unfold J;ring] at c
    simp only [mul_eq_zero,or_self] at c
    exact Or.imp_left Or.inl c
  · rw [show J 1 (-1) z = 4*z*(z+1) by unfold J;ring] at c
    simp only [mul_eq_zero,nt,false_or] at c
    exact Or.imp_left Or.inl c
  · rw [show J 1 0 z = 4*z by unfold J;ring] at c
    exact Or.inl (Or.inl ((mul_eq_zero.mp c).resolve_left nt))
  · rw [show J 1 1 z = -2*(z^2+1) by unfold J;ring] at c
    exact False.elim (mul_ne_zero nr Q c)

set_option maxHeartbeats 3500000 in
theorem quarticCompression (x y z : ℝ) : Node x y z ↔ G x = 0 ∧ G y = 0 ∧ J x y z = 0 := by
  rw [vertexIff]
  constructor
  · rintro ⟨a,b,c,h⟩
    refine ⟨a,b,?_⟩
    rcases gRoots a with rfl|rfl|rfl <;> rcases gRoots b with rfl|rfl|rfl <;>
      rcases gRoots c with rfl|rfl|rfl <;> norm_num [H] at h <;> norm_num [J]
  · rintro ⟨a,b,h⟩
    have c := fiberRoots a b h
    refine ⟨a,b,c,?_⟩
    rcases gRoots a with rfl|rfl|rfl <;> rcases gRoots b with rfl|rfl|rfl <;>
      rcases gRoots c with rfl|rfl|rfl <;> norm_num [J] at h <;> norm_num [H]

/-- The extra equation cannot be represented by another polynomial of total degree ≤3. -/
theorem quarticGenuine : ¬Cubic J := by
  intro h
  have E (x y z : ℝ) (N : Node x y z) := (quarticCompression _ _ _).mp N
  have X : Cubic (fun x _ _ => G x) := by
    rw [show (fun x _ _ => G x) = Mix 1 0 0 0 by funext x y z;simp [Mix]]
    exact mixCubic _ _ _ _
  have Y : Cubic (fun _ y _ => G y) := by
    rw [show (fun _ y _ => G y) = Mix 0 1 0 0 by funext x y z;simp [Mix]]
    exact mixCubic _ _ _ _
  obtain ⟨x,y,z,_,out,w⟩ := threeHaveExtra X Y h
    (fun x y z N => (E x y z N).1)
    (fun x y z N => (E x y z N).2.1)
    (fun x y z N => (E x y z N).2.2)
  exact out ((quarticCompression _ _ _).mpr w)

end CubicGrid
