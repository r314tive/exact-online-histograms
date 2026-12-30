import Four

set_option autoImplicit false
noncomputable section
namespace CubicGrid

set_option maxHeartbeats 2200000 in
theorem Cubic.add {f g : Test} (hf : Cubic f) (hg : Cubic g) :
    Cubic (fun x y z => f x y z + g x y z) := by
  obtain ⟨pA,pX,pY,pZ,pXX,pYY,pZZ,pXXX,pYYY,pZZZ,pXY,pXXY,pXYY,pYZ,pYYZ,pYZZ,pZX,pZZX,pZXX,pXYZ,P⟩ := hf
  obtain ⟨qA,qX,qY,qZ,qXX,qYY,qZZ,qXXX,qYYY,qZZZ,qXY,qXXY,qXYY,qYZ,qYYZ,qYZZ,qZX,qZZX,qZXX,qXYZ,Q⟩ := hg
  refine ⟨pA+qA,pX+qX,pY+qY,pZ+qZ,pXX+qXX,
    pYY+qYY,pZZ+qZZ,pXXX+qXXX,pYYY+qYYY,pZZZ+qZZZ,
    pXY+qXY,pXXY+qXXY,pXYY+qXYY,pYZ+qYZ,pYYZ+qYYZ,
    pYZZ+qYZZ,pZX+qZX,pZZX+qZZX,pZXX+qZXX,pXYZ+qXYZ,?_⟩
  intro x y z
  simp only [P,Q]
  ring

theorem smallNat (i : ℕ) (h : i ≤ 3) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

set_option maxHeartbeats 3200000 in
theorem smallTriples (i j k : ℕ) (h : i+j+k ≤ 3) :
      (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨
      (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 2 ∧ k = 0) ∨
      (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 3 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 3 ∧ k = 0) ∨
      (i = 0 ∧ j = 0 ∧ k = 3) ∨ (i = 1 ∧ j = 1 ∧ k = 0) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨
      (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 1 ∧ k = 1) := by
  rcases smallNat i (by omega) with rfl|rfl|rfl|rfl <;>
    rcases smallNat j (by omega) with rfl|rfl|rfl|rfl <;>
    rcases smallNat k (by omega) with rfl|rfl|rfl|rfl <;> norm_num at h ⊢

set_option maxHeartbeats 6000000 in
theorem singleCubic (a : ℝ) (i j k : ℕ) (h : i+j+k ≤ 3) :
    Cubic (fun x y z => a*x^i*y^j*z^k) := by
  rcases smallTriples i j k h with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · refine ⟨a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,a,0,0,0,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,a,0,0,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,a,0,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,a,0,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,a,0,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,0,a,0,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,0,0,a,0,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,a,0,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,a,0,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,a,0,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,a,0,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,a,0,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,a,0,?_⟩
    intro x y z
    ring
  · refine ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,a,?_⟩
    intro x y z
    ring

end CubicGrid
