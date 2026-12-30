import Fibers
import Minimum

set_option autoImplicit false
noncomputable section
namespace CubicGrid

open MvPolynomial
/-- Simultaneous bounds on total degree and each of the three individual degrees. -/
def Multi (d i j k : ℕ) (f : Test) : Prop :=
  ∃ P : Poly, P.totalDegree ≤ d ∧ P.degreeOf 0 ≤ i ∧ P.degreeOf 1 ≤ j ∧
    P.degreeOf 2 ≤ k ∧ value P = f

variable {d i j k e r s t : ℕ} {f g : Test}

theorem Multi.add (F : Multi d i j k f) (G : Multi e r s t g) :
    Multi (max d e) (max i r) (max j s) (max k t) (fun x y z => f x y z + g x y z) := by
  obtain ⟨P,a,b,c,h,rfl⟩ := F
  obtain ⟨Q,u,v,w,l,rfl⟩ := G
  exact ⟨P+Q,(totalDegree_add _ _).trans (max_le_max a u),
    (degreeOf_add_le _ _ _).trans (max_le_max b v),(degreeOf_add_le _ _ _).trans (max_le_max c w),
    (degreeOf_add_le _ _ _).trans (max_le_max h l),by funext x y z;simp [value]⟩

theorem Multi.mul (F : Multi d i j k f) (G : Multi e r s t g) :
    Multi (d+e) (i+r) (j+s) (k+t) (fun x y z => f x y z * g x y z) := by
  obtain ⟨P,a,b,c,h,rfl⟩ := F
  obtain ⟨Q,u,v,w,l,rfl⟩ := G
  exact ⟨P*Q,(totalDegree_mul _ _).trans (Nat.add_le_add a u),
    (degreeOf_mul_le _ _ _).trans (Nat.add_le_add b v),(degreeOf_mul_le _ _ _).trans (Nat.add_le_add c w),
    (degreeOf_mul_le _ _ _).trans (Nat.add_le_add h l),by funext x y z;simp [value]⟩

theorem multiConst (a : ℝ) : Multi 0 0 0 0 (fun _ _ _ => a) :=
  ⟨C a,by simp,by simp,by simp,by simp,by funext x y z;simp [value]⟩

theorem multiX : Multi 1 1 0 0 (fun x _ _ => x) := by
  refine ⟨X 0,?_,?_,?_,?_,?_⟩ <;> first | (funext x y z;simp [value,coord]) | simp [degreeOf_X]

theorem multiY : Multi 1 0 1 0 (fun _ y _ => y) := by
  refine ⟨X 1,?_,?_,?_,?_,?_⟩ <;> first | (funext x y z;simp [value,coord]) | simp [degreeOf_X]

theorem multiZ : Multi 1 0 0 1 (fun _ _ z => z) := by
  refine ⟨X 2,?_,?_,?_,?_,?_⟩ <;> first | (funext x y z;simp [value,coord]) | simp [degreeOf_X]

theorem multiShiftX : Multi 1 1 0 0 (fun x _ _ => up x) :=
  ((multiConst 16).mul multiX).add (multiConst (-3))

theorem multiShiftY : Multi 1 0 1 0 (fun _ y _ => up y) :=
  ((multiConst 16).mul multiY).add (multiConst (-3))

theorem multiShiftZ : Multi 1 0 0 1 (fun _ _ z => up z) :=
  ((multiConst 16).mul multiZ).add (multiConst (-3))

theorem multiGX : Multi 3 3 0 0 (fun x _ _ => G (up x)) := by
  simp only [G,sub_eq_add_neg,← neg_one_mul (up _)]
  exact ((multiShiftX.mul multiShiftX).mul multiShiftX).add ((multiConst (-1)).mul multiShiftX)

theorem multiGY : Multi 3 0 3 0 (fun _ y _ => G (up y)) := by
  simp only [G,sub_eq_add_neg,← neg_one_mul (up _)]
  exact ((multiShiftY.mul multiShiftY).mul multiShiftY).add ((multiConst (-1)).mul multiShiftY)

set_option maxHeartbeats 1600000 in
theorem multiJ : Multi 4 2 2 3 (fun x y z => J (up x) (up y) (up z)) := by
  have E : J = fun x y z =>
      z*z*z + (-1)*x*z*z*z + y*y*z*z + (-3)*x*y*z*z + y*y*z + (-1)*z +
      3*x*z + (-2)*x*y*z + (-3)*x*y*y*z + 2*x*x*z + (-1)*x*y*y + (-1)*x*y := by
    funext x y z
    unfold J
    ring
  rw [E]
  exact (((((((((((((multiShiftZ.mul multiShiftZ).mul multiShiftZ).add
    (((((multiConst (-1)).mul multiShiftX).mul multiShiftZ).mul multiShiftZ).mul multiShiftZ)).add
    (((multiShiftY.mul multiShiftY).mul multiShiftZ).mul multiShiftZ)).add
    (((((multiConst (-3)).mul multiShiftX).mul multiShiftY).mul multiShiftZ).mul multiShiftZ)).add
    ((multiShiftY.mul multiShiftY).mul multiShiftZ)).add
    ((multiConst (-1)).mul multiShiftZ)).add
    (((multiConst (3)).mul multiShiftX).mul multiShiftZ)).add
    ((((multiConst (-2)).mul multiShiftX).mul multiShiftY).mul multiShiftZ)).add
    (((((multiConst (-3)).mul multiShiftX).mul multiShiftY).mul multiShiftY).mul multiShiftZ)).add
    ((((multiConst (2)).mul multiShiftX).mul multiShiftX).mul multiShiftZ)).add
    ((((multiConst (-1)).mul multiShiftX).mul multiShiftY).mul multiShiftY)).add
    (((multiConst (-1)).mul multiShiftX).mul multiShiftY))

theorem threeIndividual :
    ∃ P Q R : Poly, P.totalDegree ≤ 3 ∧ Q.totalDegree ≤ 3 ∧ R.totalDegree = 4 ∧
      (∀ i : Fin 3, P.degreeOf i ≤ 3 ∧ Q.degreeOf i ≤ 3 ∧ R.degreeOf i ≤ 3) ∧
      ∀ x y z : ℝ, Special x y z ↔
        value P x y z = 0 ∧ value Q x y z = 0 ∧ value R x y z = 0 := by
  obtain ⟨P,p,p₀,p₁,p₂,u⟩ := multiGX
  obtain ⟨Q,q,q₀,q₁,q₂,v⟩ := multiGY
  obtain ⟨R,r,r₀,r₁,r₂,w⟩ := multiJ
  refine ⟨P,Q,R,p,q,?_,?_,?_⟩
  · apply le_antisymm r
    apply le_of_not_gt
    intro low
    have H := degreeToCubic R (by omega)
    rw [w] at H
    have E := changeCubic H (1/16) (3/16)
    have D (x : ℝ) : up ((1/16)*x+3/16) = x := upDown x
    apply False.elim
    apply quarticGenuine
    have N : chart (1/16) (3/16) (fun x y z => J (up x) (up y) (up z)) = J := by
      funext x y z
      simp only [chart,D]
    rwa [N] at E
  · intro i
    have j : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases j with rfl|rfl|rfl <;> omega
  · intro x y z
    rw [specialIff,quarticCompression,u,v,w]

#print axioms threeIndividual

end CubicGrid
