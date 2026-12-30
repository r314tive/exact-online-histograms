import Monomials
import Interior
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

set_option autoImplicit false
noncomputable section
namespace CubicGrid

open MvPolynomial
abbrev Poly := MvPolynomial (Fin 3) ℝ

def coord (x y z : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then x else if i = 1 then y else z

def value (P : Poly) : Test := fun x y z => eval (coord x y z) P

theorem finiteCubic {ι : Type*} (s : Finset ι) (f : ι → Test)
    (h : ∀ i ∈ s, Cubic (f i)) : Cubic (fun x y z => ∑ i ∈ s, f i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zeroCubic
  | @insert a s ha ih =>
    have H := h a (Finset.mem_insert_self _ _)
    have K := ih (fun i w => h i (Finset.mem_insert_of_mem w))
    simp only [Finset.sum_insert ha]
    exact H.add K

theorem degreeToCubic (P : Poly) (h : P.totalDegree ≤ 3) : Cubic (value P) := by
  classical
  have U : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  unfold value
  simp only [eval_eq']
  apply finiteCubic P.support (fun d x y z =>
    P.coeff d * ∏ i : Fin 3, coord x y z i ^ d i)
  intro d hd
  have D := (le_totalDegree hd).trans h
  rw [Finsupp.sum_fintype] at D
  · have B : d 0 + d 1 + d 2 ≤ 3 := by
      simpa [U,add_assoc] using D
    simpa [U,coord,mul_assoc] using singleCubic (P.coeff d) (d 0) (d 1) (d 2) B
  · intro i
    rfl

def Expressible (n : ℕ) (f : Test) : Prop :=
  ∃ P : Poly, P.totalDegree ≤ n ∧ value P = f

theorem Expressible.add {m n : ℕ} {f g : Test} (hf : Expressible m f) (hg : Expressible n g) :
    Expressible (max m n) (fun x y z => f x y z + g x y z) := by
  obtain ⟨P,hP,rfl⟩ := hf
  obtain ⟨Q,hQ,rfl⟩ := hg
  exact ⟨P+Q,(totalDegree_add P Q).trans (max_le_max hP hQ),by funext x y z;simp [value]⟩

theorem Expressible.mul {m n : ℕ} {f g : Test} (hf : Expressible m f) (hg : Expressible n g) :
    Expressible (m+n) (fun x y z => f x y z * g x y z) := by
  obtain ⟨P,hP,rfl⟩ := hf
  obtain ⟨Q,hQ,rfl⟩ := hg
  exact ⟨P*Q,(totalDegree_mul P Q).trans (Nat.add_le_add hP hQ),by funext x y z;simp [value]⟩

theorem expressConst (a : ℝ) : Expressible 0 (fun _ _ _ => a) :=
  ⟨C a,by simp,by funext x y z;simp [value]⟩

theorem expressX : Expressible 1 (fun x _ _ => x) :=
  ⟨X 0,by simp,by funext x y z;simp [value,coord]⟩

theorem expressY : Expressible 1 (fun _ y _ => y) :=
  ⟨X 1,by simp,by funext x y z;simp [value,coord]⟩

theorem expressZ : Expressible 1 (fun _ _ z => z) :=
  ⟨X 2,by simp,by funext x y z;simp [value,coord]⟩

set_option maxHeartbeats 2600000 in
theorem cubicToDegree {f : Test} (hf : Cubic f) : Expressible 3 f := by
  obtain ⟨rA,rX,rY,rZ,rXX,rYY,rZZ,rXXX,rYYY,rZZZ,rXY,rXXY,rXYY,rYZ,rYYZ,rYZZ,rZX,rZZX,rZXX,rXYZ,P⟩ := hf
  have e : f = (fun x y z =>
      rA + rX*x + rY*y + rZ*z + rXX*x*x + rYY*y*y + rZZ*z*z +
      rXXX*x*x*x + rYYY*y*y*y + rZZZ*z*z*z + rXY*x*y + rXXY*x*x*y + rXYY*x*y*y +
      rYZ*y*z + rYYZ*y*y*z + rYZZ*y*z*z + rZX*z*x + rZZX*z*z*x + rZXX*z*x*x + rXYZ*x*y*z) := funext (fun x => funext (fun y => funext (P x y)))
  rw [e]
  exact ((((((((((((((((((((expressConst rA).add
    ((expressConst rX).mul expressX)).add
    ((expressConst rY).mul expressY)).add
    ((expressConst rZ).mul expressZ)).add
    (((expressConst rXX).mul expressX).mul expressX)).add
    (((expressConst rYY).mul expressY).mul expressY)).add
    (((expressConst rZZ).mul expressZ).mul expressZ)).add
    ((((expressConst rXXX).mul expressX).mul expressX).mul expressX)).add
    ((((expressConst rYYY).mul expressY).mul expressY).mul expressY)).add
    ((((expressConst rZZZ).mul expressZ).mul expressZ).mul expressZ)).add
    (((expressConst rXY).mul expressX).mul expressY)).add
    ((((expressConst rXXY).mul expressX).mul expressX).mul expressY)).add
    ((((expressConst rXYY).mul expressX).mul expressY).mul expressY)).add
    (((expressConst rYZ).mul expressY).mul expressZ)).add
    ((((expressConst rYYZ).mul expressY).mul expressY).mul expressZ)).add
    ((((expressConst rYZZ).mul expressY).mul expressZ).mul expressZ)).add
    (((expressConst rZX).mul expressZ).mul expressX)).add
    ((((expressConst rZZX).mul expressZ).mul expressZ).mul expressX)).add
    ((((expressConst rZXX).mul expressZ).mul expressX).mul expressX)).add
    ((((expressConst rXYZ).mul expressX).mul expressY).mul expressZ))

theorem agrees (f : Test) : Cubic f ↔ ∃ P : Poly, P.totalDegree ≤ 3 ∧ value P = f := by
  constructor
  · exact cubicToDegree
  · rintro ⟨P,H,rfl⟩
    exact degreeToCubic P H

end CubicGrid
