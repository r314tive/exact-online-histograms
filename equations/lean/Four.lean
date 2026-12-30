import Kernel
import ThreeRows

set_option autoImplicit false
noncomputable section
namespace CubicGrid

theorem threeHaveExtra {f g h : Test}
    (cf : Cubic f) (cg : Cubic g) (ch : Cubic h)
    (vf : Vanishes f) (vg : Vanishes g) (vh : Vanishes h) :
    ∃ x y z : ℝ, InBox x y z ∧ ¬Node x y z ∧ f x y z = 0 ∧ g x y z = 0 ∧ h x y z = 0 := by
  obtain ⟨a,b,c,d,rfl⟩ := cubicKernel cf vf
  obtain ⟨e,k,l,m,rfl⟩ := cubicKernel cg vg
  obtain ⟨p,q,r,t,rfl⟩ := cubicKernel ch vh
  obtain ⟨u,v,w,o,ne,A,B,C⟩ := nullThree a b c d e k l m p q r t
  obtain ⟨x,y,z,s,box,ns,X,Y,Z,V⟩ := meetsAll u v w o ne
  refine ⟨x,y,z,box,?_,?_⟩
  · intro j
    obtain ⟨hx,hy,hz,hH⟩ := (vertexIff _ _ _).mp j
    rw [X] at hx
    rw [Y] at hy
    rw [Z] at hz
    rw [V] at hH
    exact ne ⟨(mul_eq_zero.mp hx).resolve_left ns,(mul_eq_zero.mp hy).resolve_left ns,
      (mul_eq_zero.mp hz).resolve_left ns,(mul_eq_zero.mp hH).resolve_left ns⟩
  · unfold Mix
    rw [X,Y,Z,V]
    refine ⟨?_,?_,?_⟩
    · linear_combination s*A
    · linear_combination s*B
    · linear_combination s*C

abbrev Domain := ℝ → ℝ → ℝ → Prop

def Defines (Ω Z : Domain) (fs : List Test) : Prop :=
  (∀ f ∈ fs, Cubic f) ∧ ∀ x y z, Ω x y z → (Z x y z ↔ ∀ f ∈ fs, f x y z = 0)

def Attains (Ω Z : Domain) (n : ℕ) : Prop :=
  ∃ fs : List Test, fs.length = n ∧ Defines Ω Z fs

def FourRequired (Ω Z : Domain) : Prop :=
  Attains Ω Z 4 ∧ ∀ n : ℕ, Attains Ω Z n → 4 ≤ n

theorem zeroCubic : Cubic (fun _ _ _ => 0) := by
  have E : Mix 0 0 0 0 = (fun _ _ _ => 0) := by funext x y z;simp [Mix]
  rw [← E]
  exact mixCubic _ _ _ _

theorem pad {Ω Z : Domain} {fs : List Test} (defn : Defines Ω Z fs)
    (n : fs.length < 4) : ∃ f g h : Test, Defines Ω Z [f,g,h] := by
  let O : Test := fun _ _ _ => 0
  have cz : Cubic O := zeroCubic
  cases fs with
  | nil =>
    refine ⟨O,O,O,?_⟩
    simpa [Defines,cz,show ∀ x y z, O x y z = 0 from fun _ _ _ => rfl] using defn
  | cons f fs =>
    cases fs with
    | nil =>
      refine ⟨f,O,O,?_⟩
      simpa [Defines,cz,show ∀ x y z, O x y z = 0 from fun _ _ _ => rfl] using defn
    | cons g fs =>
      cases fs with
      | nil =>
        refine ⟨f,g,O,?_⟩
        simpa [Defines,cz,show ∀ x y z, O x y z = 0 from fun _ _ _ => rfl] using defn
      | cons h fs =>
        cases fs with
        | nil => exact ⟨f,g,h,defn⟩
        | cons i fs => simp at n; omega

def four : List Test :=
  [Mix 1 0 0 0, Mix 0 1 0 0, Mix 0 0 1 0, Mix 0 0 0 1]

theorem fourWork (Ω : Domain) : Defines Ω Node four := by
  constructor
  · simp [four,mixCubic]
  · intro x y z _
    rw [vertexIff]
    simp [four,Mix]

theorem boxBound {Ω : Domain} (hΩ : ∀ x y z, InBox x y z → Ω x y z) : FourRequired Ω Node := by
  refine ⟨⟨four,rfl,fourWork Ω⟩,?_⟩
  rintro n ⟨fs,rfl,H⟩
  apply le_of_not_gt
  intro small
  obtain ⟨f,g,h,C,D⟩ := pad H small
  simp at C D
  have V (x y z : ℝ) (N : Node x y z) := (D x y z (hΩ x y z (atVertex N).1)).mp N
  obtain ⟨x,y,z,box,out,w⟩ := threeHaveExtra C.1 C.2.1 C.2.2
    (fun x y z N => (V x y z N).1)
    (fun x y z N => (V x y z N).2.1)
    (fun x y z N => (V x y z N).2.2)
  exact out ((D x y z (hΩ x y z box)).mpr w)

end CubicGrid
