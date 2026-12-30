import Ordinary

set_option autoImplicit false
noncomputable section
namespace CubicGrid

def Sizes (Ω : Domain) : Set ℕ :=
  {n | ∃ ps : List (MvPolynomial (Fin 3) ℝ), ps.length = n ∧
     (∀ P ∈ ps, P.totalDegree ≤ 3) ∧
     ∀ x y z : ℝ, Ω x y z →
       ((x,y,z) ∈ population ↔ ∀ P ∈ ps, MvPolynomial.eval (coord x y z) P = 0)}

theorem unpack (fs : List Test) (C : ∀ f ∈ fs, Cubic f) :
    ∃ ps : List Poly, ps.map value = fs ∧ ∀ P ∈ ps, P.totalDegree ≤ 3 := by
  induction fs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a fs ih =>
    obtain ⟨P,hP,k⟩ := cubicToDegree (C a (by simp))
    obtain ⟨ps,H,w⟩ := ih (fun f a => C f (List.mem_cons_of_mem _ a))
    refine ⟨P::ps,by rw [List.map_cons,H,k],?_⟩
    intro Q m
    rcases List.mem_cons.mp m with rfl|e
    · exact hP
    · exact w Q e

theorem sizesIff (Ω : Domain) (n : ℕ) :
    n ∈ Sizes Ω ↔ Attains Ω Special n := by
  constructor
  · rintro ⟨ps,L,D,Z⟩
    refine ⟨ps.map value,by rw [List.length_map,L],?_,?_⟩
    · intro f m
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp m
      exact degreeToCubic _ (D P hP)
    · intro x y z h
      simpa only [Special,List.forall_mem_map,value] using Z x y z h
  · rintro ⟨fs,L,C,Z⟩
    obtain ⟨ps,rfl,D⟩ := unpack fs C
    rw [List.length_map] at L
    refine ⟨ps,L,D,?_⟩
    intro x y z h
    simpa only [Special,List.forall_mem_map,value] using Z x y z h

theorem mvMinimum {Ω : Domain} (H : FourRequired Ω Special) :
    IsLeast (Sizes Ω) 4 := by
  exact ⟨(sizesIff _ _).mpr H.1,fun n h => H.2 n ((sizesIff _ _).mp h)⟩

/-- The minimum over lists of Mathlib polynomials of total degree at most
    three, both on the closed simplex and in its relative interior. -/
theorem minimumRealEquations :
    population.length = 16 ∧ population.Nodup ∧
    (∀ x y z, (x,y,z) ∈ population → Interior x y z) ∧
    IsLeast (Sizes Delta) 4 ∧ IsLeast (Sizes Interior) 4 :=
  ⟨simplexSixteen.1,simplexSixteen.2.1,simplexSixteen.2.2.1,
    mvMinimum simplexSixteen.2.2.2,mvMinimum interiorBound⟩

#print axioms minimumRealEquations

end CubicGrid
