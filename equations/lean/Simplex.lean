import Four
import Rescale

set_option autoImplicit false
noncomputable section
namespace CubicGrid

/-- Barycentric coordinates x,y,z and the implicit fourth coordinate 1-x-y-z. -/
def Delta : Domain := fun x y z => 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ 1

def Interior : Domain := fun x y z => 0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z < 1

def down (x : ℝ) : ℝ := (1/16)*x+3/16
def up (x : ℝ) : ℝ := 16*x+(-3)
def injectPoint (p : ℝ × ℝ × ℝ) := (down p.1,down p.2.1,down p.2.2)
def recoverPoint (p : ℝ × ℝ × ℝ) := (up p.1,up p.2.1,up p.2.2)

def population := vertices.map injectPoint
def Special : Domain := fun x y z => (x,y,z) ∈ population

theorem upDown (x : ℝ) : up (down x) = x := by unfold up down;ring
theorem downUp (x : ℝ) : down (up x) = x := by unfold up down;ring

theorem recover : Function.LeftInverse recoverPoint injectPoint := by
  rintro ⟨x,y,z⟩
  simp [recoverPoint,injectPoint,upDown]

theorem specialIff (x y z : ℝ) : Special x y z ↔ Node (up x) (up y) (up z) := by
  change (x,y,z) ∈ vertices.map injectPoint ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a,b,c⟩,n,h⟩
    change (down a,down b,down c) = (x,y,z) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rw [upDown,upDown,upDown]
    exact n
  · intro n
    exact ⟨(up x,up y,up z),n,by simp [injectPoint,downUp]⟩

theorem boxInside {x y z : ℝ} (h : InBox x y z) : Interior (down x) (down y) (down z) := by
  obtain ⟨hx,hy,hz⟩ := h
  rw [abs_le] at hx hy hz
  unfold Interior down
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem inside {x y z : ℝ} (h : Special x y z) : Interior x y z := by
  have K := boxInside (atVertex ((specialIff x y z).mp h)).1
  rwa [downUp,downUp,downUp] at K

theorem pullback {Ω Z Ω' Z' : Domain} {u v : ℝ} {fs : List Test}
    (h : Defines Ω Z fs)
    (dom : ∀ x y z, Ω' x y z → Ω (u*x+v) (u*y+v) (u*z+v))
    (nodes : ∀ x y z, Z' x y z ↔ Z (u*x+v) (u*y+v) (u*z+v)) :
    Defines Ω' Z' (fs.map (chart u v)) := by
  constructor
  · intro f m
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
    exact changeCubic (h.1 g mg) _ _
  · intro x y z d
    rw [nodes,h.2 _ _ _ (dom _ _ _ d)]
    constructor
    · intro a f m
      obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
      exact a g mg
    · intro a g m
      exact a (chart u v g) (List.mem_map.mpr ⟨g,m,rfl⟩)

theorem simplexUpper : Attains Delta Special 4 := by
  refine ⟨four.map (chart 16 (-3)),rfl,?_⟩
  exact pullback (fourWork (fun _ _ _ => True)) (fun _ _ _ _ => trivial) specialIff

theorem simplexLower (n : ℕ) (h : Attains Delta Special n) : 4 ≤ n := by
  obtain ⟨fs,k,H⟩ := h
  have dom (x y z : ℝ) (b : InBox x y z) : Delta (down x) (down y) (down z) := by
    obtain ⟨i,j,s,t⟩ := boxInside b
    exact ⟨i.le,j.le,s.le,t.le⟩
  have nodes (x y z : ℝ) : Node x y z ↔ Special (down x) (down y) (down z) := by
    rw [specialIff,upDown,upDown,upDown]
  apply (boxBound (Ω := InBox) (fun _ _ _ h => h)).2 n
  exact ⟨fs.map (chart (1/16) (3/16)),by rw [List.length_map,k],pullback H dom nodes⟩

/-- Sixteen distinct interior points need exactly four real equations
    in the ordinary full space of polynomials of total degree at most three. -/
theorem simplexSixteen :
    population.length = 16 ∧ population.Nodup ∧
    (∀ x y z, Special x y z → Interior x y z) ∧ FourRequired Delta Special :=
  ⟨rfl,distinctVertices.map injectPoint (fun _ _ n h => n (recover.injective h)),
   fun _ _ _ h => inside h,simplexUpper,simplexLower⟩

#print axioms simplexSixteen

end CubicGrid
