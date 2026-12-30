import Simplex

set_option autoImplicit false
noncomputable section
namespace CubicGrid

theorem generalLower (Ω : Domain)
    (dom : ∀ x y z, InBox x y z → Ω (down x) (down y) (down z)) :
    FourRequired Ω Special := by
  constructor
  · exact ⟨four.map (chart 16 (-3)),rfl,
      pullback (fourWork (fun _ _ _ => True)) (fun _ _ _ _ => trivial) specialIff⟩
  rintro n ⟨fs,k,H⟩
  have nodes (x y z : ℝ) : Node x y z ↔ Special (down x) (down y) (down z) := by
    rw [specialIff,upDown,upDown,upDown]
  apply (boxBound (Ω := InBox) (fun _ _ _ h => h)).2 n
  exact ⟨fs.map (chart (1/16) (3/16)),by rw [List.length_map,k],pullback H dom nodes⟩

theorem interiorBound : FourRequired Interior Special :=
  generalLower _ (fun _ _ _ => boxInside)

theorem insideExtra {f g h : Test}
    (cf : Cubic f) (cg : Cubic g) (ch : Cubic h)
    (V : ∀ x y z, Special x y z → f x y z = 0 ∧ g x y z = 0 ∧ h x y z = 0) :
    ∃ x y z : ℝ, Interior x y z ∧ ¬Special x y z ∧
      f x y z = 0 ∧ g x y z = 0 ∧ h x y z = 0 := by
  have I (x y z : ℝ) : Special (down x) (down y) (down z) ↔ Node x y z := by
    rw [specialIff,upDown,upDown,upDown]
  have W (x y z : ℝ) (N : Node x y z) := V _ _ _ ((I x y z).mpr N)
  obtain ⟨x,y,z,box,out,w⟩ := threeHaveExtra
    (changeCubic cf (1/16) (3/16)) (changeCubic cg (1/16) (3/16)) (changeCubic ch (1/16) (3/16))
    (fun x y z N => (W x y z N).1)
    (fun x y z N => (W x y z N).2.1)
    (fun x y z N => (W x y z N).2.2)
  exact ⟨down x,down y,down z,boxInside box,fun N => out ((I _ _ _).mp N),w⟩

#print axioms insideExtra

end CubicGrid
