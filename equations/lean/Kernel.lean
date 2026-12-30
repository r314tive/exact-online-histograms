import Vertices

set_option autoImplicit false
noncomputable section
namespace CubicGrid

abbrev Test := ℝ → ℝ → ℝ → ℝ

/-- All 20 ordinary monomials of total degree at most three in three variables. -/
def Cubic (f : Test) : Prop :=
  ∃ A X Y Z XX YY ZZ XXX YYY ZZZ XY XXY XYY YZ YYZ YZZ ZX ZZX ZXX XYZ : ℝ,
    ∀ x y z, f x y z =
      A + X*x + Y*y + Z*z + XX*x*x + YY*y*y + ZZ*z*z +
      XXX*x*x*x + YYY*y*y*y + ZZZ*z*z*z + XY*x*y + XXY*x*x*y + XYY*x*y*y +
      YZ*y*z + YYZ*y*y*z + YZZ*y*z*z + ZX*z*x + ZZX*z*z*x + ZXX*z*x*x + XYZ*x*y*z

def Vanishes (f : Test) : Prop := ∀ x y z, Node x y z → f x y z = 0

def Mix (a b c d : ℝ) : Test :=
  fun x y z => a*G x + b*G y + c*G z + d*H x y z

theorem mixCubic (a b c d : ℝ) : Cubic (Mix a b c d) := by
  refine ⟨0,-a,-b,-c,0,0,0,a,b,c,d,0,d,d,0,d,d,0,d,2*d,?_⟩
  intro x y z
  unfold Mix G H
  ring

set_option maxHeartbeats 6000000 in
theorem cubicKernel {f : Test} (hf : Cubic f) (hv : Vanishes f) :
    ∃ a b c d : ℝ, f = Mix a b c d := by
  obtain ⟨A,X,Y,Z,XX,YY,ZZ,XXX,YYY,ZZZ,XY,XXY,XYY,YZ,YYZ,YZZ,ZX,ZZX,ZXX,XYZ,P⟩ := hf
  have E (x y z : ℝ) (n : Node x y z) :
      A + X*x + Y*y + Z*z + XX*x*x + YY*y*y + ZZ*z*z +
      XXX*x*x*x + YYY*y*y*y + ZZZ*z*z*z + XY*x*y + XXY*x*x*y + XYY*x*y*y +
      YZ*y*z + YYZ*y*y*z + YZZ*y*z*z + ZX*z*x + ZZX*z*z*x + ZXX*z*x*x + XYZ*x*y*z = 0 :=
    (P x y z).symm.trans (hv x y z n)
  have e0 := E 0 0 0 (by norm_num [Node,vertices])
  have e1 := E (-1) 0 0 (by norm_num [Node,vertices])
  have e2 := E 1 0 0 (by norm_num [Node,vertices])
  have e3 := E 0 (-1) 0 (by norm_num [Node,vertices])
  have e4 := E 0 1 0 (by norm_num [Node,vertices])
  have e5 := E 0 0 (-1) (by norm_num [Node,vertices])
  have e6 := E 0 0 1 (by norm_num [Node,vertices])
  have e7 := E (-1) (-1) 0 (by norm_num [Node,vertices])
  have e8 := E 1 (-1) 0 (by norm_num [Node,vertices])
  have e9 := E 0 (-1) (-1) (by norm_num [Node,vertices])
  have e10 := E 0 1 (-1) (by norm_num [Node,vertices])
  have e11 := E (-1) 0 (-1) (by norm_num [Node,vertices])
  have e12 := E (-1) 0 1 (by norm_num [Node,vertices])
  have e13 := E 1 (-1) (-1) (by norm_num [Node,vertices])
  have e14 := E (-1) 1 (-1) (by norm_num [Node,vertices])
  have e15 := E (-1) (-1) 1 (by norm_num [Node,vertices])
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
  have h0 : A = 0 := e0
  have hX : X = -XXX := by linarith only [e0,e1,e2]
  have hXX : XX = 0 := by linarith only [e0,e1,e2]
  have hY : Y = -YYY := by linarith only [e0,e3,e4]
  have hYY : YY = 0 := by linarith only [e0,e3,e4]
  have hZ : Z = -ZZZ := by linarith only [e0,e5,e6]
  have hZZ : ZZ = 0 := by linarith only [e0,e5,e6]
  have hXXY : XXY = 0 := by
    linarith only [h0,hX,hXX,hY,hYY,e7,e8]
  have hXYY : XYY = XY := by
    linarith only [h0,hX,hXX,hY,hYY,e7,e8]
  have hYYZ : YYZ = 0 := by
    linarith only [h0,hY,hYY,hZ,hZZ,e9,e10]
  have hYZZ : YZZ = YZ := by
    linarith only [h0,hY,hYY,hZ,hZZ,e9,e10]
  have hZZX : ZZX = 0 := by
    linarith only [h0,hZ,hZZ,hX,hXX,e11,e12]
  have hZXX : ZXX = ZX := by
    linarith only [h0,hZ,hZZ,hX,hXX,e11,e12]
  rw [h0,hX,hY,hZ,hXX,hYY,hZZ,hXXY,hXYY,hYYZ,hYZZ,hZZX,hZXX] at e13 e14 e15
  have hXYZ : XYZ = 2*XY := by linarith only [e14]
  have hYZ : YZ = XY := by linarith only [e15,hXYZ]
  have hZX : ZX = XY := by linarith only [e13,hXYZ]
  refine ⟨XXX,YYY,ZZZ,XY,?_⟩
  funext x y z
  rw [P,h0,hX,hY,hZ,hXX,hYY,hZZ,hXXY,hXYY,hYYZ,hYZZ,hZZX,hZXX,hXYZ,hYZ,hZX]
  unfold Mix G H
  ring

end CubicGrid
