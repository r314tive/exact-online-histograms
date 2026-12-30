import Kernel

set_option autoImplicit false
noncomputable section
namespace CubicGrid

def chart (u v : ℝ) (f : Test) : Test :=
  fun x y z => f (u*x+v) (u*y+v) (u*z+v)

set_option maxHeartbeats 6000000 in
theorem changeCubic {f : Test} (hf : Cubic f) (u v : ℝ) : Cubic (chart u v f) := by
  obtain ⟨A,X,Y,Z,XX,YY,ZZ,XXX,YYY,ZZZ,XY,XXY,XYY,YZ,YYZ,YZZ,ZX,ZZX,ZXX,XYZ,P⟩ := hf
  refine ⟨(A+X*v+Y*v+Z*v+XX*v*v+YY*v*v+ZZ*v*v+XXX*v*v*v+YYY*v*v*v+ZZZ*v*v*v+XY*v*v+XXY*v*v*v+XYY*v*v*v+YZ*v*v+YYZ*v*v*v+YZZ*v*v*v+ZX*v*v+ZZX*v*v*v+ZXX*v*v*v+XYZ*v*v*v),
    u*(X+2*XX*v+3*XXX*v*v+XY*v+2*XXY*v*v+XYY*v*v+ZX*v+ZZX*v*v+2*ZXX*v*v+XYZ*v*v),
    u*(Y+2*YY*v+3*YYY*v*v+XY*v+XXY*v*v+2*XYY*v*v+YZ*v+2*YYZ*v*v+YZZ*v*v+XYZ*v*v),
    u*(Z+2*ZZ*v+3*ZZZ*v*v+YZ*v+YYZ*v*v+2*YZZ*v*v+ZX*v+2*ZZX*v*v+ZXX*v*v+XYZ*v*v),
    u*u*(XX+3*XXX*v+XXY*v+ZXX*v),
    u*u*(YY+3*YYY*v+XYY*v+YYZ*v),
    u*u*(ZZ+3*ZZZ*v+YZZ*v+ZZX*v),
    u*u*u*XXX,
    u*u*u*YYY,
    u*u*u*ZZZ,
    u*u*(XY+2*XXY*v+2*XYY*v+XYZ*v),
    u*u*u*XXY,
    u*u*u*XYY,
    u*u*(YZ+2*YYZ*v+2*YZZ*v+XYZ*v),
    u*u*u*YYZ,
    u*u*u*YZZ,
    u*u*(ZX+2*ZZX*v+2*ZXX*v+XYZ*v),
    u*u*u*ZZX,
    u*u*u*ZXX,
    u*u*u*XYZ,?_⟩
  intro x y z
  unfold chart
  rw [P]
  ring

end CubicGrid
