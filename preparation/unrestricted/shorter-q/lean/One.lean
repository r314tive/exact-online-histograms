import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
Weighted observed events for one changing pure column and a second column
restricted to the private P* branch. Averages below use three indices
different from the root and six ordered pairs. No parameter derivatives.
-/
namespace SliceCost.One
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem columnDrop (s c v w : F)
    (all : s+c=12) (outside : c ≤ 7) (identify : s=v-w) :
    5+w ≤ v := by linarith

theorem upper (t w u A : F)
    (balance : t+w ≤ u) (extra : 0 ≤ w)
    (row : u+A = 3) (centre : 2 ≤ A) : t ≤ 1 := by linarith

theorem resource (t n V h : F)
    (hn : 0 ≤ n) (hv : V ≤ 1) (hw : 0 ≤ h)
    (cap : t ≤ 1) (paid : 5+h ≤ n*V+t) :
    4 ≤ n ∧ 5 ≤ n+t := by
  have e : n*V ≤ n := by linarith [mul_le_mul_of_nonneg_left hv hn]
  constructor <;> linarith

theorem twoCoordinates (x y z a b c t L n : F)
    (cols : 5+a+b+c ≤ x+y+z+t) (self : x=a)
    (one : y-b ≤ n*L) (two : z-c ≤ n*L) :
    5 ≤ 2*n*L+t := by linarith

theorem oneEvent (x y tk ta r L : F)
    (tv : 2+tk-x-ta+y ≤ r*L) :
    2+tk-ta ≤ r*L+x-y := by linarith

theorem six (a b c x y z u v w i j k r L : F)
    (ee : a+b+c ≤ 1)
    (pa : x+y ≤ i) (pb : z+u ≤ j) (pc : v+w ≤ k)
    (ab : 2+i-(a+b+c) ≤ r*L+x-b)
    (ac : 2+i-(a+b+c) ≤ r*L+y-c)
    (ba : 2+j-(a+b+c) ≤ r*L+z-a)
    (bc : 2+j-(a+b+c) ≤ r*L+u-c)
    (ca : 2+k-(a+b+c) ≤ r*L+v-a)
    (cb : 2+k-(a+b+c) ≤ r*L+w-b) :
    8+i+j+k ≤ 6*r*L := by linarith

theorem combined (r n d i j k L : F)
    (nonnegative : 0 ≤ L) (budget : r+n ≤ d)
    (sixEvents : 8+i+j+k ≤ 6*r*L)
    (left : 5 ≤ 2*n*L+i) (middle : 5 ≤ 2*n*L+j)
    (right : 5 ≤ 2*n*L+k) :
    23 ≤ 6*d*L := by
  linarith [mul_le_mul_of_nonneg_right budget nonnegative]

theorem sharper (r n d i j k L : F)
    (nonnegative : 0 ≤ L) (budget : r+n ≤ d)
    (small : 3*d ≤ 23) (floorN : 4 ≤ n)
    (sixEvents : 8+i+j+k ≤ 6*r*L)
    (left : 5 ≤ 2*n*L+i) (middle : 5 ≤ 2*n*L+j)
    (right : 5 ≤ 2*n*L+k)
    (i0 : 5 ≤ n+i) (j0 : 5 ≤ n+j) (k0 : 5 ≤ n+k) :
    11 ≤ 6*(d-4)*L := by
  have full := combined r n d i j k L nonnegative budget sixEvents left middle right
  have half : 1 ≤ 2*L := by
    linarith [mul_le_mul_of_nonneg_right small nonnegative]
  have pay : 0 ≤ (n-4)*(2*L-1) := mul_nonneg (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_right budget nonnegative]

theorem joinAt (d : F) (join : 3*d=23) :
    (11:F)*d = 23*(d-4) := by linarith

theorem crossing (d : F) : 11*d ≤ 24*(d-4) ↔ 96 ≤ 13*d := by
  constructor <;> intro <;> linarith

theorem before (d L : F) (above : 4 < d) (turn : 13*d ≤ 96)
    (lower : 11 ≤ 6*(d-4)*L) : 4 ≤ d*L := by
  by_contra! h
  have left := mul_le_mul_of_nonneg_right lower (show 0 ≤ d by linarith)
  have right := mul_lt_mul_of_pos_right h (show 0 < d-4 by linarith)
  linarith

theorem after (d L : F) (turn : 96 ≤ 13*d) (lower : 4 ≤ d*L) :
    11 ≤ 6*(d-4)*L := by
  by_contra! h
  have left := mul_le_mul_of_nonneg_right lower (show 0 ≤ d-4 by linarith)
  have right := mul_lt_mul_of_pos_right h (show 0 < d by linarith)
  linarith

theorem later (d L : F) (lower : 4 ≤ d*L) :
    23 ≤ 6*d*L := by linarith
#print axioms columnDrop
#print axioms upper
#print axioms resource
#print axioms twoCoordinates
#print axioms oneEvent
#print axioms six
#print axioms combined
#print axioms sharper
#print axioms joinAt
#print axioms crossing
#print axioms before
#print axioms after
#print axioms later
end SliceCost.One
