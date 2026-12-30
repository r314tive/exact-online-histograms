import Contours

set_option autoImplicit false
noncomputable section
namespace CubicGrid

def G (x : ℝ) : ℝ := x*x*x - x

theorem segG {l r : ℝ} : OnSeg l r G :=
  ((segId.mul segId).mul segId).sub segId

theorem crest : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 3*r*r = 1 := by
  have C : OnSeg 0 1 (fun t => 3*t*t - 1) :=
    (((segConst 3).mul segId).mul segId).sub (segConst 1)
  obtain ⟨r,a,b,c⟩ := interiorZero (by norm_num) C (by norm_num) (by norm_num)
  exact ⟨r,a,b,sub_eq_zero.mp c⟩

theorem crestRange {r x : ℝ} (a : 0 < r) (c : 3*r*r = 1) (l : -1 ≤ x) (t : x ≤ 0) :
    0 ≤ G x ∧ G x ≤ -G r := by
  constructor
  · rw [show G x = (-x)*(x+1)*(1-x) by unfold G;ring]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · have h : 0 ≤ (x+r)^2*(-x+2*r) := mul_nonneg (sq_nonneg _) (by linarith)
    have H : -G r - G x = (x+r)^2*(-x+2*r) := by
      unfold G
      linear_combination (-x-r) * c
    linarith only [h,H]

theorem strictG {x : ℝ} (l : -1 < x) (t : x < 0) : 0 < G x := by
  rw [show G x = (-x)*(x+1)*(1-x) by unfold G;ring]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem rightControl {r y z : ℝ} (a : 0 < r) (c : 3*r*r = 1)
    (hy : r ≤ y) (hz : r ≤ z) : |y-z| * |y-z| * |y-z| ≤ |G y-G z| := by
  have yz : r*r ≤ y*z := mul_le_mul hy hz a.le (a.le.trans hy)
  have h : |y-z| * |y-z| ≤ y*y+y*z+z*z-1 := by
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    nlinarith only [yz,c]
  rw [show G y-G z = (y-z)*(y*y+y*z+z*z-1) by unfold G;ring,abs_mul,
      mul_comm |y-z| |y*y+y*z+z*z-1|]
  exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self _)) (abs_nonneg _)

theorem rightLookup {r u x : ℝ} (a : 0 < r) (b : r < 1) (c : 3*r*r = 1)
    (hu : |u| ≤ 1) (l : -1 ≤ x) (t : x ≤ 0) :
    ∃ y : ℝ, r ≤ y ∧ y ≤ 2 ∧ G y = u * G x := by
  have ⟨lo,hi⟩ := crestRange a c l t
  have m : |u * G x| ≤ G x := by
    rw [abs_mul,abs_of_nonneg lo]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu lo
  have n : G r ≤ u * G x := by linarith only [hi,(abs_le.mp m).1]
  rcases n.eq_or_lt with h|h
  · exact ⟨r,le_rfl,by linarith,h⟩
  have e : -G r < 6 := by
    unfold G
    linarith only [b,mul_pos (mul_pos a a) a]
  have C : OnSeg r 2 (fun z => G z - u * G x) := segG.sub (segConst _)
  have E : 0 < G 2 - u * G x := by
    rw [show G 2 = 6 by norm_num [G]]
    linarith only [e,hi,(abs_le.mp m).2]
  obtain ⟨y,d,f,k⟩ := interiorZero (by linarith only [b]) C (by linarith only [h]) E
  exact ⟨y,d.le,f.le,sub_eq_zero.mp k⟩

theorem rightArc {u : ℝ} (hu : |u| ≤ 1) :
    ∃ Y : ℝ → ℝ, OnSeg (-1) 0 Y ∧ Y (-1) = 1 ∧ Y 0 = 1 ∧
      ∀ x, -1 ≤ x → x ≤ 0 → 0 < Y x ∧ Y x ≤ 2 ∧ G (Y x) = u * G x := by
  obtain ⟨r,a,b,c⟩ := crest
  have E (x : ℝ) : ∃ y : ℝ, -1 ≤ x → x ≤ 0 → r ≤ y ∧ y ≤ 2 ∧ G y = u * G x := by
    by_cases h : -1 ≤ x ∧ x ≤ 0
    · obtain ⟨y,d⟩ := rightLookup a b c hu h.1 h.2
      exact ⟨y,fun _ _ => d⟩
    · exact ⟨1,fun l t => False.elim (h ⟨l,t⟩)⟩
  let Y := fun x => (E x).choose
  have Yspec (x : ℝ) (l : -1 ≤ x) (t : x ≤ 0) : r ≤ Y x ∧ Y x ≤ 2 ∧ G (Y x) = u * G x :=
    (E x).choose_spec l t
  have endPt (x : ℝ) (l : -1 ≤ x) (t : x ≤ 0) (e : G x = 0) : Y x = 1 := by
    obtain ⟨d,_,k⟩ := Yspec x l t
    have H := rightControl a c d b.le
    rw [k,e,show G 1 = 0 by norm_num [G],mul_zero,sub_zero,abs_zero] at H
    by_contra hn
    have f := abs_pos.mpr (sub_ne_zero.mpr hn)
    exact (not_lt.mpr H) (mul_pos (mul_pos f f) f)
  refine ⟨Y,?_,endPt (-1) le_rfl (by norm_num) (by norm_num [G]),
      endPt 0 (by norm_num) le_rfl (by norm_num [G]),?_⟩
  · intro x l t ε he
    have C : OnSeg (-1) 0 (fun s => u * G s) := (segConst _).mul segG
    obtain ⟨p,hp,H⟩ := C x l t (ε*ε*ε) (mul_pos (mul_pos he he) he)
    refine ⟨p,hp,?_⟩
    intro y i j hy
    obtain ⟨d,_,e⟩ := Yspec y i j
    obtain ⟨m,_,n⟩ := Yspec x l t
    have k := rightControl a c d m
    rw [e,n] at k
    apply lt_of_not_ge
    intro h
    have z := mul_le_mul h h he.le (abs_nonneg _)
    have w := mul_le_mul z h he.le (mul_self_nonneg _)
    exact not_le.mpr (k.trans_lt (H y i j hy)) w
  · intro x l t
    obtain ⟨d,h,k⟩ := Yspec x l t
    exact ⟨a.trans_le d,h,k⟩

end CubicGrid
