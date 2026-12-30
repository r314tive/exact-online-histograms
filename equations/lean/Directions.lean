import Roots

set_option autoImplicit false
noncomputable section
namespace CubicGrid

def H (x y z : ℝ) : ℝ := x*y*(1+y)+y*z*(1+z)+z*x*(1+x)+2*x*y*z

def InBox (x y z : ℝ) : Prop := |x| ≤ 2 ∧ |y| ≤ 2 ∧ |z| ≤ 2

def Meets (a b c d : ℝ) : Prop :=
  ∃ x y z s : ℝ, InBox x y z ∧ s ≠ 0 ∧
    G x = s*a ∧ G y = s*b ∧ G z = s*c ∧ H x y z = s*d

theorem segH {f g h : ℝ → ℝ} {l r : ℝ} (A : OnSeg l r f)
    (B : OnSeg l r g) (C : OnSeg l r h) : OnSeg l r (fun x => H (f x) (g x) (h x)) := by
  have E : OnSeg l r (fun _ => 1) := segConst 1
  exact ((((A.mul B).mul (E.add B)).add ((B.mul C).mul (E.add C))).add
    ((C.mul A).mul (E.add A))).add ((((segConst 2).mul A).mul B).mul C)

theorem normalized (u v w : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Meets 1 u v w := by
  obtain ⟨Y,CY,Ya,Yb,FY⟩ := rightArc hu
  obtain ⟨Z,CZ,Za,Zb,FZ⟩ := rightArc hv
  have C : OnSeg (-1) 0 (fun x => H x (Y x) (Z x) - G x * w) :=
    (segH segId CY CZ).sub (segG.mul (segConst w))
  obtain ⟨x,l,t,h⟩ := interiorZero (by norm_num) C
    (by rw [Ya,Za];norm_num [G,H]) (by rw [Yb,Zb];norm_num [G,H])
  obtain ⟨ya,yb,yy⟩ := FY x l.le t.le
  obtain ⟨za,zb,zz⟩ := FZ x l.le t.le
  have X : |x| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
  refine ⟨x,Y x,Z x,G x,⟨X,?_,?_⟩,(strictG l t).ne',?_,?_,?_,sub_eq_zero.mp h⟩
  · rwa [abs_of_pos ya]
  · rwa [abs_of_pos za]
  · exact (mul_one _).symm
  · exact yy.trans (mul_comm _ _)
  · exact zz.trans (mul_comm _ _)

theorem meetsFirst {a b c d : ℝ} (ha : a ≠ 0) (hb : |b| ≤ |a|) (hc : |c| ≤ |a|) :
    Meets a b c d := by
  have B : |b/a| ≤ 1 := by rw [abs_div,div_le_iff₀ (abs_pos.mpr ha),one_mul]; exact hb
  have C : |c/a| ≤ 1 := by rw [abs_div,div_le_iff₀ (abs_pos.mpr ha),one_mul]; exact hc
  obtain ⟨x,y,z,s,box,hs,hx,hy,hz,hH⟩ := normalized (b/a) (c/a) (d/a) B C
  have T (r : ℝ) : s*(r/a) = (s/a)*r := by simp only [div_eq_mul_inv];ring
  exact ⟨x,y,z,s/a,box,div_ne_zero hs ha,by rw [hx,mul_one,div_mul_cancel₀ _ ha],
    hy.trans (T b),hz.trans (T c),hH.trans (T d)⟩

theorem Meets.rotate {a b c d : ℝ} (m : Meets a b c d) : Meets b c a d := by
  obtain ⟨x,y,z,s,⟨bx,byy,bz⟩,hs,X,Y,Z,U⟩ := m
  have cyc : H y z x = H x y z := by unfold H;ring
  exact ⟨y,z,x,s,⟨byy,bz,bx⟩,hs,Y,Z,X,cyc.trans U⟩

theorem meetsAll (a b c d : ℝ) (ne : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    Meets a b c d := by
  by_cases h : a = 0 ∧ b = 0 ∧ c = 0
  · obtain ⟨rfl,rfl,rfl⟩ := h
    have nd : d ≠ 0 := fun u => ne ⟨rfl,rfl,rfl,u⟩
    refine ⟨1,1,1,8/d,by norm_num [InBox],div_ne_zero (by norm_num) nd,?_⟩
    rw [div_mul_cancel₀ _ nd]
    norm_num [G,H]
  have z (x y z : ℝ) (n : ¬ (x = 0 ∧ y = 0 ∧ z = 0))
      (s : |y| ≤ |x|) (t : |z| ≤ |x|) : x ≠ 0 := by
    intro e
    rw [e,abs_zero] at s t
    exact n ⟨e,abs_eq_zero.mp (le_antisymm s (abs_nonneg _)),
      abs_eq_zero.mp (le_antisymm t (abs_nonneg _))⟩
  have B (s : |a| ≤ |b|) (t : |c| ≤ |b|) : Meets a b c d :=
    (meetsFirst (z b c a (fun k => h ⟨k.2.2,k.1,k.2.1⟩) t s) t s).rotate.rotate
  have C (s : |a| ≤ |c|) (t : |b| ≤ |c|) : Meets a b c d :=
    (meetsFirst (z c a b (fun k => h ⟨k.2.1,k.2.2,k.1⟩) s t) s t).rotate
  rcases le_total |a| |b| with s|s
  · rcases le_total |b| |c| with t|t
    · exact C (s.trans t) t
    · exact B s t
  · rcases le_total |a| |c| with t|t
    · exact C t (s.trans t)
    · exact meetsFirst (z a b c h s t) s t

end CubicGrid
