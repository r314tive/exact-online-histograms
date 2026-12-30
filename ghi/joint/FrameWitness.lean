import ReadSuffix
import Sparse.OrbitCheck

/-! A path in the table of representatives. The letters on the path use
the current coordinate frame. They need not be the physical input. -/
namespace Draws.Recorded
open CF6753 Sparse Finset Packed
variable {P R G : Type} [Group G]

def walk (t : Table P R) (r : R) : Word5 → Bool × R
  | [] => (true,r)
  | a::v =>
    let z := walk t ((t.node r).child a) v
    (decide ((t.node r).level + 1 < t.D) && z.1,z.2)

variable [Fintype P] [Fintype R] [Fintype G] [DecidableEq G] [DecidableEq R] [DecidableEq P]
variable (f : Frame G P) (t : Table P R) (γ : R → A → G)
set_option maxHeartbeats 1500000

theorem travel (hr : (f.expand t γ).decode.certificate.rowsOK) {n : ℕ} {r : R} {g : G}
    (hh : Heavy (f.expand t γ).decode n (r,g))
    (v : Word5) (hv : (walk t r v).1 = true) :
    ∃ h : G, Heavy (f.expand t γ).decode (n+v.length) ((walk t r v).2,h) := by
  induction v generalizing n r g with
  | nil => exact ⟨g,hh⟩
  | cons a v ih =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at hv
    let j := f.letter g
    have h := follow (f.expand t γ).decode hr hh hv.1 (j.symm a)
    change Heavy _ _ (((f.expand t γ).node (r,g)).child _) at h
    rw [Frame.next_node] at h
    simp only [j,Equiv.apply_symm_apply] at h
    rw [walk,List.length_cons,← add_assoc,add_right_comm]
    exact ih h hv.2

omit [Fintype G] [Fintype R] [DecidableEq R] [DecidableEq G] in
theorem total (s : Table P R) (x : R)
    (hp : ∀ p, (s.source p).ok = true) (h : s.nodeOK x = true) :
    (∑ y, s.decode.takeS x y) =
      (((goals (s.node x).n s.u).1 % (radix-1) : ℕ) - ((s.sk x % (radix-1) : ℕ) : ℚ)) / s.u := by
  obtain ⟨hv,_,_,hs,_⟩ := s.data h
  have hc := (clean_goals hv).1
  unfold fitsWord at hs
  have hu : clean (s.sk x) 126 := by
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
    exact hs.1.1
  simp only [s.skip_eq hp h,← sum_div,sum_sub_distrib,← Nat.cast_sum,sum_atY hc,sum_atY hu]

def amount (s : Table P R) (r : R) : ℚ :=
  (((goals (s.node r).n s.u).1 % (radix-1) : ℕ) - ((s.sk r % (radix-1) : ℕ) : ℚ)) / s.u

omit [Fintype R] [Fintype G] [DecidableEq G] [DecidableEq R] in
theorem quote_frame (hs : f.RowSym t) (r : R)
    (hp : ∀ p, (t.source p).ok = true) (hx : (f.expand t γ).nodeOK (r,1) = true) (g : G) :
    (∑ y, (f.expand t γ).decode.takeS (r,g) y) = amount t r := by
  have hu := (f.equivariant t γ hs g).total_skip_eq (r,g)
  rw [Frame.move_node,mul_inv_cancel] at hu
  rw [← hu,total (f.expand t γ) (r,1) hp hx]
  simp only [amount,Table.sk,Frame.one_node]
  rfl

theorem reserved (hs : f.RowSym t) {z : Start5} (h : f.check t γ z 10 = true)
    (v : Word5) (hv : v.length=9) (he : (walk t t.root v).1=true)
    {b : ℚ} (hb : b ≤ amount t (walk t t.root v).2) : Quoted z b := by
  have hc := f.sound t γ z 10 hs h
  have hr : (f.expand t γ).decode.certificate.rowsOK := by
    have hu := hc
    rw [Certificate.check,Bool.and_eq_true,decide_eq_true_eq] at hu
    exact hu.1
  simp only [Frame.check,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨⟨_,inferInstance,(f.expand t γ).decode.certificate⟩,hc,?_⟩
  obtain ⟨g,hg⟩ := travel f t γ hr (initial (f.expand t γ).decode) v he
  rw [zero_add,hv] at hg
  exact cash (f.expand t γ).decode hr hg (hb.trans_eq (quote_frame f t γ hs _ h.1.2 (h.2 _) g).symm)
end Draws.Recorded
