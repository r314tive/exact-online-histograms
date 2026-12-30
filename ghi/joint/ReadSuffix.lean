import Recorded

/-! A heavy state at the recorded node is reached with at least its full
mass along paths that have read every letter. Other paths which read and
then forget may also contribute to the last skip. -/
namespace Draws.Recorded
open CF6753 Cylinder Finset

variable {P X : Type} [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq X]
  (d : Sparse.Input P X)

def Heavy (n : ℕ) (x : X) : Prop :=
  ∃ v : Word5, v.length = n ∧ d.full x ≤ observed d.certificate.machine v (.inr x)

theorem initial : Heavy d 0 d.root := by
  refine ⟨[],rfl,?_⟩
  change d.full d.root ≤ (if d.root=d.root then (1:ℚ) else 0)*d.full d.root
  simp

theorem follow (hr : d.certificate.rowsOK) {n : ℕ} {x : X} (hx : Heavy d n x)
    (hm : d.more x) (a : A) : Heavy d (n+1) (d.next x a) := by
  obtain ⟨v,hv,hl⟩ := hx
  refine ⟨v ++ [a],by simp [hv],?_⟩
  let q := d.certificate.machine
  have ok : q.legal := Certificate.legal _ hr
  let t : P ⊕ X := .inr (d.next x a)
  have he : d.full x * (q.step (.inr x)).goRead a t = d.full (d.next x a) := by
    have hu : 0 < d.full x := (hr.2 (.inr x)).1
    change d.full x * ((d.heavy x).goRead a t / d.full x) = _
    rw [mul_div_cancel₀ _ hu.ne']
    simp [Sparse.Input.heavy,hm,t]
  rw [observed,path_step]
  rw [← he]
  exact (mul_le_mul_of_nonneg_right hl (read_nn ok _ a t)).trans
    (single_le_sum (f:=fun s => observed q v s * (q.step s).goRead a t)
      (fun s _ => mul_nonneg (seen_nn ok v s) (read_nn ok s a t)) (mem_univ (.inr x : P ⊕ X)))

theorem cash (hr : d.certificate.rowsOK) {x : X} (hx : Heavy d 9 x) {b : ℚ}
    (hb : b ≤ ∑ y, d.takeS x y) :
    ∃ v : Word5, v.length=9 ∧ b ≤ last d.certificate.machine v := by
  obtain ⟨v,hv,hl⟩ := hx
  refine ⟨v,hv,hb.trans (sum_le_sum fun y _ => ?_)⟩
  let q := d.certificate.machine
  have ok : q.legal := Certificate.legal _ hr
  have he : d.full x * (q.step (.inr x)).stopSkip y = d.takeS x y := by
    have hu : 0 < d.full x := (hr.2 (.inr x)).1
    change d.full x * (d.takeS x y / d.full x) = _
    exact mul_div_cancel₀ _ hu.ne'
  rw [← he]
  exact (mul_le_mul_of_nonneg_right hl ((ok.2 _).1 y)).trans
    (single_le_sum (f:=fun s => observed q v s * (q.step s).stopSkip y)
      (fun s _ => mul_nonneg (seen_nn ok v s) ((ok.2 s).1 y)) (mem_univ (.inr x : P ⊕ X)))
end Draws.Recorded
