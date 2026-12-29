import CF6753.Model

/-! Operational interpretation of a balanced row. The same coin is used
for STOP and CONTINUE, before the next input. Unreachable branches need
no normalization. -/
namespace CF6753
open Finset

def conditional {T : Type} (v : T → ℚ) (b : ℚ) : T → ℚ :=
  fun i => if b = 0 then 0 else v i / b

def Branch {T : Type} [Fintype T] (v : T → ℚ) (b : ℚ) : Prop :=
  (∀ i, b * conditional v b i = v i) ∧ (b ≠ 0 → Dist (conditional v b))

theorem conditional_ok {T : Type} [Fintype T] {v : T → ℚ} {b : ℚ}
    (hn : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = b) : Branch v b := by
  by_cases hb : b = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp (hs.trans hb)
    exact ⟨fun i => by rw [hb,zero_mul,hz i (mem_univ i)],fun h => False.elim (h hb)⟩
  have hp : 0 ≤ b := hs ▸ sum_nonneg (fun i _ => hn i)
  simp only [Branch, Dist, conditional, if_neg hb]
  exact ⟨fun i => mul_div_cancel₀ _ hb, fun _ =>
    ⟨fun i => div_nonneg (hn i) hp,by rw [← sum_div, hs, div_self hb]⟩⟩

/-- The probability q of skipping depends only on the current state.
Both read branches are indexed by the letter learned after the coin flip. -/
theorem Row.protocol {A Y S : Type} [Nonempty A] [Fintype Y] [Fintype S]
    {r : Row A Y S} (h : r.balanced 1) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ Branch r.stopSkip q ∧ Branch r.goSkip q ∧
      ∀ a, Branch (r.stopRead a) (1-q) ∧ Branch (r.goRead a) (1-q) := by
  obtain ⟨hs,hr,gs,gr,sk,rd,hb⟩ := h
  let q := ∑ y, r.stopSkip y
  have readMass (a : A) : (∑ y, r.stopRead a y) = 1 - q := by
    exact eq_sub_of_add_eq' (hb a)
  obtain ⟨a⟩ := ‹Nonempty A›
  have hq : q ≤ 1 := sub_nonneg.mp ((readMass a) ▸
    (show 0 ≤ ∑ y, r.stopRead a y from sum_nonneg (fun y _ => hr a y)))
  exact ⟨q,sum_nonneg (fun y _ => hs y),hq,conditional_ok hs rfl,conditional_ok gs sk.symm,
    fun x => ⟨conditional_ok (hr x) (readMass x),conditional_ok (gr x)
      ((rd x).symm.trans (readMass x))⟩⟩

end CF6753
