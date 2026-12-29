import Quiet10
import Quiet11
import Quiet12
import Quiet13
import Quiet14
import Events
import TailEntry

/-!
Tested branch before the change of law. Early certificates and the
late signal use disjoint state coordinates. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin
noncomputable section
open scoped Classical
variable (J : Window) {N : ℕ} {S T : Type} [Fintype S] [Fintype T]
    {p : Policy A Y S} {q : Policy A Y T}

/-- The 659 and 189 witnesses use different states. -/
theorem five_levels (hq : Optimal q 15) (ha : Contact q) :
    848 ≤ ∑ i ∈ range 5, (level q (10+i)).card := by
  simp only [sum_range_succ,sum_range_zero]
  change 848 ≤ 0+(level q 10).card+(level q 11).card+(level q 12).card+
    (level q 13).card+(level q 14).card
  rw [← split_level q 10,← split_level q 11,← split_level q 12,← split_level q 13,
    ← split_level q 14]
  have z10 := Quiet10.lower hq ha
  have z11 := Quiet11.lower hq ha
  have z12 := Quiet12.lower hq ha
  have z13 := Quiet13.lower hq ha
  have z14 := Quiet14.lower hq ha
  have a10 := Active10.lower hq ha
  have a11 := Active11.lower hq ha
  have a12 := Active12.lower hq ha
  have a13 := Active13.lower hq ha
  have a14 := Active14.lower hq ha
  omega

theorem cost_from_contact (hq : Optimal q 15) (ha : Contact q) :
    (early q).card+848 ≤ Fintype.card T :=
  le_trans (Nat.add_le_add_left (five_levels hq ha) _) (reserved_first ha.start hq)

/-- The reference must have the stated binary observation after arbitrary
padding. Merely requiring exactness through 15 would not justify this bound. -/
theorem cost_from_miss (hb : J.Binary p) (hp : J.matchesLaw p)
    (h : SameTo N p q) (hq : Optimal q 15) (hn : 16 ≤ N)
    (miss : ¬J.matchesLaw q) :
    (early q).card + 850 + (N-18) ≤ Fintype.card T := by
  have hr := reserved (J.switch hb) h hq hn
  have hz := five_levels hq (J.contact hb h hn)
  have he := J.extra_depth hp h hq.1 hn miss
  omega

end
end CF6753.Shadow.Window
