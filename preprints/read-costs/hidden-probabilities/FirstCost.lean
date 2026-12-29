import Body
import Early

/-! Numerical specializations for the prescribed late branch only.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin
noncomputable section
open scoped Classical
variable (J : Window) {N : ℕ} {S T : Type} [Fintype S] [Fintype T]
    {p : Policy A Y S} {q : Policy A Y T}

/-- A test just at the sixteenth position. -/
theorem first_contact (hq : Optimal q 15) (ha : Contact q) :
    2058 ≤ Fintype.card T := by
  have hc := cost_from_contact hq ha
  have he := initial hq
  omega

theorem first_bound (hb : J.Binary p) (hp : J.matchesLaw p)
    (h : SameTo N p q) (hq : Optimal q 15) (hn : 16 ≤ N)
    (miss : ¬J.matchesLaw q) :
    2060 + (N-18) ≤ Fintype.card T := by
  have hc := J.cost_from_miss hb hp h hq hn miss
  have he := initial hq
  omega

theorem first_endpoint (hb : J.Binary p) (hp : J.matchesLaw p)
    (h : SameTo N p q) (hq : Optimal q 15) (hn : 16 ≤ N)
    (miss : ¬J.inside (hidden q)) :
    2060 + (N-18) ≤ Fintype.card T :=
  J.first_bound hb hp h hq hn (fun he => miss (J.necessary he hq))

end
end CF6753.Shadow.Window
