import Footprint

/-! A triangular event test on the positive part of each level.
The event may be a union. Its threshold does not depend on the
size of the state space. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
open Numeric (V total total_eq vec)
open CF6753.Space.Joint (Query agrees_on)
noncomputable section
variable {n t : ℕ} {S : Type} [Fintype S] {q : Policy A Y S}

namespace Event

def atState (q : Policy A Y S) (ys : List Y) (s : S) :=
  ∑ y ∈ ys.toFinset, ((q.step s).stopSkip y + (q.step s).stopRead 0 y)

def table (z : V) : List Y → ℕ
  | [] => 0
  | y::ys => (Query.answer 0 0 y).atRow (Order.counts ⟨0,0,z⟩) + table z ys

theorem unit (hq : q.legal) (ys : List Y) (s : S) :
    0 ≤ atState q ys s ∧ atState q ys s ≤ 1 := by
  have hn (y : Y) : 0 ≤ (q.step s).stopSkip y + (q.step s).stopRead 0 y :=
    add_nonneg ((hq.2 s).1 _) ((hq.2 s).2.1 _ _)
  exact ⟨sum_nonneg fun y _ => hn y,(sum_le_sum_of_subset_of_nonneg
    (subset_univ ys.toFinset) (fun i _ _ => hn i)).trans_eq
    (by rw [sum_add_distrib]; exact (hq.2 s).2.2.2.2.2.2 0)⟩

def row (z : V) := hist 0 0 (histWord z)

theorem value (hq : Optimal q 15) (z : V) (hl : 7+total z < 15) (ys : List Y)
    (hy : ys.Nodup) : (table z ys : ℚ) =
      72072 * ∑ s, q.reach (row z) s * atState q ys s := by
  induction ys with
  | nil => simp [atState,table]
  | cons y ys ih =>
    rw [List.nodup_cons] at hy
    let r : Order := ⟨0,0,z⟩
    have hr : r.word = row z := rfl
    have hv : total r.counts = 7+total z := by
      rw [total_eq]
      simp only [← r.correct,sum_count,hr,row,hist,List.length_append,
        show root.length=5 from rfl,show ([0,0]:Word5).length=2 from rfl,
        length_histWord,← total_eq]
      omega
    have he := agrees_on (p := q) ⟨hq.1,hq.2.1,hq.2.2⟩ (by decide : 15 ≤ 15)
      r.correct (.answer 0 0 y) (by rw [hv]; exact hl)
    rw [hr] at he
    have ha (s : S) : atState q (y::ys) s = (Query.answer 0 0 y).test q s +
        atState q ys s := by
      rw [atState,List.toFinset_cons,sum_insert (by simpa using hy.1)]
      rfl
    rw [table,Nat.cast_add,he,ih hy.2]
    simp only [ha,mul_add,sum_add_distrib]

structure Family (n : ℕ) where
  z : Fin n → V
  out : Fin n → List Y

namespace Family
variable (f : Family n)

def good (t : ℕ) (i : Fin n) : Bool :=
  decide (7+total (f.z i) = t ∧ (f.out i).Nodup ∧ 72072 < 21 * table (f.z i) (f.out i)
    ∧ ∀ j, j < i → table (f.z j) (f.out i) = 0)

theorem lower (hu : t ≤ 14) (ok : ∀ i, f.good t i = true)
    (hq : Optimal q 15) (ha : Contact q) :
    n ≤ (active q t).card := by
  simp only [good,decide_eq_true_eq] at ok
  have he (j) : 7+(histWord (f.z j)).length = t := by
    rw [length_histWord,← total_eq]
    exact (ok j).1
  apply CF6753.Space.triangular _ (fun j => q.reach (row (f.z j)))
    (fun i => atState q (f.out i))
  intro i j hji
  have hv := value hq (f.z j) (by rw [(ok j).1];omega) (f.out i) (ok i).2.1
  by_cases hh : j = i
  · subst j
    have hb : (72072 : ℚ) < 21 * (table (f.z i) (f.out i) : ℚ) := by
      exact_mod_cast (ok i).2.2.1
    have ht := enough hq.1 ha _ (he i) (by omega) _ (unit hq.1 (f.out i))
      (by change 1/21 < ∑ s, q.reach (row (f.z i)) s * atState q (f.out i) s
          linarith only [hv,hb])
    exact iff_of_false (ne_of_gt ht) (by simp)
  have hz : (table (f.z j) (f.out i) : ℚ) = 0 := by
    rw [(ok i).2.2.2 _ (lt_of_le_of_ne hji hh),Nat.cast_zero]
  have hs (s : S) (_ : s ∈ univ) :
      0 ≤ q.reach (row (f.z j)) s * atState q (f.out i) s :=
    mul_nonneg ((Policy.reach_dist hq.1 _).1 s) (unit hq.1 _ _).1
  refine iff_of_true (le_antisymm ?_ (sum_nonneg fun s _ => hs s (mem_univ _))) hh
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s h _ => hs s h))
    (by linarith only [hv,hz])

end Family
end Event
end
end CF6753.Shadow.Window
