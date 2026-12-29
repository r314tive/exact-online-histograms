import SplitMark
import Localized

/-! Small signed observation systems for states from which the future
event is impossible. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch Space
open Numeric (V total total_eq vec)
noncomputable section
open scoped Classical
variable {n t : ℕ} {S : Type} [Fintype S] {q : Policy A Y S}

structure Order where
  i : A
  j : A
  rest : V

def Order.word (r : Order) := hist r.i r.j (histWord r.rest)

def Order.counts (r : Order) : V := fun i =>
  (if i=0 then 5 else 0) + (((if r.i=i then 1 else 0)+(if r.j=i then 1 else 0)) + r.rest i)

theorem Order.correct (r : Order) (i : A) : r.word.count i = r.counts i := by
  have hh : root.count i = if i=0 then 5 else 0 := by
    revert i
    decide +kernel
  rw [word,hist,List.count_append,hh,List.count_append,count_histWord]
  simp only [counts,List.count_cons,List.count_nil,beq_iff_eq]
  omega

def Order.check (r : Order) (t : ℕ) (z : V) : Bool :=
  decide (r.i ≠ 0 ∧ r.j ≠ 0 ∧ 7+total r.rest = t ∧ ∀ a, r.counts a = z a)

theorem quiet_bound (f : CF6753.Space.Joint.System n) (r : Fin n → Order)
    (hu : t ≤ 14)
    (hr : ∀ i, (r i).check t (f.row i) = true)
    (hf : f.lines.all (CF6753.Space.Joint.Line.fits f.mask) = true)
    (hg : Sparse.Batch.Block (f.good 15) 0 n)
    (hq : Optimal q 15) (ha : Contact q) :
    n ≤ (quiet q t).card := by
  simp only [Order.check,decide_eq_true_eq] at hr
  apply f.localized (by decide : 15 ≤ 15) hf hg q ⟨hq.1,hq.2.1,hq.2.2⟩ _
    (fun j => (r j).word) (fun j a => ((r j).correct a).trans ((hr j).2.2.2 a))
  intro j s hs
  obtain ⟨hi,hj,he,_⟩ := hr j
  apply in_quiet hq.1 ha _ _ hi hj _ _ (by omega : t ≤ 15) hs
  simpa only [length_histWord,← total_eq] using he

theorem early_bound (f : CF6753.Space.Joint.System n) (hl : ∀ i, total (f.row i) ≤ 9)
    (hf : f.lines.all (CF6753.Space.Joint.Line.fits f.mask) = true)
    (hg : Sparse.Batch.Block (f.good 15) 0 n)
    (hq : Optimal q 15) : n ≤ (early q).card := by
  apply f.localized (by decide : 15 ≤ 15) hf hg q ⟨hq.1,hq.2.1,hq.2.2⟩ _
    (fun j => histWord (f.row j)) (fun j => count_histWord _)
  intro j s hs
  exact mem_filter.mpr ⟨mem_univ _,_,by rw [length_histWord,← total_eq]; exact hl j,hs⟩

end
end CF6753.Shadow.Window
