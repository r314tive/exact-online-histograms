import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
Sharp oscillation after the reduction to two responding indices.
All weights are in units of 1/123; a complete M row has weight 48.
Subsets suffice for total variation of two probability vectors.
-/
namespace Switching.Jump
open Set
variable {ι F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- At every forced point the index with the lower weight serves t. -/
theorem light {u : ι → F} {D L : F}
    (cut : IsLUB (u '' {i | u i < D}) D)
    (cost : ∀ i, u i < D → 4 + u i ≤ L) :
    4 + D ≤ L := by
  have b : D ≤ L - 4 := by
    apply cut.2
    rintro _ ⟨i, e, rfl⟩
    have := cost i e
    linarith
  linarith

/-- The larger of the two requirements is necessary. -/
theorem heavy {W D β lo hi H L : F}
    (edge : W ≤ β) (first : lo ≤ 0) (last : D ≤ hi)
    (heavyWeight : H = 4 + β - lo) (lightWeight : L = 4 + β - hi)
    (lower : 4 + D ≤ L) : 4 + max W (2 * D) ≤ H := by
  have : max W (2 * D) ≤ H - 4 := max_le (by linarith) (by linarith)
  linarith

theorem sharpSize {W D : F} (h : 0 ≤ D) (hw : D ≤ W) :
    W ≤ max W (2 * D) ∧ max W (2 * D) ≤ W + D := by
  exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩

theorem sharpCut {W D y : F} (hw : y ≤ W) :
    y + D ≤ max W (2 * D) + if y < D then 0 else D := by
  have h₁ := le_max_left W (2 * D)
  have h₂ := le_max_right W (2 * D)
  split <;> linarith

theorem broadCut {W D y z : F} (hw : y ≤ W) (h : 0 ≤ z) :
    y + D ≤ (W + D) + z := by linarith

theorem threshold {D y m : F} (hy : 0 ≤ y)
    (high : y - m ≤ D) (low : y < D → y ≤ m) :
    let z := if y < D then 0 else D
    (z = 0 ∨ z = D) ∧ 0 ≤ y - z ∧ y - z ≤ m := by
  dsimp only
  split
  · rename_i e
    exact ⟨Or.inl rfl, by linarith, by linarith [low e]⟩
  · exact ⟨Or.inr rfl, by linarith, by linarith⟩

/-- Six inequalities on edge capacities, for either legitimate choice of B. -/
theorem capacities {W D B y z la lt al at' tl ta : F}
    (scale : W ≤ B) (size : B ≤ W + D)
    (between : 0 ≤ y ∧ y ≤ W) (choice : 0 ≤ z ∧ z ≤ D)
    (cut : y + D ≤ B + z)
    (left : y ≤ la) (other : W-y ≤ lt)
    (sup : W+D-y ≤ al) (picked : 0 ≤ y-z ∧ y-z ≤ at')
    (tail : y ≤ tl) (reverse : W-y+D ≤ ta) :
    (0 ≤ y ∧ y ≤ la) ∧ (0 ≤ W-y ∧ W-y ≤ lt) ∧
    (0 ≤ B-y ∧ B-y ≤ al) ∧ (0 ≤ y-z ∧ y-z ≤ at') ∧
    (0 ≤ y ∧ y ≤ tl) ∧ (0 ≤ B-D-y+z ∧ B-D-y+z ≤ ta) := by
  obtain ⟨h₁,h₂⟩ := between
  obtain ⟨_,hz⟩ := choice
  exact ⟨⟨h₁,left⟩, ⟨by linarith,other⟩, ⟨by linarith,by linarith⟩,
    picked, ⟨h₁,tail⟩, ⟨by linarith,by linarith⟩⟩

theorem pairs (W D B y z : F) :
    y + (B-y) = B ∧ (W-y)+y = W ∧
    (y-z) + (B-D-y+z) = B-D := by
  exact ⟨by linarith,by linarith,by linarith⟩

theorem indices {W D B y z : F} (choice : z = 0 ∨ z = D) :
    let u := 4 + (B-y) + (y-z)
    let v := 4 + y + (B-D-y+z)
    4 + y + (W-y) = 4 + W ∧
    ((u = 4+B ∧ v = 4+B-D) ∨ (u = 4+B-D ∧ v = 4+B)) := by
  dsimp only
  refine ⟨by linarith, ?_⟩
  rcases choice with h | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- A signed mass change on all subsets; one attaining set suffices. -/
def tvEq (g : Set ι → F) (w : F) : Prop :=
  (∀ s, -w ≤ g s ∧ g s ≤ w) ∧ ∃ s, g s = w

omit [IsStrictOrderedRing F] in
theorem coordinate {g : Set ι → F} {w h : F} {i : ι}
    (d : tvEq g w) (change : g {i} = h) : h ≤ w :=
  change ▸ (d.1 {i}).2

theorem boundary {g : Set ι → F} {H L D : F} {i j k : ι}
    (ij : i ≠ j) (ik : i ≠ k)
    (weights : H = L + D) (lightPos : 0 ≤ L) (extra : 0 ≤ D)
    [∀ (s : Set ι) (a : ι), Decidable (a ∈ s)]
    (formula : ∀ s, g s = (if i ∈ s then H else 0) -
        (if j ∈ s then L else 0) - (if k ∈ s then D else 0)) :
    tvEq g H := by
  constructor
  · intro s
    rw [formula]
    split <;> split <;> split <;> constructor <;> linarith
  · refine ⟨{i}, ?_⟩
    rw [formula, if_pos (mem_singleton _), if_neg _, if_neg _]
    · simp
    · exact fun e => ik (mem_singleton_iff.mp e).symm
    · exact fun e => ij (mem_singleton_iff.mp e).symm

theorem scaled {g : Set ι → F} {w : F} (h : tvEq g w) :
    tvEq (fun s => g s / 48) (w / 48) := by
  constructor
  · intro s
    have := h.1 s
    dsimp only
    constructor <;> linarith [this.1, this.2]
  · obtain ⟨s,e⟩ := h.2
    exact ⟨s,congrArg (fun x : F => x / 48) e⟩

/-- An upper bound holding on all points with y below D passes to the cut. -/
theorem levelLow {y c : ι → F} {D α r : F}
    (cut : IsLUB (y '' {i | y i < D}) D)
    (low : ∀ i, y i < D → y i ≤ c i)
    (level : ∀ i, 8 - (α + y i) + 3 * c i / 2 ≤ r) :
    8 - α + D/2 ≤ r := by
  have b : D ≤ 2 * (r + α - 8) := by
    apply cut.2
    rintro _ ⟨i, e, rfl⟩
    linarith [level i, low i e]
  linarith

theorem levelHigh {y c : ι → F} {D α r W : F}
    (upper : IsLUB (insert 0 (range (fun i => y i - c i))) D)
    (base : r + α ≤ 10)
    (pos : 0 ≤ W) (endpt : ∀ i, y i ≤ W)
    (ratio : ∀ i, 2 * y i ≤ 5 * c i)
    (level : ∀ i, r ≤ 10 - (α + y i) + c i) :
    r ≤ 10 - α - D ∧ 5*D ≤ 3*W := by
  have a : D ≤ 10 - α - r := by
    apply upper.2
    intro x e
    rcases mem_insert_iff.mp e with e | ⟨i, rfl⟩
    · linarith
    · change y i - c i ≤ 10 - α - r
      linarith [level i]
  have b : D ≤ 3*W/5 := by
    apply upper.2
    intro x e
    rcases mem_insert_iff.mp e with e | ⟨i, rfl⟩
    · linarith
    · change y i - c i ≤ 3*W/5
      linarith [endpt i, ratio i]
  exact ⟨by linarith, by linarith⟩

theorem surcharge {W D α r : F}
    (left : 8 - α + D/2 ≤ r) (right : r ≤ 10 - α - D) (size : 5*D ≤ 3*W) :
    D ≤ 4/3 ∧ (4 + max W (2*D))/48 - (4+W)/48 ≤ 1/108 := by
  have : max W (2*D) ≤ W + 4/9 := max_le (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

#print axioms levelLow
#print axioms levelHigh
#print axioms surcharge
#print axioms light
#print axioms heavy
#print axioms sharpSize
#print axioms sharpCut
#print axioms broadCut
#print axioms threshold
#print axioms capacities
#print axioms pairs
#print axioms indices
#print axioms coordinate
#print axioms boundary
#print axioms scaled
end Switching.Jump
