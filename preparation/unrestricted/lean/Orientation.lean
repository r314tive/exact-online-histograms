import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

/-!
Directed incidence count. An orientation is specified only at nonroots.
The two disjoint images below are the charges in the graph inequality.
This proof works for arbitrary finite types, without any graph library.
-/
namespace Terminal.Orientation
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def covered (N : I → Finset I) (D : Finset I) : Finset I :=
  univ.filter (fun j => N j ⊆ D)

def arrows (N : I → Finset I) (D : Finset I) : Finset (I × I) :=
  univ.biUnion (fun j => (N j ∩ D).image fun i => (i,j))

theorem mem_arrows (N : I → Finset I) (D : Finset I) (i j : I) :
    (i,j) ∈ arrows N D ↔ i ∈ N j ∧ i ∈ D := by
  simp [arrows]

theorem total (N : I → Finset I) (D : Finset I) :
    (arrows N D).card = ∑ j : I, (N j ∩ D).card := by
  rw [arrows, card_biUnion]
  · exact sum_congr rfl fun j _ => card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
  · intro j _ k _ hjk
    apply disjoint_left.2
    intro x h g
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    obtain ⟨l, _, e⟩ := mem_image.mp g
    exact hjk (congrArg Prod.snd e.symm)

theorem orientation (N : I → Finset I) (D Z : Finset I) (f : I → I)
    (apart : Disjoint D Z)
    (edges : ∀ i, i ∉ Z → f i ∈ N i ∧ i ∈ N (f i))
    (avoid : ∀ i, i ∉ Z → f i ∉ Z → f (f i) ≠ i) :
    D.card + ((covered N D) \ Z).card ≤ ∑ j : I, (N j ∩ D).card := by
  let out := D.image (fun i => (i,f i))
  let inc := ((covered N D) \ Z).image (fun j => (f j,j))
  have nc : ∀ i ∈ D, i ∉ Z := fun _ h => disjoint_left.mp apart h
  have os : out ⊆ arrows N D := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (mem_arrows N D i (f i)).2 ⟨(edges i (nc _ hi)).2, hi⟩
  have ins : inc ⊆ arrows N D := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨h, g⟩ := mem_sdiff.mp hi
    have e := (edges i g).1
    exact (mem_arrows N D (f i) i).2 ⟨e, (mem_filter.mp h).2 e⟩
  have separate : Disjoint out inc := by
    rw [disjoint_left]
    intro x h g
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨j, hj, he⟩ := mem_image.mp g
    have hji : j = f i := congrArg Prod.snd he
    subst j
    exact avoid i (nc _ hi) (mem_sdiff.mp hj).2 (congrArg Prod.fst he)
  have so : out.card = D.card :=
    card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
  have si : inc.card = ((covered N D) \ Z).card :=
    card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
  rw [← total, ← so, ← si, ← card_union_of_disjoint separate]
  exact card_le_card (union_subset os ins)

theorem allEdges (N : I → Finset I) (D : Finset I) (f : I → I)
    (edges : ∀ i, f i ∈ N i ∧ i ∈ N (f i))
    (avoid : ∀ i, f (f i) ≠ i) :
    D.card + (covered N D).card ≤ ∑ j : I, (N j ∩ D).card := by
  simpa using orientation N D ∅ f (by simp)
    (fun i _ => edges i) (fun i _ _ => avoid i)

theorem rooted (N : I → Finset I) (D : Finset I) (root : I) (f : I → I)
    (outside : root ∉ D)
    (edges : ∀ i, i ≠ root → f i ∈ N i ∧ i ∈ N (f i))
    (avoid : ∀ i, i ≠ root → f i ≠ root → f (f i) ≠ i) :
    D.card + (covered N D).card ≤ (∑ j : I, (N j ∩ D).card) + 1 := by
  have h := orientation N D {root} f (by simpa using outside)
    (fun i hi => edges i (by simpa using hi))
    (fun i hi hj => avoid i (by simpa using hi) (by simpa using hj))
  have k := card_sdiff_add_card_inter (covered N D) {root}
  have l : ((covered N D) ∩ {root}).card ≤ ({root} : Finset I).card :=
    card_le_card inter_subset_right
  rw [card_singleton] at l
  omega

theorem price (d coveredCount edgesCost required : ℕ)
    (raw : 20 + edgesCost ≤ required + d + coveredCount)
    (tree : d + coveredCount ≤ edgesCost + 1) :
    19 ≤ required := by omega

theorem premium (d coveredCount edgesCost required : ℕ)
    (raw : 20 + edgesCost ≤ required + d + coveredCount)
    (cycle : d + coveredCount ≤ edgesCost) :
    20 ≤ required := by omega


/-- Every nonempty proper cut contains a two-way edge. -/
def connected (N : I → Finset I) : Prop :=
  ∀ S : Finset I, S.Nonempty → S ≠ univ →
    ∃ x ∉ S, ∃ y ∈ S, y ∈ N x ∧ x ∈ N y

/-- Root vertices need no outgoing choice. -/
structure PartialMap (N : I → Finset I) (Z S : Finset I) (f : I → I) : Prop where
  roots : Z ⊆ S
  step : ∀ i ∈ S, i ∉ Z → f i ∈ S ∧ f i ∈ N i ∧ i ∈ N (f i)
  short : ∀ i ∈ S, i ∉ Z → f i ∉ Z → f (f i) ≠ i

omit [Fintype I] in
private theorem grow {N : I → Finset I} {Z S : Finset I} {f : I → I}
    {x y : I} (s : PartialMap N Z S f)
    (hx : x ∉ S) (hy : y ∈ S) (xy : y ∈ N x) (yx : x ∈ N y) :
    PartialMap N Z (insert x S) (fun i => if i = x then y else f i) := by
  refine ⟨fun i h => mem_insert_of_mem (s.roots h), ?_, ?_⟩
  · intro i hi live
    rcases mem_insert.mp hi with rfl | old
    · simpa only [if_pos rfl] using
        And.intro (mem_insert_of_mem hy) (And.intro xy yx)
    · have hix : i ≠ x := fun e => hx (e ▸ old)
      obtain ⟨h, p⟩ := s.step i old live
      simp only [if_neg hix]
      exact ⟨mem_insert_of_mem h, p⟩
  · intro i hi live forward
    rcases mem_insert.mp hi with rfl | old
    · rw [if_pos (rfl : i = i)] at forward ⊢
      have hyx : y ≠ i := fun e => hx (e ▸ hy)
      rw [if_neg hyx]
      exact fun e => hx (e ▸ (s.step y hy forward).1)
    · have hix : i ≠ x := fun e => hx (e ▸ old)
      have hfx : f i ≠ x := fun e => hx (e ▸ (s.step i old live).1)
      simp only [if_neg hix, if_neg hfx] at forward ⊢
      exact s.short i old live forward

theorem extendPartial {N : I → Finset I} (conn : connected N)
    (Z S : Finset I) (f : I → I) (non : S.Nonempty) (s : PartialMap N Z S f) :
    ∃ g, PartialMap N Z univ g := by
  by_cases full : S = univ
  · exact ⟨f, full ▸ s⟩
  obtain ⟨x, hx, y, hy, xy, yx⟩ := conn S non full
  exact extendPartial conn Z (insert x S) _ (insert_nonempty _ _) (grow s hx hy xy yx)
termination_by Fintype.card I - S.card
decreasing_by
  have hc : (insert x S).card ≤ Fintype.card I := card_le_univ _
  rw [card_insert_of_not_mem hx] at hc ⊢
  omega

theorem cutBound (N : I → Finset I) (conn : connected N)
    (D : Finset I) (root : I) (outside : root ∉ D) :
    D.card + (covered N D).card ≤ (∑ j : I, (N j ∩ D).card) + 1 := by
  have init : PartialMap N {root} {root} id :=
    ⟨Subset.rfl, fun _ h g => (g h).elim, fun _ h g => (g h).elim⟩
  obtain ⟨f, s⟩ := extendPartial conn _ _ _ (singleton_nonempty _) init
  exact rooted N D root f outside
    (fun i hi => (s.step i (mem_univ i) (by simpa using hi)).2)
    (fun i hi hj => s.short i (mem_univ i) (by simpa using hi) (by simpa using hj))

theorem cycleBound (N : I → Finset I) (conn : connected N)
    (D C : Finset I) (non : C.Nonempty) (next : I → I)
    (around : ∀ i ∈ C, next i ∈ C ∧ next i ∈ N i ∧ i ∈ N (next i))
    (length : ∀ i ∈ C, next (next i) ≠ i) :
    D.card + (covered N D).card ≤ ∑ j : I, (N j ∩ D).card := by
  have init : PartialMap N ∅ C next :=
    ⟨empty_subset _, fun i h _ => around i h, fun i h _ _ => length i h⟩
  obtain ⟨f, s⟩ := extendPartial conn _ _ _ non init
  exact allEdges N D f
    (fun i => (s.step i (mem_univ i) (by simp)).2)
    (fun i => s.short i (mem_univ i) (by simp) (by simp))

/-- Arithmetic conclusion once a sampler has supplied the counting inequality. -/
theorem connectedPrice (N : I → Finset I) (conn : connected N) (D : Finset I)
    (root : I) (outside : root ∉ D) (required : ℕ)
    (raw : 20 + (∑ j : I, (N j ∩ D).card) ≤
      required + D.card + (covered N D).card) : 19 ≤ required :=
  price _ _ _ _ raw (cutBound N conn D root outside)

theorem cyclePrice (N : I → Finset I) (conn : connected N)
    (D C : Finset I) (non : C.Nonempty) (next : I → I)
    (around : ∀ i ∈ C, next i ∈ C ∧ next i ∈ N i ∧ i ∈ N (next i))
    (length : ∀ i ∈ C, next (next i) ≠ i) (required : ℕ)
    (raw : 20 + (∑ j : I, (N j ∩ D).card) ≤
      required + D.card + (covered N D).card) : 20 ≤ required :=
  premium _ _ _ _ raw (cycleBound N conn D C non next around length)

#print axioms connectedPrice
#print axioms cyclePrice
#print axioms extendPartial
#print axioms cutBound
#print axioms cycleBound

#print axioms mem_arrows
#print axioms total
#print axioms orientation
#print axioms allEdges
#print axioms rooted
#print axioms price
#print axioms premium
end Terminal.Orientation
