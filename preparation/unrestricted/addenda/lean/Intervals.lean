import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
Two-point covers of possibly infinite families of closed intervals.
Neither endpoint extremum is assumed attained. The predicate on pieces
is arbitrary, for instance "relatively clopen".
-/
namespace Switching.Intervals
open Set
variable {ι K : Type*} [LinearOrder K]

structure Data (l u : ι → K) (a b : K) : Prop where
  valid : ∀ i, l i ≤ u i
  bot : IsGLB (range u) a
  top : IsLUB (insert a (range l)) b

def hits (l u : ι → K) (i : ι) (x : K) := l i ≤ x ∧ x ≤ u i

def triple (l u : ι → K) : Prop := ∃ i j k, u i < l j ∧ u j < l k

def cover (l u : ι → K) : Prop :=
  ∃ x y, ∀ i, hits l u i x ∨ hits l u i y

variable {l u : ι → K} {a b x y : K}

theorem left (h : Data l u a b) (i : ι) : a ≤ u i :=
  h.bot.1 (mem_range_self i)

theorem right (h : Data l u a b) (i : ι) : l i ≤ b :=
  h.top.1 (mem_insert_of_mem _ (mem_range_self i))

theorem ends (h : Data l u a b) : a ≤ b :=
  h.top.1 (mem_insert _ _)

theorem gap (h : Data l u a b) :
    triple l u ↔ ∃ j, a < l j ∧ u j < b := by
  constructor
  · rintro ⟨i, j, k, hij, hjk⟩
    exact ⟨j, lt_of_le_of_lt (left h i) hij, lt_of_lt_of_le hjk (right h k)⟩
  · rintro ⟨j, hj, hj'⟩
    obtain ⟨_, ⟨i, rfl⟩, _, hi⟩ := h.bot.exists_between hj
    obtain ⟨z, hz, hz', _⟩ := h.top.exists_between hj'
    rcases mem_insert_iff.mp hz with rfl | ⟨k, rfl⟩
    · exact False.elim ((not_lt_of_ge (left h j)) hz')
    · exact ⟨i, j, k, hi, hz'⟩

theorem canonical (h : Data l u a b) (no : ¬ triple l u) :
    ∀ i, hits l u i a ∨ hits l u i b := by
  intro i
  rcases le_or_gt (l i) a with e | e
  · exact Or.inl ⟨e, left h i⟩
  · exact Or.inr ⟨right h i, not_lt.mp (fun f => no ((gap h).mpr ⟨i, e, f⟩))⟩

theorem avoid (h : Data l u a b) (c : cover l u) : ¬ triple l u := by
  obtain ⟨x, y, hc⟩ := c
  rintro ⟨i, j, k, hij, hjk⟩
  have hik := lt_of_lt_of_le hij (h.valid j)
  have miss : ∀ {i j : ι}, u i < l j → ∀ {t}, hits l u i t → hits l u j t → False :=
    fun d _ ei ej => (not_lt_of_ge (ej.1.trans ei.2)) d
  rcases hc i with ix | iy
  · rcases hc j with jx | jy
    · exact miss hij ix jx
    · rcases hc k with kx | ky
      · exact miss (hik.trans hjk) ix kx
      · exact miss hjk jy ky
  · rcases hc j with jx | jy
    · rcases hc k with kx | ky
      · exact miss hjk jx kx
      · exact miss (hik.trans hjk) iy ky
    · exact miss hij iy jy

theorem two_points (h : Data l u a b) : cover l u ↔ ¬ triple l u :=
  ⟨avoid h, fun no => ⟨a, b, canonical h no⟩⟩

theorem bracket (h : Data l u a b) (pos : a < b) (ord : x ≤ y)
    (c : ∀ i, hits l u i x ∨ hits l u i y) : x ≤ a ∧ b ≤ y := by
  have ha : x ≤ a := by
    apply h.bot.2
    rintro _ ⟨i, rfl⟩
    exact (c i).elim (fun p => p.2) (fun p => ord.trans p.2)
  have sup : b ≤ max a y := by
    apply h.top.2
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨i, rfl⟩
    · exact le_max_left _ _
    · apply le_trans _ (le_max_right _ _)
      exact (c i).elim (fun p => p.1.trans ord) (fun p => p.1)
  exact ⟨ha, (le_max_iff.mp sup).resolve_left (not_le_of_gt pos)⟩

def feasible (ok : Set ι → Prop) (l u : ι → K) :=
  ∃ s : Set ι, ok s ∧ ∃ x y : K, x ≤ y ∧
    (∀ i ∈ s, hits l u i x) ∧ (∀ i ∉ s, hits l u i y)

def separates (ok : Set ι → Prop) (l u : ι → K) (a b : K) :=
  ∃ s : Set ι, ok s ∧ (∀ i, u i < b → i ∈ s) ∧ (∀ i ∈ s, l i ≤ a)

theorem separation (h : Data l u a b) (pos : a < b) (ok : Set ι → Prop) :
    feasible ok l u ↔ separates ok l u a b := by
  constructor
  · rintro ⟨s, hs, x, y, ord, hx, hy⟩
    have hc : ∀ i, hits l u i x ∨ hits l u i y := by
      intro i
      by_cases e : i ∈ s
      · exact Or.inl (hx i e)
      · exact Or.inr (hy i e)
    obtain ⟨px, py⟩ := bracket h pos ord hc
    exact ⟨s, hs, fun i e => by
      by_contra f
      exact (not_lt_of_ge (py.trans (hy i f).2)) e,
      fun i e => (hx i e).1.trans px⟩
  · rintro ⟨s, hs, inside, outside⟩
    exact ⟨s, hs, a, b, le_of_lt pos, fun i e => ⟨outside i e, left h i⟩,
      fun i e => ⟨right h i, not_lt.mp (fun d => e (inside i d))⟩⟩

theorem one (h : Data l u a b) (eq : a = b) : ∀ i, hits l u i a :=
  fun i => ⟨(right h i).trans_eq eq.symm, left h i⟩

/-- If every cut which has a positive gap in the upper coordinate is allowed,
    failure of separation forces the supremum of the low piece to be b. -/
theorem approach (h : Data l u a b) (no : ¬ triple l u)
    {ok : Set ι → Prop}
    (admit : ∀ c < b, (∀ i, u i < b → u i ≤ c) → ok {i | u i < b})
    (fail : ¬ separates ok l u a b) :
    IsLUB (u '' {i | u i < b}) b := by
  constructor
  · rintro _ ⟨i, e, rfl⟩
    exact le_of_lt e
  · intro c bound
    by_contra bad
    have hc := admit c (lt_of_not_ge bad) (fun i e => bound ⟨i, e, rfl⟩)
    apply fail
    refine ⟨_, hc, fun _ e => e, ?_⟩
    intro i hi
    have : u i < b := hi
    exact ((canonical h no i).resolve_right (fun p => (not_lt_of_ge p.2) this)).1

#print axioms left
#print axioms right
#print axioms ends
#print axioms gap
#print axioms canonical
#print axioms avoid
#print axioms two_points
#print axioms bracket
#print axioms separation
#print axioms one
#print axioms approach
end Switching.Intervals
