import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset

/-!
Orbit compression of one normalized table over any linearly ordered field.

Ilmar Yunusov, 2026. MIT.
G acts on actions A and old responses Z. Neither G nor A needs to be finite.
No assumption is made about reachability in a global online sampling policy.
-/
namespace OrbitCost
noncomputable section
open scoped Classical

variable (G : Type*) {A Z : Type*} [Group G] [MulAction G A] [MulAction G Z]

/-- Diagonal orbit relation on cells. -/
def Rel (a : A) (z : Z) (b : A) (t : Z) : Prop :=
  ∃ g : G, g • a = b ∧ g • z = t

theorem self (a : A) (z : Z) : Rel G a z a z := ⟨1,one_smul _ _,one_smul _ _⟩

theorem rev {a b : A} {z t : Z} (h : Rel G a z b t) : Rel G b t a z := by
  obtain ⟨g,rfl,rfl⟩ := h
  exact ⟨g⁻¹, inv_smul_smul g _, inv_smul_smul g _⟩

theorem chain {a b d : A} {z t u : Z} (hab : Rel G a z b t) (hbd : Rel G b t d u) :
    Rel G a z d u := by
  obtain ⟨g,rfl,rfl⟩ := hab
  obtain ⟨h,rfl,rfl⟩ := hbd
  exact ⟨h*g, (smul_smul _ _ _).symm, (smul_smul _ _ _).symm⟩

theorem act (g : G) (a : A) (z : Z) : Rel G a z (g • a) (g • z) :=
  ⟨g,rfl,rfl⟩

/-- At a corner, neither the whole column nor the whole row lies in one orbit. -/
def Corner (a : A) (z : Z) : Prop :=
  (∃ b, ¬ Rel G a z b z) ∧ (∃ t, ¬ Rel G a z a t)

def Columns (A Z : Type*) [MulAction G A] [MulAction G Z] : Prop :=
  ∀ (z : Z) (a b : A), Rel G a z b z

def Rows (A Z : Type*) [MulAction G A] [MulAction G Z] : Prop :=
  ∀ (a : A) (z t : Z), Rel G a z a t

/-- In a nonsingleton orbit partition of a column, every cell has a mate
in a different block. -/
theorem other {a b : A} {z : Z} (hab : ¬ Rel G a z b z) (x : A) :
    ∃ y, ¬ Rel G x z y z := by
  by_cases h : Rel G x z a z
  · exact ⟨b, fun h' => hab (chain G (rev G h) h')⟩
  · exact ⟨a,h⟩

theorem dichotomy :
    (¬ ∃ (a : A) (z : Z), Corner G a z) ↔ Columns G A Z ∨ Rows G A Z := by
  constructor
  · intro hn
    by_cases h : Columns G A Z
    · exact Or.inl h
    · unfold Columns at h
      push_neg at h
      obtain ⟨z,a,b,hab⟩ := h
      right
      intro x u v
      have all (t : Z) : Rel G x z x t := by
        by_contra ht
        exact hn ⟨x,z,other G hab x,t,ht⟩
      exact chain G (rev G (all u)) (all v)
  · rintro (hc | hr) ⟨a,z,⟨b,hb⟩,⟨t,ht⟩⟩
    · exact hb (hc z a b)
    · exact ht (hr a z t)

/-- A corner always has a distinct orbit meeting the same column at another
corner. An arbitrary witness b in the definition need not be such a corner. -/
theorem second {a : A} {z : Z} (h : Corner G a z) :
    ∃ b, ¬ Rel G a z b z ∧ Corner G b z := by
  obtain ⟨⟨b,hb⟩,⟨t,ht⟩⟩ := h
  by_cases he : Rel G b z b t
  · obtain ⟨g,_,hz⟩ := he
    let x := g⁻¹ • a
    have hu : Rel G x z a t := ⟨g,smul_inv_smul _ _,hz⟩
    have hn : ¬ Rel G a z x z := fun e => ht (chain G e hu)
    have hv : Rel G x (g⁻¹ • z) a z :=
      ⟨g,smul_inv_smul _ _,smul_inv_smul _ _⟩
    exact ⟨x, hn, ⟨a,fun e => hn (rev G e)⟩, g⁻¹ • z,
      fun e => ht (rev G (chain G (rev G hu) (chain G e hv)))⟩
  · exact ⟨b,hb,⟨a,fun e => hb (rev G e)⟩,t,he⟩

theorem flip {a b : A} {z t : Z} (h : Rel G a z b t) : Rel G z a t b := by
  obtain ⟨g,x,y⟩ := h
  exact ⟨g,y,x⟩

theorem transpose {a : A} {z : Z} (h : Corner G a z) : Corner G z a := by
  obtain ⟨⟨b,hb⟩,⟨t,ht⟩⟩ := h
  exact ⟨⟨t,fun e => ht (flip G e)⟩,⟨b,fun e => hb (flip G e)⟩⟩

variable [Fintype Z]

/-- The responses in row b that belong to the orbit of (a,z). -/
def block (a : A) (z : Z) (b : A) : Finset Z :=
  univ.filter (fun t => Rel G a z b t)

theorem mem (a b : A) (z t : Z) : t ∈ block G a z b ↔ Rel G a z b t := by
  simp [block]

theorem own (a : A) (z : Z) : z ∈ block G a z a := (mem G a a z z).2 (self G a z)

def spanSize (a : A) (z : Z) : ℕ := (block G a z a).card

theorem pos (a : A) (z : Z) : 0 < spanSize G a z :=
  card_pos.mpr ⟨z,own G a z⟩

theorem smallest (hc : ∃ (a : A) (z : Z), Corner G a z) :
    ∃ k : ℕ, IsLeast {k | ∃ (a : A) (z : Z), Corner G a z ∧ spanSize G a z = k} k := by
  let P := fun k => ∃ (a : A) (z : Z), Corner G a z ∧ spanSize G a z = k
  have hp : ∃ k, P k := by
    obtain ⟨a,z,h⟩ := hc
    exact ⟨_,a,z,h,rfl⟩
  exact ⟨Nat.find hp, Nat.find_spec hp, fun _ h => Nat.find_min' hp h⟩


def MinSize (A Z : Type*) [MulAction G A] [MulAction G Z] [Fintype Z] (k : ℕ) :=
  IsLeast {s | ∃ (a : A) (z : Z), Corner G a z ∧ spanSize G a z = s} k

theorem size_bounds {k : ℕ} (hm : MinSize G A Z k) :
    0 < k ∧ k+k ≤ Fintype.card Z := by
  obtain ⟨a,z,hc,hk⟩ := hm.1
  obtain ⟨t,hzt,hct⟩ := second G (transpose G hc)
  have hd : Disjoint (block G a z a) (block G a t a) := by
    refine disjoint_left.mpr ?_
    intro x hzx htx
    exact hzt (flip G (chain G ((mem _ _ _ _ _).mp hzx)
      (rev G ((mem _ _ _ _ _).mp htx))))
  have hu := card_le_univ (block G a z a ∪ block G a t a)
  rw [card_union_of_disjoint hd] at hu
  exact ⟨hk ▸ pos G a z, (Nat.add_le_add (Nat.le_of_eq hk.symm)
    (hm.2 ⟨a,t,transpose G hct,rfl⟩)).trans hu⟩

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def Law (p : A → Z → F) : Prop :=
  (∀ a z, 0 ≤ p a z) ∧ (∀ a, ∑ z, p a z = 1) ∧
  ∀ (g : G) a z, p (g • a) (g • z) = p a z

omit [IsStrictOrderedRing F] in
theorem same {p : A → Z → F} (hp : Law G p) {a b : A} {z t : Z}
    (h : Rel G a z b t) : p a z = p b t := by
  obtain ⟨g,rfl,rfl⟩ := h
  exact (hp.2.2 g a z).symm

theorem mass_bound {p : A → Z → F} (hp : Law G p) (a : A) (z : Z) :
    p a z ≤ 1 / (spanSize G a z : F) := by
  have hn : (0 : F) < spanSize G a z := Nat.cast_pos.mpr (pos G a z)
  rw [le_div_iff₀ hn,mul_comm]
  calc
    (spanSize G a z : F) * p a z = ∑ _ ∈ block G a z a, p a z := by
      simp only [spanSize,sum_const,nsmul_eq_mul]
    _ = ∑ t ∈ block G a z a, p a t :=
      sum_congr rfl fun t e => same G hp ((mem G _ _ _ _).mp e)
    _ ≤ ∑ t, p a t :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => hp.1 a t
    _ = 1 := hp.2.1 a

theorem flat {p : A → Z → F} (hp : Law G p) {a : A} {z : Z}
    (h : ∀ t, Rel G a z a t) : p a z = 1 / (Fintype.card Z : F) := by
  have hn : (0 : F) < Fintype.card Z :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  rw [eq_div_iff hn.ne', mul_comm]
  calc
    (Fintype.card Z : F) * p a z = ∑ _ : Z, p a z := by simp
    _ = ∑ t, p a t := sum_congr rfl fun t _ => same G hp (h t)
    _ = 1 := hp.2.1 a


omit [Fintype Z] in
theorem move_rel (a x : A) (z t : Z) (g : G) :
    Rel G a z x t ↔ Rel G a z (g • x) (g • t) :=
  ⟨fun h => chain G h (act G g x t),fun h => chain G h (rev G (act G g x t))⟩

omit [Fintype Z] in
theorem move_any (a x : A) (z : Z) (g : G) :
    (∃ t, Rel G a z x t) ↔ (∃ t, Rel G a z (g • x) t) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,(move_rel G _ _ _ _ g).mp h⟩
  · rintro ⟨t,h⟩
    refine ⟨g⁻¹ • t,(move_rel G _ _ _ _ g).mpr ?_⟩
    rwa [smul_inv_smul]

omit [Fintype Z] in
theorem move_missing (a x : A) (z : Z) (g : G) :
    (∃ t, ¬ Rel G a z x t) ↔ (∃ t, ¬ Rel G a z (g • x) t) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,fun he => h ((move_rel G _ _ _ _ g).mpr he)⟩
  · rintro ⟨t,h⟩
    refine ⟨g⁻¹ • t,fun he => h ?_⟩
    simpa only [smul_inv_smul] using (move_rel G _ _ _ _ g).mp he

/-- Prefer the orbit of (a,z). In a row missing this orbit, avoid the
orbit of (b,z) whenever possible. -/
def support (a b : A) (z : Z) (x : A) : Finset Z :=
  if ∃ t, Rel G a z x t then block G a z x
  else if ∃ t, ¬ Rel G b z x t then univ.filter (fun t => ¬ Rel G b z x t)
  else univ

theorem support_nonempty (a b : A) (z : Z) (x : A) :
    (support G a b z x).Nonempty := by
  unfold support
  split
  · next h =>
      obtain ⟨t,ht⟩ := h
      exact ⟨t,(mem G a x z t).mpr ht⟩
  · split
    · next h =>
        obtain ⟨t,ht⟩ := h
        exact ⟨t,mem_filter.mpr ⟨mem_univ t,ht⟩⟩
    · exact ⟨z,mem_univ z⟩

theorem support_move (a b : A) (z : Z) (x : A) (t : Z) (g : G) :
    t ∈ support G a b z x ↔ g • t ∈ support G a b z (g • x) := by
  unfold support
  simp only [← move_any G a x z g, ← move_missing G b x z g]
  split
  · simp only [mem, move_rel G a x z t g]
  · split
    · simp only [mem_filter, mem_univ, true_and, move_rel G b x z t g]
    · simp

theorem support_count (a b : A) (z : Z) (x : A) (g : G) :
    (support G a b z x).card = (support G a b z (g • x)).card :=
  card_equiv (MulAction.toPerm g) (fun t => support_move G a b z x t g)

def witness (a b : A) (z : Z) (x : A) (t : Z) : F :=
  if t ∈ support G a b z x then 1 / ((support G a b z x).card : F) else 0

theorem witness_law (a b : A) (z : Z) : Law G (witness (F := F) G a b z) := by
  refine ⟨?_,?_,?_⟩
  · intro x t
    unfold witness
    split
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  · intro x
    have hn : (0 : F) < (support G a b z x).card :=
      Nat.cast_pos.mpr (card_pos.mpr (support_nonempty G a b z x))
    unfold witness
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_div_assoc,
        mul_one, div_self hn.ne']
  · intro g x t
    unfold witness
    simp only [← support_move G a b z x t g, ← support_count G a b z x g]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem witness_high (a b : A) (z : Z) :
    witness (F := F) G a b z a z = 1 / (spanSize G a z : F) := by
  have he : ∃ t, Rel G a z a t := ⟨z,self G a z⟩
  unfold witness support
  rw [if_pos he, if_pos (own G a z)]
  rfl

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem witness_low {a b : A} {z : Z} (hne : ¬ Rel G a z b z)
    (ht : ∃ t, ¬ Rel G b z b t) : witness (F := F) G a b z b z = 0 := by
  refine if_neg ?_
  unfold support
  split
  · exact fun hz => hne ((mem G _ _ _ _).mp hz)
  · exact fun hz => (mem_filter.mp hz).2 (self G b z)


/-- The worst possible directed discrepancy for a specified ordered pair of rows. -/
def price (a b : A) (z : Z) : F :=
  if Rel G a z b z then 0
  else 1 / (spanSize G a z : F) -
    if ∃ t, ¬ Rel G b z b t then 0 else 1 / (Fintype.card Z : F)

theorem pair_maximum (a b : A) (z : Z) :
    IsGreatest {d : F | ∃ p : A → Z → F, Law G p ∧ p a z - p b z = d}
      (price (F := F) G a b z) := by
  constructor
  · have hw := witness_law (F := F) G a b z
    refine ⟨_, hw, ?_⟩
    unfold price
    by_cases h : Rel G a z b z
    · rw [if_pos h, same G hw h, sub_self]
    rw [if_neg h, witness_high]
    by_cases ht : ∃ t, ¬ Rel G b z b t
    · rw [if_pos ht, witness_low (F := F) G h ht]
    · rw [if_neg ht, flat G hw (not_exists_not.mp ht)]
  · rintro d ⟨p,hp,rfl⟩
    unfold price
    by_cases h : Rel G a z b z
    · rw [if_pos h, same G hp h, sub_self]
    rw [if_neg h]
    apply sub_le_sub (mass_bound G hp a z)
    by_cases ht : ∃ t, ¬ Rel G b z b t
    · rw [if_pos ht]
      exact hp.1 b z
    · rw [if_neg ht, flat G hp (not_exists_not.mp ht)]

/-- On any prescribed corner the upper bound is attained against a suitable row. -/
theorem corner_witness {a : A} {z : Z} (hc : Corner G a z) :
    ∃ (p : A → Z → F) (b : A), Law G p ∧
        p a z = 1 / (spanSize G a z : F) ∧ p b z = 0 := by
  obtain ⟨b,hb,hb'⟩ := second G hc
  exact ⟨_,b,witness_law (F := F) G a b z,witness_high (F := F) G a b z,witness_low (F := F) G hb hb'.2⟩

def Tied (p : A → Z → F) := ∀ a b z, p a z = p b z

theorem universal :
    (∀ p : A → Z → F, Law G p → Tied p) ↔ Columns G A Z ∨ Rows G A Z := by
  constructor
  · intro ht
    apply (dichotomy G).mp
    rintro ⟨a,z,hc⟩
    obtain ⟨p,b,hp,ha,hb⟩ := corner_witness (F := F) G hc
    have h := ht p hp a b z
    rw [ha,hb] at h
    exact (ne_of_gt (div_pos zero_lt_one (Nat.cast_pos.mpr (pos G a z)))) h
  · rintro (hc | hr) p hp a b z
    · exact same G hp (hc z a b)
    · exact (flat G hp (hr a z)).trans (flat G hp (hr b z)).symm

def Discrepancies (A Z : Type*) [MulAction G A] [MulAction G Z] [Fintype Z] : Set F :=
  {d | ∃ (p : A → Z → F) (a b : A) (z : Z), Law G p ∧ |p a z - p b z| = d}

theorem variable_ceiling {k : ℕ} (hm : MinSize G A Z k) {p : A → Z → F}
    (hp : Law G p) {a b : A} {z : Z} (hab : ¬ Rel G a z b z) :
    p a z ≤ 1 / (k : F) := by
  have hn := size_bounds G hm
  have hk : (0 : F) < k := Nat.cast_pos.mpr hn.1
  have hk' : k ≤ spanSize G a z := by
    by_cases ht : ∃ t, ¬ Rel G a z a t
    · exact hm.2 ⟨a,z,⟨⟨b,hab⟩,ht⟩,rfl⟩
    · have h : block G a z a = univ :=
        eq_univ_of_forall fun t => (mem G _ _ _ _).mpr (not_exists_not.mp ht t)
      rw [spanSize,h,card_univ]
      exact (Nat.le_add_right k k).trans hn.2
  have hs : (0 : F) < spanSize G a z := Nat.cast_pos.mpr (pos G a z)
  refine (mass_bound G hp a z).trans ?_
  rw [div_le_div_iff₀ hs hk,one_mul,one_mul]
  exact Nat.cast_le.mpr hk'

theorem upper {k : ℕ} (hm : MinSize G A Z k) {p : A → Z → F} (hp : Law G p)
    (a b : A) (z : Z) : p a z - p b z ≤ 1 / (k : F) := by
  have hn := size_bounds G hm
  have hk : (0 : F) < k := Nat.cast_pos.mpr hn.1
  by_cases hab : Rel G a z b z
  · rw [same G hp hab,sub_self]
    exact (div_pos zero_lt_one hk).le
  exact (sub_le_self _ (hp.1 b z)).trans (variable_ceiling G hm hp hab)

/-- The sharp modulus of failure of the cross-action identification. -/
theorem global_maximum {k : ℕ} (hm : MinSize G A Z k) :
    IsGreatest (Discrepancies (F := F) G A Z) (1 / (k : F)) := by
  constructor
  · obtain ⟨a,z,hc,rfl⟩ := hm.1
    obtain ⟨p,b,hp,ha,hb⟩ := corner_witness (F := F) G hc
    refine ⟨p,a,b,z,hp,?_⟩
    rw [hb,sub_zero,abs_of_nonneg (hp.1 a z),ha]
  · rintro d ⟨p,a,b,z,hp,rfl⟩
    exact abs_le.mpr ⟨by linarith [upper G hm hp b a z],upper G hm hp a b z⟩


def PositiveGaps (A Z : Type*) [MulAction G A] [MulAction G Z] [Fintype Z] : Set F :=
  {d | ∃ (p : A → Z → F) (a b : A) (z : Z),
     Law G p ∧ (∀ x t, 0 < p x t) ∧ |p a z - p b z| = d}

theorem mix {p : A → Z → F} (hp : Law G p) (z : Z) {u : F} (hu : 0 ≤ u) (hv : u < 1) :
    ∃ r : A → Z → F, Law G r ∧ (∀ x t, 0 < r x t) ∧
      ∀ a b t, r a t - r b t = u * (p a t - p b t) := by
  let d : F := (1-u) / (Fintype.card Z : F)
  have hn : (0 : F) < Fintype.card Z :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have hd : 0 < d := div_pos (sub_pos.mpr hv) hn
  have hr (x : A) (t : Z) : 0 < u * p x t + d := add_pos_of_nonneg_of_pos
    (mul_nonneg hu (hp.1 _ _)) hd
  refine ⟨fun x t => u * p x t + d, ⟨fun x t => (hr x t).le,?_,?_⟩,hr,?_⟩
  · intro x
    rw [sum_add_distrib, ← mul_sum, hp.2.1, mul_one, sum_const, card_univ, nsmul_eq_mul]
    dsimp [d]
    rw [mul_div_cancel₀ _ hn.ne']
    ring
  · intro g x t
    simp only [hp.2.2]
  · intro a b t
    ring

theorem positive_interval {k : ℕ} (hm : MinSize G A Z k) {d : F} (hd : 0 ≤ d)
    (hu : d < 1 / (k : F)) : d ∈ PositiveGaps (F := F) G A Z := by
  have hk : (0 : F) < k := Nat.cast_pos.mpr (size_bounds G hm).1
  obtain ⟨a,z,hc,h⟩ := hm.1
  obtain ⟨p,b,hp,ha,hb⟩ := corner_witness (F := F) G hc
  rw [h] at ha
  obtain ⟨r,hr,hpos,hgap⟩ := mix G hp z (mul_nonneg hd hk.le) ((lt_div_iff₀ hk).mp hu)
  refine ⟨r,a,b,z,hr,hpos,?_⟩
  rw [hgap,ha,hb,sub_zero,← mul_div_assoc, mul_one, mul_div_cancel_right₀ _ hk.ne',
      abs_of_nonneg hd]

theorem strict_upper {k : ℕ} (hm : MinSize G A Z k) {p : A → Z → F}
    (hp : Law G p) (hpos : ∀ a z, 0 < p a z) (a b : A) (z : Z) :
    p a z - p b z < 1 / (k : F) := by
  have hn := size_bounds G hm
  have hk : (0 : F) < k := Nat.cast_pos.mpr hn.1
  by_cases hab : Rel G a z b z
  · rw [same G hp hab,sub_self]
    exact div_pos zero_lt_one hk
  exact (sub_lt_self _ (hpos b z)).trans_le (variable_ceiling G hm hp hab)

/-- The entire interval in any linearly ordered field can be specified, including its endpoint behaviour. -/
theorem positive_exact {k : ℕ} (hm : MinSize G A Z k) :
    PositiveGaps (F := F) G A Z = {d : F | 0 ≤ d ∧ d < 1 / (k : F)} := by
  ext d
  constructor
  · rintro ⟨p,a,b,z,hp,hpos,rfl⟩
    exact ⟨abs_nonneg _,abs_lt.mpr ⟨by linarith [strict_upper G hm hp hpos b a z],
      strict_upper G hm hp hpos a b z⟩⟩
  · exact fun h => positive_interval G hm h.1 h.2

theorem nonnegative_exact {k : ℕ} (hm : MinSize G A Z k) :
    Discrepancies (F := F) G A Z = {d : F | 0 ≤ d ∧ d ≤ 1 / (k : F)} := by
  ext d
  constructor
  · intro h
    refine ⟨?_,(global_maximum (F := F) G hm).2 h⟩
    obtain ⟨p,a,b,z,_,rfl⟩ := h
    exact abs_nonneg _
  · rintro ⟨hl,hu⟩
    obtain he | he := lt_or_eq_of_le hu
    · obtain ⟨p,a,b,z,hp,_,hd⟩ := positive_interval G hm hl he
      exact ⟨p,a,b,z,hp,hd⟩
    · exact he.symm ▸ (global_maximum (F := F) G hm).1


/-- The same criterion applies if every entry must be strictly positive. -/
theorem positive_universal :
    (∀ p : A → Z → F, Law G p → (∀ a z, 0 < p a z) → Tied p) ↔
      Columns G A Z ∨ Rows G A Z := by
  constructor
  · intro ht
    apply (dichotomy G).mp
    intro hc
    obtain ⟨k,hm⟩ := smallest G hc
    have hk : (0 : F) < k := Nat.cast_pos.mpr (size_bounds G hm).1
    have he := div_pos (show (0 : F) < 1 from zero_lt_one) hk
    have two : (0 : F) < 2 := by exact zero_lt_two
    have hh := div_pos he two
    have hsmall : (1 / (k : F)) / 2 < 1 / (k : F) := by
      rw [div_lt_iff₀ two]
      linarith
    obtain ⟨p,a,b,z,hp,hpos,hd⟩ := positive_interval G hm hh.le hsmall
    rw [ht p hp hpos a b z,sub_self,abs_zero] at hd
    exact hh.ne hd
  · exact fun h p hp _ => (universal G).mpr h p hp

omit [Fintype Z] [IsStrictOrderedRing F] [LinearOrder F] [Field F] in
/-- A fixed equivariant table admits one invariant value per old response
orbit if and only if erasing the action is lossless, including zero entries. -/
theorem factor [Nonempty A] {p : A → Z → F}
    (hp : ∀ (g : G) a z, p (g • a) (g • z) = p a z) :
    (∃ h : Z → F, (∀ (g : G) z, h (g • z) = h z) ∧ ∀ a z, p a z = h z) ↔ Tied p := by
  constructor
  · rintro ⟨h,_,hh⟩ a b z
    exact (hh a z).trans (hh b z).symm
  · intro ht
    obtain ⟨b⟩ := ‹Nonempty A›
    refine ⟨p b,?_,fun a z => ht a b z⟩
    exact fun g z => (ht b (g • b) (g • z)).trans (hp g b z)

/-- Restricting to a proper invariant part of the columns without imposing
row sums there removes the second branch of the dichotomy. -/
theorem subblock_price {B : Set Z} (hB : ∀ (g : G) z, z ∈ B → g • z ∈ B)
    (ht : ∃ t, t ∉ B) {a b : A} {z : Z} (hz : z ∈ B) (hab : ¬ Rel G a z b z) :
    IsGreatest {d : F | ∃ p : A → Z → F, Law G p ∧ p a z - p b z = d}
      (1 / (spanSize G a z : F)) := by
  obtain ⟨t,ht⟩ := ht
  have hex : ∃ u, ¬ Rel G b z b u := by
    refine ⟨t,?_⟩
    rintro ⟨g,_,rfl⟩
    exact ht (hB g z hz)
  have he := pair_maximum (F := F) G a b z
  rwa [price, if_neg hab, if_pos hex, sub_zero] at he

theorem subblock_universal {B : Set Z} (hB : ∀ (g : G) z, z ∈ B → g • z ∈ B)
    (ht : ∃ t, t ∉ B) :
    (∀ p : A → Z → F, Law G p → ∀ a b z, z ∈ B → p a z = p b z) ↔
      (∀ a b : A, ∀ z ∈ B, Rel G a z b z) := by
  constructor
  · intro hu a b z hz
    by_contra hn
    obtain ⟨p,hp,he⟩ := (subblock_price (F := F) G hB ht hz hn).1
    rw [hu p hp a b z hz,sub_self] at he
    exact (div_pos zero_lt_one (Nat.cast_pos.mpr (pos G a z))).ne he
  · exact fun h _ hp a b z hz => same G hp (h a b z hz)

omit [IsStrictOrderedRing F] in
theorem equal_block_totals {B : Set Z} (hB : ∀ (g : G) z, z ∈ B → g • z ∈ B)
    (ha : ∀ a b : A, ∃ g : G, g • a = b) {p : A → Z → F} (hp : Law G p) (a b : A) :
    (∑ z, if z ∈ B then p a z else 0) = ∑ z, if z ∈ B then p b z else 0 := by
  obtain ⟨g,rfl⟩ := ha a b
  have ih (z : Z) : g • z ∈ B ↔ z ∈ B :=
    ⟨fun h => by simpa only [inv_smul_smul] using hB g⁻¹ _ h,hB g z⟩
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm g)
    (fun z => if z ∈ B then p (g • a) z else 0))
  refine sum_congr rfl fun z _ => ?_
  change (if z ∈ B then p a z else 0) = if g • z ∈ B then p (g • a) (g • z) else 0
  simp only [ih,hp.2.2]

/-- Any equivariant embedding of at least two actions into the response
set gives maximum possible discrepancy. For old histograms use a multiple
of the point mass on each action if all these histograms are allowed. -/
theorem embedding {a b : A} (hne : a ≠ b) (mark : A → Z)
    (hi : Function.Injective mark) (he : ∀ (g : G) x, mark (g • x) = g • mark x) :
    MinSize G A Z 1 := by
  have trivial (t : Z) (h : Rel G a (mark a) a t) : t = mark a := by
    obtain ⟨g,ha,rfl⟩ := h
    rw [← he, ha]
  have hc : Corner G a (mark a) := by
    refine ⟨⟨b,?_⟩,⟨mark b,fun h => hne (hi (trivial _ h).symm)⟩⟩
    rintro ⟨g,ha,hz⟩
    exact hne (hi (by rw [← ha,he,hz]))
  have hcard : block G a (mark a) a = {mark a} := by
    ext t
    rw [mem,mem_singleton]
    exact ⟨trivial t,fun h => h.symm ▸ self G a (mark a)⟩
  refine ⟨⟨a,mark a,hc,by rw [spanSize,hcard,card_singleton]⟩,?_⟩
  rintro k ⟨x,t,_,rfl⟩
  exact pos G x t

theorem maximal_range {a b : A} (hne : a ≠ b) (mark : A → Z)
    (hi : Function.Injective mark) (he : ∀ (g : G) x, mark (g • x) = g • mark x) :
    Discrepancies (F := F) G A Z = {d : F | 0 ≤ d ∧ d ≤ 1} ∧
    PositiveGaps (F := F) G A Z = {d : F | 0 ≤ d ∧ d < 1} := by
  have hm := embedding G hne mark hi he
  rw [nonnegative_exact G hm,positive_exact G hm,Nat.cast_one,div_one]
  exact ⟨rfl,rfl⟩


section Coordinate
variable {V : Type*} (score : A → Z → V)
  (invariant : ∀ (g : G) a z, score (g • a) (g • z) = score a z)
  (varies : ∀ z, ∃ a b, score a z ≠ score b z)
  (distinguishes : ∀ z t, (∀ a, score a z = score a t) → z = t)

include invariant varies in
omit [Fintype Z] in
theorem split_column (z : Z) (x : A) : ∃ y, ¬ Rel G x z y z := by
  obtain ⟨a,b,h⟩ := varies z
  apply other G (a := a) (b := b) _ x
  rintro ⟨g,ha,hz⟩
  exact h ((invariant g a z).symm.trans (by rw [ha,hz]))

include invariant varies distinguishes in
omit [Fintype Z] in
theorem score_corner {z t : Z} (hne : z ≠ t) :
    ∃ (a : A) (y : Z), Corner G a y := by
  have hn : ¬ ∀ a, score a z = score a t := fun h => hne (distinguishes z t h)
  push_neg at hn
  obtain ⟨a,ha⟩ := hn
  refine ⟨a,z,split_column G score invariant varies z a,t,?_⟩
  rintro ⟨g,hg,hz⟩
  exact ha ((invariant g a z).symm.trans (by rw [hg,hz]))

include invariant varies distinguishes in
/-- For old histograms use score(a,z) = z(a). If every column is nonconstant
and there are two columns, k can be read off from all cells, without first
finding corners. This also applies to the strictly positive interval. -/
theorem coordinate_minimum {z t : Z} (hne : z ≠ t) :
    ∃ k : ℕ, MinSize G A Z k ∧
      IsLeast {s | ∃ (x : A) (u : Z), spanSize G x u = s} k := by
  obtain ⟨k,hm⟩ := smallest G (score_corner G score invariant varies distinguishes hne)
  obtain ⟨a,y,_,he⟩ := hm.1
  refine ⟨k,hm,⟨a,y,he⟩,?_⟩
  rintro n ⟨x,u,rfl⟩
  by_cases hr : ∀ v, Rel G x u x v
  · have hb : block G x u x = univ := by
      ext v
      exact iff_of_true ((mem G _ _ _ _).mpr (hr v)) (mem_univ v)
    rw [spanSize,hb,card_univ]
    exact (Nat.le_add_right k k).trans (size_bounds G hm).2
  push_neg at hr
  exact hm.2 ⟨x,u,⟨split_column G score invariant varies u x,hr⟩,rfl⟩

end Coordinate
end
end OrbitCost
