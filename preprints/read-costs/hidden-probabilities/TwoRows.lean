import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Preserving the barycentre of the whole read table.

Ilmar Yunusov, 2026. MIT.
All actions have a common read mass. The upper bound allows arbitrary
finite mixtures and varying read mass. Two components with the original
read mass suffice, even when both entries are in one row. This is a local
statement. It does not assert that a hidden input prefix can be identified.
-/
namespace TwoRows
open Finset
noncomputable section
open scoped Classical

variable {F A Y : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Fintype Y]

structure Table (r : F) (p : A → Y → F) : Prop where
  pos : ∀ a y, 0 ≤ p a y
  mass : ∀ a, ∑ y, p a y = r

variable {r : F} {p : A → Y → F}

theorem Table.le (h : Table r p) (a : A) (y : Y) : p a y ≤ r := by
  rw [← h.mass a]
  exact single_le_sum (fun z _ => h.pos a z) (mem_univ y)

def Interval (r u v : F) : Set F :=
  {d | |u-v| ≤ d ∧ d ≤ min (u+v) (2*r-u-v)}

def Pair (r u v d : F) : Prop :=
  ∃ (θ l h : F), 0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ l ∧ h ≤ r ∧ h-l = d ∧
    h+l = u+v ∧ θ*h + (1-θ)*l = u ∧ θ*l + (1-θ)*h = v

theorem swap {u v d : F} (hd : d ∈ Interval r u v) (hd0 : 0 < d) : Pair r u v d := by
  obtain ⟨hl,hu⟩ := hd
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hu
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  have ht : 0 < 2*d := by linarith
  refine ⟨(d+u-v)/(2*d),(u+v-d)/2,(u+v+d)/2,
    div_nonneg (by linarith) ht.le,(div_le_iff₀ ht).mpr (by linarith),
    by linarith, by linarith, by ring, by ring,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- All finite decompositions of the given table, even when individual
components have different common masses. -/
def Mixtures (p : A → Y → F) (a b : A) (y z : Y) : Set F :=
  {d | ∃ (S : Type) (fs : Fintype S) (w m : S → F) (q : S → A → Y → F),
    letI := fs
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Table (m i) (q i)) ∧
    (∀ x t, ∑ i, w i * q i x t = p x t) ∧
    ∑ i, w i * |q i a y - q i b z| = d}

/-- At most two components. Same row mass, same pair sum, and same
absolute discrepancy in *each* component. -/
def Two (r : F) (p : A → Y → F) (a b : A) (y z : Y) : Set F :=
  {d | ∃ (θ : F) (q₁ q₂ : A → Y → F), 0 ≤ θ ∧ θ ≤ 1 ∧ Table r q₁ ∧ Table r q₂ ∧
    (∀ x t, θ * q₁ x t + (1-θ) * q₂ x t = p x t) ∧
    q₁ a y + q₁ b z = p a y + p b z ∧ q₂ a y + q₂ b z = p a y + p b z ∧
    |q₁ a y - q₁ b z| = d ∧ |q₂ a y - q₂ b z| = d}

theorem bound (hp : Table r p) (a b : A) (y z : Y) :
    Mixtures p a b y z ⊆ Interval r (p a y) (p b z) := by
  rintro d ⟨S,fs,w,m,q,hw,_,hq,he,rfl⟩
  letI := fs
  have hr : ∑ i, w i * m i = r := by
    calc
      _ = ∑ i, ∑ t, w i * q i a t :=
        sum_congr rfl fun i _ => by rw [← mul_sum,(hq i).mass a]
      _ = _ := by rw [sum_comm]; simp only [he,hp.mass]
  have hs (i : S) : |q i a y-q i b z| ≤ q i a y+q i b z :=
    abs_le.mpr ⟨by linarith [(hq i).pos a y],by linarith [(hq i).pos b z]⟩
  have ht (i : S) : |q i a y-q i b z| ≤ 2*m i-q i a y-q i b z :=
    abs_le.mpr ⟨by linarith [(hq i).le b z],by linarith [(hq i).le a y]⟩
  constructor
  · rw [← he,← he b z,← sum_sub_distrib]
    refine abs_le.mpr ⟨?_,?_⟩
    · rw [← sum_neg_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub,← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (hw i)
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (hw i)
  refine le_min ?_ ?_
  · rw [← he,← he b z,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hs i) (hw i)
  rw [← hr,← he,← he b z,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm 2, ← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left (ht i) (hw i)

theorem two_mixture (r : F) (p : A → Y → F) (a b : A) (y z : Y) :
    Two r p a b y z ⊆ Mixtures p a b y z := by
  rintro d ⟨θ,q₁,q₂,hθ,kθ,hq₁,hq₂,hp,_,_,h1,h2⟩
  refine ⟨Bool,inferInstance,(fun i => if i then θ else 1-θ),fun _ => r,
    (fun i => if i then q₁ else q₂),?_,?_,?_,?_,?_⟩
  · rintro (_|_)
    · exact sub_nonneg.mpr kθ
    · exact hθ
  · simp [Fintype.sum_bool]
  · rintro (_|_)
    · exact hq₂
    · exact hq₁
  · intro x t
    simpa [Fintype.sum_bool,add_comm] using hp x t
  · simp [Fintype.sum_bool,h1,h2]
    ring

def pulse (y : Y) (u : F) (t : Y) : F := if t = y then u else 0

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem pulse_sum (y : Y) (u : F) : ∑ t, pulse y u t = u := by simp [pulse]

def paint (r : F) (f : Y → F) (y : Y) (u : F) (t : Y) :=
  pulse y u t + (r-u) / (r-f y) * (f t - pulse y (f y) t)

omit [Fintype Y] [LinearOrder F] [IsStrictOrderedRing F] in
theorem painted (r : F) (f : Y → F) (y : Y) (u : F) : paint r f y u y = u := by
  simp [paint,pulse]

omit [Fintype Y] in
theorem paint_pos {f : Y → F} {y : Y} {u : F} (hf : ∀ t, 0 ≤ f t)
    (hy : f y < r) (hu : 0 ≤ u) (hur : u ≤ r) (t : Y) : 0 ≤ paint r f y u t := by
  by_cases he : t = y
  · rw [he,painted]
    exact hu
  simp only [paint,pulse,if_neg he,zero_add,sub_zero]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hur) (sub_nonneg.mpr hy.le)) (hf t)

theorem paint_mass {f : Y → F} {y : Y} (hf : ∑ t, f t = r)
    (hy : f y < r) (u : F) : ∑ t, paint r f y u t = r := by
  unfold paint
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hf,pulse_sum,pulse_sum,
    div_mul_cancel₀ _ (sub_pos.mpr hy).ne']
  ring

omit [Fintype Y] in
theorem paint_mix {f : Y → F} {y : Y} {u v θ : F} (hy : f y < r)
    (he : θ*u + (1-θ)*v = f y) (t : Y) :
    θ * paint r f y u t + (1-θ) * paint r f y v t = f t := by
  by_cases h : t = y
  · rw [h,painted,painted,he]
  have hk : θ * ((r-u)/(r-f y)) + (1-θ) * ((r-v)/(r-f y)) = 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff (sub_pos.mpr hy).ne']
    linarith
  simp only [paint,pulse,if_neg h,zero_add,sub_zero]
  rw [← mul_assoc,← mul_assoc,← add_mul,hk,one_mul]

def separate (r : F) (p : A → Y → F) (a b : A) (y z : Y) (u v : F) (x : A) : Y → F :=
  if x = a then paint r (p a) y u
  else if x = b then paint r (p b) z v
  else p x

theorem separate_ok {a b : A} {y z : Y} {u v : F} (hp : Table r p)
    (ha : p a y < r) (hb : p b z < r)
    (hu : 0 ≤ u) (hu' : u ≤ r) (hv : 0 ≤ v) (hv' : v ≤ r) :
    Table r (separate r p a b y z u v) := by
  constructor
  · intro x t
    unfold separate
    split_ifs
    · exact paint_pos (hp.pos _) ha hu hu' t
    · exact paint_pos (hp.pos _) hb hv hv' t
    exact hp.pos _ _
  · intro x
    unfold separate
    split_ifs
    · exact paint_mass (hp.mass _) ha _
    · exact paint_mass (hp.mass _) hb _
    exact hp.mass _

def together (p : A → Y → F) (a : A) (y z : Y) (u v : F) (x : A) (t : Y) : F :=
  if x = a then p a t + pulse y (u-p a y) t + pulse z (v-p a z) t else p x t

theorem together_ok {a : A} {y z : Y} {u v : F} (hp : Table r p) (hne : y ≠ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = p a y + p a z) :
    Table r (together p a y z u v) := by
  constructor
  · intro x t
    by_cases h : x = a
    · by_cases h₁ : t = y
      · simp [together,pulse,h,h₁,hne]
        linarith
      by_cases h₂ : t = z
      · simp [together,pulse,h,h₂,hne.symm]
        linarith
      simpa [together,pulse,h,h₁,h₂] using hp.pos a t
    simpa [together,h] using hp.pos x t
  · intro x
    by_cases h : x = a
    · simp only [together,if_pos h,sum_add_distrib,hp.mass,pulse_sum]
      linarith
    simpa [together,h] using hp.mass x

theorem realize (hp : Table r p) {a b : A} {y z : Y} (hne : a ≠ b ∨ y ≠ z) :
    Interval r (p a y) (p b z) ⊆ Two r p a b y z := by
  intro d hd
  rcases hd.1.eq_or_lt with he | he
  · exact ⟨1,p,p,zero_le_one,le_rfl,hp,hp,fun x t => by simp,rfl,rfl,he,he⟩
  have hd0 := lt_of_le_of_lt (abs_nonneg _) he
  obtain ⟨θ,l,h,hθ,kθ,hl,hh,hdif,hsum,hu,hv⟩ := swap hd hd0
  have hlh : l ≤ h := by linarith
  have hhi : |h-l| = d := by rw [abs_of_nonneg (sub_nonneg.mpr hlh),hdif]
  have hlo : |l-h| = d := (abs_sub_comm _ _).trans hhi
  by_cases hab : a = b
  · subst b
    have hyz := hne.resolve_left (fun hh => hh rfl)
    let q := together p a y z
    have h1 (i j : F) : q i j a y = i := by
      simp [q,together,pulse,hyz]
    have h2 (i j : F) : q i j a z = j := by
      simp [q,together,pulse,hyz.symm]
    refine ⟨θ,q h l,q l h,hθ,kθ,together_ok hp hyz (hl.trans hlh) hl hsum,
      together_ok hp hyz hl (hl.trans hlh) ((add_comm _ _).trans hsum),?_,
      by rw [h1,h2,hsum],by rw [h1,h2,add_comm l h,hsum],
      by rw [h1,h2,hhi],by rw [h1,h2,hlo]⟩
    intro x t
    by_cases hx : x = a
    · subst x
      by_cases ht : t = y
      · rw [ht,h1,h1,hu]
      by_cases hz : t = z
      · rw [hz,h2,h2,hv]
      simp only [q,together,if_true,pulse,if_neg ht,if_neg hz,add_zero]
      ring
    simp only [q,together,if_neg hx]
    ring
  obtain ⟨hleft,hright⟩ := abs_lt.mp he
  have hm := (le_min_iff.mp hd.2).2
  have ha : p a y < r := by linarith
  have hb : p b z < r := by linarith
  let q := separate r p a b y z
  have h1 (i j : F) : q i j a y = i := by simp [q,separate,painted]
  have h2 (i j : F) : q i j b z = j := by simp [q,separate,painted,Ne.symm hab]
  refine ⟨θ,q h l,q l h,hθ,kθ,separate_ok hp ha hb (hl.trans hlh) hh hl (hlh.trans hh),
    separate_ok hp ha hb hl (hlh.trans hh) (hl.trans hlh) hh,?_,
    by rw [h1,h2,hsum],by rw [h1,h2,add_comm l h,hsum],
    by rw [h1,h2,hhi],by rw [h1,h2,hlo]⟩
  intro x t
  by_cases hx : x = a
  · subst x
    simp only [q,separate,if_true]
    exact paint_mix ha hu t
  by_cases hx' : x = b
  · subst x
    simp only [q,separate,if_neg hx,if_true]
    exact paint_mix hb hv t
  simp only [q,separate,if_neg hx,if_neg hx']
  ring

theorem exact_range (hp : Table r p) {a b : A} {y z : Y} (hne : a ≠ b ∨ y ≠ z) :
    Mixtures p a b y z = Interval r (p a y) (p b z) ∧
    Two r p a b y z = Mixtures p a b y z := by
  have h := bound hp a b y z
  have g := realize hp hne
  have f := two_mixture r p a b y z
  exact ⟨Set.Subset.antisymm h (g.trans f),Set.Subset.antisymm f (h.trans g)⟩


/-- Only the two distinguished entries must be positive, and only on
components of positive weight. -/
def Positive (p : A → Y → F) (a b : A) (y z : Y) : Set F :=
  {d | ∃ (S : Type) (fs : Fintype S) (w m : S → F) (q : S → A → Y → F),
    letI := fs
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Table (m i) (q i)) ∧
    (∀ x t, ∑ i, w i * q i x t = p x t) ∧
    (∀ i, 0 < w i → 0 < q i a y ∧ 0 < q i b z) ∧
    ∑ i, w i * |q i a y - q i b z| = d}

/-- The extra cut is strict on the *sum*, not necessarily on the upper
endpoint of the closed interval. In particular that endpoint survives
when the sum exceeds the common mass and both entries are positive. -/
theorem positive_range (hp : Table r p) {a b : A} {y z : Y} (hne : a ≠ b ∨ y ≠ z) :
    Positive p a b y z = {d | d ∈ Interval r (p a y) (p b z) ∧ d < p a y + p b z} := by
  ext d
  constructor
  · rintro ⟨S,fs,w,m,q,hw,ht,hq,he,hpos,rfl⟩
    letI := fs
    refine ⟨bound hp a b y z ⟨S,fs,w,m,q,hw,ht,hq,he,rfl⟩,?_⟩
    have hex : ∃ i, 0 < w i := by
      by_contra hn
      push_neg at hn
      have hz (i : S) := le_antisymm (hn i) (hw i)
      simp [hz] at ht
    obtain ⟨j,hj⟩ := hex
    rw [← he,← he b z,← sum_add_distrib]
    refine sum_lt_sum ?_ ⟨j,mem_univ _,?_⟩
    · intro i _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr
        ⟨by linarith [(hq i).pos a y],by linarith [(hq i).pos b z]⟩) (hw i)
    rw [← mul_add]
    obtain ⟨hu,hv⟩ := hpos j hj
    exact mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith,by linarith⟩) hj
  · rintro ⟨hd,hlt⟩
    obtain ⟨θ,q₁,q₂,hθ,kθ,hq₁,hq₂,hbar,s₁,s₂,h1,h2⟩ := realize hp hne hd
    have aux (u v : F) (hs : u + v = p a y + p b z) (hg : |u-v| = d) : 0 < u ∧ 0 < v := by
      have ha : |u-v| < u+v := by rw [hs,hg]; exact hlt
      obtain ⟨hl,hu⟩ := abs_lt.mp ha
      exact ⟨by linarith,by linarith⟩
    refine ⟨Bool,inferInstance,(fun i => if i then θ else 1-θ),fun _ => r,
      (fun i => if i then q₁ else q₂),?_,?_,?_,?_,?_,?_⟩
    · rintro (_|_)
      · exact sub_nonneg.mpr kθ
      · exact hθ
    · simp [Fintype.sum_bool]
    · rintro (_|_)
      · exact hq₂
      · exact hq₁
    · intro x t
      simpa [Fintype.sum_bool,add_comm] using hbar x t
    · rintro (_|_) _
      · exact aux _ _ s₂ h2
      · exact aux _ _ s₁ h1
    · simp [Fintype.sum_bool,h1,h2]
      ring

end
end TwoRows
