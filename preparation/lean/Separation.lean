import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
The obstruction with eleven independent rows and twelve nonnegative
generators. Elementary finite elimination keeps the imported library
small. All fields below are arbitrary where no order is assumed.
-/
namespace Preparation.Separation
open Finset
variable {F I J X Y : Type*} [Field F]

/-- Row independence restricted to two finite index sets. -/
def FreeOn (A : I → J → F) (s : Finset I) (t : Finset J) : Prop :=
  ∀ c : I → F, (∀ j ∈ t, ∑ i ∈ s, c i * A i j = 0) → ∀ i ∈ s, c i = 0

/-- Eliminate a pivot without appealing to a dimension library. -/
theorem count_free (s : Finset I) (t : Finset J) (A : I → J → F)
    (h : FreeOn A s t) : s.card ≤ t.card := by
  classical
  induction s using Finset.induction_on generalizing t A with
  | empty => simp
  | @insert i s hi ih =>
    have ex : ∃ j ∈ t, A i j ≠ 0 := by
      by_contra he
      have z (j : J) (hj : j ∈ t) : A i j = 0 :=
        Classical.byContradiction fun ne => he ⟨j,hj,ne⟩
      have d := h (fun k => if k = i then 1 else 0)
        (by intro j hj; simp [hi, z j hj]) i (mem_insert_self _ _)
      simp at d
    obtain ⟨j,hj,pivot⟩ := ex
    let B : I → J → F := fun k l => A k l - A k j / A i j * A i l
    have reduce : FreeOn B s (t.erase j) := by
      intro c hc k hk
      let d := ∑ a ∈ s, c a * (A a j / A i j)
      let w : I → F := fun a => if a = i then -d else c a
      have hw : ∀ l ∈ t, ∑ a ∈ insert i s, w a * A a l = 0 := by
        intro l hl
        have eq : ∑ a ∈ s, c a * B a l = 0 := by
          by_cases hlj : l = j
          · subst l
            simp [B, div_mul_cancel₀ _ pivot]
          · exact hc l (mem_erase.mpr ⟨hlj,hl⟩)
        rw [sum_insert hi]
        have e : ∑ a ∈ s, w a * A a l = ∑ a ∈ s, c a * A a l := by
          apply sum_congr rfl
          intro a ha
          have ne : a ≠ i := fun e => hi (e ▸ ha)
          simp [w,ne]
        rw [e]
        simp only [B, mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul] at eq
        change (∑ a ∈ s, c a * A a l) - d * A i l = 0 at eq
        simp only [w, if_true]
        rw [neg_mul, add_comm, ← sub_eq_add_neg]
        exact eq
      have ne : k ≠ i := fun e => hi (e ▸ hk)
      simpa only [w, if_neg ne] using h w hw k (mem_insert_of_mem hk)
    have b := ih (t.erase j) B reduce
    rw [card_insert_of_not_mem hi]
    have eq := card_erase_add_one hj
    omega

variable [Fintype I] [Fintype J]

def lin (c : I → F) (A : I → X → F) (x : X) := ∑ i, c i * A i x

def Free (A : I → X → F) : Prop :=
  ∀ c : I → F, (∀ x, lin c A x = 0) → ∀ i, c i = 0

theorem dimension {A : I → J → F} (h : Free A) :
    Fintype.card I ≤ Fintype.card J := by
  apply count_free univ univ A
  intro c hc i _
  exact h c (fun j => hc j (mem_univ _)) i

/-- An independent family as large as the ambient finite type spans it. -/
theorem spanning {A : I → J → F} (h : Free A)
    (le : Fintype.card J ≤ Fintype.card I) (y : J → F) :
    ∃ c : I → F, ∀ j, lin c A j = y j := by
  classical
  by_contra no
  let B : Option I → J → F := fun o => o.elim y A
  have large : Free B := by
    intro w hw i
    have eq (j : J) : w none * y j + lin (fun i => w (some i)) A j = 0 := by
      have t := hw j
      rw [lin, Fintype.sum_option] at t
      exact t
    have a : w none = 0 := by
      by_contra hn
      apply no
      refine ⟨fun i => -(w none)⁻¹ * w (some i), ?_⟩
      intro j
      have hh := eq j
      have b : lin (fun i => w (some i)) A j = -(w none * y j) :=
        eq_neg_of_add_eq_zero_right hh
      unfold lin
      simp only [mul_assoc, ← mul_sum]
      change -(w none)⁻¹ * lin (fun i => w (some i)) A j = _
      rw [b, neg_mul_neg, inv_mul_cancel_left₀ hn]
    cases i with
    | none => exact a
    | some i =>
      exact h (fun i => w (some i)) (by intro j; simpa only [a, zero_mul,
        zero_add] using (eq j)) i
  have t := dimension large
  rw [Fintype.card_option] at t
  omega

/-- Composition as a double finite sum. -/
theorem compose (c : I → F) (A : I → J → F) (B : J → X → F) (x : X) :
    lin c (fun i => lin (A i) B) x = lin (lin c A) B x := by
  simp only [lin, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- A rank-size factorization transfers row relations to its coefficients
and places every generator in the row span. -/
theorem transfer {T : I → J → F} {G : J → X → F}
    (free : Free (fun i => lin (T i) G)) (small : Fintype.card J ≤ Fintype.card I) :
    Free G ∧ ∀ j, ∃ v : I → F, ∀ x, G j x = lin v (fun i => lin (T i) G) x := by
  classical
  have t : Free T := by
    intro w h
    apply free w
    intro x
    rw [compose]
    rw [funext h]
    simp [lin]
  constructor
  · intro w hz j
    obtain ⟨v,hv⟩ := spanning t small w
    have zv : ∀ i, v i = 0 := by
      apply free v
      intro x
      rw [compose, funext hv]
      exact hz x
    rw [← hv j]
    simp [lin,zv]
  · intro j
    obtain ⟨v,hv⟩ := spanning t small (fun k => if k = j then 1 else 0)
    refine ⟨v,?_⟩
    intro x
    rw [compose, funext hv]
    simp [lin]

variable [Fintype X] [Fintype Y]

/-- A right inverse up to nonzero scale certifies independence. -/
theorem witness [DecidableEq I] {A : I → X → F}
    (V : X → I → F) {d : F} (nz : d ≠ 0)
    (test : ∀ i j, lin (A i) V j = if i = j then d else 0) : Free A := by
  intro c hc i
  have t := compose c A V i
  rw [funext hc] at t
  change (∑ j, c j * lin (A j) V i) = _ at t
  have h : c i * d = 0 := by simpa [test,show lin (fun _ : X => (0 : F)) V i = 0 by simp [lin]] using t
  exact (mul_eq_zero.mp h).resolve_right nz

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem term_pos {z : J → F} (h : 0 < ∑ j, z j) : ∃ j, 0 < z j := by
  by_contra no
  exact (not_le.mpr h) (sum_nonpos fun j _ => le_of_not_gt fun a => no ⟨j,a⟩)

omit [Fintype X] [Fintype Y] in
theorem support {T : Y → J → F} {G : J → X → F}
    (nt : ∀ y j, 0 ≤ T y j) (ng : ∀ j x, 0 ≤ G j x)
    {i : Y} {k : J} {x : X} (h : 0 < T i k) (p : 0 < G k x) :
    0 < lin (T i) G x := by
  exact sum_pos' (fun j _ => mul_nonneg (nt i j) (ng j x))
    ⟨k, mem_univ _, mul_pos h p⟩

/-- If a positive contribution occurs at a positive member of a left
relation, the label is shared with some negative member. -/
theorem linked {w v : Y → F} (nv : ∀ i, 0 ≤ v i)
    (eq : ∑ i, w i * v i = 0) {e : Y} (we : 0 < w e) (ve : 0 < v e) :
    ∃ i, w i < 0 ∧ 0 < v i := by
  by_contra no
  have n (i : Y) : 0 ≤ w i * v i := by
    rcases (nv i).eq_or_lt with h|h
    · simp [← h]
    · have nn : 0 ≤ w i := le_of_not_gt fun hw => no ⟨i,hw,h⟩
      exact mul_nonneg nn (nv i)
  have := sum_pos' (s := univ) (f := fun i => w i * v i)
    (fun i _ => n i) ⟨e,mem_univ _,mul_pos we ve⟩
  exact this.ne' eq


/-- A support obstruction for a nonnegative factorization of rank size.
The distinguished cell (e,a) is positive. For every negative row of
the left relation that can share this cell, a right relation is
nonnegative on its common support with e and strictly positive at a. -/
theorem factorGap (A : Y → X → F) (basis : I → Y)
    (free : Free (fun i => A (basis i))) (w : Y → F)
    (left : ∀ x, lin w A x = 0)
    (e : Y) (a : X) (we : 0 < w e) (entry : 0 < A e a)
    (sep : ∀ d, w d < 0 → 0 < A d a →
      ∃ f : X → F, 0 < f a ∧
        (∀ x, 0 < A e x → 0 < A d x → 0 ≤ f x) ∧
        ∀ i, ∑ x, A (basis i) x * f x = 0)
    (T : Y → J → F) (G : J → X → F)
    (nt : ∀ y j, 0 ≤ T y j) (ng : ∀ j x, 0 ≤ G j x)
    (fact : ∀ y x, A y x = lin (T y) G x) :
    Fintype.card I < Fintype.card J := by
  by_contra small
  have sm := le_of_not_gt small
  have rows : (fun i => A (basis i)) = fun i => lin (T (basis i)) G :=
    funext fun i => funext (fact (basis i))
  rw [rows] at free
  obtain ⟨ind,span⟩ := transfer (T := fun i => T (basis i)) (G := G) free sm
  have trans : ∀ j, lin w T j = 0 := by
    apply ind
    intro x
    rw [← compose, show (fun y => lin (T y) G) = A
          from (funext fun y => funext (fact y)).symm]
    exact left x
  rw [fact] at entry
  obtain ⟨j,hj⟩ := term_pos entry
  have ht : 0 < T e j := (nt e j).lt_of_ne fun eq => by
    rw [← eq, zero_mul] at hj
    exact (lt_irrefl _) hj
  have hg : 0 < G j a := (ng j a).lt_of_ne fun eq => by
    rw [← eq, mul_zero] at hj
    exact (lt_irrefl _) hj
  obtain ⟨d,hd,td⟩ := linked (v := fun y => T y j) (fun y => nt y j) (trans j) we ht
  have pos {y x} (hy : 0 < T y j) (hx : 0 < G j x) : 0 < A y x := by
    rw [fact]
    exact support nt ng hy hx
  obtain ⟨f,fa,nf,zf⟩ := sep d hd (pos td hg)
  have nn (x : X) : 0 ≤ G j x * f x := by
    rcases (ng j x).eq_or_lt with h|h
    · simp [← h]
    · exact mul_nonneg (ng j x) (nf x (pos ht h) (pos td h))
  have gt : 0 < ∑ x, G j x * f x :=
    sum_pos' (fun x _ => nn x) ⟨a,mem_univ _,mul_pos hg fa⟩
  obtain ⟨v,hv⟩ := span j
  rw [← rows] at hv
  apply gt.ne'
  simp only [hv, lin, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, zf, mul_zero, sum_const_zero]


/- Rows in order H, E, D, followed by three further rows. Column 5c+j is F_c(U_j). -/
-- BEGIN EXACT DATA
def block : Fin 12 → Fin 25 → ℤ :=
  ![![0, 3, 3, 3, 3, 0, 0, 4, 4, 4, 0, 4, 0, 4, 4, 0, 4, 4, 0, 4, 0, 4, 4, 4, 0],
   ![0, 0, 4, 4, 4, 3, 0, 3, 3, 3, 6, 0, 0, 3, 3, 6, 0, 3, 0, 3, 6, 0, 3, 3, 0],
   ![0, 4, 0, 4, 4, 6, 0, 0, 3, 3, 3, 3, 0, 3, 3, 6, 3, 0, 0, 3, 6, 3, 0, 3, 0],
   ![0, 4, 4, 0, 4, 6, 0, 3, 0, 3, 6, 3, 0, 0, 3, 3, 3, 3, 0, 3, 6, 3, 3, 0, 0],
   ![0, 4, 4, 4, 0, 6, 0, 3, 3, 0, 6, 3, 0, 3, 0, 6, 3, 3, 0, 0, 3, 3, 3, 3, 0],
   ![0, 0, 4, 4, 4, 0, 0, 4, 4, 4, 2, 0, 0, 5, 5, 2, 0, 5, 0, 5, 2, 0, 5, 5, 0],
   ![0, 4, 0, 4, 4, 2, 0, 0, 5, 5, 0, 4, 0, 4, 4, 2, 5, 0, 0, 5, 2, 5, 0, 5, 0],
   ![0, 4, 4, 0, 4, 2, 0, 5, 0, 5, 2, 5, 0, 0, 5, 0, 4, 4, 0, 4, 2, 5, 5, 0, 0],
   ![0, 4, 4, 4, 0, 2, 0, 5, 5, 0, 2, 5, 0, 5, 0, 2, 5, 5, 0, 0, 0, 4, 4, 4, 0],
   ![0, 72, 26, 26, 26, 54, 0, 32, 32, 32, 24, 72, 0, 27, 27, 24, 72, 27, 0, 27, 24, 72, 27, 27, 0],
   ![0, 26, 72, 26, 26, 24, 0, 72, 27, 27, 54, 32, 0, 32, 32, 24, 27, 72, 0, 27, 24, 27, 72, 27, 0],
   ![0, 26, 26, 72, 26, 24, 0, 27, 72, 27, 24, 27, 0, 72, 27, 54, 32, 32, 0, 32, 24, 27, 27, 72, 0]]

def coeff : Fin 12 → ℤ := ![20, 2, 2, 2, 2, -7, -7, -7, -7, 0, 0, 0]

def probe : Fin 12 → Fin 25 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 1, 0, 3, 0, 0, -1, -3, 0, 0, 0, 0, 2, -2, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 2, 0, -2, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def scale : ℤ := 60

def dual : Fin 25 → Fin 11 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![-342, 258, 258, 538, 97, 547, 547, 727, -130, -40, -40],
   ![258, -342, 258, 538, 547, 97, 547, 727, -40, -130, -40],
   ![258, 258, -342, 538, 547, 547, 97, 727, -40, -40, -130],
   ![-48, -48, -48, -368, -272, -272, -272, -542, 50, 50, 50],
   ![188, -172, -172, -452, -118, -448, -448, -628, 100, 40, 40],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![-224, 196, -84, -364, -386, -116, -296, -476, 20, 80, 40],
   ![-136, -136, 144, -416, -364, -364, -184, -544, 40, 40, 80],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![-104, 256, -244, -244, -266, 64, -356, -356, 20, 80, 0],
   ![264, -156, -156, -156, 66, -204, -204, -204, 60, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![-192, -192, 308, -192, -288, -288, 132, -288, 0, 0, 80],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![80, 80, 80, 580, 440, 440, 440, 860, -80, -80, -80],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
-- END EXACT DATA
/- These checks use kernel reduction on finite integer data. -/
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem blockDual : ∀ i j : Fin 11,
    (∑ x, block i.succ x * dual x j) = if i = j then scale else 0 := by
  decide +kernel

theorem blockLeft : ∀ x : Fin 25, ∑ i, coeff i * block i x = 0 := by
  decide +kernel

theorem blockRight : ∀ d : Fin 12, coeff d < 0 → 0 < block d 5 →
    0 < probe d 5 ∧
    (∀ x, 0 < block 1 x → 0 < block d x → 0 ≤ probe d x) ∧
    ∀ i : Fin 11, ∑ x, block i.succ x * probe d x = 0 := by
  decide +kernel

theorem blockPositive : (∀ y x, 0 ≤ block y x) ∧ 0 < coeff 1 ∧
    0 < block 1 5 ∧ 0 < scale := by
  decide +kernel


def lift (F : Type*) [Field F] (i : Fin 12) (x : Fin 25) : F := block i x

theorem blockFree : Free (fun i : Fin 11 => lift F i.succ) := by
  have pos : (0 : F) < (scale : F) := by exact_mod_cast blockPositive.2.2.2
  apply witness (fun x j => (dual x j : F)) pos.ne'
  intro i j
  have e := congrArg (fun z : ℤ => (z : F)) (blockDual i j)
  simpa only [lin, lift, Int.cast_sum, Int.cast_mul, apply_ite, Int.cast_zero] using e

/-- All twelve generators are necessary, even if they can use arbitrary
coefficients in an ordered field. No stochastic side conditions. -/
theorem twelve (T : Fin 12 → J → F) (G : J → Fin 25 → F)
    (nt : ∀ i j, 0 ≤ T i j) (ng : ∀ j x, 0 ≤ G j x)
    (fact : ∀ i x, lift F i x = lin (T i) G x) :
    12 ≤ Fintype.card J := by
  have le : Fintype.card (Fin 11) < Fintype.card J := by
    refine factorGap (lift F) Fin.succ blockFree (fun i => (coeff i : F))
      ?_ 1 5 ?_ ?_ ?_ T G nt ng fact
    · intro x
      have h := congrArg (fun z : ℤ => (z : F)) (blockLeft x)
      simpa only [lin, lift, Int.cast_sum, Int.cast_mul, Int.cast_zero] using h
    · change 0 < (coeff 1 : F)
      exact_mod_cast blockPositive.2.1
    · unfold lift
      exact_mod_cast blockPositive.2.2.1
    · intro d hw hd
      change (coeff d : F) < 0 at hw
      unfold lift at hd
      obtain ⟨hp,hn,hz⟩ := blockRight d (by exact_mod_cast hw) (by exact_mod_cast hd)
      refine ⟨fun x => (probe d x : F), by change 0 < (probe d 5 : F); exact_mod_cast hp, ?_, ?_⟩
      · intro x he hd'
        unfold lift at he hd'
        change 0 ≤ (probe d x : F)
        exact_mod_cast hn x (by exact_mod_cast he) (by exact_mod_cast hd')
      · intro i
        have h := congrArg (fun z : ℤ => (z : F)) (hz i)
        simpa only [lift, Int.cast_sum, Int.cast_mul, Int.cast_zero] using h
  rw [Fintype.card_fin] at le
  exact le


/-- The signed factorization needs only the eleven rows other than H. -/
theorem signed (i : Fin 12) :
    ∃ c : Fin 11 → F, ∀ x, lift F i x = lin c (fun j => lift F j.succ) x := by
  refine Fin.cases ?_ (fun k => ?_) i
  · have nz : (coeff 0 : F) ≠ 0 := by
      have h : (0 : ℤ) < coeff 0 := by decide +kernel
      exact ne_of_gt (by exact_mod_cast h)
    refine ⟨fun j => -(coeff 0 : F)⁻¹ * (coeff j.succ : F), ?_⟩
    intro x
    have h : (∑ i, (coeff i : F) * lift F i x) = 0 := by
      have t := congrArg (fun z : ℤ => (z : F)) (blockLeft x)
      simpa only [lift, Int.cast_sum, Int.cast_mul, Int.cast_zero] using t
    rw [Fin.sum_univ_succ] at h
    unfold lin
    simp only [mul_assoc, ← mul_sum]
    rw [eq_neg_of_add_eq_zero_right h, neg_mul_neg, inv_mul_cancel_left₀ nz]
  · refine ⟨fun j => if j = k then 1 else 0, ?_⟩
    intro x
    simp [lin]


/-- A signed factorization still uses at least eleven generators. -/
theorem signedLower (T : Fin 12 → J → F) (G : J → Fin 25 → F)
    (fact : ∀ i x, lift F i x = lin (T i) G x) :
    11 ≤ Fintype.card J := by
  by_contra n
  have h : Free (fun i : Fin 11 => lin (T i.succ) G) := by
    rw [show (fun i : Fin 11 => lin (T i.succ) G) = fun i => lift F i.succ
      from (funext fun i : Fin 11 => funext (fact i.succ)).symm]
    exact blockFree
  have freeT : Free (fun i : Fin 11 => T i.succ) := by
    intro w hw
    apply h
    intro x
    rw [compose, funext hw]
    simp [lin]
  have low := dimension freeT
  rw [Fintype.card_fin] at low
  exact n low

/-- The nonnegative upper bound is attained by the rows themselves. -/
theorem twelveUpper (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∃ (T : Fin 12 → Fin 12 → F) (G : Fin 12 → Fin 25 → F),
      (∀ i j, 0 ≤ T i j) ∧ (∀ j x, 0 ≤ G j x) ∧
      ∀ i x, lift F i x = lin (T i) G x := by
  refine ⟨fun i j => if i = j then 1 else 0, lift F, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j <;> simp [h]
  · intro j x
    unfold lift
    exact_mod_cast blockPositive.1 j x
  · intro i x
    simp [lin]

/-- Passing from scaled integer rows to any given positive row scales. -/
theorem original (s : Fin 12 → F) (hs : ∀ i, 0 < s i)
    (T : Fin 12 → J → F) (G : J → Fin 25 → F)
    (nt : ∀ i j, 0 ≤ T i j) (ng : ∀ j x, 0 ≤ G j x)
    (fact : ∀ i x, lift F i x / s i = lin (T i) G x) :
    12 ≤ Fintype.card J := by
  apply twelve (fun i j => s i * T i j) G (fun i j => mul_nonneg (hs i).le (nt i j)) ng
  intro i x
  have t := (div_eq_iff (hs i).ne').mp (fact i x)
  rw [t, mul_comm]
  simp only [lin, mul_assoc, ← mul_sum]

#print axioms Preparation.Separation.count_free
#print axioms Preparation.Separation.dimension
#print axioms Preparation.Separation.spanning
#print axioms Preparation.Separation.compose
#print axioms Preparation.Separation.transfer
#print axioms Preparation.Separation.witness
#print axioms Preparation.Separation.term_pos
#print axioms Preparation.Separation.support
#print axioms Preparation.Separation.linked
#print axioms Preparation.Separation.factorGap
#print axioms Preparation.Separation.blockDual
#print axioms Preparation.Separation.blockLeft
#print axioms Preparation.Separation.blockRight
#print axioms Preparation.Separation.blockPositive
#print axioms Preparation.Separation.blockFree
#print axioms Preparation.Separation.twelve
#print axioms Preparation.Separation.signed
#print axioms Preparation.Separation.signedLower
#print axioms Preparation.Separation.twelveUpper
#print axioms Preparation.Separation.original

end Preparation.Separation

