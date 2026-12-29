import Sparse.Goals

/-! Straight-line Horner evaluation, in the same coefficient order
as Numeric.draws. Lean checks the code generator's result by reduction. -/
namespace CF6753.Packed
open Numeric
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def baseCoeff (n y : V) := prod (fun i => pick (n i) (y i))
def baseWord (n : V) : Nat :=
  (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * (radix * 0 +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 5) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 4) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 3) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 3 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 4 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 5 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 4) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 3) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 2 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 3 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 4 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 3) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 1 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 2 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 3 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 3 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 3 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 3 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 4 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 4 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 0 * pick (n 2) 5 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 4) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 3) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 3 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 4 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 3) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 2 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 3 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 2 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 2 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 3 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 3 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 1 * pick (n 2) 4 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 3) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 3 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 1 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 2 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 2 * pick (n 2) 3 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 3 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 0 * pick (n 1) 3 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 3 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 3 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 3 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 3 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 4 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 0 * pick (n 1) 4 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 4 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 0 * pick (n 1) 5 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 4) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 3) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 2) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 3 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 4 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 3) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 2) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 2 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 3 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 3 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 3 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 0 * pick (n 2) 4 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 3) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 2) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 3 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 2 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 1 * pick (n 2) 3 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 1 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 2 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 2 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 2 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 3 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 1 * pick (n 1) 3 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 3 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 1 * pick (n 1) 4 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 3) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 2) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 1) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 3 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 0 * pick (n 2) 3 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 2 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 2 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 2 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 1 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 2 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 2 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 2 * pick (n 1) 3 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 3 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 2) +
   pick (n 0) 3 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 1) +
   pick (n 0) 3 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 2 * pick (n 4) 0) +
   pick (n 0) 3 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 3 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 3 * pick (n 1) 0 * pick (n 2) 2 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 3 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 3 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 3 * pick (n 1) 1 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 3 * pick (n 1) 2 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 4 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 1) +
   pick (n 0) 4 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 1 * pick (n 4) 0) +
   pick (n 0) 4 * pick (n 1) 0 * pick (n 2) 1 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 4 * pick (n 1) 1 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 0) +
   pick (n 0) 5 * pick (n 1) 0 * pick (n 2) 0 * pick (n 3) 0 * pick (n 4) 0)
theorem base_word_eq (n : V) : baseWord n = pack (baseCoeff n) draws := by
  rfl

def ones : V := fun _ => 1
def bump (n : V) (a : A) : V := fun i => n i + if a = i then 1 else 0
def factor (n : V) (u : ℕ) := u / denom n
def extra (n : V) (u : ℕ) := skipWeight n u ones - factor n u * baseCoeff n ones
def fastSkip (n : V) (u : ℕ) := factor n u * baseWord n + radix ^ 49 * extra n u

def fastGoals (n : V) (u : ℕ) : ℕ × (Fin 5 → ℕ) :=
  (fastSkip n u, fun a => factor n u * baseWord (bump n a) - fastSkip n u)


theorem pack_mul (l : List V) (w : ℕ) (f : V → ℕ) :
    pack (fun y => w * f y) l = w * pack f l := by
  induction l with
  | nil => simp [pack]
  | cons a t ih => rw [pack,pack,ih,Nat.mul_add,Nat.mul_left_comm]

theorem pack_add (l : List V) (f g : V → ℕ) :
    pack (fun y => f y + g y) l = pack f l + pack g l := by
  induction l with
  | nil => simp [pack]
  | cons a t ih =>
    rw [pack,pack,pack,ih,Nat.mul_add]
    omega

theorem pack_ext (l : List V) (f g : V → ℕ) (h : ∀ y ∈ l, f y = g y) :
    pack f l = pack g l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [pack,pack,ih (fun y hy => h y (by simp [hy])),h a (by simp)]

theorem base_mono (n y : V) (a : A) : baseCoeff n y ≤ baseCoeff (bump n a) y := by
  have hh (i : A) : pick (n i) (y i) ≤ pick (bump n a i) (y i) := by
    rw [pick_eq,pick_eq]
    exact Nat.choose_le_choose _ (Nat.le_add_right _ _)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (hh 0) (hh 1)) (hh 2)) (hh 3)) (hh 4)

theorem base_omit (n y : V) (a : A) (ha : y a = 0) :
    baseCoeff n y = baseCoeff (bump n a) y := by
  rw [baseCoeff,baseCoeff,prod_eq,prod_eq]
  apply Finset.prod_congr rfl
  intro i _
  by_cases he : a = i
  · subst i
    rw [ha]
    rfl
  · simp [bump,he]

theorem base_le_skip (n y : V) (u : ℕ) : factor n u * baseCoeff n y ≤ skipWeight n u y := by
  rw [skipWeight,tab_eq]
  obtain ⟨a,ha⟩ := low_mem (weight n u y)
  rw [ha]
  exact Nat.mul_le_mul_left _ (base_mono n y a)

def delta (y : V) : ℕ :=
  if y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 ∧ y 3 = 1 ∧ y 4 = 1 then 1 else 0

set_option maxRecDepth 8192 in
theorem pack_delta : pack delta draws = radix ^ 49 := by decide +kernel

theorem omit_or_ones (y : V) (hy : total y = 5) : (∃ i : A, y i = 0) ∨ y = ones := by
  by_cases h : ∃ i : A, y i = 0
  · exact Or.inl h
  right
  have hz (i : A) : y i ≠ 0 := fun he => h ⟨i,he⟩
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  unfold total at hy
  funext i
  fin_cases i
  · change y 0 = 1; omega
  · change y 1 = 1; omega
  · change y 2 = 1; omega
  · change y 3 = 1; omega
  · change y 4 = 1; omega

theorem skip_correct (n y : V) (u : ℕ) (hy : total y = 5) :
    skipWeight n u y = factor n u * baseCoeff n y + extra n u * delta y := by
  rcases omit_or_ones y hy with ⟨a,ha⟩ | he
  · have hd : delta y = 0 := by
      unfold delta
      apply if_neg
      rintro ⟨h0,h1,h2,h3,h4⟩
      have hh : y a = 1 := by
        fin_cases a
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
      omega
    rw [hd,Nat.mul_zero,Nat.add_zero]
    apply le_antisymm _ (base_le_skip n y u)
    rw [skipWeight,tab_eq,base_omit n y a ha]
    exact low_le (weight n u y) a
  · subst y
    rw [show delta ones = 1 by rfl,Nat.mul_one,extra,Nat.add_sub_of_le (base_le_skip _ _ _)]

theorem fast_skip_eq (n : V) (u : ℕ) : fastSkip n u = pack (skipWeight n u) draws := by
  let f := fun y => factor n u * baseCoeff n y
  let g := fun y => extra n u * delta y
  have he : pack (skipWeight n u) draws = pack (fun y => f y + g y) draws :=
    pack_ext _ _ _ (fun y hy => skip_correct n y u (total_of_mem_draws hy))
  rw [he,pack_add]
  unfold f g fastSkip
  rw [pack_mul,pack_mul,base_word_eq,pack_delta,Nat.mul_comm (extra _ _)]

theorem fast_read_eq (n : V) (u : ℕ) (a : A) :
    factor n u * baseWord (bump n a) - fastSkip n u = pack (readWeight n u a) draws := by
  apply Nat.sub_eq_of_eq_add
  rw [fast_skip_eq,← pack_add,base_word_eq,← pack_mul]
  apply pack_ext
  intro y _
  have hl : skipWeight n u y ≤ weight n u y a := by
    rw [skipWeight,tab_eq]
    exact low_le _ _
  rw [readWeight,Nat.sub_add_cancel hl]
  rfl

theorem fastGoals_eq_all (n : V) (u : ℕ) : fastGoals n u = goals n u :=
  Prod.ext (fast_skip_eq n u) (funext fun a => fast_read_eq n u a)

theorem fastGoals_eq {n : V} {u : ℕ} (_h : valid n u = true) : fastGoals n u = goals n u :=
  fastGoals_eq_all n u

end CF6753.Packed
