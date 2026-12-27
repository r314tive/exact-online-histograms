import Sparse.Table
/-!
Packing sparse capacities. An untrusted key function is allowed to be many-to-one.
A left inverse is checked on the support of *both* bags. Only the bound on
the total amount protects each of the digits used to recover the coefficients.
-/
namespace CF6753.Sparse.Bucket
open Packed

variable {N : Nat}
abbrev P (N : Nat) := Fin N

structure Dict where
  size : Nat
  key : P N → Nat
  back : Nat → Nat

def valid (h : Dict (N := N)) (i : P N) :=
  h.key i < h.size && h.back (h.key i) == i.val

def word (k : P N → Nat) (v : P N → Nat) : Bag (P N) → Nat
  | [] => 0
  | (x,m) :: xs => ((m * v x) <<< (128 * k x)) + word k v xs

def total (v : P N → Nat) : Bag (P N) → Nat
  | [] => 0
  | (x,m) :: xs => m * v x + total v xs

def readback (k : P N → Nat) (v : P N → Nat) (i : Nat) : Bag (P N) → Nat
  | [] => 0
  | (x,m) :: xs => (if k x = i then m * v x else 0) + readback k v i xs

theorem read_bound (k : P N → Nat) (v : P N → Nat) (i : Nat) (xs : Bag (P N)) :
    readback k v i xs ≤ total v xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases x
    simp only [readback,total]
    exact Nat.add_le_add (by split <;> simp) ih

theorem one {m : ℕ} (hm : m < radix) (k i : ℕ) :
    lane (m <<< (128*k)) i = if k = i then m else 0 := by
  rw [Nat.shiftLeft_eq, pow_mul]
  change lane (m * radix^k) i = _
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => simp [lane_zero,Nat.mod_eq_of_lt hm]
    | succ k => simp [lane_zero,Nat.pow_succ,← Nat.mul_assoc]
  | succ i ih =>
    cases k with
    | zero => rw [lane_succ,pow_zero,mul_one,Nat.div_eq_of_lt hm]; simp [lane]
    | succ k => rw [lane_succ,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_div_cancel _ rp,ih]; simp

theorem read_word (k : P N → Nat) (v : P N → Nat) (i : Nat) (xs : Bag (P N))
    (h : total v xs < radix) : lane (word k v xs) i = readback k v i xs := by
  induction xs generalizing i with
  | nil => simp [word,readback,lane]
  | cons x xs ih =>
    obtain ⟨x,m⟩ := x
    rw [total] at h
    have hm : m * v x < radix := by omega
    have ht : total v xs < radix := by omega
    rw [word,readback,lane_add_aux,one hm,ih _ ht]
    intro j _
    rw [one hm,ih _ ht]
    have := read_bound k v j xs
    split <;> omega

theorem read_coeff (h : Dict (N := N)) (v : P N → Nat) (i : P N) (xs : Bag (P N))
    (ok : xs.all (fun e => valid h e.1) = true) (hi : valid h i = true) :
    readback h.key v (h.key i) xs = Bag.coeff xs i * v i := by
  induction xs with
  | nil => simp [readback,Bag.coeff]
  | cons x xs ih =>
    obtain ⟨x,m⟩ := x
    rw [List.all_cons,Bool.and_eq_true] at ok
    have hl := ok.1
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at hl hi
    have he : h.key x = h.key i ↔ x = i :=
      ⟨fun e => Fin.ext (hl.2.symm.trans ((congrArg _ e).trans hi.2)),congrArg _⟩
    rw [readback,Bag.coeff_cons,ih ok.2,Nat.add_mul,if_congr he rfl rfl]
    by_cases hxi : x = i <;> simp [hxi]

def fits (h : Dict (N := N)) (b c : Bag (P N)) (v : P N → Nat) :=
  b.all (fun e => valid h e.1) && c.all (fun e => valid h e.1) &&
  decide (total (fun _ => 1) b < radix) && decide (total v c < radix) &&
  let x := word h.key (fun _ => 1) b
  let y := word h.key v c
  decide (clean x h.size) && decide (clean (y-x) h.size) && (x + (y-x) == y)

theorem sound {h : Dict (N := N)} {b c : Bag (P N)} {v : P N → Nat}
    (ok : fits h b c v = true) : Bag.fits b c v = true := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hb,hc⟩,h1⟩,h2⟩,⟨ha,hd⟩,he⟩ := ok
  apply List.all_eq_true.mpr
  intro e hmem
  have hi := List.all_eq_true.mp hb e hmem
  have hl : h.key e.1 < h.size := by
    simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using
      (show decide (h.key e.1 < h.size) = true from (Bool.and_eq_true_iff.mp hi).1)
  have heq := lane_le ha hd he hl
  rw [read_word _ _ _ _ h1,read_word _ _ _ _ h2,
      read_coeff h _ _ _ hb hi,read_coeff h _ _ _ hc hi,mul_one] at heq
  exact decide_eq_true heq

end CF6753.Sparse.Bucket
