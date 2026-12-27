import Sparse.Table

/-! Six 126-lane words can be accumulated in a single integer product.
Only the six decoded blocks enter the policy. The decoder deliberately
ignores any higher bits. For canonical encoding require m < block^6. -/
namespace CF6753.Sparse.Wide
open Packed

def block : ℕ := radix ^ 126
def part (m i : ℕ) := m / block ^ i % block
def words (m : ℕ) : ℕ × (A → ℕ) := (part m 0, fun a => part m (a.val+1))

variable {P : Type}

def unpack (b m : ℕ) (sk : Bag P) (rd : A → Bag P) : Partial P :=
  ⟨b, ⟨part m 0,sk⟩, fun a => ⟨part m (a.val+1),rd a⟩⟩

def ok (b m : ℕ) (sk : Bag P) (rd : A → Bag P) : Bool :=
  let check := fun i links => decide (clean (part m i) 126) &&
    (part m i % (radix-1) == Bag.total (links : Bag P))
  decide (0 < b) && check 0 sk && Numeric.axes.all fun a =>
    check (a.val+1) (rd a) && (Bag.total sk + Bag.total (rd a) == b)

theorem ok_eq {b m : ℕ} {sk : Bag P} {rd : A → Bag P} :
    ok b m sk rd = (unpack b m sk rd).ok := rfl

theorem ok_clean {b m : ℕ} {sk : Bag P} {rd : A → Bag P}
    (h : ok b m sk rd = true) (i : ℕ) (hi : i < 6) : clean (part m i) 126 := by
  rw [ok_eq] at h
  cases i with
  | zero => exact Partial.clean_sk h
  | succ i => exact Partial.clean_rd h ⟨i,by omega⟩

theorem bp : 0 < block := Nat.pow_pos rp

theorem part_zero (x : ℕ) : part x 0 = x % block := by simp [part]
theorem part_succ (x i : ℕ) : part x (i+1) = part (x/block) i := by
  rw [part,part,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm block]

theorem part_add {x y i : ℕ} (h : ∀ j ≤ i, part x j + part y j < block) :
    part (x+y) i = part x i + part y i := by
  have h0 := h 0 (Nat.zero_le _)
  rw [part_zero,part_zero] at h0
  induction i generalizing x y with
  | zero => rw [part_zero,part_zero,part_zero,Nat.add_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    rw [part_succ,part_succ,part_succ,Nat.add_div bp,if_neg (Nat.not_le.mpr h0), Nat.add_zero]
    have hn (j : ℕ) (hj : j ≤ i) : part (x/block) j + part (y/block) j < block := by
      rw [← part_succ,← part_succ]
      exact h (j+1) (by omega)
    have h' := hn 0 (Nat.zero_le _)
    rw [part_zero,part_zero] at h'
    exact ih hn h'

@[simp] theorem part_zeros (i : ℕ) : part 0 i = 0 := by simp [part]

theorem part_mul {w x i : ℕ} (h : ∀ j ≤ i, w * part x j < block) :
    part (w*x) i = w * part x i := by
  induction w generalizing i with
  | zero => simp
  | succ w ih =>
    have step {j : ℕ} (hj : j ≤ i) : part (w*x) j = w * part x j := by
      exact ih fun k hk => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ w))
        (h k (hk.trans hj))
    rw [Nat.succ_mul, part_add, step le_rfl, Nat.succ_mul]
    intro j hj
    rw [step hj,← Nat.succ_mul]
    exact h j hj

theorem part_dot_aux (s : Bag P) (v : P → ℕ) {i : ℕ}
    (h : ∀ j ≤ i, Bag.dot s (fun p => part (v p) j) < block) :
    part (Bag.dot s v) i = Bag.dot s (fun p => part (v p) i) := by
  induction s generalizing i with
  | nil => simp [Bag.dot]
  | cons a t ih =>
    simp only [Bag.dot,List.map_cons,List.sum_cons] at h ⊢
    have one {j : ℕ} (hj : j ≤ i) : part (a.2 * v a.1) j = a.2 * part (v a.1) j := by
      apply part_mul
      intro k hk
      have := h k (hk.trans hj)
      omega
    have rest {j : ℕ} (hj : j ≤ i) :
        part (Bag.dot t v) j = Bag.dot t (fun p => part (v p) j) := by
      apply ih
      intro k hk
      have := h k (hk.trans hj)
      unfold Bag.dot
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) this
    change part (a.2 * v a.1 + Bag.dot t v) i =
      a.2 * part (v a.1) i + Bag.dot t (fun p => part (v p) i)
    rw [part_add,one le_rfl,rest le_rfl]
    intro j hj
    rw [one hj,rest hj]
    exact h j hj

theorem masked_le {x : ℕ} (h : clean x 126) : x ≤ repeatLane (limit-1) 126 :=
  le_trans h.symm.le Nat.and_le_right

theorem capacity : 2^30 * repeatLane (limit-1) 126 < block := by
  calc
    2^30 * repeatLane (limit-1) 126 = (2^30 * (limit-1)) * unit 126 := by
      rw [repeatLane,Nat.mul_comm (unit 126),Nat.mul_assoc]
    _ ≤ (radix-1) * unit 126 := Nat.mul_le_mul_right _ (by decide)
    _ < block := by unfold block; rw [← unit_mul]; exact Nat.lt_succ_self _

theorem part_dot (s : Bag P) (v : P → ℕ)
    (hc : ∀ p i, i < 6 → clean (part (v p) i) 126)
    (hw : Bag.total s < 2 ^ 30) {i : ℕ} (hi : i < 6) :
    part (Bag.dot s v) i = Bag.dot s (fun p => part (v p) i) := by
  apply part_dot_aux
  intro j hj
  have h (t : Bag P) :
      Bag.dot t (fun p => part (v p) j) ≤ Bag.total t * repeatLane (limit-1) 126 := by
    induction t with
    | nil => simp [Bag.dot,Bag.total]
    | cons a t ih =>
      simp only [Bag.dot,Bag.total,List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (masked_le (hc _ _ (hj.trans_lt hi)))) ih
  exact lt_of_le_of_lt ((h s).trans (Nat.mul_le_mul_right _ hw.le)) capacity

end CF6753.Sparse.Wide
