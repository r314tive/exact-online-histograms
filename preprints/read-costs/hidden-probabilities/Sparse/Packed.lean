import CF6753.NumericProof

/-! Exact simultaneous arithmetic for many columns of integer certificates.
A lane contains 108 usable bits and 20 guard bits. Arithmetic checks below
require no trust in how the vectors of literals were generated. -/
namespace CF6753.Packed
open Numeric

def radix : Nat := 2 ^ 128
def limit : Nat := 2 ^ 108
def lane (x i : Nat) := x / radix ^ i % radix
def unit (n : Nat) := (radix ^ n - 1) / (radix - 1)
def repeatLane (x n : Nat) := unit n * x

theorem rp : 0 < radix := by decide
theorem lp : 0 < limit := by decide
theorem radix_ge : limit + limit ≤ radix := by decide

theorem unit_mul (n : Nat) : (radix-1)*unit n + 1 = radix^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (radix-1)*(radix*unit n+1)+1 = radix^(n+1) := by
      rw [Nat.pow_succ,← ih,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,
        Nat.mul_left_comm, Nat.mul_comm radix, Nat.add_assoc]
      have h := rp
      omega
    have hu : radix*unit n+1 = unit (n+1) := by
      exact Nat.eq_div_of_mul_eq_right (by decide : radix-1 ≠ 0) (by omega)
    rw [← hu]
    exact h

theorem unit_succ (n : Nat) : unit (n+1) = radix*unit n+1 := by
  have ih := unit_mul n
  have h := unit_mul (n+1)
  rw [Nat.pow_succ,← ih,Nat.add_mul,Nat.one_mul] at h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < radix-1)
  rw [Nat.mul_add _ _ 1, Nat.mul_one, Nat.mul_left_comm, Nat.mul_comm radix]
  have := rp
  omega

theorem repeat_succ (x n : Nat) :
    repeatLane x (n+1) = radix*repeatLane x n+x := by
  rw [repeatLane,unit_succ,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,repeatLane]

theorem lane_zero (x : Nat) : lane x 0 = x % radix := by simp [lane]
theorem lane_succ (x i : Nat) : lane x (i+1) = lane (x/radix) i := by
  rw [lane,lane,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm radix]

theorem lane_repeat {x i n : Nat} (hx : x < radix) (hi : i < n) :
    lane (repeatLane x n) i = x := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [lane_zero, repeat_succ, Nat.mul_add_mod,Nat.mod_eq_of_lt hx]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [lane_succ,repeat_succ,Nat.mul_add_div rp, Nat.div_eq_of_lt hx,Nat.add_zero]
      exact ih (by omega)

theorem lane_and (x y i : Nat) : lane (x &&& y) i = lane x i &&& lane y i := by
  simp only [lane, radix, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

def clean (x n : Nat) : Prop := x &&& repeatLane (limit-1) n = x

instance (x n : Nat) : Decidable (clean x n) := by unfold clean; infer_instance

theorem clean_bound {x i n : Nat} (hc : clean x n) (hi : i < n) : lane x i < limit := by
  have h := congrArg (fun y => lane y i) hc
  change lane (x &&& repeatLane (limit-1) n) i = lane x i at h
  rw [lane_and, lane_repeat (by decide : limit-1 < radix) hi] at h
  exact h ▸ Nat.lt_of_le_of_lt Nat.and_le_right (by have := lp; omega)

theorem lane_add_aux {x y i : Nat} (h : ∀ j ≤ i, lane x j + lane y j < radix) :
    lane (x+y) i = lane x i + lane y i := by
  have h0 := h 0 (Nat.zero_le _)
  rw [lane_zero,lane_zero] at h0
  induction i generalizing x y with
  | zero =>
    rw [lane_zero,lane_zero,lane_zero,Nat.add_mod,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    rw [lane_succ,lane_succ,lane_succ,Nat.add_div rp,if_neg (Nat.not_le.mpr h0), Nat.add_zero]
    have hn (j : Nat) (hj : j ≤ i) : lane (x/radix) j + lane (y/radix) j < radix := by
      rw [← lane_succ,← lane_succ]
      exact h (j+1) (by omega)
    have h' := hn 0 (Nat.zero_le _)
    rw [lane_zero,lane_zero] at h'
    exact ih hn h'

theorem lane_add {x y i n : Nat} (hx : clean x n) (hy : clean y n) (hi : i < n) :
    lane (x+y) i = lane x i + lane y i := by
  apply lane_add_aux
  intro j hj
  apply Nat.lt_of_lt_of_le _ radix_ge
  exact Nat.add_lt_add (clean_bound hx (by omega)) (clean_bound hy (by omega))

theorem lane_le {x d y i n : Nat} (hx : clean x n) (hd : clean d n) (he : x+d=y)
    (hi : i < n) : lane x i ≤ lane y i := by
  rw [← he,lane_add hx hd hi]
  omega



open Finset

@[simp] theorem lane_zero_word (i : Nat) : lane 0 i = 0 := by simp [lane]

theorem clean_word {x n : Nat} (hc : clean x n) : x < radix ^ n := by
  have h : x ≤ repeatLane (limit-1) n := by
    calc
      x = x &&& repeatLane (limit-1) n := hc.symm
      _ ≤ _ := Nat.and_le_right
  have hg := Nat.mul_le_mul_left (unit n) (by decide : limit - 1 ≤ radix - 1)
  unfold repeatLane at h
  rw [Nat.mul_comm (unit n) (radix-1)] at hg
  rw [← unit_mul]
  exact Nat.lt_succ_of_le (h.trans hg)

theorem lane_mul_aux {w x i : Nat} (h : ∀ j ≤ i, w * lane x j < radix) :
    lane (w*x) i = w * lane x i := by
  induction w generalizing i with
  | zero => simp
  | succ w ih =>
    have step {j : Nat} (hj : j ≤ i) : lane (w*x) j = w * lane x j := by
      exact ih fun k hk => Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ w))
        (h k (hk.trans hj))
    rw [Nat.succ_mul, lane_add_aux, step le_rfl, Nat.succ_mul]
    intro j hj
    rw [step hj,← Nat.succ_mul]
    exact h j hj

theorem lane_weighted_aux {α : Type} (s : Finset α) (w v : α → Nat) {i : Nat}
    (h : ∀ j ≤ i, (∑ a ∈ s, w a * lane (v a) j) < radix) :
    lane (∑ a ∈ s, w a * v a) i = ∑ a ∈ s, w a * lane (v a) i := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha] at h ⊢
    have one {j : Nat} (hj : j ≤ i) : lane (w a * v a) j = w a * lane (v a) j := by
      apply lane_mul_aux
      intro k hk
      have := h k (hk.trans hj)
      omega
    have rest {j : Nat} (hj : j ≤ i) :
        lane (∑ b ∈ s, w b * v b) j = ∑ b ∈ s, w b * lane (v b) j := by
      apply ih
      intro k hk
      have := h k (hk.trans hj)
      omega
    rw [lane_add_aux, one le_rfl, rest le_rfl]
    intro j hj
    rw [one hj,rest hj]
    exact h j hj

theorem lane_weighted {α : Type} (s : Finset α) (w v : α → Nat) {i n : Nat}
    (hc : ∀ a ∈ s, clean (v a) n) (hw : (∑ a ∈ s, w a) < 2 ^ 18) (hi : i < n) :
    lane (∑ a ∈ s, w a * v a) i = ∑ a ∈ s, w a * lane (v a) i := by
  apply lane_weighted_aux
  intro j hj
  calc
    (∑ a ∈ s, w a * lane (v a) j) ≤ ∑ a ∈ s, w a * limit :=
      sum_le_sum fun a ha => Nat.mul_le_mul_left _ (clean_bound (hc a ha) (hj.trans_lt hi)).le
    _ = (∑ a ∈ s, w a) * limit := by rw [Finset.sum_mul]
    _ ≤ 2 ^ 18 * limit := Nat.mul_le_mul_right _ hw.le
    _ < radix := by decide

theorem sum_lanes_mod {x n : Nat} (h : x < radix ^ n) :
    (∑ i ∈ range n, lane x i) % (radix - 1) = x % (radix - 1) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero] at h
    have : x = 0 := by omega
    simp [this]
  | succ n ih =>
    have hu : x/radix < radix^n := by
      apply (Nat.div_lt_iff_lt_mul rp).mpr
      rwa [Nat.pow_succ] at h
    rw [sum_range_succ',lane_zero]
    simp only [lane_succ]
    rw [Nat.add_mod,ih hu,← Nat.add_mod]
    have hx : x/radix + x%radix + (radix-1)*(x/radix) = x := by
      rw [Nat.add_right_comm,Nat.add_comm (x/radix), ← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ radix from rp), Nat.div_add_mod]
    exact (Nat.add_mul_mod_self_left _ _ _).symm.trans (congrArg (· % (radix-1)) hx)

theorem sum_lanes {x n : Nat} (hc : clean x n) (hn : n < 2 ^ 18) :
    (∑ i ∈ range n, lane x i) = x % (radix - 1) := by
  have hlt : (∑ i ∈ range n, lane x i) < radix - 1 := by
    calc
      (∑ i ∈ range n, lane x i) ≤ ∑ _ ∈ range n, limit :=
        sum_le_sum fun _ hi => (clean_bound hc (mem_range.mp hi)).le
      _ = n * limit := by simp
      _ ≤ 2 ^ 18 * limit := Nat.mul_le_mul_right _ hn.le
      _ < radix - 1 := by decide
  exact (Nat.mod_eq_of_lt hlt).symm.trans (sum_lanes_mod (clean_word hc))



theorem lane_weighted_list_aux {α : Type} (s : List α) (w v : α → Nat) {i : Nat}
    (h : ∀ j ≤ i, (s.map fun a => w a * lane (v a) j).sum < radix) :
    lane (s.map fun a => w a * v a).sum i = (s.map fun a => w a * lane (v a) i).sum := by
  induction s generalizing i with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons] at h ⊢
    have one {j : Nat} (hj : j ≤ i) : lane (w a * v a) j = w a * lane (v a) j := by
      apply lane_mul_aux
      intro k hk
      have := h k (hk.trans hj)
      omega
    have rest {j : Nat} (hj : j ≤ i) :
        lane (s.map fun b => w b * v b).sum j = (s.map fun b => w b * lane (v b) j).sum := by
      apply ih
      intro k hk
      have := h k (hk.trans hj)
      omega
    rw [lane_add_aux, one le_rfl, rest le_rfl]
    intro j hj
    rw [one hj,rest hj]
    exact h j hj

theorem lane_weighted_list {α : Type} (s : List α) (w v : α → Nat) {i n : Nat}
    (hc : ∀ a ∈ s, clean (v a) n) (hw : (s.map w).sum < 2 ^ 18) (hi : i < n) :
    lane (s.map fun a => w a * v a).sum i = (s.map fun a => w a * lane (v a) i).sum := by
  apply lane_weighted_list_aux
  intro j hj
  have aux (t : List α) (ht : ∀ a ∈ t, clean (v a) n) :
      (t.map fun a => w a * lane (v a) j).sum ≤ (t.map w).sum * limit := by
    induction t with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _
        (clean_bound (ht a (by simp)) (hj.trans_lt hi)).le) (ih (fun b hb => ht b (by simp [hb])))
  exact lt_of_le_of_lt (aux s hc) (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw.le)
    (by decide : 2^18 * limit < radix))

end CF6753.Packed
