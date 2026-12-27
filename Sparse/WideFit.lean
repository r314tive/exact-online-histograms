import Sparse.Wide

/-! A single 756-lane test for the skip and five read words. -/
namespace CF6753.Sparse.Wide
open Packed

def bundle : List ℕ → ℕ
  | [] => 0
  | h :: t => h + block * bundle t

def join (s : ℕ) (r : A → ℕ) : ℕ :=
  bundle [s,r 0,r 1,r 2,r 3,r 4]

theorem bundle_lane {xs : List ℕ} (h : ∀ x ∈ xs, clean x 126) {i : ℕ} (hi : i < xs.length) :
    part (bundle xs) i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have hb : a < block := clean_word (h a (by simp))
    cases i with
    | zero => rw [bundle,part_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]; rfl
    | succ i =>
      rw [bundle,part_succ,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hb,Nat.zero_add]
      exact ih (fun x hx => h x (by simp [hx])) (by simpa using hi)

theorem clean_list {s : ℕ} {r : A → ℕ} (hs : clean s 126) (hr : ∀ a, clean (r a) 126) :
    ∀ x ∈ [s,r 0,r 1,r 2,r 3,r 4], clean x 126 := by
  intro x hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs
  all_goals exact hr _

theorem join_skip {s : ℕ} {r : A → ℕ} (hs : clean s 126) (hr : ∀ a, clean (r a) 126) :
    part (join s r) 0 = s := bundle_lane (clean_list hs hr) (by decide : 0 < 6)

theorem join_read {s : ℕ} {r : A → ℕ} (hs : clean s 126) (hr : ∀ a, clean (r a) 126) (a : A) :
    part (join s r) (a.val+1) = r a := by
  rw [join,bundle_lane (clean_list hs hr) (by simp; omega)]
  fin_cases a <;> rfl

set_option exponentiation.threshold 16384 in
theorem part_and (x y i : ℕ) : part (x &&& y) i = part x i &&& part y i := by
  simp only [part,block,radix,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

set_option maxRecDepth 8192 in
theorem part_mask_fin :
    ∀ i : Fin 6, part (repeatLane (limit-1) 756) i.val = repeatLane (limit-1) 126 := by
  decide +kernel

theorem part_clean {x : ℕ} (h : clean x 756) (i : ℕ) (hi : i < 6) :
    clean (part x i) 126 := by
  have he := congrArg (fun y => part y i) h
  change part (x &&& repeatLane (limit-1) 756) i = part x i at he
  rw [part_and,show part (repeatLane (limit-1) 756) i = _ from part_mask_fin ⟨i,hi⟩] at he
  exact he

def fits (x y : ℕ) : Bool :=
  decide (clean x 756) && decide (clean (y-x) 756) && (x + (y-x) == y)

theorem fits_part {x y : ℕ} (h : fits x y = true) {i : ℕ} (hi : i < 6) :
    fitsWord (part x i) (part y i) = true := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have he : part x i + part (y-x) i = part y i := by
    rw [← part_add, h.2]
    intro j hj
    have hx := masked_le (part_clean h.1.1 j (hj.trans_lt hi))
    have hd := masked_le (part_clean h.1.2 j (hj.trans_lt hi))
    apply lt_of_le_of_lt (Nat.add_le_add hx hd)
    rw [← two_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^30)) capacity
  have hd : part y i - part x i = part (y-x) i :=
    Nat.sub_eq_of_eq_add (by rw [← he,Nat.add_comm])
  simp only [fitsWord,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,hd]
  exact ⟨⟨part_clean h.1.1 i hi,part_clean h.1.2 i hi⟩,he⟩

theorem fits_all {P : Type} (b : Bag P) (v : P → ℕ)
    (hc : ∀ p i, i < 6 → clean (part (v p) i) 126)
    (hw : Bag.total b < 2 ^ 30)
    {s : ℕ} {r : A → ℕ} (hs : clean s 126) (hr : ∀ a, clean (r a) 126)
    (h : fits (Bag.dot b v) (join s r) = true) :
    fitsWord (Bag.dot b fun p => part (v p) 0) s = true ∧
    ∀ a : A, fitsWord (Bag.dot b fun p => part (v p) (a.val+1)) (r a) = true := by
  constructor
  · have he := fits_part h (by decide : 0 < 6)
    rwa [part_dot b v hc hw (by decide : 0 < 6),join_skip hs hr] at he
  · intro a
    have hi : a.val+1 < 6 := by omega
    have he := fits_part h hi
    rwa [part_dot b v hc hw hi,join_read hs hr a] at he

end CF6753.Sparse.Wide
