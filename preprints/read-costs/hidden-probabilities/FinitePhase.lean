import Endpoint

/-!
For finite observations the geometric search can be cut off with zero
payoff. On words up to the cutoff this introduces no error. The same
linear state bound therefore covers endpoints at every finite depth.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Phase
open PrivateCoin
noncomputable section
open scoped Classical
variable {k : ℕ}

/-- On reaching the delimiter before time runs out the left suffix
is empty. Its distance from the right suffix is a single square. -/
def limited : ℕ → List Bool → List Bool → ℚ
  | 0, _, _ => 0
  | _+1, [], v => (value v)^2
  | d+1, b::u, v => cross (b::u) v + limited d u v.tail / 4

theorem limited_exact {d : ℕ} (u v : List Bool) (hu : u.length ≤ d) (hv : v.length ≤ d) :
    limited d u v = dist2 u v := by
  induction d generalizing u v with
  | zero =>
    have he : u = [] := by simpa using hu
    have hf : v = [] := by simpa using hv
    simp [he,hf,limited,dist2,value]
  | succ d ih =>
    cases u with
    | nil =>
      simp only [limited,dist2,value,zero_sub,neg_sq]
    | cons b u =>
      rw [limited,reflect_pair (b::u) v,List.tail_cons,ih]
      · simpa using hu
      rw [List.length_tail]
      omega

theorem size_bits (w : Word5) : (bits w).length = w.length := by simp [bits]
theorem size_parse (w : Word5) :
    (left w).length ≤ w.length ∧ (right w).length ≤ w.length := by
  induction w with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons a w ih =>
    rw [left,right,List.length_cons]
    split
    · simp [size_bits]
    simp only [List.length_cons]
    exact ⟨Nat.succ_le_succ ih.1, le_trans ih.2 (Nat.le_succ _)⟩

def restricted : Phase k → Word5 → ℚ
  | search i, w => limited (k-i.val) (left w) ((right w).drop i.val)
  | s, w => score s w

def advance : Phase k → A → Draw (Phase k)
  | search i, a =>
    if h : i.val < k then
      if a = 2 then Draw.pure (waitPair i false false false)
      else Draw.mix (3/4) (by decide +kernel) (by decide +kernel)
        (Draw.pure (first i (encodeBit a) Bool.not)) (Draw.pure (search ⟨i.val+1,by omega⟩))
    else Draw.pure (lastBit (fun _ => false))
  | s, a => update s a

theorem restricted_bound (s : Phase k) :
    0 ≤ restricted s [] ∧ restricted s [] ≤ 2 := by
  cases s with
  | search i =>
    rw [restricted,left,right,List.drop_nil]
    cases k-i.val <;> simp [limited,value]
  | _ => exact score_bound _

theorem limited_search (i : Fin (k+1)) (a : A) (w : Word5) :
    (advance (search i) a).avg (fun z => restricted z w) =
      restricted (search i) (a::w) := by
  rw [advance,restricted,left,right]
  by_cases hi : i.val < k
  · rw [dif_pos hi,show k-i.val = k-(i.val+1)+1 by omega]
    by_cases h : a = 2
    · simp only [if_pos h,Draw.avg_pure,restricted,score,quadratic,Bool.false_eq_true,
        if_false,limited,sq]
    simp only [if_neg h,Draw.avg_mix,Draw.avg_pure,restricted,score,plug_neg,limited]
    simp only [cross,testBit,digit,List.headD_cons,List.tail_cons,tail_drop]
    split <;> ring
  rw [dif_neg hi,show k-i.val = 0 by omega,limited,Draw.avg_pure]
  simp [restricted,score,plug,bit]

theorem limited_derivative (s : Phase k) (a : A) (w : Word5) :
    (advance s a).avg (fun z => restricted z w) = restricted s (a::w) := by
  cases s with
  | search i => exact limited_search _ _ _
  | _ =>
    rw [advance,restricted,← derivative]
    all_goals try (intro j hj; contradiction)
    simp only [update]
    all_goals try split
    all_goals simp only [two,Draw.avg_fair,Draw.avg_pure,restricted]

theorem generate_finite (k : ℕ) (w : Word5) (hw : w.length ≤ k) :
    restricted (start k) w = kernelValue w := by
  simp only [start,restricted,Fin.val_zero,Nat.sub_zero,List.drop_zero,kernelValue]
  exact limited_exact _ _ ((size_parse w).1.trans hw) ((size_parse w).2.trans hw)

end
end CF6753.Shadow.Phase
