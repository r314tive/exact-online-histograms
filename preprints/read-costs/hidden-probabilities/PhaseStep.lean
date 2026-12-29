import Phase

/-! A rational stochastic update for every input letter.
The same controller works for all finite lengths, including empty blocks.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Phase
open PrivateCoin
noncomputable section
open scoped Classical
variable {k : ℕ}

def two (build : MapBit → MapBit → Phase k) (f g : MapBit) (a : A) :=
  let b := encodeBit a
  Draw.fair
    (Draw.fair (Draw.pure (build (fixed f b) (fixed g b)))
               (Draw.pure (build (fixed f b) (act g b))))
    (Draw.fair (Draw.pure (build (act f b) (fixed g b)))
               (Draw.pure (build (act f b) (act g b))))

def firstBit (flag : Bool) : MapBit :=
  fun i => if flag then !i else false

def update (s : Phase k) (a : A) : Draw (Phase k) :=
  match s with
  | search i =>
      if a = 2 then
        Draw.mix (bias (k-i.val)) (bias_bounds _).1.le (bias_bounds _).2
          (Draw.pure (waitPair i true false false)) (Draw.pure (waitPair i false false false))
      else if h : i.val < k then
        Draw.mix (3/4) (by decide +kernel) (by decide +kernel)
          (Draw.pure (first i (encodeBit a) Bool.not)) (Draw.pure (search ⟨i.val+1,by omega⟩))
      else two pair id id a
  | first i b f =>
      if a = 2 then Draw.pure (waitBit i b (f false)) else
        Draw.fair (Draw.pure (first i b (fixed f (encodeBit a))))
                  (Draw.pure (first i b (act f (encodeBit a))))
  | waitBit i b flag =>
      if i.val = 0 then
        Draw.pure (lastBit (firstBit (flag && decide (b ≠ encodeBit a))))
      else Draw.pure (waitBit ⟨i.val-1,by omega⟩ b flag)
  | lastBit f =>
      Draw.fair (Draw.pure (lastBit (fixed f (encodeBit a))))
                (Draw.pure (lastBit (act f (encodeBit a))))
  | pair f g =>
      if a = 2 then Draw.pure (waitPair ⟨k,by omega⟩ true (f false) (g false))
      else two pair f g a
  | waitPair i m b c =>
      if i.val = 0 then two (lastPair m b c) id id a
      else Draw.pure (waitPair ⟨i.val-1,by omega⟩ m b c)
  | lastPair m b c f g => two (lastPair m b c) f g a

theorem bit_step (a : A) (w : Word5) :
    bits (a::w) = encodeBit a :: bits w := rfl

theorem two_left (f g : MapBit) (a : A) (w : Word5) :
    (two (pair (k := k)) f g a).avg (fun z => score z w) =
    remScore f g (value (encodeBit a::left w)) (value ((right w).drop k)) := by
  simp only [two,Draw.avg_fair,Draw.avg_pure,score]
  exact remScore_avg _ _ _ _ _

theorem two_right (m b c : Bool) (f g : MapBit) (a : A) (w : Word5) :
    (two (lastPair (k := k) m b c) f g a).avg (fun z => score z w) =
    quadratic m b c (plug f (value (bits (a::w)))) (plug g (value (bits (a::w)))) := by
  simp only [two,Draw.avg_fair,Draw.avg_pure,score]
  rw [double_avg,digit_pull,digit_pull,bit_step]

theorem next_bias (i : Fin (k+1)) (h : i.val < k) :
    bias (k-i.val) = bias (k-(i.val+1))/4 := by
  rw [show k-i.val = k-(i.val+1)+1 by omega,bias,bias,pow_succ]
  ring

theorem tail_drop (n : ℕ) (u : List Bool) :
    (u.drop n).tail = u.drop (n+1) := by
  induction n generalizing u with
  | zero => cases u <;> rfl
  | succ n ih =>
    cases u with
    | nil => simp
    | cons a u => rw [List.drop_succ_cons,List.drop_succ_cons,ih]

theorem search_step (i : Fin (k+1)) (a : A) (w : Word5) :
    (update (search i) a).avg (fun z => score z w) = score (search i) (a::w) := by
  rw [update,score,left,right]
  by_cases ha : a = 2
  · simp only [if_pos ha,Draw.avg_mix,Draw.avg_pure,score,quadratic,bit,if_true,
      Bool.false_eq_true,if_false,dist2,value]
    ring
  simp only [if_neg ha]
  by_cases hi : i.val < k
  · simp only [dif_pos hi,Draw.avg_mix,Draw.avg_pure,score,plug_neg]
    rw [next_bias i hi,reflect_pair (encodeBit a::left w) ((right w).drop i.val)]
    simp only [cross,testBit,digit,List.headD_cons,List.tail_cons,tail_drop]
    split <;> ring
  rw [dif_neg hi,two_left,show i.val = k from by omega,Nat.sub_self]
  simp only [remScore,plug_id,bias,pow_zero,div_one,dist2,sq]

theorem eval_firstBit (a b flag : Bool) (u : List Bool) :
    4/3 * plug (firstBit (flag && decide (b ≠ a))) (value u) =
      testBit b (bit flag) (a::u) := by
  cases a <;> cases b <;> cases flag <;>
    simp [firstBit,plug,bit,testBit,digit,List.headD]

theorem drop_step (n : ℕ) (h : n ≠ 0) (a : A) (w : Word5) :
    (bits (a::w)).drop n = (bits w).drop (n-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  exact List.drop_succ_cons


/-- A transition consumes the first letter. The averaging identity
therefore certifies all lengths, with no bound on either block. -/
theorem derivative (s : Phase k) (a : A) (w : Word5) :
    (update s a).avg (fun z => score z w) = score s (a::w) := by
  cases s with
  | search i => exact search_step _ _ _
  | first i b f =>
    rw [update,score,left,right]
    by_cases h : a = 2
    · simp only [if_pos h,Draw.avg_pure,score,value,plug_zero]
    simp only [if_neg h,Draw.avg_fair,Draw.avg_pure,score]
    rw [← digit_pull]
    unfold testBit
    split <;> ring
  | waitBit i b flag =>
    rw [update,score]
    by_cases h : i.val = 0
    · rw [if_pos h,Draw.avg_pure,score,h,List.drop_zero,bit_step]
      exact eval_firstBit _ _ _ _
    rw [if_neg h,Draw.avg_pure,score,drop_step _ h]
  | lastBit f =>
    simp only [update,Draw.avg_fair,Draw.avg_pure,score,bit_step]
    rw [← digit_pull]
    ring
  | pair f g =>
    rw [update,score,left,right]
    by_cases h : a = 2
    · simp only [if_pos h,Draw.avg_pure,score,value,remScore,plug_zero,quadratic,if_true]
    simp only [if_neg h,two_left]
  | waitPair i m b c =>
    rw [update,score]
    by_cases h : i.val = 0
    · rw [if_pos h,two_right,plug_id,h,List.drop_zero]
    rw [if_neg h,Draw.avg_pure,score,drop_step _ h]
  | lastPair m b c f g =>
    rw [update,score,two_right]

/-- Terminal vector and its exact expected value after a finite word. -/
def execute : List A → Phase k → ℚ
  | [], s => score s []
  | a::w, s => (update s a).avg (execute w)

theorem execute_eq (w : Word5) (s : Phase k) : execute w s = score s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => rw [execute,funext ih,derivative]

theorem generate (k : ℕ) (w : Word5) :
    execute w (start k) = bias k + kernelValue w :=
  (execute_eq _ _).trans (begin_score _ _)

end
end CF6753.Shadow.Phase
