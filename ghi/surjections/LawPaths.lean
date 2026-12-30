import Continuation

/-!
s contains the labels that have appeared. The array x counts only their
repetitions. An unseen label therefore has x i = 0. At completion each
label will have an additional first occurrence, hence the array fill x.
-/
namespace Draws.Conditioned
open Finset Path
variable {A : Type} [DecidableEq A] [Fintype A]

def fill (x : Counts A) : Counts A := fun i => x i + 1

def valid (s : Finset A) (x : Counts A) := ∀ i, i ∉ s → x i=0

abbrev Prize (A : Type) := ℚ → Counts A → ℚ
abbrev StatePrice (A : Type) := Finset A → Counts A → ℚ → ℚ

structure Grade (A : Type) [DecidableEq A] where
  inc : ℕ → Counts A → ℚ
  nn : ∀ k x, 0 ≤ inc k x
  invariant : ∀ k i j x, inc k (flipAt i j x) = inc k x
  increasing : ∀ k {i j x y}, Closer i j x y → inc k x ≤ inc k y

def Sym (f : Prize A) := ∀ i j x t, f t (flipAt i j x) = f t x

structure Better (f : Prize A) : Prop where
  sym : Sym f
  high : ∀ {t u x}, t ≤ u → f t x ≤ f u x
  flat : ∀ {i j x y t}, Closer i j x y → f t x ≤ f t y

variable (b : Grade A)

def update (k : ℕ) (s : Finset A) (x : Counts A) (t : ℚ) :=
  if s=univ then t + b.inc k (fill x) else t

def repeats (k : ℕ) (v : StatePrice A) (s : Finset A) (x : Counts A) (t : ℚ) :=
  center s (fun i => v s (bump x i) (update b (k+1) s x t))

def opens (v : StatePrice A) (s : Finset A) (x : Counts A) (t : ℚ) :=
  center sᶜ (fun i => v (insert i s) x t)

def value (f : Prize A) : ℕ → StatePrice A
  | 0,s,x,t => f (update b 0 s x t) (fill x)
  | k+1,s,x,t => mixture (chance (Fintype.card A) k s.card)
      (repeats b k (value f k) s x t) (opens (value f k) s x t)

variable {s : Finset A} {x y : Counts A} {i j : A} {t u : ℚ} {f : Prize A}

omit [Fintype A] [DecidableEq A] in
theorem fill_closer (h : Closer i j x y) : Closer i j (fill x) (fill y) :=
  ⟨h.diff,fun a b c => congrArg (·+1) (h.same a b c),
    by unfold fill; have := h.total; omega, Nat.succ_le_succ h.left, Nat.succ_le_succ h.right,
    Nat.succ_le_succ h.large⟩

omit [Fintype A] in
theorem after_repeat (h : valid s x) (hi : i ∈ s) : valid s (bump x i) := by
  intro j hj
  have hn : j ≠ i := by rintro rfl; contradiction
  simp [bump,hn,h j hj]

omit [Fintype A] in
theorem after_open (h : valid s x) (i : A) : valid (insert i s) x :=
  fun j hj => h j (fun hh => hj (mem_insert_of_mem hh))

omit [DecidableEq A] in
theorem not_full (hi : i ∉ s) : s ≠ univ := by
  intro h; exact hi (h.symm ▸ mem_univ _)

theorem gain_nn (k : ℕ) (s : Finset A) (x : Counts A) (t : ℚ) :
    t ≤ update b k s x t := by
  unfold update; split
  · exact le_add_of_nonneg_right (b.nn _ _)
  · exact le_rfl

theorem update_le (k : ℕ) (s : Finset A) (h : Closer i j x y) (ht : t ≤ u) :
    update b k s x t ≤ update b k s y u := by
  unfold update
  split
  · exact add_le_add ht (b.increasing _ (fill_closer h))
  · exact ht

theorem value_high (hf : Better f) (ht : t ≤ u) (k : ℕ) (s : Finset A)
    (x : Counts A) [Nonempty A] (hk : Fintype.card A ≤ s.card+k) :
    value b f k s x t ≤ value b f k s x u := by
  induction k generalizing s x t u with
  | zero =>
    rw [value,value]; apply hf.high; unfold update
    split
    · exact add_le_add ht le_rfl
    · exact ht
  | succ k ih =>
    rw [value,value]
    have hc := fraction Fintype.card_pos (card_le_univ s) hk
    have hop : opens (value b f k) s x t ≤ opens (value b f k) s x u := by
      apply center_mono
      intro i hi
      apply ih ht
      rw [card_insert_of_not_mem (mem_compl.mp hi)]; omega
    by_cases h : 0 < s.card ∧ Fintype.card A ≤ s.card+k
    · refine mix_mono hc.1 hc.2 ?_ hop
      apply center_mono
      intro i _
      refine ih ?_ s _ h.2
      unfold update; split
      · exact add_le_add ht le_rfl
      · exact ht
    · simpa only [mixture,no_repeat h,zero_mul,sub_zero,one_mul,zero_add] using hop

end Draws.Conditioned
