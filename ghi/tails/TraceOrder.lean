import MatchStep

/-!
Comparison of any increasing statistic obtained by accumulating gains.
The second clause is strict whenever a word can improve on the trace
of all zeros and the other letters have positive probability.
-/
namespace Draws.Path
open Finset
variable {A B : Type} [DecidableEq A] [Fintype A] [Nonempty A] [Preorder B]
  {i j : A} {x y : Counts A} {p q : A → ℚ}

structure Observer (B : Type) [Preorder B] where
  update : ℕ → B → ℕ → B
  finish : B → ℚ
  larger : ∀ n {s t : B} {u v : ℕ}, s ≤ t → u ≤ v → update n s u ≤ update n t v
  mono : Monotone finish

variable (b : Observer B)

def valAt (p : A → ℚ) : ℕ → ℕ → B → Pay A ℚ
  | 0, _, s => fun _ => b.finish s
  | r+1, n, s => fun x => step p (valAt p r (n+1) (b.update n s (gain x))) x

def seen (i j : A) (p : A → ℚ) (r n : ℕ) (s : B) : Pay A ℚ :=
  folded i j p (valAt b p r n s)

def emptyScore : ℕ → ℕ → B → ℚ
  | 0, _, s => b.finish s
  | r+1, n, s => emptyScore r (n+1) (b.update n s 0)

def possible (z : ℚ) : ℕ → ℕ → B → Counts A → Prop
  | 0, _, s, _ => z < b.finish s
  | r+1, n, s, x => ∃ a : A, possible z r (n+1) (b.update n s (gain x)) (bump x a)

theorem gain_flip (x : Counts A) (i j : A) : gain (flipAt i j x) = gain x :=
  Nat.cast_injective (R := ℚ) (reward_sym i j x)

theorem possible_flip (z : ℚ) (i j : A) {r n : ℕ} {s : B}
    (h : possible b z r n s x) : possible b z r n s (flipAt i j x) := by
  induction r generalizing n s x with
  | zero => exact h
  | succ r ih =>
    rw [possible] at h ⊢
    obtain ⟨a,ha⟩ := h
    exact ⟨Equiv.swap i j a,by rw [gain_flip,← swap_bump];exact ih ha⟩

theorem seen_step (hne : i ≠ j) (hi : 0 < p i) (hj : 0 ≤ p j)
    (hx : x j ≤ x i) (r n : ℕ) (s : B) :
    seen b i j p (r+1) n s x =
      branch i j p x (seen b i j p r (n+1) (b.update n s (gain x))) := by
  unfold seen branch
  rw [← fold_step hne hi hj hx]
  simp only [folded,valAt,gain_flip]

theorem path_order (m : Squeeze i j p q) (h : Closer i j x y)
    (r n : ℕ) {s t : B} (h₀ : s ≤ t) :
    seen b i j p r n s x ≤ seen b i j q r n t y ∧
    (floorOpen i j p → x j = 0 →
      possible b (emptyScore b r n s) r n t y →
      seen b i j p r n s x < seen b i j q r n t y) := by
  induction r generalizing n s t x y with
  | zero =>
    simp only [seen,valAt,folded_const m.pos (m.hp j),folded_const m.positive (m.hq j),
               possible,emptyScore]
    exact ⟨b.mono h₀,fun _ _ h' => h'⟩
  | succ r ih =>
    let s' := b.update n s (gain x)
    let t' := b.update n t (gain y)
    have h' : s' ≤ t' := b.larger n h₀ h.gain_le
    have hc (a : A) (ha : a ∈ others i j) :=
      ih (h.elsewhere (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1) (n+1) h'
    have ho := ih h.outer (n+1) h'
    have hi := ih h.inner (n+1) h'
    have he := ih h.cross (n+1) h'
    rw [seen_step b h.diff m.pos (m.hp j) h.left,seen_step b h.diff m.positive (m.hq j) h.right]
    have hm := match_step m h (fun a ha => (hc a ha).1) ho.1 hi.1 he.1
    refine ⟨hm.1,?_⟩
    intro ht hz can
    have hg := missing_zero h.diff hz
    have hv : emptyScore b (r+1) n s = emptyScore b r (n+1) s' := by
      simp only [emptyScore,s',hg]
    rw [hv,possible] at can
    obtain ⟨a,ha⟩ := can
    have hj : bump x i j = 0 := by simp [bump,h.diff.symm,hz]
    apply hm.2 ht
    by_cases hai : a = i
    · subst a
      exact .inr (.inl (ho.2 ht hj ha))
    by_cases haj : a = j
    · subst a
      by_cases hy : y i = y j
      · have hk := possible_flip b _ i j ha
        rw [swap_bump,flip_equal hy,Equiv.swap_apply_right] at hk
        exact .inr (.inl (ho.2 ht hj hk))
      · have hk : x j < x i := h.small.trans_lt ((lt_of_le_of_ne h.right (Ne.symm hy)).trans_le h.large)
        refine .inr (.inr ⟨hk,he.2 ht hj ?_⟩)
        rwa [inLetter,if_neg hy]
    have ha' : a ∈ others i j := mem_erase.mpr ⟨haj,mem_erase.mpr ⟨hai,mem_univ _⟩⟩
    exact .inl ⟨a,ha',(hc a ha').2 ht (by simp [bump,hz,Ne.symm haj]) ha⟩

end Draws.Path
