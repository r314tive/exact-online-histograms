import Levels

/-! Split each of the five levels according to a future event.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical
variable (J : Window) {k N : ℕ} {S T : Type} [Fintype S] [Fintype T]
    {p : Policy A Y S} {q : Policy A Y T}

/-- Only two one-sided conditions at position 16, in addition to
the new output alphabet on this branch. -/
structure Contact (q : Policy A Y T) : Prop where
  start : Onset q
  absent : ∀ (i j : A), i ≠ 0 → j ≠ 0 → ∀ u : Word5, u.length = 8 →
    q.read (root++([i,j]++u)) 2 (out 0) = 0
  frequent : ∀ u : Word5, u.length = 8 →
    20/21 ≤ q.read (root++([0,0]++u)) 2 (out 0)

theorem contact (hp : J.Binary p) (h : SameTo N p q)
    (hn : 16 ≤ N) : Contact q := by
  have he (u : Word5) (hu : u.length = 10) : (root++u).length < N := by
    rw [List.length_append,hu,show root.length=5 from rfl]; omega
  have ha (i j : A) (u : Word5) (hu : u.length = 8) :
      q.read (root++([i,j]++u)) 2 (out 0) = J.responseLaw i j 0 := by
    rw [(h _ (he _ (by rw [List.length_append,hu];rfl))).2,
      ← List.append_nil ([i,j]++u), hp i j u hu,Output.binary_bit]
    simp only [kernelValue,left,right,dist2,value,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow]
  constructor
  · intro u hu
    rw [mark,(h _ (he u hu)).2,(h _ (he u hu)).2]
    exact J.switch hp _ hu.ge
  · intro i j hi hj u hu
    rw [ha i j u hu,responseLaw,if_neg hi,if_neg hj]
  intro u hu
  rw [ha _ _ u hu,responseLaw,if_pos rfl,if_pos rfl,top,mul_zero,add_zero]
  linarith only [J.hi]

def signalTest (q : Policy A Y T) : ℕ → T → ℚ
  | 0, s => (q.step s).stopRead 2 (out 0)
  | n+1, s => ∑ t, ((q.step s).goSkip t + (q.step s).goRead 0 t) * signalTest q n t

theorem signal_mean (q : Policy A Y T) (v : Word5) (n : ℕ) :
    (∑ s, q.reach v s * signalTest q n s) =
      q.read (v++List.replicate n 0) 2 (out 0) := by
  induction n generalizing v with
  | zero => simp only [List.replicate_zero,List.append_nil,signalTest,Policy.read]
  | succ n ih =>
    rw [List.replicate_succ,show v++0::List.replicate n 0 =
      (v++[0])++List.replicate n 0 by simp,← ih]
    exact (next_test q v 0 (signalTest q n)).symm

theorem signal_bound (hq : q.legal) (n : ℕ) (s : T) :
    0 ≤ signalTest q n s ∧ signalTest q n s ≤ 1 := by
  induction n generalizing s with
  | zero =>
    rw [signalTest]
    exact ⟨(hq.2 s).2.1 _ _,(le_add_of_nonneg_right ((hq.2 s).2.1 _ _)).trans
      (trigger_range hq s).2⟩
  | succ n ih =>
    rw [signalTest]
    have hn (t : T) : 0 ≤ (q.step s).goSkip t + (q.step s).goRead 0 t :=
      add_nonneg ((hq.2 s).2.2.1 _) ((hq.2 s).2.2.2.1 _ _)
    refine ⟨sum_nonneg fun t _ => mul_nonneg (hn _) (ih t).1,?_⟩
    exact le_trans (sum_le_sum fun t _ => mul_le_of_le_one_right (hn t) (ih t).2)
      (unit_step hq 0 s).le

def quiet (q : Policy A Y T) (t : ℕ) :=
  (level q t).filter fun s => signalTest q (15-t) s = 0

def active (q : Policy A Y T) (t : ℕ) :=
  (level q t).filter fun s => signalTest q (15-t) s ≠ 0

theorem split_level (q : Policy A Y T) (t : ℕ) :
    (quiet q t).card + (active q t).card = (level q t).card := by
  have hd : Disjoint (quiet q t) (active q t) := by
    exact disjoint_left.mpr fun s hs ht => (mem_filter.mp ht).2 (mem_filter.mp hs).2
  have hu : quiet q t ∪ active q t = level q t := by
    ext s
    by_cases hz : signalTest q (15-t) s = 0 <;> simp [quiet,active,hz]
  rw [← card_union_of_disjoint hd,hu]

def hist (i j : A) (z : Word5) := root++([i,j]++z)

theorem in_level (i j : A) (z : Word5) {t : ℕ} (ht : 7+z.length = t)
    {s : T} (hs : q.reach (hist i j z) s ≠ 0) : s ∈ level q t :=
  mem_filter.mpr ⟨mem_univ _,[i,j]++z,by rw [List.length_append,show [i,j].length=2 from rfl];omega,hs⟩

theorem in_quiet (hq : q.legal) (h : Contact q) (i j : A) (hi : i ≠ 0) (hj : j ≠ 0)
    (z : Word5) {t : ℕ} (ht : 7+z.length = t) (hu : t ≤ 15)
    {s : T} (hs : q.reach (hist i j z) s ≠ 0) : s ∈ quiet q t := by
  refine mem_filter.mpr ⟨in_level _ _ _ ht hs,?_⟩
  have he := single_le_sum (s := univ) (f := fun b => q.reach (hist i j z) b * signalTest q (15-t) b)
    (fun b _ => mul_nonneg ((Policy.reach_dist hq _).1 b) (signal_bound hq _ b).1) (mem_univ s)
  rw [signal_mean,hist,List.append_assoc,List.append_assoc,
    h.absent i j hi hj _ (by rw [List.length_append,List.length_replicate];omega)] at he
  exact le_antisymm (nonpos_of_mul_nonpos_right he
    (lt_of_le_of_ne ((Policy.reach_dist hq _).1 s) hs.symm)) (signal_bound hq _ _).1

theorem enough (hq : q.legal) (h : Contact q) (z : Word5) {t : ℕ}
    (ht : 7+z.length = t) (hu : t ≤ 15) (g : T → ℚ)
    (hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1)
    (big : 1/21 < ∑ s, q.reach (hist 0 0 z) s * g s) :
    0 < ∑ s ∈ active q t, q.reach (hist 0 0 z) s * g s := by
  let v := hist 0 0 z
  have hb : 20/21 ≤ ∑ s, q.reach v s * signalTest q (15-t) s := by
    rw [signal_mean]
    unfold v hist
    rw [List.append_assoc,List.append_assoc]
    exact h.frequent _ (by rw [List.length_append,List.length_replicate];omega)
  have he : ∑ s, q.reach v s * (1-signalTest q (15-t) s) ≤ 1/21 := by
    simp only [mul_sub,mul_one,sum_sub_distrib,(Policy.reach_dist hq _).2]
    linarith only [hb]
  have hsum : ∑ s, q.reach v s * g s ≤ (∑ s ∈ active q t, q.reach v s * g s) +
      ∑ s, q.reach v s * (1-signalTest q (15-t) s) := by
    have hsub : active q t = univ.filter (fun s => s ∈ active q t) := by ext; simp
    rw [hsub,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro s _
    have hl := (Policy.reach_dist hq v).1 s
    by_cases hz : q.reach v s = 0
    · simp [hz]
    split
    · exact le_add_of_nonneg_right (mul_nonneg hl (sub_nonneg.mpr (signal_bound hq _ _).2))
    rename_i hn
    have ht' : signalTest q (15-t) s = 0 := by
      by_contra hb'
      exact hn (mem_filter.mpr ⟨in_level 0 0 z ht hz,hb'⟩)
    rw [ht',sub_zero,zero_add,mul_one]
    exact mul_le_of_le_one_right hl (hg _).2
  change 1/21 < ∑ s, q.reach v s * g s at big
  change 0 < ∑ s ∈ active q t, q.reach v s * g s
  linarith only [big,hsum,he]

end
end CF6753.Shadow.Window
