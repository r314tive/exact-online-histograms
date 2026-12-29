import Mixture

/-!
A finite obstruction to hiding a common component. We threshold the
columns. The rows have total mass at most one, so the resulting loss
does not depend on the dimension of a row.
Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Shadow
open Finset
noncomputable section
open scoped Classical

section
variable {F I S : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Fintype S]

/-- Over any ordered field, near-zero diagonal and large off-diagonal
force distinct support masks. The same proof gives an antichain. -/
theorem mask_separation (L : I → S → F) (C : I → S → F)
    (lp : ∀ i s, 0 ≤ L i s) (ls : ∀ i, ∑ s, L i s ≤ 1)
    (cp : ∀ j s, 0 ≤ C j s) (ch : ∀ j s, C j s ≤ 1)
    {t : F} (ht : 0 < t)
    {i j : I} (hm : ∀ s, t ≤ C j s → t ≤ C i s) :
    t * (∑ s, L i s * C j s) ≤ t^2 + ∑ s, L i s * C i s := by
  calc
    _ ≤ ∑ s, L i s * (t^2 + C i s) := by
      rw [mul_sum]
      refine sum_le_sum fun s _ => ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (lp i s)
      rcases le_total t (C j s) with h|h
      · exact le_trans (mul_le_of_le_one_right ht.le (ch j s))
          (le_trans (hm s h) (le_add_of_nonneg_left (sq_nonneg _)))
      exact le_trans (mul_le_mul_of_nonneg_left h ht.le)
        (by rw [← sq]; exact le_add_of_nonneg_right (cp i s))
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul]
      exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) (ls i)) _

theorem finite_gap [Fintype I] (L : I → S → F) (C : I → S → F)
    (lp : ∀ i s, 0 ≤ L i s) (ls : ∀ i, ∑ s, L i s ≤ 1)
    (cp : ∀ j s, 0 ≤ C j s) (ch : ∀ j s, C j s ≤ 1)
    (big : 2^Fintype.card S < Fintype.card I)
    {x b t r : F} (ht : 0 < t) (ht' : t ≤ 1)
    (diag : ∀ i, x + (∑ s, L i s * C i s) ≤ b+t*r)
    (off : ∀ i j, i ≠ j → b+2*t+r ≤ x + ∑ s, L i s * C j s) :
    x < b-t^2 := by
  by_contra hn
  have he := le_of_not_gt hn
  let mask : I → Finset S := fun i => univ.filter (fun s => t ≤ C i s)
  have hi : Function.Injective mask := by
    intro i j h
    by_contra hij
    have hm (s : S) (h0 : t ≤ C j s) : t ≤ C i s := by
      have hh : s ∈ mask j := mem_filter.mpr ⟨mem_univ _,h0⟩
      rw [← h] at hh
      exact (mem_filter.mp hh).2
    have hh := mask_separation L C lp ls cp ch ht hm
    have hf := mul_le_mul_of_nonneg_left (off i j hij) ht.le
    have hm' := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht')
    linarith only [hh,hf,diag i,hm',mul_pos ht (mul_pos ht ht)]
  have hc := Fintype.card_le_of_injective mask hi
  rw [Fintype.card_finset] at hc
  exact not_lt.mpr hc big

end

open PrivateCoin ObservedSplit Stitch
variable {S : Type} [Fintype S] {p : Policy A Y S}

def continuation (p : Policy A Y S) (a : A) (y : Y) : Word5 → S → ℚ
  | [], s => (p.step s).stopSkip y + (p.step s).stopRead a y
  | b::u, s => ∑ t, ((p.step s).goSkip t + (p.step s).goRead b t) * continuation p a y u t

theorem unit_step (hp : p.legal) (b : A) (s : S) :
    ∑ t, ((p.step s).goSkip t + (p.step s).goRead b t) = 1 := by
  obtain ⟨_,_,_,_,hs,hr,ht⟩ := hp.2 s
  rw [sum_add_distrib,← hs,← hr b,ht]

theorem continuation_bounds (hp : p.legal) (a : A) (y : Y) (u : Word5) (s : S) :
    0 ≤ continuation p a y u s ∧ continuation p a y u s ≤ 1 := by
  induction u generalizing s with
  | nil =>
    rw [continuation]
    refine ⟨add_nonneg ((hp.2 s).1 _) ((hp.2 s).2.1 _ _),?_⟩
    exact (add_le_add (single_le_sum (fun z _ => (hp.2 s).1 z) (mem_univ y))
      (single_le_sum (fun z _ => (hp.2 s).2.1 a z) (mem_univ y))).trans_eq
      ((hp.2 s).2.2.2.2.2.2 a)
  | cons b u ih =>
    rw [continuation]
    have hn (t : S) : 0 ≤ (p.step s).goSkip t + (p.step s).goRead b t :=
      add_nonneg ((hp.2 s).2.2.1 _) ((hp.2 s).2.2.2.1 _ _)
    refine ⟨sum_nonneg fun t _ => mul_nonneg (hn _) (ih t).1,?_⟩
    exact le_trans (sum_le_sum fun t _ => mul_le_of_le_one_right (hn t) (ih t).2)
      (unit_step hp b s).le

theorem appended (p : Policy A Y S) (w u : Word5) (a : A) (y : Y) :
    p.answer (w++u) a y = test p w (continuation p a y u) := by
  induction u generalizing w with
  | nil =>
    simp only [List.append_nil,Policy.answer,Policy.skip,Policy.read,test,continuation,
      mul_add,sum_add_distrib]
  | cons b u ih =>
    rw [show w++b::u = (w++[b])++u by simp,ih,next_test]
    rfl

def zeroPair : Word5 := root++[0,0]
def onePair : Word5 := root++[1,1]
def commonPath (p : Policy A Y S) (u : Word5) : S → ℚ :=
  u.foldl p.advance (skipFlow p (blind p root))

theorem commonPath_facts (hp : p.legal) (u : Word5) :
    (∑ s, commonPath p u s) = hidden p ∧
      ∀ s, 0 ≤ commonPath p u s ∧ ∀ a : A,
        commonPath p u s ≤ p.reach ((root++[a,a])++u) s := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨total_skip hp _,?_⟩
    intro t
    refine ⟨sum_nonneg fun s _ => mul_nonneg (blind_pos hp _ s) ((hp.2 s).2.2.1 t),?_⟩
    intro a
    rw [List.append_nil,four_flows]
    have h1 : 0 ≤ readFlow p (blind p root) a t :=
      sum_nonneg fun s _ => mul_nonneg (blind_pos hp _ s) ((hp.2 s).2.2.2.1 _ t)
    have h2 : 0 ≤ skipFlow p (informed p root a) t :=
      sum_nonneg fun s _ => mul_nonneg (informed_pos hp _ _ s) ((hp.2 s).2.2.1 t)
    have h3 : 0 ≤ readFlow p (informed p root a) a t :=
      sum_nonneg fun s _ => mul_nonneg (informed_pos hp _ _ s) ((hp.2 s).2.2.2.1 _ t)
    exact le_trans (le_trans (le_add_of_nonneg_right h1) (le_add_of_nonneg_right h2))
      (le_add_of_nonneg_right h3)
  | append_singleton u b ih =>
    have he : commonPath p (u++[b]) = p.advance (commonPath p u) b := by
      simp only [commonPath,List.foldl_append,List.foldl_cons,List.foldl_nil,Function.comp_apply]
    rw [he]
    have hn (s t : S) : 0 ≤ (p.step s).goSkip t + (p.step s).goRead b t :=
      add_nonneg ((hp.2 s).2.2.1 _) ((hp.2 s).2.2.2.1 _ _)
    constructor
    · simp only [Policy.advance]
      rw [sum_comm]
      refine Eq.trans (sum_congr rfl ?_) ih.1
      intro s _
      rw [← mul_sum,unit_step hp,mul_one]
    intro t
    refine ⟨sum_nonneg fun s _ => mul_nonneg (ih.2 s).1 (hn _ _),?_⟩
    intro a
    rw [← List.append_assoc,Policy.reach_snoc]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ((ih.2 s).2 a) (hn _ _)

def remPath (p : Policy A Y S) (u : Word5) (s : S) : ℚ :=
  p.reach (zeroPair++u) s - commonPath p u s

theorem remPath_facts (hp : p.legal) (u : Word5) :
    (∀ s, 0 ≤ remPath p u s) ∧ (∑ s, remPath p u s) = 1-hidden p := by
  obtain ⟨hm,ha⟩ := commonPath_facts hp u
  refine ⟨fun s => sub_nonneg.mpr ((ha s).2 0),?_⟩
  simp only [remPath,sum_sub_distrib,(Policy.reach_dist hp _).2,hm]

/-- At a zero in the 11-row the same observation on the 00-row
cannot see the double-skip submeasure. -/
theorem unseen (hp : p.legal) (a : A) (y : Y) (u v : Word5)
    (hz : p.answer ((onePair++u)++v) a y = 0) :
    hidden p + (∑ s, remPath p u s * (1-continuation p a y v s)) =
      1 - p.answer ((zeroPair++u)++v) a y := by
  rw [appended] at hz ⊢
  have hn := (commonPath_facts hp u).2
  have hm : ∑ s, commonPath p u s * continuation p a y v s = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun s _ => mul_nonneg (hn s).1
      (continuation_bounds hp a y v s).1)
    rw [← hz]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ((hn s).2 1)
      (continuation_bounds hp a y v s).1
  simp only [mul_sub,mul_one,sum_sub_distrib,(remPath_facts hp u).2]
  simp only [remPath,sub_mul,sum_sub_distrib,hm,test]
  ring

theorem observable_limit (hp : p.legal) (a : A) (y : Y) (v : Word5)
    (hz : p.answer (onePair++v) a y = 0) :
    hidden p ≤ 1 - p.answer (zeroPair++v) a y := by
  have h := unseen hp a y [] v hz
  rw [List.append_nil] at h
  rw [← h]
  exact le_add_of_nonneg_right (sum_nonneg fun s _ => mul_nonneg ((remPath_facts hp _).1 s)
    (sub_nonneg.mpr (continuation_bounds hp _ _ _ _).2))

/-- A finite family of stopped words witnesses the size-dependent gap.
The bits coding the suffix stop *before* a. -/
theorem observed_gap {I : Type} [Fintype I] (hp : p.legal)
    (a : A) (y : Y) (u v : I → Word5)
    (big : 2^Fintype.card S < Fintype.card I)
    {b t r : ℚ} (ht : 0 < t) (ht' : t ≤ 1)
    (zero : ∀ i j, p.answer ((onePair++u i)++v j) a y = 0)
    (diag : ∀ i, 1-p.answer ((zeroPair++u i)++v i) a y ≤ b+t*r)
    (off : ∀ i j, i ≠ j → b+2*t+r ≤ 1-p.answer ((zeroPair++u i)++v j) a y) :
    hidden p < b-t^2 := by
  refine finite_gap (r := r) (fun i => remPath p (u i)) (fun j s => 1-continuation p a y (v j) s)
    (fun i => (remPath_facts hp _).1) ?_
    (fun _ _ => sub_nonneg.mpr (continuation_bounds hp _ _ _ _).2)
    (fun _ _ => sub_le_self _ (continuation_bounds hp _ _ _ _).1) big ht ht' ?_ ?_
  · intro i
    rw [(remPath_facts hp _).2]
    exact sub_le_self _ (sum_nonneg fun s _ => mul_nonneg (blind_pos hp _ s) (share_pos hp s))
  · intro i
    rw [unseen hp _ _ _ _ (zero i i)]
    exact diag i
  · intro i j h
    rw [unseen hp _ _ _ _ (zero i j)]
    exact off i j h

end
end CF6753.Shadow
