import Diversity
import Reading15

/-!
Sensitivity to a positive lower bound on input probabilities. One prefix
of every length belongs to the same fixed word attaining worst excess.
No factor for the last, still unread letter is needed.
-/
namespace Draws.Stability
open Finset CF6753

section Prefix
variable {A : Type} [Fintype A] {p : A → ℚ} {a : ℚ} {f g : List A → ℚ}

theorem one_prefix (ha : 0 ≤ a) (hp : ∀ i, a ≤ p i) (w u : List A)
    (h : ∀ v, v.length = w.length+u.length → f v ≤ g v) :
    a ^ u.length * (g (w++u) - f (w++u)) ≤ avg p u.length g w - avg p u.length f w := by
  induction u generalizing w with
  | nil => simp [avg]
  | cons i u ih =>
    have hr (j : A) (v : List A) (hv : v.length = (w++[j]).length+u.length) : f v ≤ g v := by
      apply h
      simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *
      omega
    have hu := ih (w++[i]) (hr i)
    simp only [List.append_assoc,List.singleton_append] at hu
    rw [List.length_cons,avg,avg,← sum_sub_distrib,pow_succ',mul_assoc]
    have hn (j : A) := sub_nonneg.mpr (avg_le (fun l => ha.trans (hp l)) _ _ (hr j))
    simp only [← mul_sub]
    refine le_trans ?_ (single_le_sum (f := fun j => p j *
      (avg p u.length g (w++[j])-avg p u.length f (w++[j])))
      (fun j _ => mul_nonneg (ha.trans (hp j)) (hn j)) (mem_univ i))
    exact (mul_le_mul_of_nonneg_left hu ha).trans (mul_le_mul_of_nonneg_right (hp i) (hn i))

theorem prefix_gap (ha : 0 ≤ a) (hu : a ≤ 1) (hp : ∀ i, a ≤ p i) (w : List A)
    (h : ∀ v, v.length < w.length → f v ≤ g v) :
    a ^ (w.length-1) * (∑ n ∈ range w.length, (g (w.take n)-f (w.take n))) ≤
      expected p w.length g - expected p w.length f := by
  rw [expected,expected,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro n hn
  have hn' := mem_range.mp hn
  have hk : (w.take n).length = n := by simp only [List.length_take,min_eq_left hn'.le]
  have hr (v : List A) (hv : v.length = ([] : List A).length + (w.take n).length) :=
    h v (by simpa only [hv,List.length_nil,zero_add,hk] using hn')
  have ht := one_prefix ha hp [] (w.take n) hr
  simp only [List.nil_append,hk] at ht
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha hu (by omega))
    (sub_nonneg.mpr (h _ (hk.trans_lt hn')))) ht
end Prefix

variable {m d : ℕ} [NeZero m] {S : Type} [Fintype S] {q : Policy (Fin m) (Box m m) S}
  {p : Fin m → ℚ} {a : ℚ}

theorem floor_le (hp : ∀ i, a ≤ p i) (ha : 0 ≤ a) (hs : ∑ i, p i = 1) : a ≤ 1 :=
  (hp 0).trans ((single_le_sum (f := p) (fun i _ => ha.trans (hp i))
    (mem_univ _)).trans_eq hs)

theorem lost (hm : 2 ≤ m) (ha : 0 ≤ a) (hp : ∀ i, a ≤ p i) (hs : ∑ i, p i = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw m m) d) :
    a^(d-1)*Minimax.worst (boxLaw m m) d q ≤ envelope p d - expected p d (economy q) := by
  obtain ⟨w,hw,hv⟩ := Minimax.attains (boxLaw m m) d q
  have h (v : Input m) (h : v.length < w.length) : economy q v ≤ margin v :=
    sub_le_sub_left (Policy.benchmark_le hl (he v (h.trans_eq hw))) _
  have hx := prefix_gap ha (floor_le hp ha hs) hp w h
  have hd (v : Input m) : margin v-economy q v = q.cost v-benchmark (boxLaw m m) v := by
    unfold margin economy; ring
  simp only [hd] at hx
  rw [← expected_margin hm,← hv,Policy.excess,← hw]
  exact hx

theorem stability (hm : 2 ≤ m) (ha : 0 ≤ a) (hp : ∀ i, a ≤ p i) (hs : ∑ i, p i = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw m m) d) :
    expected p d (economy q) + a^(d-1)*Minimax.worst (boxLaw m m) d q ≤
      factor p * envelope (fair (Fin m) ℚ) d := by
  have h := lost hm ha hp hs hl he
  have hu := product_bound (by simpa using hm : 2 ≤ Fintype.card (Fin m))
    (fun i => ha.trans (hp i)) hs d
  exact (le_sub_iff_add_le'.mp h).trans hu

theorem control15 {p : Fin 5 → ℚ} {q : Policy (Fin 5) (Box 5 5) S}
    (ha : 0 ≤ a) (hp : ∀ i, a ≤ p i) (hs : ∑ i, p i = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw 5 5) 15) :
    (1 - 3125 * (∏ i, p i)) * (3035774897 / 47607421875) +
      a^14 * Minimax.worst (boxLaw 5 5) 15 q ≤
      expected p 15 q.cost - 889525386037219 / 87978515625000 := by
  have h := stability (by decide) ha hp hs hl he
  rw [reference_minus hs,Five.baseline15,Five.uniform15,factor_formula,Fintype.card_fin] at h
  norm_num at h
  linarith

end Draws.Stability
