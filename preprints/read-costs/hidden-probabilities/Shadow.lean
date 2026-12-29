import Peak
import Overlap

/-!
A strict obstruction after a hidden letter, in the original five-letter
histogram law. Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.ObservedSplit
open Finset
variable {A Y S : Type} [Fintype Y] [Fintype S] {p : Policy A Y S}

theorem oscillation_strict (hp : p.legal) (w : List A) (i j : A)
    {f : S → ℚ} {m : ℚ} (hi : ∀ s, f s ≤ m)
    (hc : 0 < p.cost w) (h : ∀ s, 0 < p.reach (w++[i]) s → 0 < f s) :
    test p (w++[j]) f < test p (w++[i]) f + m * p.cost w := by
  let v := w++[i]
  let u := w++[j]
  have hv := Policy.reach_dist hp v
  have hu := Policy.reach_dist hp u
  let s := univ.filter (fun t => 0 < p.reach v t)
  have he : s.Nonempty := by
    by_contra hb
    have hz : ∀ t, p.reach v t = 0 := by
      intro t
      exact le_antisymm (not_lt.mp fun ht => hb ⟨t,mem_filter.mpr ⟨mem_univ t,ht⟩⟩) (hv.1 _)
    have h1 := hv.2
    simp [hz] at h1
  obtain ⟨x,hx,hmin⟩ := exists_min_image s f he
  have hd := h x (mem_filter.mp hx).2
  let g (t : S) := max (0 : ℚ) (f t - f x)
  have ht := oscillation hp w i j (m := m-f x) (f := g) (fun _ => le_max_left _ _)
    (fun t => max_le (sub_nonneg.mpr (hi x)) (sub_le_sub (hi t) le_rfl))
  have hs : test p v g = test p v f - f x := by
    have hz : ∑ t, p.reach v t * f x = f x := by rw [← sum_mul,hv.2,one_mul]
    rw [test,test,← hz,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    rcases (hv.1 t).eq_or_lt with hh | hh
    · simp [← hh]
    rw [← mul_sub]
    exact congrArg (p.reach v t * ·) (max_eq_right (sub_nonneg.mpr
      (hmin t (mem_filter.mpr ⟨mem_univ _,hh⟩))))
  have hb : test p u f - f x ≤ test p u g := by
    have hz : ∑ t, p.reach u t * f x = f x := by rw [← sum_mul,hu.2,one_mul]
    rw [test,test,← hz,← sum_sub_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hu.1 t)
  change test p u g ≤ test p v g + _ at ht
  change test p u f < test p v f + _
  linarith [mul_pos hd hc]

def overlap (p : Policy A Y S) (a b : A) (y z t : Y) (s : S) : ℚ :=
  2 * (p.step s).stopSkip t + shared p a b y z false s

theorem overlap_bounds (hp : p.legal) (a b : A) (y z t : Y) (s : S) :
    0 ≤ overlap p a b y z t s ∧ overlap p a b y z t s ≤ 2 := by
  have hs : (p.step s).stopSkip t ≤ ∑ u, (p.step s).stopSkip u :=
    single_le_sum (fun u _ => (hp.2 s).1 u) (mem_univ _)
  have hu : (p.step s).stopRead a y ≤ activity p s := (components hp s).le _ _
  have hv : (p.step s).stopRead b z ≤ activity p s := (components hp s).le _ _
  refine ⟨add_nonneg (mul_nonneg (by decide) ((hp.2 s).1 t))
    (shared_range hp a b y z false s).1,?_⟩
  simp only [overlap,shared,Bool.false_eq_true,if_false]
  unfold activity at hu hv
  linarith [abs_nonneg ((p.step s).stopRead a y - (p.step s).stopRead b z)]

theorem overlap_pos (hp : p.legal) (a b : A) (y z t : Y) {s : S}
    (hu : 0 < (p.step s).stopRead a y) (hv : 0 < (p.step s).stopRead b z) :
    0 < overlap p a b y z t s := by
  simp only [overlap,shared,Bool.false_eq_true,if_false]
  rcases le_total ((p.step s).stopRead a y) ((p.step s).stopRead b z) with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)]
    linarith [(hp.2 s).1 t]
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith [(hp.2 s).1 t]

theorem overlap_mean (hp : p.legal) (w : List A) (a b : A) (y z t : Y) :
    test p w (overlap p a b y z t) =
      2 * p.skip w t + (p.read w a y + p.read w b z - gap p w a b y z) := by
  have hh : ∑ s, p.reach w s * (2 * (p.step s).stopSkip t) = 2 * p.skip w t := by
    rw [Policy.skip,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [test,overlap,mul_add,sum_add_distrib,hh]
  exact congrArg (_ + ·) (shared_mean hp w a b y z false)

end CF6753.ObservedSplit

namespace CF6753.Shadow
open Finset PrivateCoin ObservedSplit

def root : Word5 := [0,0,0,0,0]
def out (a : A) : Y :=
  (![![5,0,0,0,0], ![4,1,0,0,0], ![4,0,1,0,0], ![4,0,0,1,0], ![4,0,0,0,1]] : A → Y) a

def after (v : Word5) : Y → ℚ := law (root++v)

theorem shift (u : Word5) (y : Y) : common after u y = common law (root++u) y := by
  simp only [common,after,List.append_assoc]

theorem shift_base (u : Word5) : benchmark after u = benchmark law (root++u) := by
  simp only [benchmark,shift]

theorem root_cost : benchmark law root = 5/6 := by
  have he := Peak.common_mass root (by decide)
  have hc : ((root.length.choose 5 : ℚ) + ObservableLaw.extra root (fun _ => 1)) /
      ObservableLaw.denominator 5 root = 1/6 := by decide +kernel
  exact sub_right_inj.mp (he.trans (hc.trans (by decide +kernel : (1:ℚ)/6 = 1 - 5/6)))

theorem next_cost (a : A) : benchmark after [a] = 5/7 := by
  rw [shift_base]
  have hc : (((root++[a]).length.choose 5 : ℚ) +
      ObservableLaw.extra (root++[a]) (fun _ => 1)) /
      ObservableLaw.denominator 5 (root++[a]) = 2/7 := by
    revert a
    decide +kernel
  have he := Peak.common_mass (root++[a]) (by simp [root])
  exact sub_right_inj.mp (he.trans (hc.trans (by decide +kernel : (2:ℚ)/7 = 1 - 5/7)))

open ObservableLaw
def part (a b : A) :=
  ((weight (root++[a]) (values (out b)) : ℚ) + extra (root++[a]) (values (out b))) /
    denominator 5 (root++[a])
def whole (a b : A) :=
  ((weight (root++[a]) (values (out b)) : ℚ) + bonus (root++[a]) (values (out b)) b) /
    denominator 5 (root++[a])

theorem total_out : ∀ b : A, ∑ i, values (out b) i = 5 := by decide +kernel

theorem computed : ∀ a : A, part a 0 = (if a = 0 then 2/7 else 1/21) ∧
    ∀ b : A, whole a b - part a b = (if a = 0 then 5/7 else 5/21) := by
  decide +kernel

theorem coordinates :
    ∀ a : A, common after [a] (out 0) = (if a = 0 then 2/7 else 1/21) ∧
      ∀ b : A, after [a,b] (out b) - common after [a] (out b) =
        (if a = 0 then 5/7 else 5/21) := by
  intro a
  have hn : 5 ≤ (root++[a]).length + 1 := by simp [root]
  have hs (b : A) : common after [a] (out b) = part a b :=
    (shift _ _).trans (common_law _ hn (total_out _))
  refine ⟨(hs _).trans (computed a).1,fun b => ?_⟩
  have hr : after [a,b] (out b) = whole a b := by
    simpa only [after,law,List.append_assoc,List.singleton_append,whole] using
      split_law (root++[a]) hn (total_out b) b
  rw [hr,hs]
  exact (computed a).2 b

variable {S : Type} [Fintype S] {p : Policy A Y S} {d : ℕ}

def probe (p : Policy A Y S) : ℚ := gap p (root++[1]) 0 1 (out 0) (out 1)
def positive (p : Policy A Y S) : Prop :=
  ∀ s, 0 < p.reach (root++[1]) s →
    0 < (p.step s).stopRead 0 (out 0) ∧ 0 < (p.step s).stopRead 1 (out 1)

theorem facts (hd : 7 ≤ d) (hp : p.legal) (hx : p.exactThrough law d)
    (hz : Minimax.worst law d p = 0) :
    p.cost root = 5/6 ∧ ∀ a : A, p.cost (root++[a]) = 5/7 ∧
      p.skip (root++[a]) (out 0) = (if a = 0 then 2/7 else 1/21) ∧
      ∀ b : A, p.read (root++[a]) b (out b) = (if a = 0 then 5/7 else 5/21) := by
  have hn : root.length < d := lt_of_lt_of_le (by decide) hd
  refine ⟨((Policy.tight_iff hp (hx _ hn)).mpr (pointwise hp hx hz _ hn).1).trans root_cost,?_⟩
  intro a
  have ha : (root++[a]).length < d := lt_of_lt_of_le (by simp [root]) hd
  obtain ⟨hs,hr⟩ := pointwise hp hx hz _ ha
  have H := coordinates a
  simp only [shift,after,List.append_assoc] at H
  refine ⟨((Policy.tight_iff hp (hx _ ha)).mpr hs).trans ((shift_base [a]).symm.trans (next_cost a)),
    (hs _).trans H.1,fun b => ?_⟩
  rw [hr,List.append_assoc]
  exact H.2 b

/-- The two equal cells alone would permit twice the actual maximum. -/
theorem local_interval (hd : 7 ≤ d) (hp : p.legal) (hx : p.exactThrough law d)
    (hz : Minimax.worst law d p = 0) :
    TwoRows.Mixtures (p.read (root++[1])) 0 1 (out 0) (out 1) =
      {v : ℚ | 0 ≤ v ∧ v ≤ 10/21} := by
  obtain ⟨hc,_,hr⟩ := (facts hd hp hx hz).2 1
  simp only [show (1 : A) ≠ 0 by decide,if_false] at hr
  rw [(TwoRows.exact_range (table hp (root++[1])) (a := 0) (b := 1)
    (y := out 0) (z := out 1) (Or.inl (by decide))).1,hc,hr,hr]
  unfold TwoRows.Interval
  rw [sub_self,abs_zero,show min ((5 : ℚ)/21+5/21) (2*(5/7)-5/21-5/21) = 10/21 by decide +kernel]

theorem obstruction (hd : 7 ≤ d) (hp : p.legal) (hx : p.exactThrough law d)
    (hz : Minimax.worst law d p = 0) :
    0 ≤ probe p ∧ probe p ≤ 5/21 ∧ (positive p → probe p < 5/21) := by
  obtain ⟨hc,hh⟩ := facts hd hp hx hz
  obtain ⟨cr,sr,rr⟩ := hh 0
  obtain ⟨_,sl,rl⟩ := hh 1
  simp only [if_pos rfl,if_true] at sr rr
  simp only [show (1 : A) ≠ 0 by decide,if_false] at sl rl
  let f := overlap p 0 1 (out 0) (out 1) (out 0)
  have hlo (s : S) : 0 ≤ f s := (overlap_bounds hp _ _ _ _ _ _).1
  have hhi (s : S) : f s ≤ 2 := (overlap_bounds hp _ _ _ _ _ _).2
  have hzero : gap p (root++[0]) 0 1 (out 0) (out 1) = 0 := by
    have hu : 0 ≤ test p (root++[0]) (shared p 0 1 (out 0) (out 1) true) :=
      sum_nonneg fun s _ => mul_nonneg ((Policy.reach_dist hp _).1 s)
        (shared_range hp _ _ _ _ _ _).1
    rw [shared_mean hp,sumOrComplement,if_pos rfl,pairSum,cr,rr,rr] at hu
    exact le_antisymm (by linarith)
      (sum_nonneg fun s _ => mul_nonneg ((Policy.reach_dist hp _).1 s) (abs_nonneg _))
  have hr : test p (root++[0]) f = 2 := by
    unfold f
    rw [overlap_mean hp,sr,rr,rr,hzero]
    ring
  have hl : test p (root++[1]) f = 4/7 - probe p := by
    unfold f probe
    rw [overlap_mean hp,sl,rl,rl]
    ring
  refine ⟨sum_nonneg fun s _ => mul_nonneg ((Policy.reach_dist hp _).1 s) (abs_nonneg _),?_,?_⟩
  · have h := oscillation hp root 1 0 hlo hhi
    rw [hl,hr,hc] at h
    linarith
  · intro hn
    have h := oscillation_strict hp root 1 0 hhi (by rw [hc]; decide +kernel)
      (fun s hs => overlap_pos hp _ _ _ _ _ (hn s hs).1 (hn s hs).2)
    rw [hl,hr,hc] at h
    linarith

end CF6753.Shadow
