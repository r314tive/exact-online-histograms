import ObservedSplit
import CF6753.Minimax

/-!
A quantitative obstruction to splicing at an unobserved prefix.
Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.ObservedSplit
open Finset Stitch
noncomputable section
open scoped Classical

variable {A Y S T : Type} [Fintype Y] [Fintype S] [Fintype T]

def test (p : Policy A Y S) (w : List A) (f : S → ℚ) : ℚ := ∑ s, p.reach w s * f s

omit [Fintype Y] in
theorem next_test (p : Policy A Y S) (w : List A) (i : A) (f : S → ℚ) :
    test p (w++[i]) f =
    ∑ s, p.reach w s * ∑ t, ((p.step s).goSkip t + (p.step s).goRead i t) * f t := by
  unfold test
  rw [Policy.reach_snoc]
  simp only [Policy.advance,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm

theorem oscillation {p : Policy A Y S} (hp : p.legal) (w : List A) (i j : A)
    {f : S → ℚ} {m : ℚ} (lo : ∀ s, 0 ≤ f s) (hi : ∀ s, f s ≤ m) :
    test p (w++[j]) f ≤ test p (w++[i]) f + m * p.cost w := by
  rw [next_test,next_test,Policy.cost_read hp w j]
  have hr : (∑ y, p.read w j y) = ∑ s, p.reach w s * ∑ y, (p.step s).stopRead j y :=
    weighted (p.reach w) (fun s => (p.step s).stopRead j)
  rw [hr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm m,← mul_add,(hp.2 s).2.2.2.2.2.1 j,mul_sum univ (fun t => (p.step s).goRead j t) m,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) ((Policy.reach_dist hp w).1 s)
  have he := (hp.2 s).2.2.2.1
  rw [add_mul,add_mul]
  linarith [mul_nonneg (he i t) (lo t),mul_le_mul_of_nonneg_right (hi t) (he j t)]

def activity (p : Policy A Y S) (s : S) : ℚ := 1 - ∑ y, (p.step s).stopSkip y

theorem average_activity {p : Policy A Y S} (hp : p.legal) (w : List A) :
    test p w (activity p) = p.cost w := by
  simp only [test,activity,mul_sub,mul_one,sum_sub_distrib,(Policy.reach_dist hp w).2]
  exact congrArg (1 - ·) (weighted (p.reach w) (fun s => (p.step s).stopSkip)).symm

def pairSum (p : Policy A Y S) (w : List A) (a b : A) (y z : Y) : ℚ :=
  p.read w a y + p.read w b z

/-- Twice the expected smaller entry. For the complement replace both
entries by the common read mass minus that entry. -/
def shared (p : Policy A Y S) (a b : A) (y z : Y) (complement : Bool) (s : S) : ℚ :=
  let u := (p.step s).stopRead a y
  let v := (p.step s).stopRead b z
  (if complement then 2 * activity p s - (u+v) else u+v) - |u-v|

def sumOrComplement (p : Policy A Y S) (w : List A) (a b : A) (y z : Y)
    (c : Bool) : ℚ :=
  if c then 2*p.cost w - pairSum p w a b y z else pairSum p w a b y z

theorem shared_range {p : Policy A Y S} (hp : p.legal) (a b : A) (y z : Y)
    (c : Bool) (s : S) : 0 ≤ shared p a b y z c s ∧ shared p a b y z c s ≤ 2 := by
  have h := components hp s
  have hs : activity p s ≤ 1 := sub_le_self _ (sum_nonneg fun t _ => (hp.2 s).1 t)
  have hu : (p.step s).stopRead a y ≤ activity p s := h.le _ _
  have hv : (p.step s).stopRead b z ≤ activity p s := h.le _ _
  have h1 := h.pos a y
  have h2 := h.pos b z
  cases c <;> simp only [shared, Bool.false_eq_true,if_false,if_true] <;> constructor
  all_goals
    rcases le_total ((p.step s).stopRead a y) ((p.step s).stopRead b z) with he|he
    · rw [abs_of_nonpos (sub_nonpos.mpr he)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr he)]
      linarith

theorem shared_mean {p : Policy A Y S} (hp : p.legal) (w : List A) (a b : A) (y z : Y) (c : Bool) :
    test p w (shared p a b y z c) = sumOrComplement p w a b y z c - gap p w a b y z := by
  have he : ∑ i, p.reach w i * (2 * activity p i) = 2 * p.cost w := by
    exact (sum_congr rfl fun i _ => mul_left_comm _ _ _).trans
      ((mul_sum _ _ _).symm.trans (congrArg (2 * ·) (average_activity hp w)))
  cases c <;> simp only [test,shared,Bool.false_eq_true,if_false,if_true,mul_sub,mul_add,
    sum_sub_distrib,sum_add_distrib,he,gap,sumOrComplement,pairSum,Policy.read]

/-- At sibling histories the two overlap coordinates can change by at most
twice the cost of the preceding read. The estimate holds for every legal
machine, regardless of optimality or its private state count. -/
theorem sibling {p : Policy A Y S} (hp : p.legal) (w : List A)
    (i j a b : A) (y z : Y) (c : Bool) :
    sumOrComplement p (w++[j]) a b y z c - gap p (w++[j]) a b y z ≤
    sumOrComplement p (w++[i]) a b y z c - gap p (w++[i]) a b y z + 2 * p.cost w := by
  rw [← shared_mean hp,← shared_mean hp]
  exact oscillation hp w i j (fun s => (shared_range hp a b y z c s).1)
    (fun s => (shared_range hp a b y z c s).2)

theorem sum_same {p : Policy A Y S} {q : Policy A Y T} (h : Same p q) (w : List A)
    (a b : A) (y z : Y) (c : Bool) :
    sumOrComplement q w a b y z c = sumOrComplement p w a b y z c := by
  simp only [sumOrComplement,pairSum,same_cost h,(h w).2]

theorem fibre_sibling {p : Policy A Y S} (w : List A)
    (i j a b : A) (y z : Y) (c strict : Bool) {d : ℚ}
    (hd : d ∈ fibre p (w++[i]) a b y z strict) :
    d ≤ sumOrComplement p (w++[i]) a b y z c + 2 * p.cost w -
      (sumOrComplement p (w++[j]) a b y z c - sumOrComplement p (w++[j]) a b y z (!c)) := by
  obtain ⟨T,ft,q,hq,hs,hg,_⟩ := hd
  letI := ft
  have hh := sibling hq w i j a b y z c
  rw [sum_same hs,sum_same hs,same_cost hs,hg] at hh
  have hn : 0 ≤ test q (w++[j]) (shared q a b y z (!c)) :=
    sum_nonneg fun s _ => mul_nonneg ((Policy.reach_dist hq _).1 s)
      (shared_range hq a b y z (!c) s).1
  rw [shared_mean hq,sum_same hs] at hn
  linarith

namespace Hidden
abbrev Letter := Fin 2
abbrev Answer := Fin 4
abbrev State := Fin 3

def emit (a : Letter) : Answer := if a = 0 then 0 else 1
def other (a : Letter) : Answer := if a = 0 then 2 else 3

/-- States are initial (0), high (1), and low (2). -/
def examplePolicy : Policy Letter Answer State where
  init := point 0
  step s :=
    if s = 0 then {
      stopSkip := fun y => point 0 y / 2
      stopRead := fun a y => point (if a = 0 then 1 else 2) y / 2
      goSkip := fun t => point 1 t / 2
      goRead := fun a t => point (if a = 0 then 2 else 1) t / 2 }
    else {
      stopSkip := fun _ => 0
      stopRead := fun a => point (if s = 1 then emit a else other a)
      goSkip := fun _ => 0
      goRead := fun _ => point s }

def target : List Letter → Answer → ℚ
  | [i],y => (point 0 y + point (if i = 0 then 1 else 2) y) / 2
  | [i,a],y => if i = 0 then (point (emit a) y + point (other a) y) / 2
    else point (emit a) y
  | _,y => point 0 y

theorem ok : examplePolicy.legal := by
  refine ⟨point_dist _,?_⟩
  decide +kernel

theorem answers : examplePolicy.exactThrough target 2 := by
  have two : ∀ i : Letter, ∀ a y,
      examplePolicy.answer [i] a y = target ([i]++[a]) y := by decide +kernel
  intro u hu
  match u with
  | [] => unfold Policy.exactAt; decide +kernel
  | [i] => exact two i
  | _::_::_ => simp at hu; omega

theorem zero : Minimax.worst target 2 examplePolicy = 0 := by
  have h : ∀ i j : Letter, examplePolicy.excess target [i,j] = 0 := by decide +kernel
  obtain ⟨w,hw,he⟩ := Minimax.attains target 2 examplePolicy
  rw [← he]
  match w with
  | [i,j] => exact h i j
  | [] | [_] | _::_::_::_ => simp at hw

theorem numbers :
    examplePolicy.cost [] = 1/2 ∧ examplePolicy.cost [0] = 1 ∧
    examplePolicy.read [0] 0 0 = 1/2 ∧ examplePolicy.read [0] 1 1 = 1/2 ∧
    sumOrComplement examplePolicy [0] 0 1 0 1 false = 1 ∧
    sumOrComplement examplePolicy [1] 0 1 0 1 false = 2 ∧
    sumOrComplement examplePolicy [1] 0 1 0 1 true = 0 ∧
    gap examplePolicy [0] 0 1 0 1 = 0 := by
  decide +kernel

theorem unobserved : ¬ Forced examplePolicy [0] := by
  intro h
  have h1 : examplePolicy.cost [] = 1 := h ⟨0,by decide⟩
  linarith [numbers.1]

theorem local_interval :
    TwoRows.Mixtures (examplePolicy.read [0]) 0 1 0 1 = {d : ℚ | 0 ≤ d ∧ d ≤ 1} := by
  obtain ⟨_,hr,hu,hv,_⟩ := numbers
  rw [(TwoRows.exact_range (table ok [0]) (a := 0) (b := 1) (y := 0) (z := 1)
    (Or.inl (by decide))).1,hr,hu,hv]
  have hl : |(1 : ℚ)/2-1/2| = 0 := by decide +kernel
  have hh : min ((1 : ℚ)/2+1/2) (2*1-1/2-1/2) = 1 := by decide +kernel
  unfold TwoRows.Interval
  rw [hl,hh]

theorem global_singleton : fibre examplePolicy [0] 0 1 0 1 false = {0} := by
  ext d
  constructor
  · intro hd
    have hu := fibre_sibling (p := examplePolicy) [] 0 1 0 1 0 1 false false hd
    obtain ⟨hc,_,_,_,ha,hb,hc',_⟩ := numbers
    rw [List.nil_append,List.nil_append,hc,ha,hb,show (!false) = true by rfl,hc'] at hu
    obtain ⟨T,ft,q,hq,_,rfl,_⟩ := hd
    letI := ft
    exact Set.mem_singleton_iff.mpr (le_antisymm (by linarith)
      (sum_nonneg fun s _ => mul_nonneg ((Policy.reach_dist hq _).1 s) (abs_nonneg _)))
  · intro hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨State,inferInstance,examplePolicy,ok,fun _ => ⟨fun _ => rfl,fun _ _ => rfl⟩,
      numbers.2.2.2.2.2.2.2,by simp⟩

end Hidden
end
end CF6753.ObservedSplit
