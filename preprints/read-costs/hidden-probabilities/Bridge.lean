import Refill

/-!
Insert the shared and private rows and return to the original sampler
with its old distribution after *each* pair of letters.
Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Shadow
open Finset PrivateCoin Stitch ObservedSplit
noncomputable section
open scoped Classical

variable {S : Type} [Fintype S] {p : Policy A Y S} {x : ℚ} (e : Space p x)
    {v : ℚ} (c : Choice e v)

abbrev Phases (S : Type) := Bool ⊕ (A × Bool) ⊕ S
def initial : Phases S := .inl false
def unknown : Phases S := .inl true
def known (a : A) (i : Bool) : Phases S := .inr (.inl (a,i))
def returnTo (s : S) : Phases S := .inr (.inr s)

def splitRead (a : A) (t : Phases S) : ℚ :=
  5/6 * (c.θ * point (known a true) t + (1-c.θ) * point (known a false) t)

def startRow : Row A Y (Phases S) where
  stopSkip := p.skip []
  stopRead := p.read []
  goSkip t := 1/6 * point unknown t
  goRead := splitRead e c

def machine : Policy A Y (Phases S) where
  init := point initial
  step
    | .inl false => startRow e c
    | .inl true => liftRow (Equiv.refl _) (Equiv.refl _) returnTo ((commonRow e).normalize (1/6))
    | .inr (.inl (a,i)) =>
      liftRow (Equiv.refl _) (Equiv.refl _) returnTo ((privateRow e c a i).normalize (5/6))
    | .inr (.inr s) => liftRow (Equiv.refl _) (Equiv.refl _) returnTo (p.step s)

theorem start_ok (hp : Good p) : (startRow e c).balanced 1 := by
  obtain ⟨sk,rd,_,_,_,_,h⟩ := balanced hp.1 []
  have hr : p.cost [] = 5/6 :=
    (hp.2.2 [] (by decide)).trans ((shift_base []).trans root_cost)
  refine ⟨sk,rd,fun t => mul_nonneg (by decide +kernel) ((point_dist _).1 t),
    fun a t => mul_nonneg (by decide +kernel)
      (add_nonneg (mul_nonneg c.lo ((point_dist _).1 t))
        (mul_nonneg (sub_nonneg.mpr c.hi) ((point_dist _).1 t))),?_,?_,h⟩
  · simp only [startRow,← mul_sum,(point_dist _).2]
    unfold Policy.cost at hr
    linarith
  · intro a
    simp only [startRow,splitRead,← mul_sum,sum_add_distrib,(point_dist _).2,
      ← Policy.cost_read hp.1,hr]
    ring

theorem machine_ok (hp : Good p) : (machine e c).legal := by
  refine ⟨point_dist _,?_⟩
  rintro ((_ | _) | (⟨a,i⟩ | s))
  · exact start_ok e c hp
  · exact liftRow_balanced _ _ _ (Row.normalize_ok (by decide +kernel) (common_ok e))
  · exact liftRow_balanced _ _ _ (Row.normalize_ok (by decide +kernel) (private_ok e c hp a i))
  exact liftRow_balanced _ _ _ (hp.1.2 s)

theorem reach_one (a : A) (s : Phases S) :
    (machine e c).reach [a] s = 1/6 * point unknown s + splitRead e c a s := by
  change (machine e c).advance (point initial) a s = _
  rw [Policy.advance,point_eval]
  rfl

theorem one_eval (a : A) (f : Phases S → ℚ) :
    (∑ s, (machine e c).reach [a] s * f s) =
      1/6 * f unknown + 5/6 * (c.θ * f (known a true) + (1-c.θ) * f (known a false)) := by
  simp only [reach_one,splitRead,add_mul,mul_assoc,sum_add_distrib,← mul_sum,point_eval]

theorem resume (a b : A) :
    (machine e c).reach [a,b] = push returnTo (p.reach [a,b]) := by
  funext t
  change (machine e c).advance ((machine e c).reach [a]) b t = _
  rw [Policy.advance,one_eval]
  let r := commonRow e
  let l := residual e a
  change 1/6 * (push returnTo (fun s => r.goSkip s / (1/6)) t +
       push returnTo (fun s => r.goRead b s / (1/6)) t) +
    5/6 * (c.θ * (push returnTo (fun s => l.goSkip s / (5/6)) t +
      push returnTo (fun s => l.goRead b s / (5/6)) t) +
    (1-c.θ) * (push returnTo (fun s => l.goSkip s / (5/6)) t +
      push returnTo (fun s => l.goRead b s / (5/6)) t)) = _
  simp only [push,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  split
  · simp only [l,r,residual,commonRow]
    ring
  ring

theorem reach_later (a b : A) (u : Word5) :
    (machine e c).reach (a::b::u) = push returnTo (p.reach (a::b::u)) := by
  induction u using List.reverseRecOn with
  | nil => exact resume e c a b
  | append_singleton u i ih =>
    change (machine e c).reach ((a::b::u)++[i]) = push returnTo (p.reach ((a::b::u)++[i]))
    rw [Policy.reach_snoc,ih,Policy.reach_snoc]
    exact advance_push p (machine e c) (Equiv.refl _) (Equiv.refl _) returnTo
      (fun _ => rfl) _ _

/-- The suffix policy even agrees on the joint terminal observations beyond
the certified horizon. -/
theorem machine_same : Same p (machine e c) := by
  intro u
  match u with
  | [] =>
    constructor
    · intro y
      change ∑ s, point (initial : Phases S) s * ((machine e c).step s).stopSkip y = _
      rw [point_eval]
      rfl
    · intro a y
      change ∑ s, point (initial : Phases S) s * ((machine e c).step s).stopRead a y = _
      rw [point_eval]
      rfl
  | [a] =>
    constructor
    · intro y
      rw [Policy.skip,one_eval]
      change 1/6 * ((commonRow e).stopSkip y / (1/6)) +
        5/6 * (c.θ * ((residual e a).stopSkip y / (5/6)) +
        (1-c.θ) * ((residual e a).stopSkip y / (5/6))) = _
      simp only [residual]
      ring
    · intro b y
      rw [Policy.read,one_eval]
      change 1/6 * ((commonRow e).stopRead b y / (1/6)) +
        5/6 * (c.θ * (c.q a true b y / (5/6)) + (1-c.θ) * (c.q a false b y / (5/6))) = _
      rw [← mul_div_assoc c.θ,← mul_div_assoc (1-c.θ),← add_div,c.average]
      simp only [residual]
      ring
  | a::b::u =>
    constructor
    · intro y
      rw [Policy.skip,reach_later,push_eval]
      rfl
    · intro i y
      rw [Policy.read,reach_later,push_eval]
      rfl

theorem machine_probe : gap (machine e c) [1] 0 1 (out 0) (out 1) = v := by
  rw [gap,one_eval]
  let f (s : Phases S) :=
    |((machine e c).step s).stopRead 0 (out 0) - ((machine e c).step s).stopRead 1 (out 1)|
  have h0 : f unknown = 0 := by
    change |(1/6-x) * point (out 0) (out 0) / (1/6) - (1/6-x) * point (out 1) (out 1) / (1/6)| = 0
    simp [point]
  have hi (i : Bool) : f (known 1 i) = v / (5/6) := by
    change |c.q 1 i 0 (out 0)/(5/6) - c.q 1 i 1 (out 1)/(5/6)| = _
    rw [← sub_div]
    refine Eq.trans ?_ (congrArg (fun r : ℚ => r/(5/6)) (c.diff i))
    dsimp only
    rcases le_total (c.q 1 i 0 (out 0)) (c.q 1 i 1 (out 1)) with h|h
    · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by decide +kernel)),
        abs_of_nonpos (sub_nonpos.mpr h),neg_div]
    · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (by decide +kernel)),
        abs_of_nonneg (sub_nonneg.mpr h)]
  change 1/6 * f unknown + 5/6 * (c.θ * f (known 1 true) + (1-c.θ) * f (known 1 false)) = v
  rw [h0,hi,hi]
  ring

theorem machine_positive (hv : v < 1/7 + 2*x) (s : Phases S)
    (hs : 0 < (machine e c).reach [1] s) :
    0 < ((machine e c).step s).stopRead 0 (out 0) ∧
    0 < ((machine e c).step s).stopRead 1 (out 1) := by
  have ha (i : Bool) :
      0 < ((machine e c).step (known 1 i)).stopRead 0 (out 0) ∧
      0 < ((machine e c).step (known 1 i)).stopRead 1 (out 1) := by
    have hh := abs_lt.mp ((c.diff i).trans_lt hv)
    change 0 < c.q 1 i 0 (out 0)/(5/6) ∧ 0 < c.q 1 i 1 (out 1)/(5/6)
    constructor <;> apply div_pos _ (by decide +kernel) <;> linarith [hh.1,hh.2,c.sum i]
  by_cases h : s = unknown
  · subst s
    change 0 < (1/6-x) * point (out 0) (out 0) / (1/6) ∧ 0 < (1/6-x) * point (out 1) (out 1) / (1/6)
    simp only [point,if_pos rfl,if_true]
    constructor <;> apply div_pos _ (by decide +kernel) <;> linarith only [e.hi]
  by_cases ht : s = known 1 true
  · exact ht.symm ▸ ha true
  by_cases hf : s = known 1 false
  · exact hf.symm ▸ ha false
  simp [reach_one,splitRead,point,h,ht,hf] at hs

theorem machine_twice : twice (machine e c) [] = x := by
  have hh (t : Phases S) :
      blind (machine e c) [] t = 1/6 * point unknown t := by
    change (∑ s, point (initial : Phases S) s * ((machine e c).step s).goSkip t) = _
    rw [point_eval]
    rfl
  simp only [twice,hh,mul_assoc,← mul_sum,point_eval]
  change 1/6 * ∑ y, x * point (out 0) y / (1/6) = x
  rw [← sum_div,← mul_sum,(point_dist _).2]
  ring

theorem rebuild (room : Room) {x v : ℚ} (hx : 0 ≤ x) (hi : x ≤ 1/21) (hv : 0 ≤ v)
    (hu : v ≤ 1/7 + 2*x) :
    ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T),
      letI := ft
      Good q ∧ twice q [] = x ∧ gap q [1] 0 1 (out 0) (out 1) = v ∧
      (v < 1/7 + 2*x → ∀ s, 0 < q.reach [1] s →
        0 < (q.step s).stopRead 0 (out 0) ∧ 0 < (q.step s).stopRead 1 (out 1)) := by
  obtain ⟨S,ft,p,hp,hh⟩ := room
  letI := ft
  obtain ⟨e⟩ := hh x hx hi
  obtain ⟨c⟩ := choose e hp hv hu
  refine ⟨Phases S,inferInstance,machine e c,⟨machine_ok e c hp,?_,?_⟩,
    machine_twice e c,machine_probe e c,machine_positive e c⟩
  · intro u h a y
    rw [Policy.answer,(machine_same e c u).1,(machine_same e c u).2]
    exact hp.2.1 u h a y
  · intro u h
    exact (same_cost (machine_same e c) u).trans (hp.2.2 _ h)

end
end CF6753.Shadow
