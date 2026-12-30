import Marker

/-! Marginal reach is unchanged. The tagged portion has a second,
independent description using only read transitions. -/
namespace Draws.Cylinder
open Finset CF6753 Stitch
noncomputable section
open scoped Classical
variable {A Y S : Type} [Fintype S] (w : List A) (β : ℚ) (q : Policy A Y S)

theorem split_go (z : Replica w S) (a : A) (t : Replica w S) :
    law (lifted w β q) z a t =
      push (fun y => (y,(none : Tag w))) (q.step z.1).goSkip t +
      push (fun y => (y,tick w a z.2)) ((q.step z.1).goRead a) t := by
  simp only [law,lifted]
  ring

theorem measure (z : Replica w S) (a : A) (f : Replica w S → ℚ) :
    (∑ t, law (lifted w β q) z a t * f t) =
       (∑ t, (q.step z.1).goSkip t * f (t,none)) +
       ∑ t, (q.step z.1).goRead a t * f (t,tick w a z.2) := by
  simp only [split_go,add_mul,sum_add_distrib,push_eval]

theorem expect (p : Policy A Y S) (u : List A) (a : A) (f : S → ℚ) :
    dot (p.reach (u++[a])) f =
      dot (p.reach u) (fun s => ∑ t, law p s a t * f t) := by
  rw [Policy.reach_snoc]
  exact dual (law p) a (p.reach u) f

theorem marginal (u : List A) (f : S → ℚ) :
    dot ((lifted w β q).reach u) (fun z => f z.1) = dot (q.reach u) f := by
  induction u using List.reverseRecOn generalizing f with
  | nil => exact push_eval _ _ _
  | append_singleton u a ih =>
    rw [expect,expect]
    have he (z : Replica w S) :
        (∑ t, law (lifted w β q) z a t * f t.1) = ∑ t, law q z.1 a t * f t := by
      rw [measure w β q z a (fun t => f t.1)]
      simp only [law,add_mul,sum_add_distrib]
    simp only [he]
    exact ih (fun s => ∑ t, law q s a t * f t)

theorem marked (u : List A) (f : Replica w S → ℚ) (hf : ∀ s, f (s,none) = 0) :
    dot ((lifted w β q).reach u) f = dot (observed q u) (fun s => f (s,mark w u)) := by
  induction u using List.reverseRecOn generalizing f with
  | nil => exact push_eval _ _ _
  | append_singleton u a ih =>
    rw [expect]
    have he (z : Replica w S) :
        (∑ t, law (lifted w β q) z a t * f t) =
          ∑ t, (q.step z.1).goRead a t * f (t,tick w a z.2) := by
      simp only [measure,hf,mul_zero,sum_const_zero,zero_add]
    simp only [he]
    rw [ih (fun z => ∑ t, (q.step z.1).goRead a t * f (t,tick w a z.2))
      (by intro s; simp [tick,hf])]
    unfold observed
    rw [path_step,dual]
    simp only [mark_step]
    rfl

theorem test_mark (u : List A) (f : S → ℚ) :
    dot ((lifted w β q).reach u) (fun z => toll w β z.2 * f z.1) =
      if u=w then β * dot (observed q w) f else 0 := by
  rw [marked w β q u _ (by intro s; simp [toll,endTag])]
  simp only [toll,reached]
  split
  next h =>
    subst u
    rw [dot,dot,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  next => simp [dot]

theorem answer_same (u : List A) (a : A) (y : Y) :
    (lifted w β q).answer u a y = q.answer u a y := by
  have he := marginal w β q u (fun s => (q.step s).stopSkip y + (q.step s).stopRead a y)
  simp only [Policy.answer,Policy.read,Policy.skip,← sum_add_distrib]
  simp only [dot] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl; intro z _; simp only [lifted]; ring
  · exact sum_congr rfl fun _ _ => mul_add _ _ _

theorem skip_diff (u : List A) (y : Y) :
    q.skip u y - (lifted w β q).skip u y = if u=w then β * joint q y w else 0 := by
  have hm := marginal w β q u (fun s => (q.step s).stopSkip y)
  have he := test_mark w β q u (fun s => (q.step s).stopSkip y)
  change dot (q.reach u) _ - _ = _
  rw [← hm]
  refine Eq.trans ?_ he
  simp only [dot,Policy.skip,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  simp only [lifted]
  ring

theorem cost_diff [Fintype Y] (u : List A) :
    (lifted w β q).cost u = q.cost u + if u=w then β * last q w else 0 := by
  have hh : ∑ y, (q.skip u y - (lifted w β q).skip u y) =
      if u=w then β * last q w else 0 := by
    simp only [skip_diff]
    split <;> simp [*,last,mul_sum]
  rw [sum_sub_distrib] at hh
  rw [Policy.cost,Policy.cost,← hh]
  ring

end
end Draws.Cylinder
