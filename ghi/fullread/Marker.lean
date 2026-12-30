import LastSkip
import ObservedSplit

/-!
Track one exact string of reads. The tag is lost after the first skip
or mismatch. Transferring a fraction of the skip branch to a dummy read
at the marked history preserves every stopped answer.
-/
namespace Draws.Cylinder
open Finset CF6753 Stitch
noncomputable section
open scoped Classical
variable {A Y S : Type} [Fintype S] [Fintype Y]

abbrev Tag (w : List A) := Option (Fin (w.length+1))
abbrev Replica (w : List A) (S : Type) := S × Tag w

def mark (w u : List A) : Tag w :=
  if h : ObservedSplit.Initial u w then
    some ⟨u.length, by
      obtain ⟨z,rfl⟩ := h
      rw [List.length_append]; omega⟩
  else none

def tick (w : List A) (a : A) : Tag w → Tag w
  | none => none
  | some i => mark w (w.take i.val ++ [a])

def endTag (w : List A) : Tag w := some ⟨w.length, Nat.lt_succ_self _⟩

def toll (w : List A) (β : ℚ) (j : Tag w) := if j=endTag w then β else 0

theorem reached (w u : List A) : mark w u = endTag w ↔ u=w := by
  constructor
  · intro h
    by_cases hu : ObservedSplit.Initial u w
    · rw [mark,dif_pos hu,endTag] at h
      have hh : u.length = w.length := congrArg Fin.val (Option.some.inj h)
      exact ObservedSplit.done hu (by simpa only [hh] using Nat.lt_irrefl w.length)
    rw [mark,dif_neg hu] at h
    contradiction
  · rintro rfl
    rw [mark,dif_pos (show ObservedSplit.Initial u u from ⟨[],List.append_nil _⟩)]
    rfl

theorem mark_step (w u : List A) (a : A) : tick w a (mark w u) = mark w (u++[a]) := by
  by_cases hu : ObservedSplit.Initial u w
  · rw [mark,dif_pos hu,tick]
    exact congrArg (fun z => mark w (z++[a])) (ObservedSplit.hit hu)
  rw [mark,dif_neg hu,tick,mark,dif_neg (ObservedSplit.miss hu a)]

def lifted (w : List A) (β : ℚ) (q : Policy A Y S) : Policy A Y (Replica w S) where
  init := push (fun s => (s,mark w [])) q.init
  step z :=
    let b := toll w β z.2
    let r := q.step z.1
    let lost := push (fun t => (t,(none : Tag w))) r.goSkip
    {stopSkip := fun y => (1-b) * r.stopSkip y
     stopRead := fun a y => r.stopRead a y + b * r.stopSkip y
     goSkip := fun t => (1-b) * lost t
     goRead := fun a t => push (fun y => (y,tick w a z.2)) (r.goRead a) t + b * lost t}

variable {q : Policy A Y S} {β : ℚ}

theorem lift_ok (w : List A) (h : q.legal) (hb : 0 ≤ β) (hu : β ≤ 1) :
    (lifted w β q).legal := by
  constructor
  · exact ⟨push_nonneg _ h.1.1,(sum_push _ _).trans h.1.2⟩
  intro z
  have ht : 0 ≤ toll w β z.2 ∧ toll w β z.2 ≤ 1 := by
    unfold toll; split
    · exact ⟨hb,hu⟩
    · exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨s,r,g,t,hg,hr,hz⟩ := h.2 z.1
  refine ⟨fun y => mul_nonneg (sub_nonneg.mpr ht.2) (s y),
    fun a y => add_nonneg (r a y) (mul_nonneg ht.1 (s y)),
    fun l => mul_nonneg (sub_nonneg.mpr ht.2) (push_nonneg _ g l),
    fun a l => add_nonneg (push_nonneg _ (t a) l) (mul_nonneg ht.1 (push_nonneg _ g l)),
    ?_,?_,?_⟩
  · simp only [lifted,← mul_sum,sum_push,hg]
  · intro a; simp only [lifted,sum_add_distrib,← mul_sum,sum_push,hg,hr]
  · intro a
    simp only [lifted,sum_add_distrib,← mul_sum]
    linarith [hz a]

end
end Draws.Cylinder
