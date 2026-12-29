import PairTrace

/-! A two-step interface to an already certified suffix policy.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow
open Finset PrivateCoin Stitch
noncomputable section
open scoped Classical

variable {S : Type} [Fintype S]

/-- Submeasures of the original two-step continuation law. The names
specify exactly which letters have been read. No disjointness is assumed. -/
structure Space (p : Policy A Y S) (x : ℚ) where
  lo : 0 ≤ x
  hi : x ≤ 1/21
  neither : S → ℚ
  second : A → S → ℚ
  first : A → S → ℚ
  npos : ∀ s, 0 ≤ neither s
  spos : ∀ b s, 0 ≤ second b s
  fpos : ∀ a s, 0 ≤ first a s
  nsum : ∑ s, neither s = x
  ssum : ∀ b, ∑ s, second b s = 1/6-x
  fsum : ∀ a, ∑ s, first a s = 2/7-x
  room : ∀ a b t, neither t + second b t + first a t ≤ p.reach [a,b] t

def Good (p : Policy A Y S) : Prop :=
  p.legal ∧ p.exactThrough after 10 ∧ ∀ u, u.length < 10 → p.cost u = benchmark after u

def Room : Prop :=
  ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T),
    letI := ft
    Good p ∧ ∀ x : ℚ, 0 ≤ x → x ≤ 1/21 → Nonempty (Space p x)

theorem reserve {p : Policy A Y S} (hp : p.legal) (z : S) (x : A → S)
    (h0 : ∀ a, x a ≠ z) (hi : Function.Injective x)
    (h : ∀ a b, 1/21 ≤ p.reach [a,b] z ∧
      (if a=b then (17:ℚ)/42 else 5/21) ≤ p.reach [a,b] (x a) ∧
      1/6 ≤ p.reach [a,b] (x b)) :
    ∀ q : ℚ, 0 ≤ q → q ≤ 1/21 → Nonempty (Space p q) := by
  intro q hq hu
  refine ⟨⟨hq,hu,(fun t => q * point z t),
    (fun b t => (1/6-q) * point (x b) t),
    (fun a t => 5/21 * point (x a) t + (1/21-q) * point z t),
    (fun s => mul_nonneg hq ((point_dist _).1 s)),
    (fun _ s => mul_nonneg (by linarith only [hu]) ((point_dist _).1 s)),
    (fun _ s => add_nonneg (mul_nonneg (by decide +kernel) ((point_dist _).1 s))
      (mul_nonneg (sub_nonneg.mpr hu) ((point_dist _).1 s))),?_,?_,?_,?_⟩⟩
  · rw [← mul_sum,(point_dist _).2,mul_one]
  · intro b
    rw [← mul_sum,(point_dist _).2,mul_one]
  · intro a
    simp only [sum_add_distrib,← mul_sum,(point_dist _).2]
    ring
  intro a b t
  obtain ⟨hz,ha,hb⟩ := h a b
  by_cases ht : t = z
  · subst t
    simp only [point,if_pos rfl,if_true,if_neg (h0 a).symm,if_neg (h0 b).symm]
    linarith
  by_cases ht' : t = x a
  · subst t
    by_cases hab : a = b
    · subst b
      rw [if_pos rfl] at ha
      simp only [point,if_neg ht,if_pos rfl,if_true]
      linarith
    have hn : x a ≠ x b := fun he => hab (hi he)
    rw [if_neg hab] at ha
    simp only [point,if_neg ht,if_pos rfl,if_true,if_neg hn]
    linarith
  by_cases ht'' : t = x b
  · subst t
    simp only [point,if_neg ht,if_neg ht',if_pos rfl,if_true]
    linarith
  simp only [point,if_neg ht,if_neg ht',if_neg ht'',mul_zero,add_zero]
  exact (Policy.reach_dist hp _).1 _

theorem reach_two (c : Certificate A Y S) (ok : c.check after 10 = true) (a b : A) :
    c.machine.reach [a,b] = c.mass [a,b] := by
  rw [Certificate.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := ok.2
  rw [Certificate.tree] at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Nat.succ_ne_zero,false_or,decide_eq_true_eq] at h
  have h1 := h.2.2 a
  rw [Certificate.tree] at h1
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Nat.succ_ne_zero,false_or,decide_eq_true_eq] at h1
  exact c.advance ok.1 [a] (c.advance ok.1 [] rfl h.2.1 a) h1.2.1 b

theorem suffix_law :
    boxSuffixLaw 5 5 (Numeric.vec 5 0 0 0 0) = after := by
  funext u y
  have he : histWord (Numeric.vec 5 0 0 0 0) = root := by decide +kernel
  rw [boxSuffixLaw, suffixLaw_eq_target,he]
  rfl

theorem install (c : Certificate A Y S)
    (ok : c.check (boxSuffixLaw 5 5 (Numeric.vec 5 0 0 0 0)) 10 = true)
    (z : S) (x : A → S) (h0 : ∀ a, x a ≠ z) (hi : Function.Injective x)
    (h : ∀ a b, 1/21 ≤ c.mass [a,b] z ∧
      (if a=b then (17:ℚ)/42 else 5/21) ≤ c.mass [a,b] (x a) ∧
      1/6 ≤ c.mass [a,b] (x b)) : Room := by
  rw [suffix_law] at ok
  obtain ⟨hp,hx,hc,_⟩ := c.sound after 10 ok
  refine ⟨S,_,c.machine,⟨hp,hx,hc⟩,reserve hp z x h0 hi ?_⟩
  intro a b
  rw [reach_two c ok]
  exact h a b

end
end CF6753.Shadow
