import InvoiceStep

/-! Combine prices across the 3125 possible initial words. The numeric
certificate can be relabelled, even though a policy need not be symmetric. -/
namespace Draws.Cylinder
open Finset Five CF6753
variable {i j : A} {x y : X} {k : ℕ} {a b c : ℚ}

def root (x : X) (a b : ℚ) : Prop :=
  ∃ (v : Rules) (z r : ℚ), Sheet v x 9 x a z r ∧ 0 < r ∧ z/r=b

def front : ℕ → X → ℚ → Prop
  | 0,x,a => ∃ b, root x a b
  | k+1,x,a => ∃ f : A → ℚ, (∑ i, f i)/5 = a ∧ ∀ i, front k (bump x i) (f i)

theorem root_make {v : Rules} {z : ℚ} (h : Sheet v x 9 x a z c)
    (hu : 0<c ∧ z/c=b) : root x a b :=
  ⟨v,z,c,h,hu⟩

theorem front_flip (h : front k (flipAt i j x) a) : front k x a := by
  induction k generalizing x a with
  | zero =>
    obtain ⟨b,v,z,r,hs,hc,he⟩ := h
    exact ⟨b,v,z,r,undo hs,hc,he⟩
  | succ k ih =>
    obtain ⟨f,hf,hs⟩ := h
    refine ⟨fun l => f (Equiv.swap i j l),?_,?_⟩
    · rwa [Equiv.sum_comp]
    intro l
    apply ih
    rw [swap_bump]
    exact hs _

theorem front_child (j : A) (h : front k y a) (he : flipAt i j (bump x i)=y) :
    front k (bump x i) a := by
  apply front_flip (i:=i) (j:=j)
  rwa [he]

theorem front_close {d e r : ℚ}
    (h₀ : front k (bump x 0) a) (h₁ : front k (bump x 1) b)
    (h₂ : front k (bump x 2) c) (h₃ : front k (bump x 3) d)
    (h₄ : front k (bump x 4) e)
    (hu : (a+b+c+d+e)/5=r) : front (k+1) x r := by
  refine ⟨![a,b,c,d,e],?_,fun i => ?_⟩
  · rw [Fin.sum_univ_five]; exact hu
  · have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide
    rcases hh with rfl|rfl|rfl|rfl|rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

variable {S : Type} [Fintype S] {q : Policy A (Box 5 5) S} {w : Input 5}

theorem root_bounds (hr : root (hist w) a b) (h : Optimal q) (hw : w.length=5) :
    a ≤ avg (fair A ℚ) 9 (joint q (Peak.ones 5)) w ∧
      ∃ u : Input 5, u.length=9 ∧ b ≤ joint q (Peak.ones 5) (w++u) := by
  obtain ⟨v,z,r,hs,hc,rfl⟩ := hr
  exact hs.bounds h hw.le (by omega) (fun _ => min_le_right _ _) hc

theorem front_low (h : Optimal q) (hw : w.length+k=5) (ht : front k (hist w) a) :
    a ≤ avg (fair A ℚ) (k+9) (joint q (Peak.ones 5)) w := by
  induction k generalizing a w with
  | zero =>
    obtain ⟨b,hb⟩ := ht
    exact (root_bounds hb h hw).1
  | succ k ih =>
    obtain ⟨f,hf,hs⟩ := ht
    rw [show k+1+9 = k+9+1 by omega,avg,← hf,sum_div]
    apply sum_le_sum
    intro i _
    have ht := hs i
    rw [← extend] at ht
    have hu := ih (w:=w++[i]) (by simp only [List.length_append,List.length_singleton]; omega) ht
    rw [show fair A ℚ i = 1/5 by simp [fair,A],one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hu (by norm_num)

end Draws.Cylinder
