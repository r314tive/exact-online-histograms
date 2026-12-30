import CylinderCost

/-! Two uses of the same price inequality, for a mean and for a maximum. -/
namespace Draws.Cylinder
open Finset CF6753 Five
variable {S : Type} [Fintype S] {q : Policy A (Box 5 5) S} {k : ℕ} {w : Input 5}
  {f g : Pay A ℚ} {a b c : ℚ} {x : X}

def plus (g : Pay A ℚ) (x : X) := max (g x) 0

def fee (g : Pay A ℚ) (x : X) := g x * target x

structure Invoice (f g : Pay A ℚ) (k : ℕ) (x : X) (a b c : ℚ) : Prop where
  first : signTest f k x
  second : signTest g k x
  low : mean (fair A ℚ) k (fee f) x = a
  high : mean (fair A ℚ) k (fee g) x = b
  rate : mean (fair A ℚ) k (plus g) x = c

theorem upper_price (h : Optimal q) (g : Pay A ℚ) (d : ℚ) (w : Input 5) (k : ℕ)
    (hu : ∀ u : Input 5, u.length=k → joint q (Peak.ones 5) (w++u) ≤ d) :
    avg (fair A ℚ) k (fun z => g (hist z) * joint q (Peak.ones 5) z) w ≤
      mean (fair A ℚ) k (plus g) (hist w) * d := by
  induction k generalizing w with
  | zero =>
    have hh : joint q (Peak.ones 5) w ≤ d := by simpa using hu [] rfl
    exact mul_le_mul (le_max_left _ _) hh (joint_nn h.legal _ _) (le_max_right _ _)
  | succ k ih =>
    rw [avg,mean,step,sum_mul]
    apply sum_le_sum
    intro i _
    have ht (u : Input 5) (hu' : u.length=k) :
        joint q (Peak.ones 5) (w++[i]++u) ≤ d := by
      simpa only [List.append_assoc,List.singleton_append] using
        hu (i::u) (by simp [hu'])
    have he := ih _ ht
    rw [extend] at he
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (fair_pos i).le

theorem joint_max (q : Policy A (Box 5 5) S) (w : Input 5) (k : ℕ) :
    ∃ z : Input 5, z.length=k ∧ ∀ u : Input 5, u.length=k →
      joint q (Peak.ones 5) (w++u) ≤ joint q (Peak.ones 5) (w++z) := by
  have hn : (univ : Finset (List.Vector A k)).Nonempty :=
    ⟨⟨List.replicate k 0,List.length_replicate⟩,mem_univ _⟩
  obtain ⟨z,_,hz⟩ := exists_max_image univ
    (fun z : List.Vector A k => joint q (Peak.ones 5) (w++z.val)) hn
  exact ⟨z.val,z.property,fun u hu => hz ⟨u,hu⟩ (mem_univ _)⟩

theorem Invoice.bounds (hb : Invoice f g k (hist w) a b c) (h : Optimal q)
    (hw : w.length ≤ 5) (hk : w.length+k=14) (hf : ∀ x, f x ≤ 1) (hc : 0 < c) :
    a ≤ avg (fair A ℚ) k (joint q (Peak.ones 5)) w ∧
      ∃ u : Input 5, u.length=k ∧ b/c ≤ joint q (Peak.ones 5) (w++u) := by
  constructor
  · rw [← hb.low]
    refine le_trans (dual_target h hw hk hb.first) ?_
    apply avg_le (fun i => (fair_pos i).le)
    intro z _
    exact mul_le_of_le_one_left (joint_nn h.legal _ _) (hf _)
  obtain ⟨u,hu,ht⟩ := joint_max q w k
  refine ⟨u,hu,(div_le_iff₀ hc).mpr ?_⟩
  rw [← hb.high,← hb.rate,mul_comm]
  exact (dual_target h hw hk hb.second).trans (upper_price h g _ w k ht)

end Draws.Cylinder
