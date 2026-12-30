import CylinderBounds

/-!
Signatures are used only for pricing. Their injectivity is not required.
All prices, inequalities and three averages are independently checked.
-/
namespace Draws.Cylinder
open Finset Five

abbrev Rules := ℕ → ℚ × ℚ

def stamp (p x : X) := ∑ i, 6^(15*p i+x i)

def low (v : Rules) (p x : X) := min (v (stamp p x)).1 1

def high (v : Rules) (p x : X) := (v (stamp p x)).2

abbrev Sheet (v : Rules) (p : X) (k : ℕ) (x : X) (a b c : ℚ) :=
  Invoice (low v p) (high v p) k x a b c

variable {i j : A} {p x : X} {v : Rules} {k : ℕ} {a b c : ℚ}

theorem stamp_swap (i j : A) (p x : X) :
    stamp (flipAt i j p) (flipAt i j x) = stamp p x :=
  Equiv.sum_comp (Equiv.swap i j) (fun a => 6^(15*p a+x a))

theorem target_swap (i j : A) (x : X) : target (flipAt i j x) = target x := by
  have he : ∏ a, flipAt i j x a = ∏ a, x a := Equiv.prod_comp (Equiv.swap i j) x
  rw [target,target,he,reward_sym]

theorem test_swap {f g : Pay A ℚ} (h : ∀ z, f (flipAt i j z) = g z)
    (ht : signTest f k (flipAt i j x)) : signTest g k x := by
  induction k generalizing x with
  | zero => exact True.intro
  | succ k ih =>
    constructor
    · intro hk
      have hh := ht.1 hk
      rw [← Equiv.sum_comp (Equiv.swap i j) (fun a => f (bump (flipAt i j x) a))] at hh
      simpa only [← swap_bump,h] using hh
    · intro l
      apply ih
      rw [swap_bump]
      exact ht.2 _

theorem mean_flip {f g : Pay A ℚ} (h : ∀ z, f (flipAt i j z)=g z) (k : ℕ) (x : X) :
    mean (fair A ℚ) k f (flipAt i j x) = mean (fair A ℚ) k g x := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    rw [mean,mean,step,step]
    rw [← Equiv.sum_comp (Equiv.swap i j)
      (fun a => fair A ℚ a * mean (fair A ℚ) k f (bump (flipAt i j x) a))]
    simp only [← swap_bump,ih,fair]

theorem undo (h : Sheet v (flipAt i j p) k (flipAt i j x) a b c) :
    Sheet v p k x a b c := by
  have h₁ (z : X) : low v (flipAt i j p) (flipAt i j z) = low v p z := by
    simp only [low,stamp_swap]
  have h₂ (z : X) : high v (flipAt i j p) (flipAt i j z) = high v p z := by
    simp only [high,stamp_swap]
  refine ⟨test_swap h₁ h.first,test_swap h₂ h.second,?_,?_,?_⟩
  · exact Eq.trans (mean_flip (i:=i) (j:=j) (f:=fee (low v (flipAt i j p))) (g:=fee (low v p))
      (fun z => by rw [fee,fee,h₁,target_swap]) k x).symm h.low
  · exact Eq.trans (mean_flip (i:=i) (j:=j) (f:=fee (high v (flipAt i j p))) (g:=fee (high v p))
      (fun z => by rw [fee,fee,h₂,target_swap]) k x).symm h.high
  · exact Eq.trans (mean_flip (i:=i) (j:=j) (f:=plus (high v (flipAt i j p))) (g:=plus (high v p))
      (fun z => by rw [plus,plus,h₂]) k x).symm h.rate

theorem child {y : X} (j : A) (hs : Sheet v p k y a b c)
    (hp : flipAt i j p = p) (hy : flipAt i j (bump x i) = y) :
    Sheet v p k (bump x i) a b c := by
  apply undo (i:=i) (j:=j)
  rwa [hp,hy]

end Draws.Cylinder
