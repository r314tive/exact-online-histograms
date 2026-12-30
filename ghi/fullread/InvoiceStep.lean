import InvoiceSwap

/-! Local verification rules. The two line tests occur exactly one letter
above the leaves, including all leaves that omit one or more labels. -/
namespace Draws.Cylinder
open Finset Five
variable {v : Rules} {p x : X} {k : ℕ} {a b c : ℚ}

theorem close_leaf
    (hs : fee (low v p) x = a ∧ fee (high v p) x = b ∧ plus (high v p) x = c) :
    Sheet v p 0 x a b c := ⟨True.intro,True.intro,hs.1,hs.2.1,hs.2.2⟩

def rowSum (g : Pay A ℚ) (x : X) :=
  g (bump x 0)+g (bump x 1)+g (bump x 2)+g (bump x 3)+g (bump x 4)

def checkLine (v : Rules) (p x : X) (k : ℕ) :=
  if k=0 then rowSum (low v p) x ≤ 0 ∧ rowSum (high v p) x ≤ 0 else True

noncomputable instance : Decidable (checkLine v p x k) := by
  unfold checkLine; split <;> infer_instance

theorem mean_rule {f : Pay A ℚ} {r s t u w : ℚ}
    (h₀ : mean (fair A ℚ) k f (bump x 0) = r)
    (h₁ : mean (fair A ℚ) k f (bump x 1) = s)
    (h₂ : mean (fair A ℚ) k f (bump x 2) = t)
    (h₃ : mean (fair A ℚ) k f (bump x 3) = u)
    (h₄ : mean (fair A ℚ) k f (bump x 4) = w)
    (hs : (r+s+t+u+w)/5 = a) : mean (fair A ℚ) (k+1) f x = a := by
  rw [mean,step,Fin.sum_univ_five,h₀,h₁,h₂,h₃,h₄,← hs]
  simp only [fair,A,Fintype.card_fin]; push_cast; ring

theorem lines {f : Pay A ℚ} (h : k=0 → rowSum f x ≤ 0)
    (h₀ : signTest f k (bump x 0)) (h₁ : signTest f k (bump x 1))
    (h₂ : signTest f k (bump x 2)) (h₃ : signTest f k (bump x 3))
    (h₄ : signTest f k (bump x 4)) : signTest f (k+1) x := by
  refine ⟨fun hk => ?_,fun i => ?_⟩
  · rw [Fin.sum_univ_five]; exact h hk
  · have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide
    rcases hh with rfl|rfl|rfl|rfl|rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

theorem close {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ c₀ c₁ c₂ c₃ c₄ : ℚ}
    (h₀ : Sheet v p k (bump x 0) a₀ b₀ c₀)
    (h₁ : Sheet v p k (bump x 1) a₁ b₁ c₁)
    (h₂ : Sheet v p k (bump x 2) a₂ b₂ c₂)
    (h₃ : Sheet v p k (bump x 3) a₃ b₃ c₃)
    (h₄ : Sheet v p k (bump x 4) a₄ b₄ c₄)
    (hs : checkLine v p x k ∧ (a₀+a₁+a₂+a₃+a₄)/5 = a ∧
        (b₀+b₁+b₂+b₃+b₄)/5 = b ∧ (c₀+c₁+c₂+c₃+c₄)/5 = c) :
    Sheet v p (k+1) x a b c := by
  have hh (e : k=0) :
      rowSum (low v p) x ≤ 0 ∧ rowSum (high v p) x ≤ 0 := by
    simpa only [checkLine,if_pos e] using hs.1
  exact ⟨lines (fun e => (hh e).1) h₀.first h₁.first h₂.first h₃.first h₄.first,
    lines (fun e => (hh e).2) h₀.second h₁.second h₂.second h₃.second h₄.second,
    mean_rule h₀.low h₁.low h₂.low h₃.low h₄.low hs.2.1,
    mean_rule h₀.high h₁.high h₂.high h₃.high h₄.high hs.2.2.1,
    mean_rule h₀.rate h₁.rate h₂.rate h₃.rate h₄.rate hs.2.2.2⟩

end Draws.Cylinder
