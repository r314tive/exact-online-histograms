import StateTrade

/-!
Nine affine tests for every left derivative of the late signal.
Only signed linear combinations of reached rows are used for separation.
They do not define additional policies. Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Shadow.Anchor
open Finset PrivateCoin
noncomputable section

def X (w : Word5) := value (left w)
def Yv (w : Word5) := value (right w)
def Z (w : Word5) := value (bits w)

theorem bits_affine (u : Word5) :
    ∃ a b : ℚ, ∀ w, Z (u++w) = a + b*Z w := by
  induction u with
  | nil => exact ⟨0,1,fun w => by simp⟩
  | cons i u ih =>
    obtain ⟨a,b,he⟩ := ih
    have hh (w) : Z ((i::u)++w) = value (encodeBit i :: bits (u++w)) := rfl
    cases hi : encodeBit i
    · refine ⟨a/2,b/2,fun w => ?_⟩
      rw [hh,hi,value,← Z,he]
      ring
    · refine ⟨1-a/2,-b/2,fun w => ?_⟩
      rw [hh,hi,value,← Z,he]
      ring

theorem form (u : Word5) :
    (∃ a b : ℚ, ∀ w, X (u++w) = a+b*X w ∧ Yv (u++w) = Yv w) ∨
    (∃ a b c : ℚ, ∀ w, X (u++w) = a ∧ Yv (u++w) = b+c*Z w) := by
  induction u with
  | nil => exact .inl ⟨0,1,fun w => by simp⟩
  | cons i u ih =>
    by_cases hi : i = 2
    · obtain ⟨a,b,he⟩ := bits_affine u
      right
      refine ⟨0,a,b,fun w => ?_⟩
      simp only [X,Yv,List.cons_append,left,right,if_pos hi,value]
      exact ⟨trivial,he w⟩
    have h1 (w) : X ((i::u)++w) = value (encodeBit i :: left (u++w)) := by
      rw [X,List.cons_append,left,if_neg hi]
    have h2 (w) : Yv ((i::u)++w) = Yv (u++w) := by
      rw [Yv,List.cons_append,right,if_neg hi]; rfl
    rcases ih with ⟨a,b,he⟩ | ⟨a,b,c,he⟩
    · left
      cases ht : encodeBit i
      · refine ⟨a/2,b/2,fun w => ⟨?_,(h2 w).trans (he w).2⟩⟩
        rw [h1,ht,value,← X,(he w).1]
        ring
      refine ⟨1-a/2,-b/2,fun w => ⟨?_,(h2 w).trans (he w).2⟩⟩
      rw [h1,ht,value,← X,(he w).1]
      ring
    right
    cases ht : encodeBit i
    · refine ⟨a/2,b,c,fun w => ⟨?_,(h2 w).trans (he w).2⟩⟩
      rw [h1,ht,value,← X,(he w).1]
    refine ⟨1-a/2,b,c,fun w => ⟨?_,(h2 w).trans (he w).2⟩⟩
    rw [h1,ht,value,← X,(he w).1]

def eval (f : Word5 → ℚ) : List (ℚ × Word5) → ℚ
  | [] => 0
  | (a,v)::l => a*f v + eval f l

def short (m : List (ℚ × Word5)) := ∀ p ∈ m, p.2.length ≤ 2

def leftWeights (a b : ℚ) : List (ℚ × Word5) :=
    [(2*a^2 + 4*a*b - 2*a + 8/3*b^2 - 2*b + 1/3, []),
     (-10*a^2 - 16*a*b + 11*a - 8*b^2 + 10*b - 2, [0]),
     (-4*a*b - a, [1]),
     (10*a^2 + 12*a*b - 12*a + 16/3*b^2 - 8*b + 8/3, [0,0]),
     (-4*a^2 + 4*a, [0,1]),
     (2*a^2 + 4*a*b, [1,0])]

def rightWeights (a b : ℚ) : List (ℚ × Word5) :=
    [(2*a^2 + 2*a*b, []),
     (-10*a^2 - 10*a*b, [0]),
     (-1/3 + a*b + 4/3*b^2, [2]),
     (10*a^2 + 10*a*b, [0,0]),
     (-4*a^2 - 4*a*b, [0,1]),
     (2*a^2 + 2*a*b, [1,0]),
     (-a*b, [1,2]),
     (4/3 - 4/3*b^2, [2,0])]

set_option maxHeartbeats 1400000 in
theorem expand_left (a b c d : ℚ) (w : Word5) :
    eval (fun u => c+d*kernelValue (u++w)) (leftWeights a b) =
      c+d*(a+b*X w-Yv w)^2 := by
  simp [eval,leftWeights,kernelValue,dist2,X,Yv,left,right,encodeBit,value,
    show (0:A) ≠ 2 by decide,show (1:A) ≠ 2 by decide]
  ring

set_option maxHeartbeats 1400000 in
theorem expand_right (a b c d : ℚ) (w : Word5) :
    eval (fun u => c+d*kernelValue (u++w)) (rightWeights a b) =
      c+d*(a+b*Z w)^2 := by
  simp [eval,rightWeights,kernelValue,dist2,Z,bits,left,right,encodeBit,value,
    show (0:A) ≠ 2 by decide,show (1:A) ≠ 2 by decide]
  ring

theorem representation (v : Word5) :
    ∃ m, short m ∧ ∀ (c d : ℚ) (w : Word5),
      eval (fun u => c+d*kernelValue (u++w)) m = c + d*kernelValue (v++w) := by
  rcases form v with ⟨a,b,he⟩|⟨a,b,e,he⟩
  · refine ⟨leftWeights a b,by simp [short,leftWeights],fun c d w => ?_⟩
    rw [expand_left,kernelValue,dist2,← X,← Yv,(he w).1,(he w).2]
  refine ⟨rightWeights (a-b) (-e),by simp [short,rightWeights],fun c d w => ?_⟩
  rw [expand_right,kernelValue,dist2,← X,← Yv,(he w).1,(he w).2]
  ring

end
end CF6753.Shadow.Anchor
