import Digit

/-! A finite generator for a strictly positive perturbation of a
squared-distance series. Its state count grows linearly with the cutoff.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow
open Finset PrivateCoin
noncomputable section
open scoped Classical

inductive Phase (k : ℕ)
  | search (i : Fin (k+1))
  | first (i : Fin (k+1)) (b : Bool) (f : MapBit)
  | waitBit (i : Fin (k+1)) (b flag : Bool)
  | lastBit (f : MapBit)
  | pair (f g : MapBit)
  | waitPair (i : Fin (k+1)) (mode a b : Bool)
  | lastPair (mode a b : Bool) (f g : MapBit)

namespace Phase
variable {k : ℕ}

private abbrev Labels (d : ℕ) :=
  Fin (d+1) ⊕ (Fin (d+1) × Bool × MapBit) ⊕ (Fin (d+1) × Bool × Bool) ⊕ MapBit ⊕
    (MapBit × MapBit) ⊕ (Fin (d+1) × Bool × Bool × Bool) ⊕ (Bool × Bool × Bool × MapBit × MapBit)

private def count (d : ℕ) : Phase d ≃ Labels d where
  toFun
    | search i => .inl i
    | first i b f => .inr (.inl (i,b,f))
    | waitBit i b g => .inr (.inr (.inl (i,b,g)))
    | lastBit f => .inr (.inr (.inr (.inl f)))
    | pair f g => .inr (.inr (.inr (.inr (.inl (f,g)))))
    | waitPair i m a b => .inr (.inr (.inr (.inr (.inr (.inl (i,m,a,b))))))
    | lastPair m a b f g => .inr (.inr (.inr (.inr (.inr (.inr (m,a,b,f,g))))))
  invFun
    | .inl i => search i
    | .inr (.inl (i,b,f)) => first i b f
    | .inr (.inr (.inl (i,b,g))) => waitBit i b g
    | .inr (.inr (.inr (.inl f))) => lastBit f
    | .inr (.inr (.inr (.inr (.inl (f,g))))) => pair f g
    | .inr (.inr (.inr (.inr (.inr (.inl (i,m,a,b)))))) => waitPair i m a b
    | .inr (.inr (.inr (.inr (.inr (.inr (m,a,b,f,g)))))) => lastPair m a b f g
  left_inv := by intro i; cases i <;> rfl
  right_inv := by rintro (_|(_|(_|(_|(_|(_|_)))))) <;> rfl

instance (k : ℕ) : Fintype (Phase k) := Fintype.ofEquiv _ (count k).symm
theorem card (k : ℕ) : Fintype.card (Phase k) = 21*k+169 := by
  rw [Fintype.card_congr (count k)]
  simp only [Labels,MapBit,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]
  ring

def bias (d : ℕ) := (1:ℚ)/4^d
theorem bias_bounds (d : ℕ) : 0 < bias d ∧ bias d ≤ 1 :=
  ⟨div_pos zero_lt_one (pow_pos (by decide) _),
    (div_le_iff₀ (pow_pos (by decide : (0:ℚ)<4) d)).mpr
      (by rw [one_mul]; exact one_le_pow₀ (by decide))⟩

def start (k : ℕ) : Phase k := search 0

def testBit (b : Bool) (x : ℚ) (v : List Bool) :=
  if b = digit v then (0:ℚ) else 4/3*x*(1-value v.tail)

def score : Phase k → Word5 → ℚ
  | search i, w => bias (k-i.val) + dist2 (left w) ((right w).drop i.val)
  | first i b f, w => testBit b (plug f (value (left w))) ((right w).drop i.val)
  | waitBit i b flag, w => testBit b (bit flag) ((bits w).drop i.val)
  | lastBit f, w => 4/3 * plug f (value (bits w))
  | pair f g, w => remScore f g (value (left w)) (value ((right w).drop k))
  | waitPair i m a b, w =>
      quadratic m a b (value ((bits w).drop i.val)) (value ((bits w).drop i.val))
  | lastPair m a b f g, w => quadratic m a b (plug f (value (bits w))) (plug g (value (bits w)))

theorem begin_score (k : ℕ) (w : Word5) :
    score (start k) w = bias k + kernelValue w := by
  simp [start,score,kernelValue]

theorem testBit_bound (a b : Bool) : 0 ≤ testBit b (bit a) [] ∧ testBit b (bit a) [] ≤ 2 := by
  revert a b
  decide +kernel

theorem score_bound (s : Phase k) : 0 ≤ score s [] ∧ score s [] ≤ 2 := by
  cases s with
  | search i =>
    have h := bias_bounds (k-i.val)
    simp only [score,left,right,List.drop_nil,dist2,value,sub_self,sq,mul_zero,add_zero]
    exact ⟨h.1.le,le_trans h.2 (by decide)⟩
  | first i b f =>
    simp only [score,left,right,List.drop_nil,value,plug_zero]
    exact testBit_bound _ _
  | waitBit i b flag =>
    simp only [score,bits,List.map_nil,List.drop_nil]
    exact testBit_bound _ _
  | lastBit f =>
    have h : ∀ a : Bool, 0 ≤ (4:ℚ)/3 * bit a ∧ (4:ℚ)/3 * bit a ≤ 2 := by decide +kernel
    simp only [score,bits,List.map_nil,value,plug_zero]
    exact h _
  | pair f g =>
    have h : ∀ a b : Bool, 0 ≤ 1+bit a*bit b ∧ 1+bit a*bit b ≤ 2 := by decide +kernel
    simp only [score,left,right,List.drop_nil,remScore,value,plug_zero,sub_zero]
    exact h _ _
  | waitPair i m a b =>
    simp only [score,bits,List.map_nil,List.drop_nil,value]
    exact quadratic_bit m a b false false
  | lastPair m a b f g =>
    simp only [score,bits,List.map_nil,value,plug_zero]
    exact quadratic_bit _ _ _ _ _

end Phase
end
end CF6753.Shadow
