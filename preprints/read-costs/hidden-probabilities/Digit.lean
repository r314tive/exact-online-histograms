import LowerGap

/-!
Input-driven probabilities. A reflected binary fraction is sampled by
retaining a single random Boolean map. Two independent maps suffice for
the quadratic remainder. Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Shadow
open Finset PrivateCoin Stitch
noncomputable section
open scoped Classical

structure Draw (T : Type) [Fintype T] where
  wt : T → ℚ
  law : Dist wt

namespace Draw
variable {T : Type} [Fintype T]

def avg (d : Draw T) (f : T → ℚ) : ℚ := ∑ t, d.wt t * f t
def pure (t : T) : Draw T := ⟨point t,point_dist _⟩
def mix (p : ℚ) (hp : 0 ≤ p) (hu : p ≤ 1) (d e : Draw T) : Draw T :=
  ⟨fun i => p * d.wt i + (1-p) * e.wt i,
    fun i => add_nonneg (mul_nonneg hp (d.law.1 i))
      (mul_nonneg (sub_nonneg.mpr hu) (e.law.1 i)),by
      simp only [sum_add_distrib,← mul_sum,d.law.2,e.law.2]
      ring⟩
def fair (d e : Draw T) := mix (1/2) (by decide +kernel) (by decide +kernel) d e

@[simp] theorem avg_pure (t : T) (f : T → ℚ) : (pure t).avg f = f t := point_eval _ _
@[simp] theorem avg_mix (p hp hu) (d e : Draw T) (f : T → ℚ) :
    (mix p hp hu d e).avg f = p*d.avg f + (1-p)*e.avg f := by
  simp only [avg,mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

@[simp] theorem avg_fair (d e : Draw T) (f : T → ℚ) :
    (fair d e).avg f = (d.avg f + e.avg f)/2 := by
  rw [fair,avg_mix]
  ring

theorem avg_constant (d : Draw T) (v : ℚ) : d.avg (fun _ => v) = v := by
  rw [avg,← sum_mul,d.law.2,one_mul]

theorem avg_linear (d : Draw T) (p q : ℚ) (f : T → ℚ) :
    d.avg (fun i => p+q*f i) = p+q*d.avg f := by
  have hh (i : T) : d.wt i * (q*f i) = q*(d.wt i * f i) := mul_left_comm _ _ _
  simp only [avg,mul_add,hh,sum_add_distrib,← sum_mul,← mul_sum,d.law.2,one_mul]

end Draw

abbrev MapBit := Bool → Bool

def bit (a : Bool) : ℚ := if a then 1 else 0
def plug (f : MapBit) (x : ℚ) := bit (f false)*(1-x)+bit (f true)*x
def fixed (f : MapBit) (b : Bool) : MapBit := fun _ => f b
def act (f : MapBit) (b : Bool) : MapBit := fun u => f (b ^^ u)

@[simp] theorem plug_id (x : ℚ) : plug id x = x := by simp [plug,bit]
@[simp] theorem plug_neg (x : ℚ) : plug Bool.not x = 1-x := by simp [plug,bit]
@[simp] theorem plug_zero (f : MapBit) : plug f 0 = bit (f false) := by simp [plug]

theorem digit_pull (f : MapBit) (b : Bool) (u : List Bool) :
    (plug (fixed f b) (value u) + plug (act f b) (value u))/2 =
    plug f (value (b::u)) := by
  cases b <;> simp only [value,plug,fixed,act,Bool.false_xor,Bool.true_xor,
    Bool.not_true,Bool.not_false] <;> ring

/-- Biaffine in the last two arguments. The false branch is needed for
a delimiter encountered during the geometric search. -/
def quadratic (m a b : Bool) (x y : ℚ) :=
  if m then 1+(bit a-x)*(bit b-y) else x*y

theorem quadratic_bit (m a b i j : Bool) :
    0 ≤ quadratic m a b (bit i) (bit j) ∧ quadratic m a b (bit i) (bit j) ≤ 2 := by
  revert m a b i j
  decide +kernel

theorem double_avg (m a b : Bool) (x y z t : ℚ) :
    ((quadratic m a b x z + quadratic m a b x t)/2 +
      (quadratic m a b y z + quadratic m a b y t)/2)/2 =
      quadratic m a b ((x+y)/2) ((z+t)/2) := by
  unfold quadratic
  split <;> ring

def remScore (f g : MapBit) (x y : ℚ) := 1 + (plug f x - y)*(plug g x - y)
theorem remScore_avg (f g : MapBit) (b : Bool) (u : List Bool) (y : ℚ) :
    ((remScore (fixed f b) (fixed g b) (value u) y +
      remScore (fixed f b) (act g b) (value u) y)/2 +
      (remScore (act f b) (fixed g b) (value u) y +
      remScore (act f b) (act g b) (value u) y)/2)/2 =
    remScore f g (value (b::u)) y := by
  unfold remScore
  rw [← digit_pull f b u,← digit_pull g b u]
  ring

def encodeBit (a : A) : Bool := decide (a = 1)
def bits (w : Word5) : List Bool := w.map encodeBit
def left : Word5 → List Bool
  | [] => []
  | a::w => if a = 2 then [] else encodeBit a :: left w
def right : Word5 → List Bool
  | [] => []
  | a::w => if a = 2 then bits w else right w

def message (u v : List Bool) : Word5 := writeBits u ++ 2::writeBits v
def kernelValue (w : Word5) := dist2 (left w) (right w)

@[simp] theorem bits_encode (u : List Bool) : bits (writeBits u) = u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp [bits,writeBits,encodeBit] at ih ⊢ <;> exact ih

theorem parse_message (u v : List Bool) :
    left (message u v) = u ∧ right (message u v) = v := by
  induction u with
  | nil => exact ⟨rfl,bits_encode v⟩
  | cons b u ih =>
    have hh : message (b::u) v = (if b then 1 else 0)::message u v := rfl
    rw [hh,left,right,ih.1,ih.2]
    cases b <;> simp [encodeBit]

theorem message_value (u v : List Bool) : kernelValue (message u v) = dist2 u v := by
  rw [kernelValue,(parse_message u v).1,(parse_message u v).2]

end
end CF6753.Shadow
