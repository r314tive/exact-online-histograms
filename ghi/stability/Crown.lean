import Elementary

/-!
Input probability of attaining the largest savings available on a word.
The free last letter is integrated away before counting the blocks.
-/
namespace Draws.Stability
open Finset Path
open scoped Classical
variable {A : Type} [Fintype A] {m : ℕ} [NeZero m] {p : Fin m → ℚ}

theorem concat (p : A → ℚ) (a b : ℕ) (f : List A → ℚ) (w : List A) :
    avg p (a+b) f w = avg p a (fun v => avg p b f v) w := by
  induction a generalizing w with
  | zero => rw [Nat.zero_add,avg]
  | succ a ih =>
    rw [Nat.succ_add,avg]
    conv_rhs => rw [avg]
    exact sum_congr rfl fun i _ => congrArg (p i * ·) (ih _)

theorem left_prefix (p : A → ℚ) (r : ℕ) (f : List A → ℚ) (v w : List A) :
    avg p r f (v++w) = avg p r (fun x => f (v++x)) w := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => simp only [avg,List.append_assoc,ih]

theorem right_scale (p : A → ℚ) (r : ℕ) (f : List A → ℚ) (z : ℚ) (w : List A) :
    avg p r (fun x => f x*z) w = avg p r f w*z := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => simp only [avg,ih,sum_mul,mul_assoc]

theorem left_scale (p : A → ℚ) (r : ℕ) (f : List A → ℚ) (z : ℚ) (w : List A) :
    avg p r (fun x => z*f x) w = z*avg p r f w := by
  simp only [mul_comm z,right_scale]

theorem same_length (p : A → ℚ) (hp : ∀ i, 0 ≤ p i) {r : ℕ} {f g : List A → ℚ}
    (h : ∀ v, v.length=r → f v=g v) :
    avg p r f [] = avg p r g [] := by
  apply le_antisymm <;> apply avg_le hp r [] <;> intro v hv <;>
    simp only [List.length_nil,zero_add] at hv <;> rw [h v hv]

noncomputable def smoothWord (w : Input m) : ℚ := if smooth w then 1 else 0

theorem concat_value (hp : ∀ i, 0 ≤ p i) (r : ℕ) :
    avg p (m+r) smoothWord [] = (m.factorial:ℚ)*(∏ i, p i)*avg p r smoothWord [] := by
  rw [concat,← complete p hp,← right_scale]
  apply same_length p hp
  intro w hw
  have hh : (fun v => smoothWord (w++v)) = (fun v => uniqueWord w*smoothWord v) := by
    funext v
    unfold smoothWord uniqueWord
    rw [split_blocks hw]
    split_ifs <;> simp_all
  have h := left_prefix p r smoothWord w []
  rw [List.append_nil,hh,left_scale] at h
  exact h

theorem block_price (hp : ∀ i, 0 ≤ p i) (k r : ℕ) (hr : r ≤ m) :
    avg p (r+m*k) smoothWord [] =
      ((m.factorial:ℚ)*(∏ i, p i))^k * ((r.factorial:ℚ)*elementary p r) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul,Nat.mul_zero,Nat.add_zero,← fresh p hp]
    apply same_length p hp
    intro w hw
    simp only [smoothWord,uniqueWord,within (hw.trans_le hr)]
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm _ m,concat_value hp,ih,pow_succ']
    ring

theorem top_atom (hm : 2 ≤ m) {n : ℕ} (hn : m ≤ n) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    tailPr p (n+1) margin (ceilingAt m (n+1)) =
      ((m.factorial:ℚ)*(∏ i, p i))^(n/m) * (((n%m).factorial:ℚ)*elementary p (n%m)) := by
  have h := block_price hp (n/m) (n%m) (Nat.mod_lt n (NeZero.pos m)).le
  rw [Nat.mod_add_div] at h
  rw [tailPr,utility,ignore_last hs,← h]
  apply same_length p hp
  intro w hw
  simp only [hitAt,smoothWord,← hw,top_iff hm (hn.trans_eq hw.symm)]

theorem crown15 {p : Fin 5 → ℚ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    tailPr p 15 margin (15241/36036) = (120*(∏ i, p i))^2*(24*elementary p 4) := by
  rw [← ceiling15,top_atom (n:=14) (by decide) (by decide) hp hs]
  norm_num [Nat.factorial]

end Draws.Stability
