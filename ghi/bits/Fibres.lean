import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A certificate for the exact fixed length of one tag when the integer sum
is known. A low field has every residue modulo Q exactly once. High
digits contribute a multiple of Q. All other low digits are kept as a
common label. The high histogram sometimes determines the bit length
even when it does not determine the maximum fibre size.
-/

namespace HistogramFibres

variable {X L H : Type}

def Tags (f : X → ℕ) (n : ℕ) : Prop :=
  ∃ g : X → Fin n, ∀ x y, g x = g y → f x = f y → x=y

abbrev Cell (f : X → ℕ) (j : ℕ) := {x : X // f x = j}

theorem criterion [Fintype X] (f : X → ℕ) (n : ℕ) :
    Tags f n ↔ ∀ j, Fintype.card (Cell f j) ≤ n := by
  constructor
  · rintro ⟨g,ok⟩ j
    let enc : Cell f j → Fin n := fun x => g x.val
    have hi : Function.Injective enc := by
      intro x y he
      exact Subtype.ext (ok _ _ he (x.property.trans y.property.symm))
    simpa using Fintype.card_le_of_injective enc hi
  · intro bound
    have exist (j : ℕ) : Nonempty (Cell f j ↪ Fin n) :=
      Function.Embedding.nonempty_of_card_le (by simpa using bound j)
    let enc (j : ℕ) := Classical.choice (exist j)
    let g (x : X) := enc (f x) ⟨x,rfl⟩
    refine ⟨g,?_⟩
    intro x y he eq
    have common (t : ℕ) (z : X) (hz : f z=t) : g z=enc t ⟨z,hz⟩ := by
      subst t
      rfl
    rw [common (f y) x eq,common (f y) y rfl] at he
    exact congrArg Subtype.val ((enc _).injective he)

theorem enlarge {f : X → ℕ} {n N : ℕ} (h : Tags f n) (le : n ≤ N) : Tags f N := by
  obtain ⟨g,ok⟩ := h
  exact ⟨Fin.castLE le ∘ g,fun x y he => ok x y (Fin.castLE_injective le he)⟩

def sum (Q : ℕ) (offset : L → ℕ) (high : H → ℕ) (x : L × Fin Q × H) : ℕ :=
  offset x.1 + (x.2.1.val + Q*high x.2.2)

variable [Fintype L] [Fintype H] {Q : ℕ}

theorem high_tag (offset : L → ℕ) (high : H → ℕ)
    (hq : 0 < Q) {B : ℕ} (hu : ∀ i, Fintype.card (Cell high i) ≤ B) :
    Tags (sum Q offset high) (Fintype.card L * B) := by
  obtain ⟨g,ok⟩ := (criterion _ _).mpr hu
  obtain ⟨lab⟩ : Nonempty ((L × Fin B) ↪ Fin (Fintype.card L * B)) :=
    Function.Embedding.nonempty_of_card_le (by simp)
  refine ⟨fun x => lab (x.1,g x.2.2),?_⟩
  rintro ⟨l,u,x⟩ ⟨j,v,y⟩ eq he
  have E : (l,g x) = (j,g y) := lab.injective eq
  obtain ⟨rfl,hg⟩ := Prod.mk.inj E
  simp only [sum,Nat.add_left_cancel_iff] at he
  have md := congrArg (· % Q) he
  have div := congrArg (· / Q) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] at md
  simp only [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt u.isLt,
    Nat.div_eq_of_lt v.isLt,Nat.zero_add] at div
  rw [Fin.ext md,ok _ _ hg div]

theorem window {r Q w j : ℕ} (hq : 0 < Q) (hr : r < w*Q) (hw : w ≤ j+1) :
    let T := (j+1)*Q-1
    r ≤ T ∧ j+1-w ≤ (T-r)/Q ∧ (T-r)/Q ≤ j := by
  dsimp
  have hu := Nat.mul_le_mul_right Q hw
  refine ⟨by omega,(Nat.le_div_iff_mul_le hq).mpr ?_,?_⟩
  · rw [Nat.sub_mul]
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hq,Nat.succ_eq_add_one]
    omega

theorem many (offset : L → ℕ) (high : H → ℕ)
    (hq : 0 < Q) {w j C n : ℕ} (hs : ∀ l, offset l < w*Q) (hw : w ≤ j+1)
    (hl : ∀ i, j+1-w ≤ i → i ≤ j → C ≤ Fintype.card (Cell high i))
    (ok : Tags (sum Q offset high) n) :
    Fintype.card L * C ≤ n := by
  let T := (j+1)*Q-1
  let index (l : L) := (T-offset l)/Q
  have band (l : L) := window hq (hs l) hw
  have enough (l : L) : Nonempty (Fin C ↪ Cell high (index l)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact hl _ (band l).2.1 (band l).2.2)
  let pick (l : L) := Classical.choice (enough l)
  let f (z : L × Fin C) : L × Fin Q × H :=
    (z.1,⟨(T-offset z.1)%Q,Nat.mod_lt _ hq⟩,(pick z.1 z.2).val)
  have he (z : L × Fin C) : sum Q offset high (f z) = T := by
    have hz : offset z.1 ≤ T := (band z.1).1
    simp only [sum,f,(pick z.1 z.2).property,index,Nat.mod_add_div]
    omega
  have hi : Function.Injective f := by
    rintro ⟨l,u⟩ ⟨m,v⟩ eq
    have h : l=m := congrArg Prod.fst eq
    subst m
    have h' : (pick l u).val = (pick l v).val := congrArg (fun z => z.2.2) eq
    rw [(pick l).injective (Subtype.ext h')]
  obtain ⟨tag,h⟩ := ok
  have inj : Function.Injective (tag ∘ f) := fun x y e =>
    hi (h _ _ e ((he x).trans (he y).symm))
  simpa using Fintype.card_le_of_injective _ inj

theorem exact_length (offset : L → ℕ) (high : H → ℕ)
    (hq : 0 < Q) {w j B C b : ℕ} (hs : ∀ l, offset l < w*Q) (hw : w ≤ j+1)
    (hu : ∀ i, Fintype.card (Cell high i) ≤ B)
    (hl : ∀ i, j+1-w ≤ i → i ≤ j → C ≤ Fintype.card (Cell high i))
    (upper : Fintype.card L*B ≤ 2^b)
    (lower : 2^(b-1) < Fintype.card L*C) :
    IsLeast {d : ℕ | Tags (sum Q offset high) (2^d)} b := by
  refine ⟨enlarge (high_tag offset high hq hu) upper,?_⟩
  intro d hd
  have h := many offset high hq hs hw hl hd
  by_contra hn
  have h' : 2^d ≤ 2^(b-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms criterion
#print axioms high_tag
#print axioms window
#print axioms many
#print axioms exact_length


/-- The tag alphabet may equivalently be the set of binary strings. -/
theorem binary (f : X → ℕ) (b : ℕ) :
    Tags f (2^b) ↔
      ∃ g : X → (Fin b → Bool), ∀ x y, g x = g y → f x = f y → x=y := by
  constructor
  · rintro ⟨g,ok⟩
    obtain ⟨e⟩ : Nonempty (Fin (2^b) ↪ (Fin b → Bool)) :=
      Function.Embedding.nonempty_of_card_le (by simp [Fintype.card_pi_const])
    exact ⟨e ∘ g,fun x y h => ok x y (e.injective h)⟩
  · rintro ⟨g,ok⟩
    obtain ⟨e⟩ : Nonempty ((Fin b → Bool) ↪ Fin (2^b)) :=
      Function.Embedding.nonempty_of_card_le (by simp [Fintype.card_pi_const])
    exact ⟨e ∘ g,fun x y h => ok x y (e.injective h)⟩

theorem as_sum [Fintype X] (f : X → ℕ) (i : ℕ) :
    Fintype.card (Cell f i) = ∑ x, if f x=i then 1 else 0 := by
  rw [Fintype.card_subtype, Finset.card_filter]

/-- Add one independent field. This covers both a whole digit and
one binary place by taking m = 2. -/
theorem convolution [Fintype X] (f : X → ℕ) (m a i : ℕ) :
    Fintype.card (Cell (fun p : X × Fin m => f p.1 + a*p.2.val) i) =
    ∑ y : Fin m, if a*y.val ≤ i then Fintype.card (Cell f (i-a*y.val)) else 0 := by
  rw [as_sum,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : a*y.val ≤ i
  · simp only [if_pos h,as_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [show f x+a*y.val=i ↔ f x=i-a*y.val by omega]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (show f x + a*y.val ≠ i by omega)

theorem one_point (i : ℕ) :
    Fintype.card (Cell (fun _ : Unit => (0:ℕ)) i) = if i=0 then 1 else 0 := by
  rw [as_sum]
  simp [eq_comm]

/-- Tags are invariant under relabelling of inputs, and under any
injective change of the integer total such as adding fixed leading bits. -/
theorem transfer {Y : Type} (e : X ≃ Y) (f : X → ℕ) (g : Y → ℕ) (n : ℕ)
    (compat : ∀ x y, f x=f y ↔ g (e x)=g (e y)) : Tags f n ↔ Tags g n := by
  constructor
  · rintro ⟨tag,h⟩
    refine ⟨tag ∘ e.symm,?_⟩
    intro x y he hg
    apply e.symm.injective
    apply h _ _ he
    exact (compat _ _).mpr (by simpa using hg)
  · rintro ⟨tag,h⟩
    exact ⟨tag ∘ e,fun x y he hf => e.injective (h _ _ he ((compat _ _).mp hf))⟩

#print axioms binary
#print axioms as_sum
#print axioms convolution
#print axioms one_point
#print axioms transfer

end HistogramFibres
