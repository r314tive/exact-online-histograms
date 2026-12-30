import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact number of legal indices with a fixed sum for each independent
row. The positions in each binary column are labelled. The terminal
state tests the carry against all remaining bits of the target.
-/
namespace HistogramIndex

noncomputable section

structure Column where
  width : ℕ
  charge : Fin width → ℕ

abbrev Pattern (a : Column) := Fin a.width → Bool

noncomputable def score (a : Column) (v : Pattern a) : ℕ :=
  ∑ i, if v i then a.charge i else 0

def Paths : List Column → Type
  | [] => Unit
  | a::r => Pattern a × Paths r

noncomputable instance pathsFinite : (r : List Column) → Fintype (Paths r)
  | [] => inferInstanceAs (Fintype Unit)
  | a::r =>
    letI : Fintype (Paths r) := pathsFinite r
    inferInstanceAs (Fintype (Pattern a × Paths r))

noncomputable def total : (r : List Column) → Paths r → ℕ
  | [], _ => 0
  | a::r, p => score a p.1 + 2 * total r p.2

abbrev Fibre (r : List Column) (c t : ℕ) :=
  {p : Paths r // c + total r p = t}

noncomputable def count : List Column → ℕ → ℕ → ℕ
  | [], c, t => if c=t then 1 else 0
  | a::r, c, t => ∑ v : Pattern a,
    if (c+score a v)%2=t%2 then count r ((c+score a v)/2) (t/2) else 0

theorem carry (u v t : ℕ) :
    u+2*v=t ↔ u%2=t%2 ∧ u/2+v=t/2 := by omega

theorem size (r : List Column) (c t : ℕ) :
    Fintype.card (Fibre r c t) = count r c t := by
  induction r generalizing c t with
  | nil =>
    rw [Fintype.card_subtype, Finset.card_filter]
    change (∑ _p : Unit, if c+0=t then 1 else 0) = _
    simp [count]
  | cons a r ih =>
    rw [Fintype.card_subtype, Finset.card_filter]
    change (∑ p : Pattern a × Paths r,
      if c+(score a p.1 + 2 * total r p.2)=t then 1 else 0) = _
    rw [Fintype.sum_prod_type, count]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : (c+score a v)%2=t%2
    · rw [if_pos h, ← ih, Fintype.card_subtype, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro p _
      simp only [← Nat.add_assoc, carry,h,true_and]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro p _
      exact if_neg (by dsimp only; rw [← Nat.add_assoc, carry]; exact fun q => h q.1)

theorem prior_iff (p m R x cap : ℕ) (hm : 0 < m) (hr : 0 < R)
    (hp : 0 < p) (hc : p ≤ cap) (hmp : m ∣ p) (hmr : m ∣ R) :
    (∃ z, 0 < z ∧ z ≤ cap ∧ m*z + R*x=p) ↔ x ≤ (p-1)/R := by
  rw [Nat.le_div_iff_mul_le hr,Nat.mul_comm x]
  constructor
  · rintro ⟨z,hz,_,he⟩
    have := Nat.mul_pos hm hz
    omega
  · intro hx
    have hd : m ∣ p-R*x := Nat.dvd_sub hmp (dvd_mul_of_dvd_left hmr _)
    obtain ⟨z,hz⟩ := hd
    refine ⟨z,?_,?_,by omega⟩
    · by_contra h
      rw [show z=0 by omega, Nat.mul_zero] at hz
      omega
    · have h := Nat.mul_le_mul_right z hm
      rw [Nat.one_mul] at h
      omega

theorem slack (x b n : ℕ) (hn : b < n) :
    x ≤ b ↔ ∃! y : Fin n, x+y.val=b := by
  constructor
  · intro h
    refine ⟨⟨b-x,by omega⟩,by simp [Nat.add_sub_of_le h],?_⟩
    intro y hy
    exact Fin.ext (by dsimp; omega)
  · rintro ⟨y,h,_⟩
    omega


/-- For a previously missing field the slack index is canonical. -/
theorem prior_unique (p m R x cap : ℕ) (hm : 0 < m)
    {z y : ℕ} (a : 0 < z ∧ z ≤ cap ∧ m*z + R*x=p)
    (b : 0 < y ∧ y ≤ cap ∧ m*y + R*x=p) : z=y := by
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel (a.2.2.trans b.2.2.symm))

noncomputable def multiplicity (a : Column) (u : ℕ) : ℕ :=
  ∑ v : Pattern a, if score a v=u then 1 else 0

theorem regroup (a : Column) (n : ℕ) (h : ∀ v, score a v < n) (f : ℕ → ℕ) :
    (∑ v : Pattern a, f (score a v)) =
    ∑ j : Fin n, multiplicity a j.val * f j.val := by
  simp only [multiplicity,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_eq_single (⟨score a v,h v⟩ : Fin n)]
  · simp
  · intro j _ hj
    have hh : score a v ≠ j.val := fun he => hj (Fin.ext he.symm)
    simp [hh]
  · simp

theorem column_count (a : Column) (r : List Column) (n c t : ℕ)
    (h : ∀ v, score a v < n) :
    count (a::r) c t = ∑ j : Fin n, multiplicity a j.val *
      (if (c+j.val)%2=t%2 then count r ((c+j.val)/2) (t/2) else 0) := by
  exact regroup a n h
    (fun u => if (c+u)%2=t%2 then count r ((c+u)/2) (t/2) else 0)

structure Row where
  columns : List Column
  target : ℕ

abbrev Solutions (r : Row) := Fibre r.columns 0 r.target

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def product (p : ι → Row) := ∏ i, count (p i).columns 0 (p i).target

theorem product_size (p : ι → Row) :
    Fintype.card (∀ i, Solutions (p i)) = product p := by
  simp only [Fintype.card_pi,Solutions,size,product]

theorem feasible (p : ι → Row) (b : ℕ) :
    (∃ write : (∀ i, Solutions (p i)) → (Fin b → Bool), Function.Injective write) ↔
    product p ≤ 2^b := by
  have hb : Fintype.card (Fin b → Bool) = 2^b := by
    simp [Fintype.card_pi_const]
  rw [← product_size, ← hb]
  constructor
  · rintro ⟨write,hw⟩
    exact Fintype.card_le_of_injective write hw
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨e,e.injective⟩

theorem minimum (p : ι → Row) (b : ℕ) (upper : product p ≤ 2^b)
    (lower : b=0 ∨ 2^(b-1) < product p) :
    IsLeast {d : ℕ | ∃ write : (∀ i, Solutions (p i)) → (Fin d → Bool),
      Function.Injective write} b := by
  refine ⟨(feasible p b).mpr upper,?_⟩
  intro d hd
  have h := (feasible p d).mp hd
  rcases lower with h0|hl
  · omega
  by_contra hb
  have h' : 2^d ≤ 2^(b-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms carry
#print axioms size
#print axioms prior_iff
#print axioms slack
#print axioms prior_unique
#print axioms regroup
#print axioms column_count
#print axioms product_size
#print axioms feasible
#print axioms minimum



/-- The order on the bucket labels is arbitrary. Concatenate their
half-open intervals in that order. Empty buckets require no special case. -/
noncomputable def start (w : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, w i

theorem step (w : ℕ → ℕ) (j : ℕ) :
    start w (j+1) = start w j + w j := Finset.sum_range_succ _ _

theorem monotone (w : ℕ → ℕ) : Monotone (start w) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [step]
  omega

theorem range (w : ℕ → ℕ) {j n x : ℕ} (hj : j < n) (hx : x < w j) :
    start w j + x < start w n := by
  have h := monotone w (show j+1 ≤ n from hj)
  rw [step] at h
  omega

theorem separated (w : ℕ → ℕ) {i j x y : ℕ} (hx : x < w i) (hy : y < w j)
    (he : start w i + x = start w j + y) : i=j ∧ x=y := by
  by_cases a : i<j
  · have := range w a hx
    omega
  by_cases b : j<i
  · have := range w b hy
    omega
  have eq : i=j := by omega
  subst j
  exact ⟨rfl,Nat.add_left_cancel he⟩

theorem cover (w : ℕ → ℕ) (n k : ℕ) (hk : k < start w n) :
    ∃ i x, i<n ∧ x<w i ∧ start w i + x=k := by
  induction n with
  | zero => simp [start] at hk
  | succ n ih =>
    rw [step] at hk
    by_cases h : k < start w n
    · obtain ⟨i,x,hi,hx,he⟩ := ih h
      exact ⟨i,x,by omega,hx,he⟩
    exact ⟨n,k-start w n,by omega,by omega,by omega⟩

theorem block (w : ℕ → ℕ) (n k : ℕ) (hk : k < start w n) :
    ∃! q : ℕ × ℕ, q.1<n ∧ q.2<w q.1 ∧ start w q.1+q.2=k := by
  obtain ⟨i,x,hi,hx,he⟩ := cover w n k hk
  refine ⟨(i,x),⟨hi,hx,he⟩,?_⟩
  rintro ⟨j,y⟩ ⟨_,hy,he'⟩
  obtain ⟨rfl,rfl⟩ := separated w (i:=j) (x:=y) hy hx (he'.trans he.symm)
  rfl

/-- Two child codes in the balanced product tree can be split without
rounding each child's length. The right child is the low digit. -/
theorem split (m n k : ℕ) (hk : k < m*n) :
    ∃! q : ℕ × ℕ, q.1<m ∧ q.2<n ∧ q.1*n+q.2=k := by
  have hn : 0<n := by
    by_contra h
    rw [show n=0 by omega, Nat.mul_zero] at hk
    omega
  refine ⟨(k/n,k%n),⟨(Nat.div_lt_iff_lt_mul hn).mpr hk,Nat.mod_lt _ hn,?_⟩,?_⟩
  · dsimp
    rw [Nat.mul_comm,Nat.div_add_mod]
  · rintro ⟨x,y⟩ ⟨_,hy,he⟩
    change x*n+y=k at he
    rw [← he,Nat.mul_comm x, Nat.mul_add_div hn, Nat.mul_add_mod,
      Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy, Nat.add_zero]

#print axioms step
#print axioms monotone
#print axioms range
#print axioms separated
#print axioms cover
#print axioms block
#print axioms split

end
end HistogramIndex
