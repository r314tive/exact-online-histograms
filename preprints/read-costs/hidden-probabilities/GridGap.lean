import TailBound

/-! A logarithmic state lower bound for approaching an excluded endpoint.
All tests are stopped words of length 2n+19 for a policy with n states.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow
open Finset PrivateCoin ObservedSplit
noncomputable section

def value : List Bool → ℚ
  | [] => 0
  | false::u => value u / 2
  | true::u => 1 - value u / 2

theorem unit_value (u : List Bool) : 0 ≤ value u ∧ value u ≤ 1 := by
  induction u with
  | nil => rw [value]; exact ⟨le_rfl, zero_le_one⟩
  | cons b u ih => cases b <;> rw [value] <;> constructor <;> linarith [ih.1,ih.2]

def digit (u : List Bool) : Bool := u.headD false
def dist2 (u v : List Bool) := (value u - value v)^2
def cross (u v : List Bool) :=
  if digit u = digit v then (0 : ℚ) else (1-value u.tail)*(1-value v.tail)

theorem reflect_pair (u v : List Bool) :
    dist2 u v = cross u v + dist2 u.tail v.tail / 4 := by
  rcases u with _|⟨(_|_),u⟩ <;> rcases v with _|⟨(_|_),v⟩ <;>
    simp [dist2,cross,digit,List.headD,value] <;> ring

def cutoff : ℕ → List Bool → List Bool → ℚ
  | 0, u, v => 1 + dist2 u v
  | k+1, u, v => cross u v + cutoff k u.tail v.tail / 4

theorem exact_remainder (k : ℕ) (u v : List Bool) :
    cutoff k u v = (1:ℚ)/4^k + dist2 u v := by
  induction k generalizing u v with
  | zero => simp [cutoff]
  | succ k ih =>
    rw [cutoff,ih,reflect_pair u v,pow_succ]
    ring

theorem grid (n i : ℕ) (hi : i ≤ 2^n) :
    ∃ u : List Bool, u.length = n+1 ∧ value u * 2^n = (i:ℚ) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero] at hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl|rfl
    · exact ⟨[false],rfl,by decide +kernel⟩
    exact ⟨[true],rfl,by decide +kernel⟩
  | succ n ih =>
    by_cases h : i ≤ 2^n
    · obtain ⟨u,hl,he⟩ := ih i h
      refine ⟨false::u,by rw [List.length_cons,hl],?_⟩
      rw [value,pow_succ,← he]
      ring
    obtain ⟨u,hl,he⟩ := ih (2^(n+1)-i) (by rw [pow_succ] at hi ⊢; omega)
    rw [Nat.cast_sub hi,Nat.cast_pow,Nat.cast_ofNat,pow_succ] at he
    refine ⟨true::u,by rw [List.length_cons,hl],?_⟩
    rw [value,pow_succ]
    linarith only [he]

def scale (n : ℕ) := (1:ℚ) / 2^n
theorem scale_bounds (n : ℕ) : 0 < scale n ∧ scale n ≤ 1 :=
  ⟨div_pos zero_lt_one (pow_pos (by decide) _),
    (div_le_iff₀ (pow_pos (by decide : (0:ℚ)<2) n)).mpr
      (by rw [one_mul]; exact one_le_pow₀ (by decide))⟩

theorem apart {n : ℕ} {u v : List Bool} {i j : ℕ}
    (hi : value u * 2^n = (i : ℚ)) (hj : value v * 2^n = (j : ℚ))
    (hne : i ≠ j) : (scale n)^2 ≤ dist2 u v := by
  have lower {r s : ℕ} {x y : ℚ} (a : x * 2^n = (r : ℚ)) (b : y * 2^n = (s : ℚ))
      (h : r < s) : scale n ≤ y-x := by
    refine (div_le_iff₀ (pow_pos (by decide : (0:ℚ)<2) n)).mpr ?_
    have he : (r:ℚ)+1 ≤ (s:ℚ) := by exact_mod_cast h
    rw [sub_mul,a,b]
    linarith only [he]
  have hs := (scale_bounds n).1.le
  unfold dist2
  rcases lt_or_gt_of_ne hne with h|h
  · rw [← neg_sq (value u - value v),neg_sub]
    exact pow_le_pow_left₀ hs (lower hi hj h) _
  exact pow_le_pow_left₀ hs (lower hj hi h) _

def writeBits (u : List Bool) : Word5 := u.map (fun b => if b then 1 else 0)
def leftWord (u : List Bool) : Word5 := List.replicate 8 0 ++ writeBits u ++ [2]

theorem length_test {u v : List Bool} {n : ℕ} (hu : u.length = n+1)
    (hv : v.length = n+1) (a : A) :
    (((zeroPair++leftWord u)++writeBits v)++[a]).length = 2*n+19 := by
  simp [zeroPair,root,leftWord,writeBits,hu,hv]
  omega

variable {S : Type} [Fintype S] {p : Policy A Y S}

def ReadsGrid (p : Policy A Y S) (a : A) (y : Y) (b c : ℚ) (u v : List Bool) : Prop :=
  p.answer ((onePair++leftWord u)++writeBits v) a y = 0 ∧
  1-p.answer ((zeroPair++leftWord u)++writeBits v) a y = b+c*dist2 u v

/-- Only one input length and one output cell are used. -/
theorem grid_gap {a : A} {y : Y} {b c : ℚ} (hp : p.legal)
    (hc : 0 < c) (hu : c ≤ 1) (n : ℕ) (hn : Fintype.card S ≤ n)
    (sig : ∀ u v : List Bool, u.length = n+1 → v.length = n+1 → ReadsGrid p a y b c u v) :
    hidden p < b-(c*(scale n)^2/2)^2 := by
  let I := Fin (2^n+1)
  have pick (i : I) := grid n i.val (Nat.le_of_lt_succ i.isLt)
  let bits (i : I) := Classical.choose (pick i)
  have cert (i : I) : (bits i).length = n+1 ∧ value (bits i)*2^n = (i.val:ℚ) :=
    Classical.choose_spec (pick i)
  have obs (i j : I) := sig (bits i) (bits j) (cert i).1 (cert j).1
  have big : 2^Fintype.card S < Fintype.card I := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) hn)
  have ht : 0 < c*(scale n)^2/2 := div_pos
    (mul_pos hc (pow_pos (scale_bounds n).1 _)) (by decide)
  have ht' : c*(scale n)^2/2 ≤ 1 := by
    have hh := mul_le_one₀ hu (sq_nonneg (scale n))
      (pow_le_one₀ (scale_bounds n).1.le (scale_bounds n).2 (n := 2))
    linarith only [hh]
  refine observed_gap (r := 0) hp a y (fun i => leftWord (bits i))
    (fun j => writeBits (bits j)) big ht ht' (fun i j => (obs i j).1) ?_ ?_
  · intro i
    rw [(obs i i).2]
    simp [dist2]
  · intro i j h
    rw [(obs i j).2]
    have hm := apart (cert i).2 (cert j).2 (fun he => h (Fin.ext he))
    linarith only [mul_le_mul_of_nonneg_left hm hc.le]

theorem class_grid_gap {a : A} {y : Y} {b c : ℚ} (hc : 0 < c) (hu : c ≤ 1)
    (sig : ∀ u v, ReadsGrid p a y b c u v) {x : ℚ} (hx : possible p x) : x < b := by
  obtain ⟨T,ft,q,hq,hs,rfl⟩ := hx
  letI := ft
  have hr (w : Word5) : q.answer w a y = p.answer w a y := by
    rw [Policy.answer,Policy.answer,(hs w).1,(hs w).2]
  have h := grid_gap (a := a) (y := y) (b := b) hq hc hu (Fintype.card T) le_rfl (by
    intro u v _ _
    rw [ReadsGrid,hr,hr]
    exact sig u v)
  exact lt_of_lt_of_le h (sub_le_self _ (sq_nonneg _))

end
end CF6753.Shadow
