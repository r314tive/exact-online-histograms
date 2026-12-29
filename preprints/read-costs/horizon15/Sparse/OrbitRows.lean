import Sparse.OrbitCheck

/-! Packed equivariance. A lane mask certifies many letter moves with
the same displacement. Its coverage is checked once per permutation.
Equality of the sparse continuation measures is checked on the support
of both sides and therefore remains sound with repeated entries. -/
namespace CF6753.Sparse
open Packed

namespace Shuffle

structure Shift where
  src : ℕ
  dst : ℕ
  mask : ℕ

abbrev Plan := List Shift

def Shift.covers (s : Shift) (i j : ℕ) : Bool :=
  let k := i - s.src
  (s.src + k == i) && (s.dst + k == j) && (lane s.mask k == radix - 1)

def Shift.same (s : Shift) (x y : ℕ) : Bool :=
  ((x >>> (128*s.src)) &&& s.mask) == ((y >>> (128*s.dst)) &&& s.mask)

def valid (ss : Plan) (σ : Equiv.Perm A) : Bool :=
  Numeric.draws.all fun v =>
    let i := Numeric.draws.idxOf v
    let j := Numeric.draws.idxOf (v ∘ σ.symm)
    ss.any fun s => s.covers i j

def matchesWord (ss : Plan) (x y : ℕ) : Bool :=
  (x == 0 && y == 0) || ss.all (fun s => s.same x y)

theorem shift_lane (x d k : ℕ) :
    lane (x >>> (128*d)) k = lane x (d+k) := by
  rw [lane,lane,Nat.shiftRight_eq_div_pow,radix,pow_mul, Nat.div_div_eq_div_mul,
    pow_add]

theorem unmask (x k : ℕ) :
    lane x k &&& (radix - 1) = lane x k := by
  rw [radix, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
  exact Nat.mod_lt _ rp

theorem Shift.transfer {i j x y : ℕ} {s : Shift}
    (c : s.covers i j = true) (h : s.same x y = true) : lane x i = lane y j := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at c
  have e := congrArg (fun w => lane w (i - s.src)) (eq_of_beq h)
  simp only [lane_and,shift_lane,c.1.1,c.1.2,c.2,unmask] at e
  exact e

theorem same_law {ss : Plan} {σ : Equiv.Perm A} {x y : ℕ}
    (hv : valid ss σ = true) (h : matchesWord ss x y = true) (u : Y) :
    atY y (relabelBox 5 σ u) = atY x u := by
  have he : Numeric.val (relabelBox 5 σ u) = Numeric.val u ∘ σ.symm := rfl
  have ht : Numeric.total (Numeric.val u ∘ σ.symm) = Numeric.total (Numeric.val u) := by
    rw [Numeric.total_eq,Numeric.total_eq]
    exact Equiv.sum_comp σ.symm (Numeric.val u)
  rw [atY,atY,he,ht]
  split
  · rename_i hu
    have hc := List.all_eq_true.mp hv _ (Numeric.mem_draws _ hu)
    obtain ⟨s,hs,hc⟩ := List.any_eq_true.mp hc
    simp only [matchesWord,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    rcases h with ⟨rfl,rfl⟩ | h
    · simp
    · exact (Shift.transfer hc (h s hs)).symm
  · rfl

variable {P : Type} [DecidableEq P]

def sameBag (ρ : Equiv.Perm P) (b c : Bag P) : Bool :=
  (b.all (fun x => c.coeff (ρ x.1) == b.coeff x.1)) &&
  (c.all (fun x => c.coeff x.1 == b.coeff (ρ.symm x.1)))

theorem coeff_zero {b : Bag P} {p : P} (h : ¬∃ n, (p,n) ∈ b) : b.coeff p = 0 := by
  unfold Bag.coeff
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨⟨q,v⟩,hq,rfl⟩ := List.mem_map.mp hn
  exact if_neg (show q ≠ p by intro e; subst q; exact h ⟨v,hq⟩)

theorem sameBag_sound {ρ : Equiv.Perm P} {b c : Bag P} (h : sameBag ρ b c = true) (p : P) :
    c.coeff (ρ p) = b.coeff p := by
  simp only [sameBag,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  by_cases hb : ∃ n, (p,n) ∈ b
  · obtain ⟨n,hn⟩ := hb
    exact h.1 _ hn
  by_cases hc : ∃ n, (ρ p,n) ∈ c
  · obtain ⟨n,hn⟩ := hc
    simpa using h.2 _ hn
  rw [coeff_zero hb,coeff_zero hc]

def sameBranch (ss : Plan) (ρ : Equiv.Perm P) (b c : Branch P) : Bool :=
  matchesWord ss b.word c.word && sameBag ρ b.links c.links

def sameRow (σ : Equiv.Perm A) (ρ : Equiv.Perm P) (ss : Plan) (b c : Partial P) : Bool :=
  b.b == c.b && sameBranch ss ρ b.sk c.sk &&
  Numeric.axes.all (fun a => sameBranch ss ρ (b.rd a) (c.rd (σ a)))

end Shuffle

namespace Frame
open Shuffle
variable {G P R : Type} [Group G] [DecidableEq P]
  (f : Frame G P) (t : Table P R)

def rowCheck (v : G) (ss : Plan) (p : P) :=
  sameRow (f.letter v) (f.priv v) ss (t.source p) (t.source (f.priv v p))

theorem rowCheck_sound {v : G} {ss : Plan} (hs : valid ss (f.letter v) = true)
    (h : ∀ p, f.rowCheck t v ss p = true) : f.single t v := by
  intro p
  have hp := h p
  simp only [rowCheck,sameRow,sameBranch,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨hb,hsk,hgs⟩,hr⟩ := hp
  refine ⟨congrArg Nat.cast hb.symm,fun y => ?_,fun a y => ?_,fun q => ?_,fun a q => ?_⟩
  · exact congrArg Nat.cast (same_law hs hsk y)
  · exact congrArg Nat.cast (same_law hs (hr a (Numeric.mem_axes _)).1 y)
  · exact congrArg Nat.cast (sameBag_sound hgs q)
  · exact congrArg Nat.cast (sameBag_sound (hr a (Numeric.mem_axes _)).2 q)

end Frame
end CF6753.Sparse
