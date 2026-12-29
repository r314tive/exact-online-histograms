import Sparse.Decoder

namespace CF6753.Sparse
open Finset
abbrev Bag (P : Type) := List (P × ℕ)

namespace Bag
variable {P : Type} [DecidableEq P]
def coeff (b : Bag P) (i : P) := (b.map (fun x => if x.1 = i then x.2 else 0)).sum
def dot (b : Bag P) (v : P → ℕ) := (b.map (fun x => x.2 * v x.1)).sum
def total (b : Bag P) := (b.map Prod.snd).sum
def times (b : Bag P) (n : ℕ) : Bag P := b.map fun x => (x.1,n*x.2)
def send (b : Bag P) (v : P → Bag P) := b.flatMap (fun x => times (v x.1) x.2)
def fits (b next : Bag P) (scale : P → ℕ) :=
  b.all fun x => decide (coeff b x.1 ≤ coeff next x.1 * scale x.1)

theorem coeff_cons (p i : P) (n : ℕ) (b : Bag P) :
    coeff ((p,n)::b) i = (if p = i then n else 0) + coeff b i := by
  simp [coeff]

theorem coeff_append (a b : Bag P) (i : P) :
    coeff (a++b) i = coeff a i + coeff b i := by simp [coeff]

theorem coeff_times (a : Bag P) (w : ℕ) (i : P) :
    coeff (times a w) i = w * coeff a i := by
  induction a with
  | nil => simp [times,coeff]
  | cons p a h =>
    rcases p with ⟨p,n⟩
    simp only [times,List.map_cons,coeff_cons] at h ⊢
    rw [h, Nat.mul_add]
    split <;> simp

theorem coeff_send (a : Bag P) (f : P → Bag P) (i : P) :
    coeff (send a f) i = dot a (fun p => coeff (f p) i) := by
  induction a with
  | nil => simp [send,coeff,dot]
  | cons p a h =>
    simp only [send,List.flatMap_cons,coeff_append,coeff_times,dot,List.map_cons,List.sum_cons] at h ⊢
    rw [h]

theorem fits_le {a b : Bag P} {v : P → ℕ} (h : fits a b v = true) (i : P) :
    coeff a i ≤ coeff b i * v i := by
  by_cases hm : ∃ n, (i,n) ∈ a
  · obtain ⟨n,hn⟩ := hm
    exact of_decide_eq_true (List.all_eq_true.mp h (i,n) hn)
  · have hz : coeff a i = 0 := by
      unfold coeff
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨⟨j,n⟩,hj,rfl⟩ := List.mem_map.mp hx
      exact if_neg (show j ≠ i by intro e; subst j; exact hm ⟨n,hj⟩)
    rw [hz]
    exact Nat.zero_le _

variable [Fintype P]
theorem dot_eq (a : Bag P) (v : P → ℕ) :
    dot a v = ∑ p, coeff a p * v p := by
  induction a with
  | nil => simp [dot,coeff]
  | cons p a h =>
    rcases p with ⟨p,n⟩
    simp only [coeff_cons,add_mul,sum_add_distrib,ite_mul,zero_mul, sum_ite_eq, mem_univ, if_true]
    exact congrArg (n*v p + ·) h

theorem total_eq (b : Bag P) : total b = ∑ p, coeff b p := by
  simpa [dot,total] using dot_eq b (fun _ => 1)

end Bag
end CF6753.Sparse
