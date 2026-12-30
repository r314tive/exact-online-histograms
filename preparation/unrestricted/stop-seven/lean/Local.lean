import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
After the four-cycle reduction. F0 denotes D(13D-112)/(D-4).
All dimensions refer to the separated projection. The model-to-row identities
are hypotheses. The last two tests include the endpoint with local rank five.
-/
namespace PlateauCost.Local
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]


theorem threshold (T r : F)
    (defn : 208*T=1175+r) (rad : r*r=916369) :
    104*T*T-1175*T+1116=0 := by
  linarith [congrArg (fun z => z*z) (show 208*T-1175=r by linarith)]

theorem above (D T F0 : F)
    (t : 41 < 4*T) (par : 104*T*T-1175*T+1116=0)
    (val : F0*(D-4)=D*(13*D-112)) (here : T ≤ D) :
    279 ≤ 8*F0 ∧ (8*F0=279 → D=T) := by
  have hp : 0 < 104*(D+T)-1175 := by linarith
  have fact : (8*F0-279)*(D-4)=(D-T)*(104*(D+T)-1175) := by
    linarith
  constructor
  · by_contra! h
    linarith [mul_nonneg (sub_nonneg.mpr here) hp.le,
      mul_neg_of_neg_of_pos (show 8*F0-279 < 0 by linarith)
        (show 0 < D-4 by linarith)]
  · intro h
    by_contra bad
    linarith [congrArg (fun z => z*(D-4)) h,
      mul_pos (show 0 < D-T by rcases lt_or_eq_of_le here with a|a <;> first | linarith | exact (bad a.symm).elim) hp]

theorem third (D dt δ τ B η z u a t j k : F)
    (hD : 0 ≤ D) (charge : 2*z ≥ 2+2*δ-2*η-B)
    (last : B ≤ 2*η-2*δ) (contact : u ≥ z-2*τ)
    (spare : 0 ≤ a+j+k)
    (events : 4*dt ≥ D*(3+2*η+a+u+j+k))
    (decomp : 2*dt=D*(2+δ-τ)+2*t) : 0 ≤ t := by
  linarith [mul_le_mul_of_nonneg_left
    (show 4+2*δ-2*τ ≤ 3+2*η+a+u+j+k by linarith) hD]

theorem pay (m x v n z w y S V R Q d : F)
    (rates : n+z=1+v) (adjust : y=w-1-z)
    (mass : S ≥ m*(n+w-y)+x*(n+z)+2*(m-x)-9-Q)
    (skip : (1+v)*x ≤ 12-d-Q)
    (part : V ≥ S+R) :
    d+4*m-21+(m+2*x)*v+R ≤ V := by
  linarith [congrArg (fun a => m*a) (show n+w-y=2+v by linarith),
    congrArg (fun a => x*a) rates]

theorem change (D m x v τ : F)
    (hD : 41 ≤ 4*D) (ht : 0 ≤ τ) (hx : 0 ≤ x)
    (cap : 2*x ≤ 7*(1+τ)) (size : m=D*(1+τ))
    (rate : -τ ≤ 2*v*(1+τ)) : -(D+7)*τ ≤ 2*(m+2*x)*v := by
  rw [size]
  rcases le_or_gt 0 v with hv|hv
  · have hm : 0 ≤ D*(1+τ)+2*x := by
      linarith [mul_nonneg (show 0 ≤ D by linarith) (show 0 ≤ 1+τ by linarith)]
    linarith [mul_nonneg hm hv, mul_nonneg (show 0 ≤ D+7 by linarith) ht]
  · linarith [mul_le_mul_of_nonneg_left rate (show 0 ≤ D+7 by linarith),
      mul_le_mul_of_nonpos_right cap hv.le]

theorem price (D F0 Dsum w t ξ A τ δ m ν cost : F)
    (hD : 41 ≤ 4*D) (ht : 0 ≤ τ) (ha : 0 ≤ A)
    (old : F0+2*D*A ≤ Dsum) (root : 2*w=D*(2-δ))
    (fixed : 2*t=D*(2+δ-τ)+2*ξ) (size : m=D*(1+τ))
    (corr : -(D+7)*τ ≤ 2*ν)
    (top : Dsum+2*w+2*t+4*m-97-8*τ-5*A+ν ≤ cost) :
    F0+8*D-97+2*ξ ≤ cost := by
  linarith [mul_le_mul_of_nonneg_right hD ht, mul_le_mul_of_nonneg_right hD ha]

theorem roots (D F0 ξ t j k : F)
    (hD : 41 < 4*D) (hf : 279 ≤ 8*F0) (hx : 0 ≤ ξ)
    (weighted : F0+8*D-97+2*ξ ≤ 2*t+j+k)
    (upper : j+k ≤ 11) (lower : F0-25 ≤ j+k)
    (one : 8*j ≤ 47) (two : 8*k ≤ 47) :
    71 < 16*t ∧ 4 ≤ j ∧ 4 ≤ k ∧ 8 < j+k ∧
    (j=4 → 8*F0=279 ∧ 8*k=47) ∧ (k=4 → 8*F0=279 ∧ 8*j=47) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · intro eq
    constructor <;> linarith
  · intro eq
    constructor <;> linarith

theorem plateau (D ξ t j k : F)
    (h : 8*D-61+2*ξ ≤ 2*t+j+k) (pair : j+k=11)
    (a : j+t ≤ 11) (b : k+t ≤ 11) :
    4*D-36+ξ ≤ t ∧ t ≤ j ∧ t ≤ k ∧ 2*ξ ≤ 83-8*D ∧
    j ≤ 47-4*D-ξ ∧ k ≤ 47-4*D-ξ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem offAxis (p a b c e : F)
    (cost : p+2 ≤ a+b) (lower : 4 ≤ p)
    (ca : 3*a+9*c ≤ 9) (cb : 3*b+9*e ≤ 9)
    (positive : 0 ≤ c ∧ 0 ≤ e)
    (boundary : p=4 → 0 < c) : False := by
  rcases positive with ⟨hc,he⟩
  have eq : p=4 := by linarith
  linarith [boundary eq]

theorem full (k a n p b u : ℕ)
    (one : 2 ≤ p) (inside : p ≤ u) (containsN : n ≤ u)
    (count : 5+u+b ≤ k+n) (many : 2 ≤ n → 1 ≤ b)
    (upper : k+a=9) (external : 3 ≤ a) : k=6 ∧ a=3 := by omega

theorem excluded (k n p u c : ℕ)
    (all : p=2) (union : u+c=n+p) (both : 5+u+c ≤ k+n)
    (cap : k ≤ 6) : False := by omega

theorem sharp (k a n p b u : ℕ)
    (someP : 1 ≤ p) (inside : p ≤ u) (containsN : n ≤ u)
    (count : 5+u+b ≤ k+n) (many : 2 ≤ n → 1 ≤ b)
    (upper : k+a=9) (low : k ≤ 5) : k=5 ∧ a=4 ∧ n=1 ∧ p=1 ∧ u=1 := by omega
#print axioms threshold
#print axioms above
#print axioms third
#print axioms pay
#print axioms change
#print axioms price
#print axioms roots
#print axioms plateau
#print axioms offAxis
#print axioms full
#print axioms excluded
#print axioms sharp
end PlateauCost.Local
