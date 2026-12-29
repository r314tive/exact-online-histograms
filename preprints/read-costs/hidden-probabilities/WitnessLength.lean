import Anchors
import Bounds.Separation

/-!
Length of a shortest discrepancy. The reference series need not
have a small stochastic realization. Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Shadow.Anchor
open Finset PrivateCoin
noncomputable section
open scoped Classical
variable {S : Type}

theorem eval_lin (m : List (ℚ × Word5)) (f : Word5 → S → ℚ) (g : S → ℚ)
    (u : Finset S) :
    ∑ s ∈ u, eval (fun v => f v s) m * g s =
      eval (fun v => ∑ s ∈ u, f v s * g s) m := by
  induction m with
  | nil => simp [eval]
  | cons p m ih =>
    obtain ⟨a,v⟩ := p
    simp only [eval,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ih]

theorem eval_congr {f g : Word5 → ℚ} (h : ∀ v, v.length ≤ 2 → f v = g v)
    {m : List (ℚ × Word5)} (hs : short m) : eval f m = eval g m := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    obtain ⟨a,v⟩ := p
    simp only [short,List.forall_mem_cons] at hs
    rw [eval,eval,h v hs.1,ih hs.2]

theorem shortest {P : Word5 → Prop} (hp : ∃ w, ¬ P w) :
    ∃ w, ¬ P w ∧ ∀ u, u.length < w.length → P u := by
  have hn : ∃ n : ℕ, ∃ w, w.length = n ∧ ¬ P w := by
    obtain ⟨w,hw⟩ := hp
    exact ⟨_,w,rfl,hw⟩
  obtain ⟨w,he,hw⟩ := Nat.find_spec hn
  refine ⟨w,hw,fun u hu => ?_⟩
  by_contra hb
  exact Nat.find_min hn (m := u.length) (hu.trans_eq he) ⟨u,rfl,hb⟩

def stack {T : Type} {n k : ℕ} (a : Fin n → T) (b : Fin k → T)
    (i : Fin (n+k)) : T :=
  if h : i.val < n then a ⟨i.val,h⟩ else b ⟨i.val-n,by omega⟩

theorem joined {n k : ℕ} (U : Finset S) (x g : Fin n → S → ℚ) (y f : Fin k → S → ℚ)
    (he : Space.Separated U y f)
    (hc : ∀ i j, (∑ s ∈ U, x j s * f i s) = 0)
    (hg : Space.Separated U x g) : n+k ≤ U.card := by
  apply Space.triangular U (stack x y) (stack g f)
  intro i j hji
  by_cases hi : i.val < n
  · have hj : j.val < n := by omega
    simp only [stack,dif_pos hi,dif_pos hj]
    rw [hg _ _ (show j.val ≤ i.val from hji)]
    simp only [ne_eq,Fin.ext_iff]
  by_cases hj : j.val < n
  · simp only [stack,dif_pos hj,dif_neg hi,hc]
    exact iff_of_true trivial (by omega)
  simp only [stack,dif_neg hi,dif_neg hj]
  rw [he _ _ (show j.val-n ≤ i.val-n from Nat.sub_le_sub_right hji n)]
  simp only [ne_eq,Fin.ext_iff]
  omega

/-- Prefixes of lengths 3 to B can be separated if there is a first
discrepancy later than or at B, and each reach vector up to B lives in U. -/
theorem witness_plus {k : ℕ} (U : Finset S) (μ : Word5 → S → ℚ) (test : Word5 → S → ℚ)
    (F : Word5 → ℚ) {c d : ℚ} {B : ℕ}
    (read : ∀ v, v.length ≤ B → ∀ w, (∑ s ∈ U, μ v s * test w s) = F (v++w))
    (ok : ∀ w, w.length < B → F w = c+d*kernelValue w)
    (bad : ∃ w, F w ≠ c+d*kernelValue w)
    (y f : Fin k → S → ℚ) (he : Space.Separated U y f)
    (align : ∀ i, ∃ (a b : ℚ) (r : Word5), ∀ u : Word5, u.length ≤ B →
      (∑ s ∈ U, μ u s * f i s) = a+b*kernelValue (u++r)) : B-2+k ≤ U.card := by
  obtain ⟨w,hne,hmin⟩ := shortest (P := fun w => F w = c+d*kernelValue w) bad
  have hb : B ≤ w.length := le_of_not_gt (fun h => hne (ok _ h))
  let t (j : Fin (B-2)) := j.val+3
  have ht (j : Fin (B-2)) : 3 ≤ t j ∧ t j ≤ B := by unfold t; omega
  let v (j) := w.take (t j)
  let r (i) := w.drop (t i)
  have hv (j) : (v j).length = t j :=
    (List.length_take).trans (min_eq_left ((ht j).2.trans hb))
  have hr (i) : (r i).length = w.length - t i := List.length_drop
  have ha (j) := representation (v j)
  let m j := (ha j).choose
  let row (j) (s : S) := μ (v j) s - eval (fun u => μ u s) (m j)
  apply joined U row (fun i => test (r i)) y f he
  · intro i j
    obtain ⟨a,b,z,hz⟩ := align i
    have hm := (ha j).choose_spec
    have hh : 2 ≤ B := by have := ht j; omega
    have hs : eval (fun u => ∑ s ∈ U, μ u s * f i s) (m j) =
        a+b*kernelValue (v j++z) :=
      (eval_congr (fun u h => hz u (h.trans hh)) hm.1).trans (hm.2 a b z)
    simp only [row,sub_mul,sum_sub_distrib,eval_lin _ μ (f i) U,
      hz _ ((hv j).le.trans (ht j).2),hs,sub_self]
  intro i j hji
  have hm := (ha j).choose_spec
  have good (u : Word5) (hu : u.length ≤ 2) :
      ∑ s ∈ U, μ u s * test (r i) s = c+d*kernelValue (u++r i) := by
    rw [read _ (hu.trans (by have := ht i; omega))]
    apply hmin
    rw [List.length_append,hr]
    have := ht i
    omega
  have hsub : eval (fun u => ∑ s ∈ U, μ u s * test (r i) s) (m j) =
      c+d*kernelValue (v j++r i) := (eval_congr good hm.1).trans (hm.2 c d (r i))
  simp only [row,sub_mul,sum_sub_distrib,eval_lin _ μ (test (r i)) U,
    read _ ((hv j).le.trans (ht j).2),hsub,sub_eq_zero]
  by_cases hh : j = i
  · subst j
    rw [show v i++r i = w from List.take_append_drop _ _]
    exact iff_of_false hne (by simp)
  have hlt : j.val < i.val := Fin.lt_def.mp (lt_of_le_of_ne hji hh)
  refine iff_of_true (hmin _ ?_) hh
  rw [List.length_append,hv,hr]
  have hi := ht i
  unfold t at *
  omega

theorem witness (U : Finset S) (μ : Word5 → S → ℚ) (test : Word5 → S → ℚ)
    (F : Word5 → ℚ) {c d : ℚ} {B : ℕ}
    (read : ∀ v, v.length ≤ B → ∀ w, (∑ s ∈ U, μ v s * test w s) = F (v++w))
    (ok : ∀ w, w.length < B → F w = c+d*kernelValue w)
    (bad : ∃ w, F w ≠ c+d*kernelValue w) : B-2 ≤ U.card :=
  witness_plus (k := 0) U μ test F read ok bad Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

end
end CF6753.Shadow.Anchor
