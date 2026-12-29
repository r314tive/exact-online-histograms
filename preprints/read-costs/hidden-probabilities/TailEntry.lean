import TailCost

/-! Two independent directions at entry are in addition to the
discrepancy rows. Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin
noncomputable section
open scoped Classical
variable (J : Window) {N : ℕ} {S T : Type} [Fintype S] [Fintype T]
    {p : Policy A Y S} {q : Policy A Y T}

def arrival (q : Policy A Y T) (i j : A) (v : Word5) : T → ℚ :=
  q.reach (((root++[i,j])++pad)++v)

theorem arrived (i j : A) (v : Word5) (hv : 15+v.length < N)
    (g : T → ℚ) :
    ∑ s ∈ lateSet q N, arrival q i j v s * g s =
      ∑ s, arrival q i j v s * g s := by
  refine sum_subset (subset_univ _) ?_
  intro s _ hs
  have he : arrival q i j v s = 0 := by
    by_contra hb
    exact hs (mem_filter.mpr ⟨mem_univ _,i,j,v,hv,hb⟩)
  rw [he,zero_mul]

theorem arrival_mass (hq : q.legal) (i j : A) (v : Word5) (hv : 15+v.length < N) :
    ∑ s ∈ lateSet q N, arrival q i j v s * 1 = 1 := by
  rw [arrived _ _ _ hv (fun _ => 1)]
  simp only [arrival,mul_one,(Policy.reach_dist hq _).2]

theorem arrival_test (q : Policy A Y T) (i j : A) (v : Word5) (hv : 15+v.length < N)
    (w : Word5) :
    ∑ s ∈ lateSet q N, arrival q i j v s * Space.future q 0 (out 0) w s =
      hook q i j (v++w) := by
  rw [arrived _ _ _ hv]
  simp only [arrival,Space.observe,hook,stopped,List.append_assoc]

theorem hook_value (hp : J.matchesLaw p) (h : SameTo N p q)
    (i j : A) (v : Word5) (hv : 15+v.length < N) :
    hook q i j v = J.responseLaw i j (kernelValue v) := by
  have hl : ((root++[i,j])++(pad++v)).length < N := by
    simp only [List.length_append,show [i,j].length=2 from rfl,show pad.length=8 from rfl,
      show root.length=5 from rfl]
    omega
  rw [hook,stopped,Policy.answer,(h _ hl).1,(h _ hl).2,← Policy.answer]
  exact hp _ _ _

def entries (q : Policy A Y T) (r : Fin 2) : T → ℚ :=
  if r = 0 then arrival q 1 1 [] else arrival q 0 0 []

def tests (q : Policy A Y T) (r : Fin 2) : T → ℚ :=
  if r = 0 then fun _ => 1 else Space.future q 0 (out 0) []

theorem first_two (hp : J.matchesLaw p) (h : SameTo N p q) (hq : q.legal)
    (hn : 16 ≤ N) : Space.Separated (lateSet q N) (entries q) (tests q) := by
  have hl : 15+([] : Word5).length < N := hn
  have ht (i j : A) :
      ∑ s ∈ lateSet q N, arrival q i j [] s * Space.future q 0 (out 0) [] s =
        J.responseLaw i j 0 := by
    rw [arrival_test q i j _ hl, List.append_nil,J.hook_value hp h i j [] hl,
      show kernelValue [] = 0 by decide +kernel]
  have ha : J.responseLaw 1 1 0 = 0 := by
    simp [responseLaw]
  have hb : J.responseLaw 0 0 0 ≠ 0 := by
    simp only [responseLaw,if_true,top,mul_zero,add_zero]
    linarith only [J.hi]
  intro i j hji
  by_cases hi : i = 0
  · have hj : j = 0 := by omega
    simp only [tests,entries,hi,hj,if_true,arrival_mass hq 1 1 [] hl]
    simp
  by_cases hj : j = 0
  · simp only [tests,entries,hj,if_true,if_neg hi,ht,ha]
    exact iff_of_true trivial (Ne.symm hi)
  have he : j = i := by omega
  simp only [tests,entries,if_neg hj,if_neg hi,ht]
  exact iff_of_false hb (not_not.mpr he)

theorem extra_depth (hp : J.matchesLaw p) (h : SameTo N p q) (hq : q.legal)
    (hn : 16 ≤ N) (miss : ¬J.matchesLaw q) :
    N-18+2 ≤ (lateSet q N).card := by
  unfold matchesLaw at miss
  push_neg at miss
  obtain ⟨i,j,w,hw⟩ := miss
  change hook q i j w ≠ _ at hw
  rw [J.affine_law] at hw
  have ht (u : Word5) (hu : u.length ≤ N-16) : 15+u.length < N := by omega
  have hb (u : Word5) (hu : u.length ≤ N-16) :
      hook q i j u = J.responseLaw i j 0 +
        (J.responseLaw i j 1-J.responseLaw i j 0)*kernelValue u :=
    (J.hook_value hp h i j u (ht u hu)).trans (J.affine_law i j _)
  rw [show N-18 = (N-16)-2 by omega]
  apply Anchor.witness_plus _ (arrival q i j) (Space.future q 0 (out 0)) (hook q i j)
    (fun u hu => arrival_test q i j u (ht u hu)) (fun u hu => hb u hu.le)
    ⟨w,hw⟩ _ _ (J.first_two hp h hq hn)
  intro j'
  by_cases hj : j' = 0
  · refine ⟨1,0,[],fun v hv => ?_⟩
    simp only [tests,if_pos hj,zero_mul,add_zero]
    exact arrival_mass hq _ _ _ (ht _ hv)
  refine ⟨J.responseLaw i j 0,J.responseLaw i j 1-J.responseLaw i j 0,[],fun u hu => ?_⟩
  simp only [tests,if_neg hj,arrival_test q i j u (ht _ hu),List.append_nil]
  exact hb _ hu

end
end CF6753.Shadow.Window
