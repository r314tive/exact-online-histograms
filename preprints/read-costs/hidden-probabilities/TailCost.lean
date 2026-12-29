import WitnessLength

/-!
Sharp dependence on the depth in a single branch. Keep the union
of states reached after entry separate. Ilmar Yunusov, 2026. MIT.
-/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical
variable (J : Window) {N : ℕ} {S T : Type} [Fintype S] [Fintype T]
    {p : Policy A Y S} {q : Policy A Y T}

/-- States reachable at some tested late prefix of the specified form. -/
def lateSet (q : Policy A Y T) (N : ℕ) : Finset T :=
  univ.filter fun s => ∃ (i j : A) (v : Word5), 15+v.length < N ∧
    q.reach (((root++[i,j])++pad)++v) s ≠ 0

def hook (q : Policy A Y T) (i j : A) (w : Word5) : ℚ :=
  stopped q (pad++w) 0 (out 0) i j

theorem affine_law (i j : A) (x : ℚ) :
    J.responseLaw i j x = J.responseLaw i j 0 +
      (J.responseLaw i j 1-J.responseLaw i j 0)*x := by
  unfold responseLaw top bottom
  split_ifs <;> ring

theorem depth_cost (hp : J.matchesLaw p) (h : SameTo N p q)
    (miss : ¬J.matchesLaw q) : N-18 ≤ (lateSet q N).card := by
  by_cases hn : N ≤ 18
  · omega
  unfold matchesLaw at miss
  push_neg at miss
  obtain ⟨i,j,w,hw⟩ := miss
  let v : Word5 := ((root++[i,j])++pad)
  have he (r : Policy A Y T) (u) : r.answer (v++u) 0 (out 0) = hook r i j u := by
    simp only [hook,stopped,v,List.append_assoc]
  have hl (u : Word5) (hu : u.length ≤ N-16) : (v++u).length < N := by
    rw [List.length_append,show v.length=15 by rfl]
    omega
  have ht (u : Word5) (hu : u.length ≤ N-16) :
      hook q i j u = J.responseLaw i j (kernelValue u) := by
    rw [← he,Policy.answer,(h _ (hl _ hu)).1,(h _ (hl _ hu)).2,← Policy.answer]
    simpa only [v,List.append_assoc,stopped] using hp i j u
  change hook q i j w ≠ _ at hw
  rw [J.affine_law] at hw
  rw [show N-18 = (N-16)-2 by omega]
  apply Anchor.witness _ (fun u => q.reach (v++u)) (Space.future q 0 (out 0))
    (hook q i j) _ _ ⟨w,hw⟩
  · intro u hu t
    have hz (s) (hs : s ∉ lateSet q N) : q.reach (v++u) s = 0 := by
      by_contra hb
      exact hs (mem_filter.mpr ⟨mem_univ _,i,j,u,by omega,hb⟩)
    rw [sum_subset (subset_univ (lateSet q N)) (fun s _ hs => by simp only [hz s hs,zero_mul]),
      Space.observe,List.append_assoc,he]
  intro u hu
  rw [ht u hu.le,J.affine_law]

theorem finite_forces (hp : J.matchesLaw p) (h : SameTo N p q)
    (hn : (lateSet q N).card + 19 ≤ N) : J.matchesLaw q := by
  by_contra hb
  have := J.depth_cost hp h hb
  omega

theorem finite_endpoint (hp : J.matchesLaw p) (h : SameTo N p q)
    (hq : Optimal q 15) (miss : ¬J.inside (hidden q)) :
    N-18 ≤ (lateSet q N).card :=
  J.depth_cost hp h (fun he => miss (J.necessary he hq))

theorem strengthening (hp : J.matchesLaw p) (h : SameTo N p q)
    (hq : Optimal q 15) (hn : (lateSet q N).card + 19 ≤ N) :
    (J.upperOpen = true →
      hidden q < J.h - (1/21*(scale (Fintype.card T))^2/2)^2) ∧
    (J.lowerOpen = true →
      J.l + 2*(1/21*(scale (2*Fintype.card T))^2/4)^2 < hidden q) :=
  J.quantitative (J.finite_forces hp h hn) hq

end
end CF6753.Shadow.Window
