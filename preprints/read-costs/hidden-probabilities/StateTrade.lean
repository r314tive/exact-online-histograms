import FullSpectrum

/-!
One tradeoff between observational depth, tolerance and state count.
All inequalities here are explicit and use only rational arithmetic.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical
variable (J : Window) {k N : ℕ} {S T : Type} [Fintype S] [Fintype T]
    {p : Policy A Y S} {q : Policy A Y T}

/-- Only one terminal answer is used for the lower bound. -/
theorem finite_test (hp : J.matchesLaw p) (h : SameTo N p q)
    (hk : 2*k+19 ≤ N) (u v : List Bool) (hu : u.length = k+1) (hv : v.length = k+1) :
    ReadsGrid q 0 (out 0) J.h (slope J.upperOpen) u v ∧
    TestsFloor q 0 (out 0) J.l (slope J.lowerOpen) u v := by
  have he (i j : A) : stopped q (leftWord u++writeBits v) 0 (out 0) i j =
      stopped p (leftWord u++writeBits v) 0 (out 0) i j := by
    have hl : ((root++[i,j])++(leftWord u++writeBits v)).length < N := by
      simp only [root,List.length_append,leftWord,writeBits,List.length_map,List.length_cons,
        List.length_nil,List.length_replicate,hu,hv]
      omega
    rw [stopped,stopped,Policy.answer,Policy.answer,(h _ hl).1,(h _ hl).2]
  have ha (r : Policy A Y T) (i : A) :
      r.answer (((root++[i,i])++leftWord u)++writeBits v) 0 (out 0) =
        stopped r (leftWord u++writeBits v) 0 (out 0) i i := by
    rw [stopped,List.append_assoc _ (leftWord u)]
  obtain ⟨hb,hf⟩ := J.grid_law hp u v
  constructor
  · rw [ReadsGrid,zeroPair,onePair,ha,ha,he,he,stopped,stopped,
      ← List.append_assoc _ (leftWord u),← List.append_assoc _ (leftWord u)]
    exact hb
  rw [TestsFloor,readFloor,he,he,he,he]
  exact hf

theorem finite_upper_gap (hp : J.matchesLaw p) (hq : q.legal) (hs : SameTo N p q)
    (hu : J.upperOpen = true) (hn : 2*Fintype.card T+19 ≤ N) :
    hidden q < J.h - (1/21*(scale (Fintype.card T))^2/2)^2 := by
  apply grid_gap (a := 0) (y := out 0) hq (by decide +kernel) (by decide +kernel) _ le_rfl
  intro u v h0 h1
  have he := (J.finite_test hp hs hn u v h0 h1).1
  rw [hu] at he
  exact he

theorem finite_lower_gap (hp : J.matchesLaw p) (hq : Optimal q 15) (hs : SameTo N p q)
    (hl : J.lowerOpen = true) (hn : 4*Fintype.card T+19 ≤ N) :
    J.l + 2*(1/21*(scale (2*Fintype.card T))^2/4)^2 < hidden q := by
  apply lower_grid_gap (by decide) (a := 0) (y := out 0) hq (by decide +kernel)
    (by decide +kernel) _ le_rfl
  intro u v h0 h1
  have he := (J.finite_test (k := 2*Fintype.card T) hp hs (by omega) u v h0 h1).2
  rw [hl] at he
  exact he

theorem finite_size (hp : J.AllDepths p) (hq : Optimal q 15) (hs : SameTo N p q) :
    (J.upperOpen = true → hidden q = J.h → N < 2*Fintype.card T+19) ∧
    (J.lowerOpen = true → hidden q = J.l → N < 4*Fintype.card T+19) := by
  constructor
  · intro hu he
    by_contra hn
    have hh := J.finite_upper_gap hp.1.2.1 hq.1 hs hu (le_of_not_gt hn)
    exact (lt_irrefl _) ((hh.trans_le (sub_le_self _ (sq_nonneg _))).trans_eq he.symm)
  intro hl he
  by_contra hn
  have hh := J.finite_lower_gap hp.1.2.1 hq hs hl (le_of_not_gt hn)
  exact (lt_irrefl _) ((lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (by decide) (sq_nonneg _))) hh).trans_eq he)

/-- The finite and all-length upper bounds have a common linear slope
in the depth or the number of geometric cutoff levels. -/
theorem joint_upper (h : J.AllDepths p) :
    ∃ B : ℕ, ∀ n : ℕ, ∀ x : ℚ, J.closure x →
      ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T), letI := ft
        Optimal q 15 ∧ SameTo n p q ∧ (J.Fits x n → Same p q) ∧ hidden q = x ∧
          Fintype.card T ≤ B+756*n := by
  obtain ⟨b,hb⟩ := h.1.2.2.2
  obtain ⟨c,hc⟩ := h.2.2
  refine ⟨max b c,?_⟩
  intro n x hx
  by_cases ha : J.Fits x n
  · obtain ⟨T,ft,q,hq,hs,hh,hl⟩ := hb n x ha
    letI := ft
    exact ⟨T,ft,q,hq,fun w _ => hs w,fun _ => hs,hh,by omega⟩
  obtain ⟨T,ft,q,hq,hs,hh,hl⟩ := hc n x hx
  letI := ft
  exact ⟨T,ft,q,hq,hs,fun h => (ha h).elim,hh,by omega⟩


/-- For a closed endpoint in the finite-depth projection one may
choose the cheaper of the finite and infinite approximation bounds. -/
theorem cheaper (h : J.AllDepths p) :
    ∃ B : ℕ, ∀ N k : ℕ, ∀ x : ℚ, J.closure x → (N ≤ k ∨ J.Fits x k) →
      ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T), letI := ft
        Optimal q 15 ∧ SameTo N p q ∧ (k < N → Same p q) ∧ hidden q = x ∧
          Fintype.card T ≤ B+756*min N k := by
  obtain ⟨B,hb⟩ := J.joint_upper h
  refine ⟨B,?_⟩
  intro N k x hx hk
  obtain ⟨T,ft,q,hq,hs,hh,hl,hc⟩ := hb (min N k) x hx
  letI := ft
  have he (hn : k < N) : Same p q :=
    hh (by rw [min_eq_right hn.le]; exact hk.resolve_left (not_le.mpr hn))
  refine ⟨T,ft,q,hq,?_,he,hl,hc⟩
  rcases le_or_gt N k with ht|ht
  · rwa [min_eq_left ht] at hs
  exact fun w _ => he ht w

theorem finite_or_separated (hp : J.AllDepths p) (hq : Optimal q 15) (hs : SameTo N p q) :
    (J.upperOpen = true → N < 2*Fintype.card T+19 ∨
      hidden q < J.h - (1/21*(scale (Fintype.card T))^2/2)^2) ∧
    (J.lowerOpen = true → N < 4*Fintype.card T+19 ∨
      J.l + 2*(1/21*(scale (2*Fintype.card T))^2/4)^2 < hidden q) := by
  exact ⟨fun ho => or_iff_not_imp_left.mpr fun hn => J.finite_upper_gap hp.1.2.1
    hq.1 hs ho (le_of_not_gt hn),fun ho => or_iff_not_imp_left.mpr fun hn =>
      J.finite_lower_gap hp.1.2.1 hq hs ho (le_of_not_gt hn)⟩

end
end CF6753.Shadow.Window
