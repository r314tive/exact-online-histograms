import Spectrum
import FinitePhase

/-! No finite observational depth sees an excluded endpoint,
even if it sees all input words up to that depth.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow.Window
open Finset PrivateCoin ObservedSplit Stitch
noncomputable section
open scoped Classical

variable (J : Window) {k N : ℕ} {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
  {p : Policy A Y S} {r : Policy A Y T} {r' : Policy A Y U} {x : ℚ}

def bounded (N : ℕ) (a : J.closure x) : Output (Phase N) where
  start := Phase.start N
  next := Phase.advance
  prob s l w := J.rate x l (Phase.restricted s w)
  range s l := by
    simpa only [sub_zero] using J.rate_bound a (d := 0) le_rfl
      (by rw [mul_zero]; exact sub_nonneg.mpr a.1)
      (by rw [mul_zero]; exact sub_nonneg.mpr a.2) l (Phase.restricted_bound s)
  progress s l i u := by
    have h := Phase.limited_derivative s i u
    have he (r : ℚ) : J.rate x l r =
        J.rate x l 0 + (J.rate x l 1-J.rate x l 0)*r := by
      simpa only [sub_zero] using J.affine_rate x 0 l r
    rw [he (Phase.restricted s (i::u)),← h,← Draw.avg_linear]
    exact congrArg (Phase.advance s i).avg (funext fun t => he _)

theorem bounded_signal (N : ℕ) (a : J.closure x) (i j : A) (w : Word5) (hw : w.length ≤ N) :
    (J.bounded N a).signal x i j w = J.responseLaw i j (kernelValue w) := by
  simp only [Output.signal,bounded,Phase.generate_finite _ _ hw]
  exact J.mean a _ _ _

def SameTo (N : ℕ) (p : Policy A Y S) (q : Policy A Y T) : Prop :=
  ∀ u : Word5, u.length < N →
    (∀ y, q.skip u y = p.skip u y) ∧ ∀ i y, q.read u i y = p.read u i y

theorem short_same (hp : Optimal p 15) (hr : Optimal r 15) (hn : N ≤ 15) : SameTo N p r := by
  intro u hu
  have ht := hu.trans_le hn
  obtain ⟨hs,hd⟩ := pointwise hp.1 hp.2.1 hp.2.2 _ ht
  obtain ⟨hs',hd'⟩ := pointwise hr.1 hr.2.1 hr.2.2 _ ht
  exact ⟨fun y => (hs' y).trans (hs y).symm,fun i y => (hd' i y).trans (hd i y).symm⟩

theorem combined_to (hp : Optimal p 15) (hs : SameTo N r r') :
    SameTo N (Splice.combined p r root) (Splice.combined p r' root) := by
  intro u hu
  by_cases h : ∃ v, u = root++v
  · obtain ⟨v,rfl⟩ := h
    rw [List.length_append] at hu
    obtain ⟨sk,rd⟩ := Splice.new_observations p r root v
    obtain ⟨sk',rd'⟩ := Splice.new_observations p r' root v
    obtain ⟨ht,ht'⟩ := hs v (by omega)
    exact ⟨fun y => (sk' y).trans ((ht y).trans (sk y).symm),
      fun i y => (rd' i y).trans ((ht' i y).trans (rd i y).symm)⟩
  obtain ⟨sk,rd⟩ := Splice.old_observations p r root (forced_root hp) hp.1 _ h
  obtain ⟨sk',rd'⟩ := Splice.old_observations p r' root (forced_root hp) hp.1 _ h
  exact ⟨fun y => (sk' y).trans (sk y).symm,fun i y => (rd' i y).trans (rd i y).symm⟩

theorem finite_signals {R V : Type} [Fintype R] [Fintype V] {z : Output R} {z' : Output V}
    (hr : Good r) (hr' : Good r')
    (he : ∀ i j w, w.length ≤ N →
      z.signal (twice r []) i j w = z'.signal (twice r' []) i j w) :
    SameTo N (z.extend r) (z'.extend r') := by
  exact fun w hw => Output.one_signal hr hr' w (fun i j u hu => he i j u (hu.trans hw.le))

def toDepth (N : ℕ) (p : Policy A Y S) (x : ℚ) : Prop :=
  ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T), letI := ft
    Optimal q 15 ∧ SameTo N p q ∧ hidden q = x

theorem bounded_size (N : ℕ) (hp : Optimal p 15) (hr : Optimal r 15) (hr' : Optimal r' 15)
    (a : J.Fits (hidden r) k) (b : J.closure (hidden r')) :
    ∃ q : Policy A Y (New S U N), Optimal q 15 ∧ SameTo N (J.build p r a) q ∧
      hidden q = hidden r' := by
  let z := J.bounded N b
  let q := z.extend (tailPolicy r')
  refine ⟨Splice.combined p q root,
    combine hp (z.preserves_good _ (tail_good hr')),?_,(new_trace p q).trans
      (z.preserves_twice (tailPolicy r'))⟩
  apply combined_to hp
  apply finite_signals (tail_good hr) (tail_good hr')
  intro i j w hw
  exact (J.exact_signal a i j w).trans (J.bounded_signal _ b i j w hw).symm

theorem finite_limits (hp : J.matchesLaw p) (hr : Optimal r 15) (hn : 16 ≤ N)
    (hs : SameTo N p r) : J.closure (hidden r) := by
  have h (i j : A) : stopped r (pad++[]) 0 (out 0) i j = stopped p (pad++[]) 0 (out 0) i j := by
    have ht : ((root++[i,j])++(pad++[])).length < N := by
      simp only [List.length_append,root,List.length_cons,List.length_nil,pad,List.length_replicate]
      omega
    rw [stopped,stopped,Policy.answer,Policy.answer,(hs _ ht).1,(hs _ ht).2]
  obtain ⟨hz,hu,hl⟩ := J.reference hp []
  have h0 : kernelValue [] = 0 := by decide +kernel
  rw [← h] at hz
  rw [h0,top,mul_zero,add_zero,← h] at hu
  have hl' : readFloor r (pad++[]) 0 (out 0) = J.l := by
    rw [h0,bottom,mul_zero,sub_zero] at hl
    simp only [readFloor,h] 
    exact hl
  exact ⟨hl'.ge.trans (floor_bound (by decide) hr _ _ _ hz),
    le_trans (observable_limit hr.1 _ _ _ hz) hu.le⟩

end
end CF6753.Shadow.Window
