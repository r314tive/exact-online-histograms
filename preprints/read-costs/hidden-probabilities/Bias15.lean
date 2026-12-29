import proofs.Through15
import TailEntry
import SplitMark
import LayerIn

/-! No assumption about an optimizer remains in these endpoints. -/
namespace CF6753.PrivateCoin
open Sparse.Horizon

theorem attained_down {d : ℕ} (h : d ≤ 15) : Attained d := by
  obtain ⟨S,ft,p,hp,hb,hx,hs,hz⟩ := simultaneous15
  letI := ft
  exact ⟨S,ft,p,hp,hb,fun w hw => hx w (hw.trans_le h),fun w hw => hs w (hw.trans_le h),
    fun w hw => hz w (hw.trans h)⟩

theorem spread15 : Spreads 15 = {v : ℚ | 0 ≤ v ∧ v ≤ 2/3} :=
  spread_exact (by decide) simultaneous15

theorem strict15 : StrictSpreads 15 = {v : ℚ | 0 ≤ v ∧ v < 2/3} :=
  strict_exact (by decide) simultaneous15

theorem all_biases : ∀ d : ℕ, 5 < d → d ≤ 15 →
    (∀ e : Bias, Alternative e d) ∧
    Spreads d = {v : ℚ | 0 ≤ v ∧ v ≤ 2/3} ∧
    StrictSpreads d = {v : ℚ | 0 ≤ v ∧ v < 2/3} := by
  intro d hd hu
  have att := attained_down hu
  exact ⟨fun e => alternate e hd att,spread_exact hd att,strict_exact hd att⟩

theorem region15 (W ε v : ℚ) (strict : Bool) :
    Region 15 W ε v strict ↔ 0 ≤ ε ∧ ε ≤ 1/6 ∧ ε ≤ W ∧ W ≤ 126089/24024 ∧
      ε ≤ v ∧ v ≤ 2/3 + ε ∧ (strict = true → v < 2/3 + ε) := by
  rw [region (by decide) simultaneous15,limit15]

theorem projection15 (W v : ℚ) (strict : Bool) :
    (∃ ε, Region 15 W ε v strict) ↔
      0 ≤ W ∧ W ≤ 126089/24024 ∧ 0 ≤ v ∧ v ≤ 2/3 + min W (1/6) ∧
      (strict = true → v < 2/3 + min W (1/6)) := by
  rw [projection (by decide) simultaneous15,limit15]

theorem hidden15 : Shadow.FixedSpace :=
  Shadow.fixed_space simultaneous15 Sparse.T50000_10.layer

theorem both15 : Shadow.Rectangle :=
  Shadow.rectangle hidden15

theorem exact_both {d : ℕ} (h : 7 ≤ d) (hu : d ≤ 15) (u v : ℚ) (a b : Bool) :
    Shadow.feasible d u v a b ↔
      0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ v ∧ v ≤ 5/21 ∧
        (a = true → u < 2/3) ∧ (b = true → v < 5/21) :=
  Shadow.exact_rectangle both15 h hu u v a b

open Shadow in
theorem full_class :
    ∃ (R : Type) (ft : Fintype R) (r : Policy A Y R), letI := ft
      Optimal r 15 ∧ (∀ strict : Bool,
        ObservedSplit.fibre r (root++[1]) 0 1 (out 0) (out 1) strict = admissible strict) ∧
      TwoRows.Mixtures (r.read (root++[1])) 0 1 (out 0) (out 1) =
        {v : ℚ | 0 ≤ v ∧ v ≤ 10/21} :=
  Shadow.single_fibre hidden15

theorem traces15 : Shadow.FixedTraces :=
  Shadow.fixed_traces simultaneous15 Sparse.T50000_10.layer

theorem joint15 : Shadow.JointTraces :=
  Shadow.joint_traces traces15

theorem exact_triple {d : ℕ} (h : 7 ≤ d) (hu : d ≤ 15) (u x v : ℚ) (a b : Bool) :
    Shadow.realizable d u x v a b ↔
      0 ≤ u ∧ u ≤ 2/3 ∧ 0 ≤ x ∧ x ≤ 1/21 ∧ 0 ≤ v ∧ v ≤ 1/7 + 2*x ∧
        (a = true → u < 2/3) ∧ (b = true → v < 1/7 + 2*x) :=
  Shadow.exact_traces joint15 h hu u x v a b

theorem spectrum15 (J : Shadow.Window) (hne : ∃ x, J.inside x) :
    ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T), letI := ft
      J.Binary p ∧ J.AllDepths p :=
  J.binary_depths traces15 hne

open Shadow Shadow.Window in
theorem open_top15 :
    ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T), letI := ft
      Optimal p 15 ∧ (∀ n, toDepth n p (1/21)) ∧ ¬ possible p (1/21) ∧
        (∀ x, possible p x ↔ 0 ≤ x ∧ x < 1/21) :=
  Shadow.Window.missing_top traces15

open Shadow Shadow.Window in
theorem open_bottom15 :
    ∃ (T : Type) (ft : Fintype T) (p : Policy A Y T), letI := ft
      Optimal p 15 ∧ (∀ n, toDepth n p 0) ∧ ¬ possible p 0 ∧
        (∀ x, possible p x ↔ 0 < x ∧ x ≤ 1/21) :=
  Shadow.Window.missing_bottom traces15

#print Shadow.FixedTraces
#print Shadow.JointTraces
#print Shadow.realizable
#print Shadow.Window.Realizes
#print Shadow.Window.AllDepths
#print Shadow.Window.Binary
#print Shadow.Window.SameTo
#print Shadow.Window.toDepth
#print Shadow.possible
#print Shadow.hidden
#print Shadow.twice
#print Shadow.FixedSpace
#print Shadow.Rectangle
#print Shadow.feasible
#print Shadow.Optimal
#print Shadow.probe
#print Shadow.positive
#print ObservedSplit.Same
#print ObservedSplit.fibre
#print Region
#print overpay
#print RangeAt
#print Spreads
#print StrictSpreads
#print spread
#print PositivePair
#check spread15
#check strict15
#check all_biases
#check region15
#check projection15
#print axioms region15
#print axioms projection15
#print axioms spread15
#print axioms strict15
#print axioms all_biases
#check hidden15
#print axioms hidden15
#check both15
#print axioms both15
#check exact_both
#print axioms exact_both
#check full_class
#print axioms full_class
#check traces15
#print axioms traces15
#check joint15
#print axioms joint15
#check exact_triple
#print axioms exact_triple
#check spectrum15
#print axioms spectrum15
#check open_top15
#print axioms open_top15
#check open_bottom15
#print axioms open_bottom15
end CF6753.PrivateCoin
