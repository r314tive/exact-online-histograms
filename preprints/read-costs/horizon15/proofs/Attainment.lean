import Sparse.Horizon
import CF6753.Protocol

/-! A common finite policy, including the order of the coin flip and
the coordinatewise optimal split. Only the joint subprobabilities are fixed,
not the internal transitions or the choice of finite state space. -/
namespace CF6753.Sparse.Horizon
open Finset Stitch

def Attained (d : ℕ) : Prop :=
  ∃ (S : Type) (ft : Fintype S) (p : Policy A Y S),
    letI := ft
    p.legal ∧
    (∀ s, ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧
      CF6753.Branch (p.step s).stopSkip q ∧ CF6753.Branch (p.step s).goSkip q ∧
      ∀ a, CF6753.Branch ((p.step s).stopRead a) (1-q) ∧ CF6753.Branch ((p.step s).goRead a) (1-q)) ∧
    p.exactThrough (boxLaw 5 5) d ∧
    (∀ w : Word5, w.length < d → p.cost w = benchmark (boxLaw 5 5) w ∧
      (∀ y, p.skip w y = common (boxLaw 5 5) w y) ∧
      (∀ a y, p.read w a y = boxLaw 5 5 (w ++ [a]) y - common (boxLaw 5 5) w y)) ∧
    ∀ w : Word5, w.length ≤ d → p.excess (boxLaw 5 5) w = 0

theorem realize {k : ℕ} (h : ∀ z ∈ sevenStarts, Has z k) : Attained (5+k) := by
  classical
  have hex (z : Start5) : ∃ f, z ∈ sevenStarts → Works z k f := by
    by_cases hz : z ∈ sevenStarts
    · obtain ⟨f,hf⟩ := h z hz
      exact ⟨f,fun _ => hf⟩
    · obtain ⟨f,_⟩ := h ![5,0,0,0,0] List.mem_cons_self
      exact ⟨f,fun he => False.elim (hz he)⟩
  let f := fun z => Classical.choose (hex z)
  letI : ∀ z, Fintype ((f z).S) := fun z => (f z).ft
  let c := fun z => (f z).cert
  have ok : Sat c k := fun z hz => Classical.choose_spec (hex z) hz
  have hl := lawful c ok
  refine ⟨_, inferInstance, assembled c, hl, fun s => Row.protocol (hl.2 s),
    fun w hw => (at_word c ok w hw).1, ?_, ?_⟩
  · intro w hw
    obtain ⟨he,hc⟩ := at_word c ok w hw
    have hs := (Policy.tight_iff hl he).mp hc
    refine ⟨hc, hs, ?_⟩
    intro a y
    rw [← hs y]
    exact eq_sub_of_add_eq' (he a y)
  · intro w hw
    refine sum_eq_zero fun i hi => sub_eq_zero.mpr (at_word c ok _ ?_).2
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (mem_range.mp hi) hw)

theorem Attained.minima {d : ℕ} (h : Attained d) :
    ∀ D ≤ d, IsLeast (Minimax.achieved (boxLaw 5 5) D) 0 := by
  obtain ⟨S, ft, p, hl, _, he, _, hz⟩ := h
  letI := ft
  intro D hD
  exact Minimax.least_of_zero _ _ p hl (fun w hw => he w (lt_of_lt_of_le hw hD))
    (fun w hw => hz w (hw.le.trans hD))

#print axioms realize
#print axioms Attained.minima
end CF6753.Sparse.Horizon
