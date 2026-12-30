import Cylinder15
import proofs.Attainment

/-!
Preserve one suffix certificate with a quantitative guarantee when combining
the seven cases. All global conclusions remain existential. In particular
there is no premise identifying a canonical witness of an existence proof.
-/
namespace Draws.Recorded
open Finset CF6753 Stitch Cylinder
open CF6753.Sparse.Horizon
abbrev A := Fin 5
abbrev Y := Box 5 5

def Reserves (b : ℚ) (f : Family) : Prop := letI := f.ft
  ∃ v : Word5, v.length = 9 ∧ b ≤ last f.cert.machine v

def Quoted (z : Start5) (b : ℚ) : Prop := ∃ f, Works z 10 f ∧ Reserves b f

def Available (b : ℚ) : Prop :=
  ∃ (T : Type) (ft : Fintype T) (q : Policy A Y T), letI := ft
    Optimal q ∧ ∃ u : Word5, u.length = 14 ∧ b ≤ last q u

def Covers : Prop := ∀ z ∈ sevenStarts, Has z 10

theorem interval {b δ : ℚ} (h : Available b) (hd : 0 ≤ δ) (hu : δ ≤ b) :
    IsLeast (losses δ) (δ/6103515625) := by
  obtain ⟨T,ft,q,hq,u,hw,hl⟩ := h
  letI := ft
  have hh := Cylinder.isolate hq hw hd (hu.trans hl)
  refine ⟨⟨_,inferInstance,_,hh.1.legal,hh.1.exact,hh.1.worst,?_⟩,floor15 δ⟩
  have hg := hh.1.gap (fair A ℚ) (fun i => (fair_pos i).le)
  rw [Five.uniform15,fair_word] at hg
  exact hg.trans (by rw [hw]; ring)

theorem combined {S : Start5 → Type} [∀ z, Fintype (S z)] [∀ z, DecidableEq (S z)]
    (c : ∀ z, Certificate A Y (S z)) (ok : Sat c 10) :
    Optimal (assembled c) := by
  have h := lawful c ok
  have he : (assembled c).exactThrough (boxLaw 5 5) 15 :=
    fun w hw => (at_word c ok _ hw).1
  exact ⟨h,he,(worst_zero_iff h he).mpr fun w hw => (at_word c ok w hw).2⟩

section
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq T]
variable (p : Policy A Y S) (q : Policy A Y T)
variable (σ : Equiv.Perm A) (τ : Equiv.Perm Y) (f : S → T)

theorem read_push (h : ∀ s, q.step (f s) = liftRow σ τ f (p.step s)) (v : S → ℚ) (a : A) :
    send (read q) (push f v) a = push f (send (read p) v (σ a)) := by
  funext t
  rw [send,push_eval]
  simp only [Cylinder.read,h,liftRow,push,send,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by by_cases ht : t = f s <;> simp [ht]

theorem last_push (h : ∀ s, q.step (f s) = liftRow σ τ f (p.step s))
    {w : Word5} (init : observed q w = push f p.init) (v : Word5) :
    last q (w ++ v) = last p (v.map σ) := by
  have aux : observed q (w ++ v) = push f (observed p (v.map σ)) := by
    induction v using List.reverseRecOn with
    | nil => exact (congrArg (observed q) (List.append_nil _)).trans init
    | append_singleton v a ih =>
      rw [← List.append_assoc,List.map_append,List.map_singleton]
      unfold observed at ih ⊢
      rw [path_step,path_step,ih]
      exact read_push p q σ τ f h _ a
  unfold last joint dot
  rw [← Equiv.sum_comp τ (fun y => ∑ s, observed p (v.map σ) s * (p.step s).stopSkip y)]
  exact sum_congr rfl fun y _ => by
    rw [aux,push_eval]
    simp only [h, liftRow]
end
end Draws.Recorded
