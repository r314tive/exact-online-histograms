import LastSkip
import Positive

/-! Initial compulsory reads and the observable target for a specific answer. -/
namespace Draws.Cylinder
open Finset CF6753 ObservableLaw Five
variable {S : Type} [Fintype S] {q : Policy A (Box 5 5) S}
  {w : Input 5} {k : ℕ} {g : Pay A ℚ}

structure Optimal (q : Policy A (Box 5 5) S) : Prop where
  legal : q.legal
  exact : q.exactThrough (boxLaw 5 5) 15
  zero : Minimax.worst (boxLaw 5 5) 15 q = 0

theorem paid (h : Optimal q) (w : Input 5) (hw : w.length < 15) (y : Box 5 5) :
    q.skip w y = common (boxLaw 5 5) w y :=
  (Policy.tight_iff h.legal (h.exact w hw)).mp
    ((worst_zero_iff h.legal h.exact).mp h.zero _ hw) y

theorem mandatory (h : Optimal q) (w : Input 5) (hw : w.length ≤ 5) :
    observed q w = q.reach w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    simp only [List.length_append,List.length_singleton] at hw
    have hu : ∑ t, ∑ s, q.reach w s * (q.step s).goSkip t = 0 := by
      have hz (y : Box 5 5) : q.skip w y = 0 :=
        (paid h w (by omega) y).trans (common_before (by decide) _ (by omega) _)
      have hh : ∑ y, q.skip w y = 0 := by simp [hz]
      rw [sum_comm]
      unfold Policy.skip at hh
      rw [sum_comm] at hh
      simp only [← mul_sum] at hh ⊢
      exact Eq.trans (sum_congr rfl fun s _ => congrArg (q.reach w s * ·)
        (h.legal.2 s).2.2.2.2.1.symm) hh
    have hn (t : S) : 0 ≤ ∑ s, q.reach w s * (q.step s).goSkip t :=
      sum_nonneg fun s _ => mul_nonneg ((Policy.reach_dist h.legal w).1 s)
        ((h.legal.2 s).2.2.1 t)
    have hv (t : S) : ∑ s, q.reach w s * (q.step s).goSkip t = 0 :=
      le_antisymm ((single_le_sum (f:=fun a => ∑ s, q.reach w s * (q.step s).goSkip a)
        (fun a _ => hn a) (mem_univ t)).trans_eq hu) (hn t)
    funext t
    have he : path (read q) q.init w = q.reach w := ih (by omega)
    simp only [observed,path_step,he,send,read,Policy.reach_snoc,Policy.advance,
      mul_add,sum_add_distrib,hv,zero_add]

def target (x : X) : ℚ := ((∏ i, x i : ℕ) + reward A ℚ x)/3003

theorem terminal (h : Optimal q) (w : Input 5) (hw : w.length=14) :
    q.skip w (Peak.ones 5) = target (hist w) := by
  have he : values (Peak.ones 5) = fun _ => 1 := rfl
  have ht : ∑ i, values (Peak.ones 5) i = 5 := by simp [he]
  have hwgt : weight w (fun _ => 1) = ∏ i, hist w i := by
    simp [weight,hist]
  have hd : denominator 5 w = 3003 := by rw [denominator,hw]; decide +kernel
  rw [paid h w (by omega),common_law w (by omega) ht,he,old_gain,hwgt,hd]
  rfl

theorem signed_prefix (h : Optimal q) (hw : w.length ≤ 5)
    (hx : signTest g k (hist w)) :
    avg (fair A ℚ) k (fun z => g (hist z) * q.skip z (Peak.ones 5)) w ≤
      avg (fair A ℚ) k (fun z => g (hist z) * joint q (Peak.ones 5) z) w := by
  let v := fun s => (q.step s).stopSkip (Peak.ones 5)
  have hv : ∀ s, 0 ≤ v s := fun s => (h.legal.2 s).1 _
  have hu : path (read q) q.init w = path (law q) q.init w := mandatory h w hw
  have he : dot (path (law q) q.init w) (back (law q) v g k (hist w)) ≤
      dot (path (read q) q.init w) (back (read q) v g k (hist w)) := by
    rw [hu]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (deletion h.legal hv k hx s)
      ((Policy.reach_dist h.legal w).1 s)
  rw [integrate,integrate] at he
  exact he

theorem dual_target (h : Optimal q) (hw : w.length ≤ 5) (hk : w.length+k=14)
    (hx : signTest g k (hist w)) :
    mean (fair A ℚ) k (fun x => g x * target x) (hist w) ≤
      avg (fair A ℚ) k (fun z => g (hist z) * joint q (Peak.ones 5) z) w := by
  rw [← Stability.mean_hist]
  refine le_trans ?_ (signed_prefix h hw hx)
  apply avg_le (fun a => (fair_pos a).le)
  intro z hz
  exact le_of_eq (congrArg (g (hist z) * ·) (terminal h z (hz.trans hk)).symm)

end Draws.Cylinder
