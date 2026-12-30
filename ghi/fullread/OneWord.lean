import MarkedFlow
import CylinderCost

/-! Extra cost localised on a single ordered prefix. -/
namespace Draws.Cylinder
open Finset CF6753 Five
variable {B : Type} [Fintype B] [DecidableEq B]

def prob (p : B → ℚ) (w : List B) := (w.map p).prod

theorem single_avg (p : B → ℚ) (δ : ℚ) (w u : List B) (k : ℕ) :
    avg p k (fun v => if v=w then δ else 0) u =
      if w.take u.length = u ∧ w.length=u.length+k then prob p (w.drop u.length)*δ else 0 := by
  induction k generalizing u with
  | zero =>
    rw [avg]
    by_cases h : u=w
    · subst u; simp [prob]
    rw [if_neg h,if_neg]
    rintro ⟨hp,hl⟩
    rw [Nat.add_zero] at hl
    rw [← hl,List.take_length] at hp
    exact h hp.symm
  | succ k ih =>
    rw [avg]
    by_cases h : w.length=u.length+(k+1)
    · have hlt : u.length < w.length := by omega
      let i := w[u.length]
      have ht : w.take (u.length+1) = w.take u.length ++ [i] :=
        List.take_succ_eq_append_getElem hlt
      have hd : w.drop u.length = i :: w.drop (u.length+1) :=
        List.drop_eq_getElem_cons hlt
      have hx (a : B) : w.take (u.length+1) = u++[a] ↔ w.take u.length=u ∧ i=a := by
        rw [ht]
        constructor
        · intro he
          have hp := congrArg (List.take u.length) he
          have hz := congrArg (List.drop u.length) he
          have hh : (w.take u.length).length = u.length := List.length_take.trans
            (min_eq_left hlt.le)
          have h₀ : w.take u.length = u := by
            rwa [List.take_append_of_le_length (by omega),List.take_left,
              List.take_of_length_le hh.le] at hp
          rw [h₀] at he
          exact ⟨h₀,List.cons.inj (List.append_cancel_left he) |>.1⟩
        · exact fun ⟨e,f⟩ => by rw [e,f]
      have hk : w.length=u.length+1+k := by omega
      simp only [ih,List.length_append,List.length_singleton,hx,hk,← Nat.add_assoc,
        Nat.add_comm k 1,Nat.add_assoc,and_true]
      rw [hd]
      by_cases hp : w.take u.length=u
      · simp [hp,prob,mul_assoc]
      · simp [hp]
    · have hn : w.length≠u.length+1+k := by omega
      simp [ih,h,hn]

theorem single_price (p : B → ℚ) (δ : ℚ) (w : List B) :
    expected p (w.length+1) (fun v => if v=w then δ else 0) = prob p w*δ := by
  rw [expected,sum_range_succ]
  have hz : ∑ k ∈ range w.length,
      avg p k (fun v => if v=w then δ else 0) [] = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have he := (mem_range.mp hk).ne'
    simp [single_avg,he]
  rw [hz,zero_add]
  simp [single_avg]

theorem fair_word (w : Input 5) : prob (fair A ℚ) w = (1/5:ℚ)^w.length := by
  induction w with
  | nil => simp [prob]
  | cons i w ih =>
    rw [List.length_cons,pow_succ',← ih]
    simp [prob,fair,A]

end Draws.Cylinder
