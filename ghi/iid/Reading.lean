import Envelope
import Peak
import CF6753.Minimax

/-!
Input randomness is outside the policy. Exactness still quantifies over each
fixed word. The reference is the expected read count of reservoir sampling.
-/
namespace Draws
open Finset CF6753 CF6753.ObservableLaw
section Word
variable {A : Type} [Fintype A] {p : A → ℚ} {f g : List A → ℚ} {d : ℕ}

def avg (p : A → ℚ) : ℕ → (List A → ℚ) → List A → ℚ
  | 0, f, w => f w
  | n+1, f, w => ∑ a, p a * avg p n f (w++[a])

def expected (p : A → ℚ) (d : ℕ) (f : List A → ℚ) : ℚ :=
  ∑ n ∈ range d, avg p n f []

theorem avg_le (hp : ∀ a, 0 ≤ p a) (n : ℕ) (w : List A)
    (h : ∀ v, v.length = w.length+n → f v ≤ g v) :
    avg p n f w ≤ avg p n g w := by
  induction n generalizing w with
  | zero => exact h _ rfl
  | succ n ih =>
    rw [avg,avg]
    apply sum_le_sum
    intro a _
    refine mul_le_mul_of_nonneg_left (ih _ fun v hv => h v ?_) (hp a)
    simp only [List.length_append,List.length_singleton] at hv
    omega

theorem avg_tie (hp : ∀ a, 0 < p a) (n : ℕ) (w : List A)
    (h : ∀ v, v.length = w.length+n → f v ≤ g v)
    (he : avg p n f w = avg p n g w) (u : List A) (hu : u.length = n) :
    f (w++u) = g (w++u) := by
  induction u generalizing w n with
  | nil =>
    subst n
    simpa only [List.append_nil,List.length_nil,avg] using he
  | cons a u ih =>
    subst n
    rw [List.length_cons,avg,avg] at he
    have hr (b : A) (v : List A) (hv : v.length = (w++[b]).length+u.length) : f v ≤ g v := by
      apply h
      simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *
      omega
    have hh := (sum_eq_sum_iff_of_le (fun b _ => mul_le_mul_of_nonneg_left
      (avg_le (fun k => (hp k).le) _ _ (hr b)) (hp b).le)).mp he a (mem_univ _)
    have h' := ih _ (w++[a]) (hr a) (mul_left_cancel₀ (hp a).ne' hh) rfl
    simpa only [List.append_assoc,List.singleton_append] using h'

theorem expected_le (hp : ∀ a, 0 ≤ p a) (h : ∀ v, v.length < d → f v ≤ g v) :
    expected p d f ≤ expected p d g :=
  sum_le_sum fun n hn => avg_le hp n [] fun v hv => h v (by simpa [hv] using mem_range.mp hn)

theorem expected_tie (hp : ∀ a, 0 < p a) (h : ∀ v, v.length < d → f v ≤ g v)
    (he : expected p d f = expected p d g) {v : List A} (hv : v.length < d) :
    f v = g v := by
  have hh (n : ℕ) (hn : n ∈ range d) : avg p n f [] ≤ avg p n g [] := by
    exact avg_le (fun a => (hp a).le) _ _ fun w hw => h w (by simpa [hw] using mem_range.mp hn)
  have he' := (sum_eq_sum_iff_of_le hh).mp he v.length (mem_range.mpr hv)
  have he'' := avg_tie hp _ _ (fun u hu => h u (by simpa [hu] using hv)) he' v rfl
  exact he''

end Word

section Link
variable {m : ℕ} [NeZero m]
abbrev Input (m : ℕ) := List (Fin m)

def hist (w : Input m) : Counts (Fin m) := fun i => w.count i

omit [NeZero m] in
theorem extend (w : Input m) (a : Fin m) : hist (w++[a]) = bump (hist w) a := by
  funext i
  by_cases h : a = i <;> simp [hist,bump,List.count_append,List.count_cons,eq_comm,h]

def reservoir (m n : ℕ) : ℚ := if n < m then 1 else (m : ℚ)/(n+1)

def margin (w : Input m) := reservoir m w.length - benchmark (boxLaw m m) w

omit [NeZero m] in
theorem reservoir_eq (n : ℕ) (hn : m ≤ n) :
    reservoir m n = 1 - (n.choose m : ℚ) / ((n+1).choose m : ℚ) := by
  rw [reservoir,if_neg (not_lt.mpr hn)]
  have h : m ≤ n+1 := by omega
  have hp : (0 : ℚ) < (n+1).choose m := Nat.cast_pos.mpr (Nat.choose_pos h)
  have hu : (0 : ℚ) < (n:ℚ)+1 := by linarith [Nat.cast_nonneg (α := ℚ) n]
  have hh := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq n m)
  push_cast [Nat.cast_sub h] at hh
  have he : (n.choose m : ℚ) / ((n+1).choose m : ℚ) = ((n:ℚ)+1-m)/(n+1) := by
    rw [div_eq_div_iff hp.ne' hu.ne',mul_comm _ (((n+1).choose m : ℚ))]
    exact hh
  rw [he,sub_div,div_self hu.ne']
  ring

theorem old_gain (w : Input m) : extra w (fun _ => 1) = gain (hist w) := by
  have he : bonus w (fun _ => 1) = missing (hist w) := funext (bonus_ones w)
  unfold extra gain
  simp only [he]

theorem margin_eq (hm : 2 ≤ m) (w : Input m) :
    margin w = if w.length < m then 0 else
      reward (Fin m) ℚ (hist w) / ((w.length+1).choose m : ℚ) := by
  unfold margin
  split
  · next h => rw [benchmark_before hm w h,reservoir,if_pos h,sub_self]
  · next h =>
      have hw := not_lt.mp h
      have hh := Peak.common_mass w hw
      rw [old_gain,denominator,add_div] at hh
      rw [reservoir_eq _ hw]
      unfold reward
      linarith



theorem average_margin (hm : 2 ≤ m) (p : Fin m → ℚ) (n : ℕ) (w : Input m) :
    avg p n margin w = if w.length+n < m then 0 else
      mean p n (reward (Fin m) ℚ) (hist w) / (((w.length+n)+1).choose m : ℚ) := by
  induction n generalizing w with
  | zero => exact margin_eq hm _
  | succ n ih =>
    have hn (a : Fin m) : (w++[a]).length+n = w.length+(n+1) := by
      simp only [List.length_append,List.length_singleton]
      omega
    simp only [avg,ih,hn,extend]
    split
    · next h => simp [h]
    · next h => simp only [if_neg h,mean,step,← mul_div_assoc,← sum_div]

theorem expected_margin (hm : 2 ≤ m) (p : Fin m → ℚ) (d : ℕ) :
    expected p d margin = envelope p d := by
  have he : hist ([] : Input m) = 0 := by ext; simp [hist]
  apply sum_congr rfl
  intro n _
  simp only [average_margin hm,part,Fintype.card_fin,List.length_nil,zero_add,he]

variable {S : Type} [Fintype S] {q : Policy (Fin m) (Box m m) S}
  {p : Fin m → ℚ} {d : ℕ}

def economy (q : Policy (Fin m) (Box m m) S) (w : Input m) : ℚ :=
  reservoir m w.length - q.cost w

theorem upper_policy (hm : 2 ≤ m) (hp : ∀ a, 0 ≤ p a)
    (hl : q.legal) (he : q.exactThrough (boxLaw m m) d) :
    expected p d (economy q) ≤ envelope p d := by
  rw [← expected_margin hm]
  exact expected_le hp fun v hv => sub_le_sub_left (Policy.benchmark_le hl (he v hv)) _

theorem worst_zero_iff (hl : q.legal) (he : q.exactThrough (boxLaw m m) d) :
    Minimax.worst (boxLaw m m) d q = 0 ↔
      ∀ w : Input m, w.length < d → q.cost w = benchmark (boxLaw m m) w := by
  constructor
  · intro hm w hw
    let x := w ++ List.replicate (d-w.length) (0 : Fin m)
    have hlen : x.length = d := by simp only [x,List.length_append,List.length_replicate]; omega
    have hz : q.excess (boxLaw m m) x = 0 :=
      le_antisymm ((Minimax.le_worst _ d q x hlen).trans_eq hm) (Policy.nonneg hl he x hlen.le)
    have hn (i : ℕ) (hi : i ∈ range x.length) :
        0 ≤ q.cost (x.take i) - benchmark (boxLaw m m) (x.take i) := by
      apply sub_nonneg.mpr (Policy.benchmark_le hl (he _ ?_))
      rw [List.length_take]
      exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_eq hlen)
    have h0 := (sum_eq_zero_iff_of_nonneg hn).mp hz w.length
      (mem_range.mpr (hw.trans_eq hlen.symm))
    simpa only [x,List.take_left] using sub_eq_zero.mp h0
  · intro h
    obtain ⟨w,hw,hv⟩ := Minimax.attains _ d q
    rw [← hv,Policy.excess]
    refine sum_eq_zero fun n hn => sub_eq_zero.mpr (h _ ?_)
    rw [List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hn).trans_eq hw)

theorem expected_tight (hm : 2 ≤ m) (hp : ∀ a, 0 ≤ p a)
    (hl : q.legal) (he : q.exactThrough (boxLaw m m) d)
    (hz : Minimax.worst (boxLaw m m) d q = 0) :
    expected p d (economy q) = envelope p d := by
  refine le_antisymm (upper_policy hm hp hl he) ?_
  rw [← expected_margin hm]
  apply expected_le hp
  intro v hv
  exact sub_le_sub_left (((worst_zero_iff hl he).mp hz v hv).le) _

/-- All ties for the iid envelope. Here p is the input distribution, q the policy.
The short-horizon case needs no restriction on the input distribution. -/
theorem best_iff (hm : 2 ≤ m) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw m m) d) :
    expected p d (economy q) = envelope (fair (Fin m) ℚ) d ↔
      (d ≤ m ∨ p = fair (Fin m) ℚ) ∧ Minimax.worst (boxLaw m m) d q = 0 := by
  have h := ties hp hs d
  rw [Fintype.card_fin] at h
  constructor
  · intro hu
    have hit := le_antisymm (upper hp hs d) (hu ▸ upper_policy hm hp hl he)
    have hh := h.mp hit
    refine ⟨hh,(worst_zero_iff hl he).mpr ?_⟩
    intro w hw
    rcases hh with hd|rfl
    · have hlt : w.length < m := hw.trans_le hd
      exact (Policy.forced_cost_before hl (he _ hw) hm hlt).trans (benchmark_before hm w hlt).symm
    · rw [← expected_margin hm] at hu
      exact sub_right_inj.mp (expected_tie fair_pos
        (fun v hv => sub_le_sub_left (Policy.benchmark_le hl (he v hv)) _) hu hw)
  · rintro ⟨hh,hz⟩
    exact (expected_tight hm hp hl he hz).trans (h.mpr hh)

end Link
end Draws
