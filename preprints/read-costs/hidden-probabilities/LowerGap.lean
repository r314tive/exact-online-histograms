import GridGap

/-! A complementary test of the lower end of the same interval.
Ilmar Yunusov, 2026. MIT. -/
namespace CF6753.Shadow
open Finset PrivateCoin ObservedSplit
noncomputable section
open scoped Classical
variable {S : Type} [Fintype S] {p : Policy A Y S}

def expectAt (p : Policy A Y S) (μ : S → ℚ) (w : Word5) (d : A) (y : Y) : ℚ :=
  ∑ s, μ s * continuation p d y w s

def bothRead (p : Policy A Y S) (a b : A) := readFlow p (informed p root a) b
def flowAfter (p : Policy A Y S) (a b : A) (w : Word5) :=
  w.foldl p.advance (bothRead p a b)

theorem propagate (p : Policy A Y S) (μ : S → ℚ) (u v : Word5) (d : A) (y : Y) :
    expectAt p μ (u++v) d y = expectAt p (u.foldl p.advance μ) v d y := by
  induction u generalizing μ with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,List.foldl_cons,← ih]
    simp only [expectAt,continuation,Policy.advance,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]

theorem flow_law {d : ℕ} (hd : 7 ≤ d) (hp : Optimal p d) (a b : A) (u : Word5) :
    (∀ s, 0 ≤ flowAfter p a b u s) ∧
      ∑ s, flowAfter p a b u s = 23/42 + hidden p := by
  induction u using List.reverseRecOn with
  | nil =>
    have h := facts hd hp.1 hp.2.1 hp.2.2
    have hg : test p (root++[a]) (share p) = 2/7 := by
      rw [test,sum_share,(h.2 a).1]
      decide +kernel
    rw [peel] at hg
    refine ⟨fun s => sum_nonneg fun t _ => mul_nonneg (informed_pos hp.1 _ _ t)
      ((hp.1.2 t).2.2.2.1 _ _),?_⟩
    change (∑ s, readFlow p (informed p root a) b s) = _
    rw [total_read hp.1,informed_sum hp.1,h.1]
    unfold hidden twice
    linarith only [hg]
  | append_singleton u i ih =>
    have he : flowAfter p a b (u++[i]) = p.advance (flowAfter p a b u) i := by
      simp only [flowAfter,List.foldl_append,List.foldl_cons,List.foldl_nil,Function.comp_apply]
    rw [he]
    refine ⟨fun s => sum_nonneg fun t _ => mul_nonneg (ih.1 t)
      (add_nonneg ((hp.1.2 t).2.2.1 _) ((hp.1.2 t).2.2.2.1 _ _)),?_⟩
    simp only [Policy.advance]
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl ?_) ih.2
    intro t _
    rw [← mul_sum,unit_step hp.1,mul_one]

def stopped (p : Policy A Y S) (w : Word5) (d : A) (y : Y) (a b : A) : ℚ :=
  p.answer ((root++[a,b])++w) d y

theorem decompose_stop (p : Policy A Y S) (w : Word5) (d : A) (y : Y) (a b : A) :
    stopped p w d y a b =
      expectAt p (skipFlow p (blind p root)) w d y +
      expectAt p (readFlow p (blind p root) b) w d y +
      expectAt p (skipFlow p (informed p root a)) w d y +
      expectAt p (bothRead p a b) w d y := by
  rw [stopped,appended]
  simp only [test,four_flows,expectAt,bothRead,add_mul,sum_add_distrib]

/-- Every part of the 11 signal vanishes separately by nonnegativity. -/
theorem cancel (hp : p.legal) (w : Word5) (d : A) (y : Y)
    (hz : stopped p w d y 1 1 = 0) :
    stopped p w d y 0 1 + stopped p w d y 1 0 - stopped p w d y 0 0 =
      expectAt p (bothRead p 0 1) w d y + expectAt p (bothRead p 1 0) w d y -
      expectAt p (bothRead p 0 0) w d y := by
  have hn (μ : S → ℚ) (h : ∀ s, 0 ≤ μ s) : 0 ≤ expectAt p μ w d y :=
    sum_nonneg fun s _ => mul_nonneg (h s) (continuation_bounds hp d y w s).1
  have hs (μ : S → ℚ) (h : ∀ s, 0 ≤ μ s) : 0 ≤ expectAt p (skipFlow p μ) w d y :=
    hn _ (fun t => sum_nonneg fun s _ => mul_nonneg (h s) ((hp.2 s).2.2.1 t))
  have hr (μ : S → ℚ) (h : ∀ s, 0 ≤ μ s) : 0 ≤ expectAt p (readFlow p μ 1) w d y :=
    hn _ (fun t => sum_nonneg fun s _ => mul_nonneg (h s) ((hp.2 s).2.2.2.1 _ t))
  have hj : 0 ≤ expectAt p (bothRead p 1 1) w d y := hr _ (informed_pos hp _ _)
  rw [decompose_stop] at hz
  rw [decompose_stop,decompose_stop,decompose_stop]
  linarith only [hz,hj,hs _ (blind_pos hp root),hr _ (blind_pos hp root),
    hs _ (informed_pos hp root 1)]

def leftFlow (p : Policy A Y S) (u : Word5) : S ⊕ S → ℚ
  | .inl s => (flowAfter p 0 1 u s + flowAfter p 1 0 u s)/2
  | .inr s => flowAfter p 0 0 u s/2

def rightTest (p : Policy A Y S) (v : Word5) (d : A) (y : Y) : S ⊕ S → ℚ
  | .inl s => continuation p d y v s
  | .inr s => 1-continuation p d y v s

def readFloor (p : Policy A Y S) (w : Word5) (d : A) (y : Y) :=
  stopped p w d y 0 0 - stopped p w d y 0 1 - stopped p w d y 1 0 - 23/42

theorem residual_floor {D : ℕ} (hd : 7 ≤ D) (hp : Optimal p D) (u v : Word5) (d : A) (y : Y)
    (hz : stopped p (u++v) d y 1 1 = 0) :
    (∑ s, leftFlow p u s * rightTest p v d y s) =
      (hidden p-readFloor p (u++v) d y)/2 := by
  have he := cancel hp.1 _ _ _ hz
  rw [propagate,propagate,propagate] at he
  unfold expectAt at he
  rw [Fintype.sum_sum_type]
  simp only [leftFlow,rightTest,div_mul_eq_mul_div,add_mul,mul_sub,mul_one,← sum_div,
    sum_add_distrib,sum_sub_distrib,(flow_law hd hp _ _ u).2,readFloor]
  unfold flowAfter
  linarith only [he]

theorem left_facts {D : ℕ} (hd : 7 ≤ D) (hp : Optimal p D) (u : Word5) :
    (∀ s, 0 ≤ leftFlow p u s) ∧ ∑ s, leftFlow p u s ≤ 1 := by
  constructor
  · rintro (s|s)
    · exact div_nonneg (add_nonneg ((flow_law hd hp _ _ _).1 s)
        ((flow_law hd hp _ _ _).1 s)) (by decide)
    exact div_nonneg ((flow_law hd hp _ _ _).1 s) (by decide)
  rw [Fintype.sum_sum_type]
  simp only [leftFlow,← sum_div,sum_add_distrib,(flow_law hd hp _ _ u).2]
  linarith only [(compressed_bound hd hp.1 hp.2.1 hp.2.2).2.1]

theorem right_facts (hp : p.legal) (v : Word5) (d : A) (y : Y) (s : S ⊕ S) :
    0 ≤ rightTest p v d y s ∧ rightTest p v d y s ≤ 1 := by
  rcases s with s|s
  · exact continuation_bounds hp d y v s
  exact ⟨sub_nonneg.mpr (continuation_bounds hp d y v s).2,
    sub_le_self _ (continuation_bounds hp d y v s).1⟩

theorem floor_bound {D : ℕ} (hd : 7 ≤ D) (hp : Optimal p D) (u : Word5) (d : A) (y : Y)
    (hz : stopped p u d y 1 1 = 0) : readFloor p u d y ≤ hidden p := by
  have hh : 0 ≤ ∑ s, leftFlow p u s * rightTest p [] d y s :=
    sum_nonneg fun s _ => mul_nonneg ((left_facts hd hp _).1 s) (right_facts hp.1 _ _ _ s).1
  rw [residual_floor hd hp _ _ _ _ (by rwa [List.append_nil]),List.append_nil] at hh
  linarith only [hh]

def TestsFloor (p : Policy A Y S) (a : A) (y : Y) (b c : ℚ) (u v : List Bool) :=
  stopped p (leftWord u++writeBits v) a y 1 1 = 0 ∧
  readFloor p (leftWord u++writeBits v) a y = b-c*dist2 u v

theorem lower_grid_gap {D : ℕ} (hd : 7 ≤ D) {a : A} {y : Y} {b c : ℚ} (hp : Optimal p D)
    (hc : 0 < c) (hu : c ≤ 1) (n : ℕ) (hn : 2*Fintype.card S ≤ n)
    (sig : ∀ u v : List Bool, u.length = n+1 → v.length = n+1 → TestsFloor p a y b c u v) :
    b+2*(c*(scale n)^2/4)^2 < hidden p := by
  let I := Fin (2^n+1)
  have pick (i : I) := grid n i.val (Nat.le_of_lt_succ i.isLt)
  let bits (i : I) := Classical.choose (pick i)
  have cert (i : I) : (bits i).length = n+1 ∧ value (bits i)*2^n = (i.val:ℚ) :=
    Classical.choose_spec (pick i)
  let U (i : I) := leftWord (bits i)
  let V (i : I) := writeBits (bits i)
  let L (i : I) := leftFlow p (U i)
  let C (i : I) := rightTest p (V i) a y
  have he (i j : I) : (∑ s, L i s * C j s) =
      (hidden p-(b-c*dist2 (bits i) (bits j)))/2 := by
    obtain ⟨hz,ho⟩ := sig (bits i) (bits j) (cert i).1 (cert j).1
    unfold L C U V
    rw [residual_floor hd hp _ _ _ _ hz,ho]
  have big : 2^Fintype.card (S ⊕ S) < Fintype.card I := by
    rw [Fintype.card_fin,Fintype.card_sum,← two_mul]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) hn)
  have ht : 0 < c*(scale n)^2/4 := div_pos
    (mul_pos hc (pow_pos (scale_bounds n).1 _)) (by decide)
  have ht' : c*(scale n)^2/4 ≤ 1 := by
    have hh := mul_le_one₀ hu (sq_nonneg (scale n))
      (pow_le_one₀ (scale_bounds n).1.le (scale_bounds n).2 (n := 2))
    linarith only [hh]
  have h := finite_gap (x := -hidden p/2) (b := -b/2) (r := 0) L C
    (fun _ => (left_facts hd hp _).1) (fun _ => (left_facts hd hp _).2)
    (fun _ _ => (right_facts hp.1 _ _ _ _).1) (fun _ _ => (right_facts hp.1 _ _ _ _).2)
    big ht ht' (by
      intro i
      rw [he]
      simp only [dist2,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mul_zero,sub_zero]
      linarith) (by
      intro i j h
      rw [he]
      have hm := apart (cert i).2 (cert j).2 (fun hij => h (Fin.ext hij))
      linarith only [mul_le_mul_of_nonneg_left hm hc.le])
  linarith only [h]

end
end CF6753.Shadow
