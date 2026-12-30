import UniformPath

/-!
Input letters are iid. First integrate over the private coins on each word.
Then compare the resulting deterministic word scores under the input laws.
-/
namespace Draws.Path
open Finset CF6753
variable {A : Type}

def earned (f : List A → ℚ) (w : List A) : ℚ :=
  ∑ n ∈ range w.length, f (w.take n)

theorem earned_append (f : List A → ℚ) (w : List A) (a : A) :
    earned f (w++[a]) = earned f w + f w := by
  rw [earned,List.length_append,List.length_singleton,sum_range_succ,List.take_left]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [List.take_append_of_le_length (mem_range.mp hi).le]

theorem earned_mono {f g : List A → ℚ} (w : List A)
    (h : ∀ v, v.length < w.length → f v ≤ g v) : earned f w ≤ earned g w := by
  apply sum_le_sum
  intro i hi
  apply h
  rw [List.length_take]
  exact lt_of_le_of_lt (min_le_left _ _) (mem_range.mp hi)

def increment (m n k : ℕ) : ℚ :=
  if n<m then 0 else (k : ℚ) / ((n+1).choose m : ℚ)

def test (m : ℕ) {φ : ℚ → ℚ} (hφ : Monotone φ) : Observer ℚ where
  update n s k := s+increment m n k
  finish := φ
  mono := hφ
  larger := by
    intro n s t u v hs hv
    apply add_le_add hs
    unfold increment
    split
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) (Nat.cast_nonneg _)

theorem empty_test (m : ℕ) {φ : ℚ → ℚ} (hφ : Monotone φ) (d n : ℕ) (s : ℚ) :
    emptyScore (test m hφ) d n s = φ s := by
  induction d generalizing n s with
  | zero => rfl
  | succ d ih =>
    rw [emptyScore,ih]
    simp [test,increment]

variable {m : ℕ} [NeZero m] {φ : ℚ → ℚ} {p : Fin m → ℚ} {d : ℕ}

theorem credit (hm : 2 ≤ m) (w : Input m) (a : Fin m) :
    earned margin (w++[a]) = earned margin w + increment m w.length (gain (hist w)) := by
  rw [earned_append,margin_eq hm]
  rfl

theorem expectation (hm : 2 ≤ m) (hφ : Monotone φ) (d : ℕ) (w : Input m) :
    avg p d (fun v => φ (earned margin v)) w =
      valAt (test m hφ) p d w.length (earned margin w) (hist w) := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    simp only [avg,valAt,step]
    exact sum_congr rfl fun a _ => by
      rw [ih,extend,credit hm,List.length_append,List.length_singleton]
      rfl

theorem witness (hm : 2 ≤ m) (hφ : Monotone φ) {z : ℚ} (w u : Input m)
    (he : z < φ (earned margin (w++u))) :
    possible (test m hφ) z u.length w.length (earned margin w) (hist w) := by
  induction u generalizing w with
  | nil => simpa [possible,test] using he
  | cons a u ih =>
    rw [List.length_cons,possible]
    refine ⟨a,?_⟩
    have h := ih (w++[a]) (by simpa using he)
    rw [extend,credit hm,List.length_append,List.length_singleton] at h
    exact h

def utility (p : Fin m → ℚ) (d : ℕ) (f : Input m → ℚ) (φ : ℚ → ℚ) :=
  avg p d (fun v => φ (earned f v)) []

theorem max_utility (hm : 2 ≤ m) (hφ : Monotone φ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (d : ℕ) :
    utility p d margin φ ≤ utility (fair (Fin m) ℚ) d margin φ ∧
    (p ≠ fair (Fin m) ℚ → ∀ w : Input m, w.length = d → φ 0 < φ (earned margin w) →
      utility p d margin φ < utility (fair (Fin m) ℚ) d margin φ) := by
  have hx : hist ([] : Input m) = 0 := by ext; simp [hist]
  have h₀ : earned margin ([] : Input m) = 0 := by simp [earned]
  have h := first_order (test m hφ) d 0 hp hs
  rw [empty_test] at h
  simp only [utility,expectation hm hφ,List.length_nil,hx,h₀]
  refine ⟨h.1,fun hn w hw he => h.2 hn ?_⟩
  have hh := witness hm hφ [] w (by simpa using he : φ 0 < _)
  rwa [hw,List.length_nil,hx,h₀] at hh

variable {S : Type} [Fintype S] {q : Policy (Fin m) (Box m m) S}

theorem any_policy (hp : ∀ a, 0 ≤ p a) (hφ : Monotone φ)
    (hl : q.legal) (he : q.exactThrough (boxLaw m m) d) :
    utility p d (economy q) φ ≤ utility p d margin φ := by
  refine avg_le hp d [] (fun w hw => hφ (earned_mono w ?_))
  intro v hv
  rw [List.length_nil,zero_add] at hw
  exact sub_le_sub_left (Policy.benchmark_le hl (he v (hv.trans_eq hw))) _

theorem tight_policy (hp : ∀ a, 0 ≤ p a) (hl : q.legal) (he : q.exactThrough (boxLaw m m) d)
    (hz : Minimax.worst (boxLaw m m) d q = 0) (φ : ℚ → ℚ) :
    utility p d (economy q) φ = utility p d margin φ := by
  have hh (w : Input m) (hw : w.length = ([] : Input m).length + d) :
      φ (earned (economy q) w) = φ (earned margin w) := by
    rw [List.length_nil,zero_add] at hw
    apply congrArg φ
    apply sum_congr rfl
    intro i hi
    have hi' : (w.take i).length < d := by
      rw [List.length_take]
      exact lt_of_le_of_lt (min_le_left _ _) ((mem_range.mp hi).trans_eq hw)
    rw [economy,(worst_zero_iff hl he).mp hz _ hi']
    rfl
  exact le_antisymm (avg_le hp d [] fun v hv => (hh v hv).le)
    (avg_le hp d [] fun v hv => (hh v hv).ge)

def hitAt (t x : ℚ) : ℚ := if t ≤ x then 1 else 0

theorem hit_mono (t : ℚ) : Monotone (hitAt t) := by
  intro x y he
  unfold hitAt
  split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith

def tailPr (p : Fin m → ℚ) (d : ℕ) (f : Input m → ℚ) (t : ℚ) : ℚ :=
  utility p d f (hitAt t)

theorem tail_bound (hm : 2 ≤ m) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw m m) d) (t : ℚ) :
    tailPr p d (economy q) t ≤ tailPr (fair (Fin m) ℚ) d margin t :=
  (any_policy hp (hit_mono t) hl he).trans (max_utility hm (hit_mono t) hp hs d).1

theorem tail_strict (hm : 2 ≤ m) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hl : q.legal) (he : q.exactThrough (boxLaw m m) d)
    (hne : p ≠ fair (Fin m) ℚ) {t : ℚ} (ht : 0 < t)
    (w : Input m) (hw : w.length = d) (hw' : t ≤ earned margin w) :
    tailPr p d (economy q) t < tailPr (fair (Fin m) ℚ) d margin t := by
  refine (any_policy hp (hit_mono t) hl he).trans_lt
    ((max_utility hm (hit_mono t) hp hs d).2 hne w hw ?_)
  rw [hitAt,if_neg (not_le.mpr ht),hitAt,if_pos hw']
  exact zero_lt_one

end Draws.Path
