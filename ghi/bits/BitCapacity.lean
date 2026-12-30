import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-!
For a fixed selection of hidden bits of weights 2^k and 3*2^k, a
column contributes one of 0,1,3,4 in units of 2^k. A selection works
for every total iff these digit strings have pairwise distinct values.
The formula below is for this universal problem after removing equal
candidate weights. The code does not assume a particular instance size.
-/

namespace HistogramBits
inductive Level where
  | gap | one | three | both
  deriving DecidableEq, Repr
inductive Carry where
  | clear | small | full
  deriving DecidableEq, Repr
open Level Carry

def radius : Carry → ℕ
  | clear => 0
  | small => 1
  | full => 2

def hasOne : Level → Bool
  | one | both => true
  | _ => false

def enabled (k : Carry) (s : Level) : Prop := k = clear ∨ hasOne s = false

def advance : Carry → Level → Carry
  | _, both => full
  | full, gap => small
  | small, three | full, three => full
  | _, _ => clear

def digit : Level → ℕ → Prop
  | gap, d => d = 0
  | one, d => d = 0 ∨ d = 1
  | three, d => d = 0 ∨ d = 3
  | both, d => d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4

instance (s : Level) (a : ℕ) : Decidable (digit s a) := by
  cases s <;> simp only [digit] <;> infer_instance

def fits : List Level → List ℕ → Prop
  | [], ds => ds = []
  | _::_, [] => False
  | s::ss, x::xs => digit s x ∧ fits ss xs

def value : List ℕ → ℕ
  | [] => 0
  | a::xs => a + 2 * value xs

def Safe (k : Carry) (ss : List Level) : Prop :=
  ∀ x y, fits ss x → fits ss y →
    value x ≤ value y + radius k → value y ≤ value x + radius k → x = y

theorem exists_input (ss : List Level) : ∃ x, fits ss x := by
  induction ss with
  | nil => exact ⟨[],rfl⟩
  | cons s ss ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨0::x, ?_, hx⟩
    cases s <;> simp [digit]

theorem low_gap (k : Carry) (s : Level) (d : ℕ)
    (hd : d ≤ radius (advance k s)) :
    ∃ a b, digit s a ∧ digit s b ∧
      a+2*d ≤ b+radius k ∧ b ≤ a+2*d+radius k := by
  have h : d ≤ 2 := by
    refine hd.trans ?_
    cases advance k s <;> decide
  have tr : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases tr with rfl|rfl|rfl
  · exact ⟨0,0,by cases s <;> simp [digit],by cases s <;> simp [digit],by omega,by omega⟩
  · cases k <;> cases s <;> simp [advance,radius] at hd
    all_goals first
      | refine ⟨0,3,?_⟩; decide
      | refine ⟨1,3,?_⟩; decide
      | refine ⟨0,0,?_⟩; decide
  · cases k <;> cases s <;> simp [advance,radius] at hd
    all_goals first
      | refine ⟨0,3,?_⟩; decide
      | refine ⟨0,4,?_⟩; decide

theorem high_gap (k : Carry) (s : Level) (a b x y : ℕ)
    (he : enabled k s) (ha : digit s a) (hb : digit s b)
    (h : a+2*x ≤ b+2*y+radius k) (g : b+2*y ≤ a+2*x+radius k) :
    x ≤ y+radius (advance k s) ∧ y ≤ x+radius (advance k s) ∧ (x=y → a=b) := by
  cases k <;> cases s <;>
    simp [enabled,hasOne,advance,radius,digit] at * <;> omega

theorem safe_cons (k : Carry) (s : Level) (ss : List Level) :
    Safe k (s::ss) ↔ enabled k s ∧ Safe (advance k s) ss := by
  constructor
  · intro h
    constructor
    · by_contra hn
      obtain ⟨x,hx⟩ := exists_input ss
      have ha : digit s 0 := by cases s <;> simp [digit]
      have hb : digit s 1 := by cases s <;> simp [enabled,hasOne,digit] at *
      have hp : 1 ≤ radius k := by cases k <;> simp [enabled,radius] at *
      have q := h (0::x) (1::x) ⟨ha,hx⟩ ⟨hb,hx⟩
        (by simp [value]; omega) (by simp [value]; omega)
      cases q
    · have oriented : ∀ x y, fits ss x → fits ss y → value y ≤ value x →
          value x ≤ value y+radius (advance k s) → x=y := by
        intro x y hx hy le hi
        obtain ⟨a,b,ha,hb,h₁,h₂⟩ :=
          low_gap k s (value x - value y) (by omega)
        have q := h (a::x) (b::y) ⟨ha,hx⟩ ⟨hb,hy⟩
          (by simp only [value]; omega) (by simp only [value]; omega)
        exact (List.cons.inj q).2
      intro x y hx hy le ge
      rcases le_total (value y) (value x) with h'|h'
      · exact oriented x y hx hy h' le
      · exact (oriented y x hy hx h' ge).symm
  · rintro ⟨he,hs⟩ (_|⟨a,x⟩) (_|⟨b,y⟩) hx hy le ge
    all_goals try contradiction
    have ⟨ha,hx'⟩ := hx
    have ⟨hb,hy'⟩ := hy
    obtain ⟨h₁,h₂,h₃⟩ := high_gap k s a b (value x) (value y) he ha hb le ge
    have hxy := hs x y hx' hy' h₁ h₂
    subst y
    rw [h₃ rfl]

/-- Information visible from the available columns: will a unit
weight occur before two consecutive empty levels clear the carry? -/
def watch : List Level → Carry → Bool
  | [], _ => false
  | _::_, clear => false
  | gap::_, small => false
  | gap::xs, full => watch xs small
  | three::xs, _ => watch xs full
  | _::_, _ => true

@[simp] theorem watch_clear (xs : List Level) : watch xs clear = false := by
  cases xs with
  | nil => rfl
  | cons a _ => cases a <;> rfl

def permits (a e : Level) : Prop := e = gap ∨ e = a ∨ a = both

def within : List Level → List Level → Prop
  | [], ys => ys=[]
  | _::_, [] => False
  | a::xs, e::ys => permits a e ∧ within xs ys

def weight : Level → ℕ
  | gap => 0
  | both => 2
  | _ => 1

def cost : List Level → ℕ
  | [] => 0
  | a::xs => weight a + cost xs

/-- Count each nonempty level once. Count it twice exactly at a
double opportunity followed by no unit weight in its component. -/
def bonus (a : Level) (xs : List Level) : ℕ :=
  if a=both ∧ watch xs full = false then 1 else 0

def count : List Level → ℕ
  | [] => 0
  | a::xs => (if a=gap then 0 else 1) + bonus a xs + count xs

def charge (k : Carry) (xs : List Level) : ℕ :=
  if watch xs k then 1 else 0

theorem step_bound (a e : Level) (k : Carry) (xs : List Level)
    (hp : permits a e) (he : enabled k e) :
    weight e + charge k (a::xs) ≤
      (if a=gap then 0 else 1) + bonus a xs + charge (advance k e) xs := by
  cases a <;> cases e <;> cases k <;>
    simp [permits,enabled,hasOne,weight,charge,bonus,watch,advance] at *
  all_goals split_ifs <;> first | omega | simp_all

theorem upper (xs ys : List Level) (k : Carry) (hw : within xs ys) (hs : Safe k ys) :
    cost ys + charge k xs ≤ count xs := by
  induction xs generalizing ys k with
  | nil =>
    have : ys=[] := hw
    subst ys
    simp [cost,count,charge,watch]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons e ys =>
      obtain ⟨hp,hw'⟩ := hw
      obtain ⟨he,h'⟩ := (safe_cons k e ys).1 hs
      have h := ih ys (advance k e) hw' h'
      have h₁ := step_bound a e k xs hp he
      simp only [cost,count]
      omega

def choice (a : Level) (xs : List Level) : Level :=
  if a=both ∧ watch xs full then one else a

def chosen : List Level → List Level
  | [] => []
  | a::xs => choice a xs :: chosen xs

theorem step_choice (a : Level) (xs : List Level) (k : Carry)
    (h : watch (a::xs) k = false) :
    permits a (choice a xs) ∧ enabled k (choice a xs) ∧
    watch xs (advance k (choice a xs)) = false ∧
    weight (choice a xs) = (if a=gap then 0 else 1) + bonus a xs := by
  cases a <;> cases k <;> cases hx : watch xs full <;>
    simp [watch,choice,advance,permits,enabled,hasOne,weight,bonus,hx] at *
  all_goals assumption

theorem realizes (xs : List Level) (k : Carry) (h : watch xs k = false) :
    within xs (chosen xs) ∧ Safe k (chosen xs) ∧ cost (chosen xs) = count xs := by
  induction xs generalizing k with
  | nil =>
    refine ⟨rfl,?_,rfl⟩
    intro x y hx hy _ _
    exact Eq.trans (show x=[] from hx) (show y=[] from hy).symm
  | cons a xs ih =>
    obtain ⟨hp,he,hnext,hc⟩ := step_choice a xs k h
    obtain ⟨hw,hs,hc'⟩ := ih (advance k (choice a xs)) hnext
    exact ⟨⟨hp,hw⟩,(safe_cons _ _ _).2 ⟨he,hs⟩,by simp only [chosen,cost,count,hc,hc']⟩

def Unique (xs : List Level) : Prop :=
  ∀ x y, fits xs x → fits xs y → value x = value y → x=y

theorem no_collision (xs : List Level) : Unique xs ↔ Safe clear xs := by
  unfold Safe Unique
  simp only [radius, Nat.add_zero]
  exact ⟨fun h x y hx hy le ge => h x y hx hy (le_antisymm le ge),
    fun h x y hx hy eq => h x y hx hy eq.le eq.ge⟩

def achievable (xs : List Level) : Set ℕ :=
  {n | ∃ ys, within xs ys ∧ Unique ys ∧ cost ys = n}

theorem sharp (xs : List Level) : IsGreatest (achievable xs) (count xs) := by
  obtain ⟨hw,hs,hc⟩ := realizes xs clear (watch_clear xs)
  refine ⟨⟨chosen xs,hw,(no_collision _).2 hs,hc⟩,?_⟩
  rintro n ⟨ys,hy,hu,rfl⟩
  exact (Nat.le_add_right _ _).trans (upper xs ys clear hy ((no_collision _).1 hu))

#print axioms safe_cons
#print axioms step_bound
#print axioms upper
#print axioms realizes
#print axioms no_collision
#print axioms sharp
end HistogramBits


/-!
Lift the sharp bound from normalized levels to *labelled* offered bits.
An index belongs to the unit or triple side of one level. The same index may
be used at another level or on the other side. The set chosen for erasure is
fixed before the bits and the observed sum are supplied. A word of hidden
bits is the subset of erased positions whose values are one.
-/
namespace HistogramBits
namespace Labels
open Level

abbrev Slots (α : Type) := Finset α × Finset α
variable {α : Type}

def part (q p : Slots α) : Prop := q.1 ⊆ p.1 ∧ q.2 ⊆ p.2

def contained : List (Slots α) → List (Slots α) → Prop
  | [], ys => ys = []
  | _::_, [] => False
  | p::xs, q::ys => part q p ∧ contained xs ys

def thin (p : Slots α) : Prop := p.1.card ≤ 1 ∧ p.2.card ≤ 1

def sparse : List (Slots α) → Prop
  | [] => True
  | p::xs => thin p ∧ sparse xs

def level (p : Slots α) : Level :=
  if p.1.card = 0 then (if p.2.card = 0 then gap else three)
  else (if p.2.card = 0 then one else both)

def units (p : Slots α) : ℕ := p.1.card + 3*p.2.card

def size : List (Slots α) → ℕ
  | [] => 0
  | p::xs => p.1.card + p.2.card + size xs

def free (xs : List (Slots α)) : Prop :=
  ∀ y z, contained xs y → contained xs z →
    value (y.map units) = value (z.map units) → y=z

theorem downward {p q : Slots α} (hp : thin p) (h : part q p) : thin q :=
  ⟨(Finset.card_le_card h.1).trans hp.1,(Finset.card_le_card h.2).trans hp.2⟩

theorem normalize_part {p q : Slots α} (h : part q p) :
    permits (level p) (level q) := by
  have ha := Finset.card_le_card h.1
  have hb := Finset.card_le_card h.2
  unfold level permits
  split_ifs <;> simp <;> omega

theorem normalize_word {xs ys : List (Slots α)} (h : contained xs ys) :
    within (xs.map level) (ys.map level) := by
  induction xs generalizing ys with
  | nil =>
    have : ys=[] := h
    subst ys
    exact rfl
  | cons p xs ih =>
    cases ys with
    | nil => contradiction
    | cons q ys =>
      obtain ⟨h,h'⟩ := h
      exact ⟨normalize_part h,ih h'⟩

theorem singleton_choice {s : Finset α} (h : 0 < s.card) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = 1 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp h
  exact ⟨{x},Finset.singleton_subset_iff.mpr hx,Finset.card_singleton _⟩

theorem lift_part (p : Slots α) (e : Level) (h : permits (level p) e) :
    ∃ q, part q p ∧ thin q ∧ level q = e := by
  cases e with
  | gap => exact ⟨(∅,∅),by simp [part,thin,level]⟩
  | one =>
    have ha : 0 < p.1.card := by
      unfold permits level at h
      split_ifs at h <;> simp at h <;> omega
    obtain ⟨a,hs,hc⟩ := singleton_choice ha
    exact ⟨(a,∅),by simp [part,thin,level,hc,hs]⟩
  | three =>
    have hb : 0 < p.2.card := by
      unfold permits level at h
      split_ifs at h <;> simp at h <;> omega
    obtain ⟨b,hs,hc⟩ := singleton_choice hb
    exact ⟨(∅,b),by simp [part,thin,level,hc,hs]⟩
  | both =>
    have hh : 0 < p.1.card ∧ 0 < p.2.card := by
      unfold permits level at h
      split_ifs at h <;> simp at h
      omega
    obtain ⟨a,hs,hc⟩ := singleton_choice hh.1
    obtain ⟨b,ht,hd⟩ := singleton_choice hh.2
    exact ⟨(a,b),by simp [part,thin,level,hs,ht,hc,hd]⟩

theorem lift_word {xs : List (Slots α)} {es : List Level}
    (h : within (xs.map level) es) :
    ∃ ys, contained xs ys ∧ sparse ys ∧ ys.map level=es := by
  induction xs generalizing es with
  | nil =>
    have : es=[] := h
    subst es
    exact ⟨[],rfl,trivial,rfl⟩
  | cons p xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨hp,he⟩ := h
      obtain ⟨q,hq,hthin,hlevel⟩ := lift_part p e hp
      obtain ⟨ys,hy,hsmall,hmap⟩ := ih he
      exact ⟨q::ys,⟨hq,hy⟩,⟨hthin,hsmall⟩,by simp [hlevel,hmap]⟩

theorem thin_count {xs : List (Slots α)} (h : sparse xs) :
    size xs = cost (xs.map level) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨⟨ha,hb⟩,ht⟩ := h
    simp only [size,List.map,cost,ih ht,level]
    split_ifs <;> simp only [weight] <;> omega

theorem represents {p q : Slots α} (hp : thin p) (h : part q p) :
    digit (level p) (units q) := by
  have ha := Finset.card_le_card h.1
  have hb := Finset.card_le_card h.2
  obtain ⟨ha',hb'⟩ := hp
  unfold level units
  split_ifs <;> simp only [digit] <;> omega

def symbol : Level → ℕ
  | gap => 0
  | one => 1
  | three => 3
  | both => 4

theorem encode (p : Slots α) (h : thin p) : units p = symbol (level p) := by
  obtain ⟨ha,hb⟩ := h
  unfold level units
  split_ifs <;> simp only [symbol] <;> omega

theorem lift_digit (p : Slots α) (n : ℕ) (h : digit (level p) n) :
    ∃ q, part q p ∧ units q = n := by
  have : ∃ e, permits (level p) e ∧ symbol e = n := by
    cases hp : level p <;> rw [hp] at h <;> simp only [digit] at h
    · exact ⟨gap,Or.inl rfl,h.symm⟩
    · rcases h with rfl|rfl
      · exact ⟨gap,Or.inl rfl,rfl⟩
      · exact ⟨one,Or.inr (Or.inl rfl),rfl⟩
    · rcases h with rfl|rfl
      · exact ⟨gap,Or.inl rfl,rfl⟩
      · exact ⟨three,Or.inr (Or.inl rfl),rfl⟩
    · rcases h with rfl|rfl|rfl|rfl
      · exact ⟨gap,Or.inl rfl,rfl⟩
      · exact ⟨one,Or.inr (Or.inr rfl),rfl⟩
      · exact ⟨three,Or.inr (Or.inr rfl),rfl⟩
      · exact ⟨both,Or.inr (Or.inr rfl),rfl⟩
  obtain ⟨e,he,rfl⟩ := this
  obtain ⟨q,hq,hthin,rfl⟩ := lift_part p e he
  exact ⟨q,hq,encode q hthin⟩


theorem choices {xs : List (Slots α)} {ns : List ℕ}
    (h : fits (xs.map level) ns) : ∃ ys, contained xs ys ∧ ys.map units=ns := by
  induction xs generalizing ns with
  | nil =>
    have : ns=[] := h
    subst ns
    exact ⟨[],rfl,rfl⟩
  | cons p xs ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨hd,hf⟩ := h
      obtain ⟨q,hq,rfl⟩ := lift_digit p n hd
      obtain ⟨ys,hy,rfl⟩ := ih hf
      exact ⟨q::ys,⟨hq,hy⟩,rfl⟩

theorem unique {xs : List (Slots α)} (h : free xs) : Unique (xs.map level) := by
  intro u v hu hv eq
  obtain ⟨y,hy,rfl⟩ := choices hu
  obtain ⟨z,hz,rfl⟩ := choices hv
  rw [h _ _ hy hz eq]

theorem realizable (xs : List (Slots α)) : ∃ ys, contained xs ys := by
  obtain ⟨u,hu⟩ := exists_input (xs.map level)
  obtain ⟨y,hy,_⟩ := choices hu
  exact ⟨y,hy⟩

theorem no_duplicate {xs : List (Slots α)} (h : free xs) : sparse xs := by
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨ys,hys⟩ := realizable xs
    have same : ∀ q r, part q p → part r p → units q = units r → q = r := by
      intro q r hq hr hu
      exact (List.cons.inj (h (q::ys) (r::ys) ⟨hq,hys⟩ ⟨hr,hys⟩
        (by simp [value,hu]))).1
    have bound : thin p := by
      constructor
      · apply Finset.card_le_one.mpr
        intro i hi j hj
        have eq := same ({i},∅) ({j},∅) (by simp [part,hi]) (by simp [part,hj])
          (by simp [units])
        simpa using eq
      · apply Finset.card_le_one.mpr
        intro i hi j hj
        have eq := same (∅,{i}) (∅,{j}) (by simp [part,hi]) (by simp [part,hj])
          (by simp [units])
        simpa using eq
    refine ⟨bound,ih ?_⟩
    intro y z hy hz hv
    have he : part (∅,∅) p := by simp [part]
    exact (List.cons.inj (h ((∅,∅)::y) ((∅,∅)::z) ⟨he,hy⟩ ⟨he,hz⟩
        (by simp [value,hv]))).2

theorem read_part {p s t : Finset α} (hp : p.card ≤ 1) (hs : s ⊆ p)
    (ht : t ⊆ p) (e : s.card=t.card) : s=t := by
  rcases Nat.eq_zero_or_pos s.card with h|h
  · rw [Finset.card_eq_zero.mp h,Finset.card_eq_zero.mp (e.symm.trans h)]
  · exact (Finset.eq_of_subset_of_card_le hs (hp.trans h)).trans
      (Finset.eq_of_subset_of_card_le ht (by omega)).symm

theorem read_digit {p q r : Slots α} (hp : thin p) (hq : part q p) (hr : part r p)
    (he : units q = units r) : q=r := by
  obtain ⟨hu,hv⟩ := downward hp hq
  obtain ⟨hw,hz⟩ := downward hp hr
  unfold units at he
  exact Prod.ext (read_part hp.1 hq.1 hr.1 (by omega))
                 (read_part hp.2 hq.2 hr.2 (by omega))

theorem image {xs ys : List (Slots α)} (h : sparse xs) (hy : contained xs ys) :
    fits (xs.map level) (ys.map units) := by
  induction xs generalizing ys with
  | nil =>
    have : ys=[] := hy
    subst ys
    exact rfl
  | cons p xs ih =>
    cases ys with
    | nil => contradiction
    | cons q ys =>
      obtain ⟨hp,hs⟩ := h
      obtain ⟨hq,hy'⟩ := hy
      exact ⟨represents hp hq,ih hs hy'⟩

theorem injective {xs ys zs : List (Slots α)} (h : sparse xs)
    (hy : contained xs ys) (hz : contained xs zs) (he : ys.map units = zs.map units) :
    ys=zs := by
  induction xs generalizing ys zs with
  | nil => exact (show ys=[] from hy).trans (show zs=[] from hz).symm
  | cons p xs ih =>
    cases ys with
    | nil => contradiction
    | cons q ys =>
      cases zs with
      | nil => contradiction
      | cons r zs =>
        obtain ⟨hp,hs⟩ := h
        obtain ⟨hq,hy'⟩ := hy
        obtain ⟨hr,hz'⟩ := hz
        simp only [List.map,List.cons.injEq] at he
        rw [read_digit hp hq hr he.1, ih hs hy' hz' he.2]

theorem criterion (xs : List (Slots α)) :
    free xs ↔ sparse xs ∧ Unique (xs.map level) := by
  refine ⟨fun h => ⟨no_duplicate h,unique h⟩,?_⟩
  rintro ⟨hs,hu⟩ ys zs hy hz he
  exact injective hs hy hz (hu _ _ (image hs hy) (image hs hz) he)

def attainable (xs : List (Slots α)) : Set ℕ :=
  {n | ∃ ys, contained xs ys ∧ free ys ∧ size ys = n}

theorem reduction (xs : List (Slots α)) :
    attainable xs = achievable (xs.map level) := by
  ext n
  constructor
  · rintro ⟨ys,hy,hfree,rfl⟩
    exact ⟨ys.map level,normalize_word hy,unique hfree,(thin_count (no_duplicate hfree)).symm⟩
  · rintro ⟨es,he,hu,rfl⟩
    obtain ⟨ys,hy,hs,rfl⟩ := lift_word he
    exact ⟨ys,hy,(criterion _).mpr ⟨hs,hu⟩,thin_count hs⟩

theorem optimum (xs : List (Slots α)) :
    IsGreatest (attainable xs) (count (xs.map level)) := by
  rw [reduction]
  exact sharp _

#print axioms no_duplicate
#print axioms criterion
#print axioms reduction
#print axioms optimum

end Labels
end HistogramBits
