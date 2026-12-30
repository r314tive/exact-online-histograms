import Rows
import Mathlib.Data.Finset.Max

/-!
The online sample rank witness. The list records the supports of
one minor, with its rows and columns both put in pivot order.
The external exporter checks the link with the two JSON tables.
-/
namespace ExactWidth.Staircase
open ExactWidth.Rows
variable {F I J : Type*} [Field F]

theorem staircase {s : Finset I} {t : Finset J} {R : I → J → F}
    (height : I → ℕ) (pivot : I → J) (inside : ∀ i ∈ s, pivot i ∈ t)
    (diag : ∀ i ∈ s, R i (pivot i) ≠ 0)
    (zero : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → height j ≤ height i → R j (pivot i) = 0) :
    Independent s t R := by
  classical
  intro w hw i hi
  by_contra hn
  let z := s.filter (fun j => w j ≠ 0)
  have nonempty : z.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨a,ha,top⟩ := Finset.exists_max_image z height nonempty
  have as := (Finset.mem_filter.mp ha).1
  have neq := (Finset.mem_filter.mp ha).2
  have h := hw _ (inside a as)
  unfold mix at h
  rw [Finset.sum_eq_single_of_mem a as] at h
  · exact mul_ne_zero neq (diag a as) h
  · intro j hj ne
    by_cases hn' : w j = 0
    · simp [hn']
    have haz : j ∈ z := Finset.mem_filter.mpr ⟨hj,hn'⟩
    rw [zero a as j hj ne (top j haz), mul_zero]

def good (k : ℕ) : List (List ℕ) → Bool
  | [] => true
  | l :: ls => l.contains k && l.all (fun n => decide (n ≤ k)) && good (k+1) ls

theorem decode {k : ℕ} {ls : List (List ℕ)} (h : good k ls = true)
    {i : ℕ} (hi : i < ls.length) :
    k+i ∈ ls.getD i [] ∧ ∀ j ∈ ls.getD i [], j ≤ k+i := by
  induction ls generalizing i k with
  | nil => simp at hi
  | cons l rest ih =>
    simp only [good, Bool.and_eq_true, List.contains_iff_mem,
      List.all_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa [List.getD] using h.1
    | succ i =>
      have lt : i < rest.length := by simpa using hi
      have step := ih h.2 lt
      have e : k + i.succ = k + 1 + i := by omega
      rw [e]
      simpa only [List.getD, List.getElem?_cons_succ] using step

theorem triangular {n : ℕ} {ls : List (List ℕ)}
    (len : ls.length = n) (ok : good 0 ls = true) (R : ℕ → ℕ → F)
    (support : ∀ i < n, ∀ j < n, R i j ≠ 0 ↔ j ∈ ls.getD i []) :
    Independent (Finset.range n) (Finset.range n) R := by
  apply staircase (fun i => i) (fun i => i) (fun _ hi => hi)
  · intro i hi
    have lt := Finset.mem_range.mp hi
    apply (support i lt i lt).mpr
    simpa only [zero_add] using (decode ok (i:=i) (by rwa [len])).1
  · intro i hi j hj ne le
    by_contra hn
    have lt := Finset.mem_range.mp hj
    have e := (support j lt i (Finset.mem_range.mp hi)).mp hn
    have u := (decode ok (i:=j) (by rwa [len])).2 _ e
    omega

def second (p : List ℕ) (k : ℕ) : List (List ℕ) → Bool
  | [] => true
  | l :: ls => l.contains k &&
    l.all (fun n => decide (n = k ∨ (n ∈ p ∧ k ∉ p))) && second p (k+1) ls

theorem separate {p : List ℕ} {k : ℕ} {ls : List (List ℕ)} (h : second p k ls = true)
    {i : ℕ} (hi : i < ls.length) :
    k+i ∈ ls.getD i [] ∧ ∀ j ∈ ls.getD i [], j = k+i ∨ (j ∈ p ∧ k+i ∉ p) := by
  induction ls generalizing i k with
  | nil => simp at hi
  | cons l rest ih =>
    simp only [second, Bool.and_eq_true, List.contains_iff_mem,
      List.all_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa [List.getD] using h.1
    | succ i =>
      have lt : i < rest.length := by simpa using hi
      have step := ih h.2 lt
      have e : k + i.succ = k + 1 + i := by omega
      rw [e]
      simpa only [List.getD, List.getElem?_cons_succ] using step

theorem splitRows {n : ℕ} {ls : List (List ℕ)} {p : List ℕ}
    (len : ls.length = n) (ok : second p 0 ls = true) (R : ℕ → ℕ → F)
    (support : ∀ i < n, ∀ j < n, R i j ≠ 0 ↔ j ∈ ls.getD i []) :
    Independent (Finset.range n) (Finset.range n) R := by
  let height := fun i : ℕ => if i ∈ p then 0 else 1
  apply staircase height (fun i => i) (fun _ hi => hi)
  · intro i hi
    have lt := Finset.mem_range.mp hi
    apply (support i lt i lt).mpr
    simpa only [zero_add] using (separate ok (i:=i) (by rwa [len])).1
  · intro i hi j hj ne le
    by_contra hn
    have lt := Finset.mem_range.mp hj
    have e := (support j lt i (Finset.mem_range.mp hi)).mp hn
    have u := (separate ok (i:=j) (by rwa [len])).2 _ e
    simp only [zero_add] at u
    obtain ⟨one,two⟩ := u.resolve_left (Ne.symm ne)
    simp [height,one,two] at le

theorem compose {s : Finset I} {t : Finset J} {K : Type*} {c : Finset K}
    {B : I → J → F} {L : J → K → F}
    (h : Independent s t B) (h' : Independent t c L) :
    Independent s c (fun i => mix t (B i) L) := by
  intro w hw
  apply h
  apply h'
  intro k hk
  rw [shuffle]
  exact hw k hk

def transition : List (List ℕ) := [
  [0],
  [1],
  [2],
  [3],
  [4],
  [5],
  [6],
  [7],
  [8],
  [9],
  [10],
  [11],
  [12],
  [13],
  [14],
  [15],
  [16],
  [17],
  [18],
  [19],
  [20],
  [21],
  [22],
  [23],
  [24],
  [25],
  [26],
  [27],
  [28],
  [29],
  [30],
  [31],
  [32],
  [33],
  [34],
  [35],
  [36],
  [37],
  [38],
  [39],
  [40],
  [41],
  [42],
  [43],
  [44],
  [45],
  [46],
  [47],
  [48],
  [49],
  [50],
  [51],
  [52],
  [53],
  [54],
  [55],
  [56],
  [57],
  [58],
  [59],
  [60],
  [61],
  [62],
  [63],
  [64],
  [65],
  [66],
  [67],
  [68],
  [69],
  [70],
  [71],
  [72],
  [73],
  [74],
  [75],
  [76],
  [77],
  [78],
  [79],
  [80],
  [81],
  [82],
  [83],
  [84],
  [85],
  [86],
  [87],
  [88],
  [89],
  [90],
  [91],
  [92],
  [93],
  [1, 4, 82, 94],
  [83, 95],
  [22, 96],
  [84, 97],
  [91, 98],
  [18, 99],
  [34, 100],
  [37, 101],
  [44, 46, 87, 102],
  [87, 90, 103],
  [48, 49, 91, 104],
  [59, 88, 105],
  [60, 90, 106],
  [59, 91, 107],
  [83, 108],
  [85, 109],
  [86, 110],
  [14, 111],
  [14, 86, 112],
  [21, 84, 113],
  [24, 84, 114],
  [83, 115],
  [84, 116],
  [52, 117],
  [57, 88, 118],
  [58, 89, 90, 119],
  [18, 19, 22, 85, 120],
  [29, 30, 32, 86, 121],
  [11, 82, 84, 94, 108, 111, 122],
  [5, 95, 109, 123],
  [2, 3, 110, 124],
  [2, 4, 111, 125],
  [7, 98, 112, 126],
  [11, 113, 127],
  [10, 23, 83, 108, 109, 110, 114, 128],
  [15, 100, 109, 115, 129],
  [13, 29, 110, 130],
  [13, 30, 111, 131],
  [14, 35, 86, 98, 110, 132],
  [16, 37, 111, 133],
  [16, 41, 112, 134],
  [99, 113, 114, 135],
  [100, 115, 136],
  [101, 116, 137],
  [24, 30, 84, 114, 118, 138],
  [39, 85, 91, 100, 115, 139],
  [49, 87, 89, 102, 117, 140],
  [47, 87, 102, 118, 141],
  [52, 88, 89, 91, 104, 117, 142],
  [52, 87, 89, 90, 103, 119, 143],
  [55, 118, 144],
  [56, 57, 68, 89, 91, 118, 145],
  [90, 106, 118, 146],
  [91, 107, 119, 147],
  [60, 119, 148],
  [56, 89, 118, 119, 149],
  [87, 89, 117, 118, 141, 149, 150],
  [56, 89, 118, 144, 149, 151]
]

def responses : List (List ℕ) := [
  [0],
  [1],
  [2],
  [3],
  [4],
  [5],
  [6],
  [7],
  [8],
  [9],
  [10],
  [11],
  [12],
  [13],
  [14],
  [15],
  [16],
  [17],
  [18, 120],
  [19],
  [20, 120],
  [21],
  [22],
  [23, 121],
  [24],
  [25, 92],
  [26, 93],
  [27],
  [28],
  [29, 121],
  [30],
  [31, 92, 121],
  [32],
  [33, 93],
  [34, 92],
  [35],
  [36],
  [37, 93],
  [38],
  [39],
  [40],
  [41],
  [42],
  [43],
  [44],
  [45],
  [46],
  [47],
  [48],
  [49],
  [50],
  [51],
  [52],
  [53],
  [54],
  [55],
  [56],
  [57],
  [58],
  [59],
  [60],
  [61],
  [62],
  [63],
  [64],
  [65],
  [66],
  [67],
  [68],
  [69],
  [70],
  [71],
  [72],
  [73],
  [74],
  [75],
  [76],
  [77],
  [78],
  [79],
  [80],
  [81],
  [82],
  [83],
  [84],
  [85],
  [86],
  [87],
  [88],
  [89],
  [90],
  [91],
  [92],
  [93],
  [94],
  [95, 120],
  [96],
  [97],
  [98],
  [99],
  [100],
  [101],
  [102],
  [103],
  [104],
  [105],
  [106],
  [107],
  [108],
  [109],
  [110],
  [111],
  [112],
  [113],
  [114],
  [115],
  [116],
  [117],
  [118],
  [119],
  [120],
  [121],
  [122],
  [123],
  [124],
  [125],
  [126],
  [127],
  [128],
  [129],
  [121, 130],
  [131],
  [92, 132],
  [93, 133],
  [134],
  [135],
  [120, 136],
  [137],
  [138],
  [139],
  [140],
  [141],
  [142],
  [143],
  [144],
  [145],
  [146],
  [147],
  [148],
  [149],
  [150],
  [151]
]

def primary : List ℕ := [82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 149]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem pattern : transition.length = 152 ∧ responses.length = 152 ∧
    good 0 transition = true ∧ second primary 0 responses = true := by
  decide +kernel

abbrev ids := Finset.range 152

def Shape (R : ℕ → ℕ → F) (ls : List (List ℕ)) : Prop :=
  ∀ i < 152, ∀ j < 152, R i j ≠ 0 ↔ j ∈ ls.getD i []

theorem minor {T L : ℕ → ℕ → F}
    (ht : Shape T transition) (hl : Shape L responses) :
    Independent ids ids (fun i => mix ids (T i) L) := by
  exact compose (triangular pattern.1 pattern.2.2.1 T ht)
    (splitRows pattern.2.1 pattern.2.2.2 L hl)

variable {T L : ℕ → ℕ → F}
    {t : Finset I} {c : Finset J} {B : ℕ → I → F} {D : I → J → F} {pick : ℕ → J}

theorem transfer (ht : Shape T transition) (hl : Shape L responses)
    (chosen : ∀ j ∈ ids, pick j ∈ c)
    (eq : ∀ i ∈ ids, ∀ j ∈ ids, mix t (B i) D (pick j) = mix ids (T i) L j) :
    Independent ids c (fun i => mix t (B i) D) := by
  intro w hw
  apply minor ht hl
  intro k hk
  suffices mix ids w (fun i => mix ids (T i) L) k =
      mix ids w (fun i => mix t (B i) D) (pick k) from this.trans (hw _ (chosen k hk))
  exact Finset.sum_congr rfl fun i hi => congrArg (w i * ·) (eq i hi k hk).symm

theorem atLeast (ht : Shape T transition) (hl : Shape L responses)
    (chosen : ∀ j ∈ ids, pick j ∈ c)
    (eq : ∀ i ∈ ids, ∀ j ∈ ids, mix t (B i) D (pick j) = mix ids (T i) L j) :
    152 ≤ t.card := by
  simpa only [ids,Finset.card_range] using size (pullback (transfer ht hl chosen eq))

theorem extra {M : Type*} {R P : I → J → F}
    (ht : Shape T transition) (hl : Shape L responses)
    (chosen : ∀ j ∈ ids, pick j ∈ c)
    (eq : ∀ i ∈ ids, ∀ j ∈ ids, mix t (B i) D (pick j) = mix ids (T i) L j)
    (base : Finset M) (constant : M → I → F) (a : M → F) (x : I → F)
    (centre : ∀ k ∈ c, mix t x D k = mix base a (fun i => mix t (constant i) D) k)
    (agree : ∀ i ∈ base, ∀ k ∈ c, mix t (constant i) R k = mix t (constant i) P k)
    (different : ∃ k ∈ c, mix t x R k ≠ mix t x P k) :
    153 ≤ t.card := by
  simpa only [ids,Finset.card_range] using
    switching (transfer ht hl chosen eq) base constant a x centre agree different

#print axioms staircase
#print axioms decode
#print axioms triangular
#print axioms separate
#print axioms splitRows
#print axioms compose
#print axioms pattern
#print axioms minor
#print axioms transfer
#print axioms atLeast
#print axioms extra
end ExactWidth.Staircase
