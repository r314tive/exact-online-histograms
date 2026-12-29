import Sparse.Half

/-! Six aligned words share each shuffle shift.  A regular mask reads
only from its own block even when the shift is applied before extraction.
The quick link path accepts only an exact singleton image or two empty
bags. General inputs retain the original two-sided coefficient test. -/
namespace CF6753.Sparse.Whole
open Packed Wide
open Shuffle (Shift)

set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

def regular (ss : Shuffle.Plan) : Bool :=
  ss.all fun s => decide (128*s.src ≤ 16128 ∧ 128*s.dst ≤ 16128 ∧
    s.mask < 2^(16128-128*s.src) ∧ s.mask < 2^(16128-128*s.dst))

theorem regular0 : regular Shuffle.plan0 = true := by decide +kernel
theorem regular1 : regular Shuffle.plan1 = true := by decide +kernel
theorem regular2 : regular Shuffle.plan2 = true := by decide +kernel
theorem regular3 : regular Shuffle.plan3 = true := by decide +kernel

theorem block_bits : block = 2^16128 := by decide +kernel

theorem bundled {xs : List ℕ} (h : ∀ x ∈ xs, x < block) {i : ℕ} (hi : i < xs.length) :
    part (bundle xs) i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have hb : a < block := h a (by simp)
    cases i with
    | zero => rw [bundle,part_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]; rfl
    | succ i =>
      rw [bundle,part_succ,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hb,Nat.zero_add]
      exact ih (fun x hx => h x (by simp [hx])) (by simpa using hi)

theorem part_lt (x i : ℕ) : part x i < block := Nat.mod_lt _ bp

def align (σ : Equiv.Perm A) (y : ℕ) : ℕ :=
  Wide.join (part y 0) fun a => part y ((σ a).val+1)

theorem join_rows (s : ℕ) (r : A → ℕ) (hs : s < block) (hr : ∀ a, r a < block) :
    part (Wide.join s r) 0 = s ∧
    ∀ a : A, part (Wide.join s r) (a.val+1) = r a := by
  have h : ∀ x ∈ [s,r 0,r 1,r 2,r 3,r 4], x < block := by
    intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs
    all_goals exact hr _
  constructor
  · exact bundled h (by decide : 0 < 6)
  · intro a
    unfold Wide.join
    rw [bundled h (by simp; omega)]
    fin_cases a <;> rfl

theorem align_rows (σ : Equiv.Perm A) (y : ℕ) :
    part (align σ y) 0 = part y 0 ∧
    ∀ a : A, part (align σ y) (a.val+1) = part y ((σ a).val+1) :=
  join_rows (part y 0) (fun a => part y ((σ a).val+1)) (part_lt _ _) (fun _ => part_lt _ _)

def spread (m : ℕ) : ℕ := bundle [m,m,m,m,m,m]

theorem spread_part {m i : ℕ} (hm : m < block) (hi : i < 6) :
    part (spread m) i = m := by
  have h : ∀ x ∈ [m,m,m,m,m,m], x < block := by simpa using hm
  rw [spread,bundled h hi]
  have h' := List.getElem_mem (l := [m,m,m,m,m,m]) hi
  simp only [List.mem_cons,List.mem_nil_iff,or_false,or_self] at h'
  exact h'

theorem shift_part (x i k : ℕ) {m : ℕ} (hi : i < 6) (hk : k ≤ 16128)
    (hm : m < 2^(16128-k)) :
    part ((x >>> k) &&& spread m) i = ((part x i) >>> k) &&& m := by
  have hmb : m < block := by
    rw [block_bits]
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  rw [part_and,spread_part hmb hi]
  have hs : part x i >>> k = part (x >>> k) i % 2^(16128-k) := by
    have e : block = 2^k * 2^(16128-k) := by rw [← Nat.pow_add,Nat.add_sub_of_le hk,block_bits]
    rw [part,part,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
      Nat.mod_mod_of_dvd _ (show 2^(16128-k) ∣ block by rw [e]; exact dvd_mul_left _ _)]
    conv => lhs; arg 1; arg 2; rw [e]
    rw [Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm (block^i)]
  rw [hs]
  calc
    _ = (part (x >>> k) i &&& m) % 2^(16128-k) :=
      (Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right hm)).symm
    _ = _ := by rw [Nat.and_mod_two_pow,Nat.mod_eq_of_lt hm]

def matching (ss : Shuffle.Plan) (x y : ℕ) : Bool :=
  ss.all fun s =>
    let m := spread s.mask
    ((x >>> (128*s.src)) &&& m) == ((y >>> (128*s.dst)) &&& m)

theorem extract {ss : Shuffle.Plan} {x y : ℕ} (hr : regular ss = true)
    (h : matching ss x y = true) {i : ℕ} (hi : i < 6) :
    Shuffle.matchesWord ss (part x i) (part y i) = true := by
  rw [Shuffle.matchesWord,Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro s hs
  have hv := of_decide_eq_true (List.all_eq_true.mp hr s hs)
  have he := congrArg (fun z => part z i) (eq_of_beq (List.all_eq_true.mp h s hs))
  simp only [shift_part _ _ _ hi hv.1 hv.2.2.1,shift_part _ _ _ hi hv.2.1 hv.2.2.2] at he
  exact beq_iff_eq.mpr he

variable {N K : ℕ}

def links (ρ : Equiv.Perm (Fin N)) : Bag (Fin N) → Bag (Fin N) → Bool
  | [], [] => true
  | [(x,m)], [(y,n)] => ((ρ x).val == y.val) && (m == n)
  | b,c => Shuffle.sameBag ρ b c

theorem links_sound {ρ : Equiv.Perm (Fin N)} {b c : Bag (Fin N)}
    (h : links ρ b c = true) : Shuffle.sameBag ρ b c = true := by
  unfold links at h
  split at h
  · rfl
  · rename_i x m y n
    simp only [Bool.and_eq_true,beq_iff_eq,← Fin.ext_iff] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [Shuffle.sameBag,Bag.coeff]
  · exact h

def row (σ : Equiv.Perm A) (ρ : Equiv.Perm (Fin N)) (ss : Shuffle.Plan)
    (b c : Atom (Fin N)) : Bool :=
  b.scale == c.scale &&
  matching ss b.payload (align σ c.payload) &&
  links ρ b.sk c.sk &&
  Numeric.axes.all fun a => links ρ (b.rd a) (c.rd (σ a))

theorem row_sound {σ : Equiv.Perm A} {ρ : Equiv.Perm (Fin N)} {ss : Shuffle.Plan}
    {b c : Atom (Fin N)} (hr : regular ss = true)
    (h : row σ ρ ss b c = true) : Shuffle.sameRow σ ρ ss b.toRow c.toRow = true := by
  simp only [row,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨hb,hm⟩,hs⟩,hd⟩ := h
  have ha := align_rows σ c.payload
  have hsk := extract hr hm (by decide : 0 < 6)
  rw [ha.1] at hsk
  simp only [Shuffle.sameRow,Shuffle.sameBranch,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨hb,hsk,links_sound hs⟩, fun a hmem => ⟨?_,links_sound (hd a hmem)⟩⟩
  have hrd := extract hr hm (by omega : a.val+1 < 6)
  rw [ha.2] at hrd
  exact hrd

variable (t : Plan N K) (i j : A) (f : Fin N → Fin N) (hi : Function.Involutive f)

def half (ss : Shuffle.Plan) (p : Fin N) : Bool :=
  if p.val ≤ (f p).val then
    row (Equiv.swap i j) (Auto.invol f hi) ss (t.atom p) (t.atom (f p))
  else true

theorem half_sound {ss : Shuffle.Plan} (hr : regular ss = true)
    (hc : Batch.Block (half t i j f hi ss) 0 N) :
    Batch.Block (Auto.half t.tab i j f hi ss) 0 N := by
  intro p h0 hn
  have h := hc p h0 hn
  rw [half] at h
  rw [Auto.half]
  split
  · rename_i hp
    rw [if_pos hp] at h
    exact row_sound hr h
  · rfl

def halfGen {i j : A} {f : Fin N → Fin N} {ss : Shuffle.Plan}
    (hi : Function.Involutive f) (hv : Shuffle.valid ss (Equiv.swap i j) = true)
    (hr : regular ss = true)
    (hc : Batch.Block (half t i j f hi ss) 0 N) : Auto.group t.tab :=
  Auto.halfGen t.tab hi hv (half_sound t i j f hi hr hc)

/-! The second implementation exchanges only the two displaced read
blocks. Each compiled plan may be checked once before processing rows. -/

def get (x k : ℕ) : ℕ := (x >>> (16128*k)) &&& (block-1)

theorem get_part (x k : ℕ) : get x k = part x k := by
  rw [get,part,block_bits,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]

theorem part_xor (x y i : ℕ) :
    part (x ^^^ y) i = part x i ^^^ part y i := by
  simp only [part,block_bits,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem part_put {x : ℕ} (h : x < block) (i j : ℕ) :
    part (x <<< (16128*i)) j = if j = i then x else 0 := by
  rw [← get_part,get,block_bits,Nat.and_two_pow_sub_one_eq_mod]
  rw [block_bits] at h
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
  by_cases hk : k < 16128
  · rw [decide_eq_true hk,Bool.true_and]
    by_cases hj : j = i
    · subst j
      simp
    rw [if_neg hj]
    by_cases hl : j < i
    · rw [decide_eq_false (by omega : ¬16128*j+k ≥ 16128*i)]
      simp
    · have he := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega : 16128 ≤ 16128*j+k-16128*i)))
      rw [he]
      simp
  · rw [decide_eq_false hk,Bool.false_and]
    split
    · exact (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hk)))).symm
    · simp

def transpose (i j : A) (y : ℕ) : ℕ :=
  let u := i.val+1
  let v := j.val+1
  let d := get y u ^^^ get y v
  y ^^^ (d <<< (16128*u)) ^^^ (d <<< (16128*v))

theorem transpose_part (i j : A) (y k : ℕ) :
    part (transpose i j y) k =
      part y (if k = i.val+1 then j.val+1 else if k = j.val+1 then i.val+1 else k) := by
  have hd : (part y (i.val+1) ^^^ part y (j.val+1)) < block := by
    rw [block_bits]
    apply Nat.xor_lt_two_pow <;> rw [← block_bits] <;> exact part_lt _ _
  simp only [transpose,get_part,part_xor,part_put hd]
  by_cases hi : k = i.val+1
  · rw [if_pos hi,if_pos hi]
    by_cases hj : k = j.val+1
    · rw [if_pos hj,← hi,← hj,Nat.xor_self,Nat.xor_zero,Nat.xor_zero]
    · rw [if_neg hj,Nat.xor_zero,hi,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rw [if_neg hi,if_neg hi,Nat.xor_zero]
    by_cases hj : k = j.val+1
    · rw [if_pos hj,if_pos hj,hj,Nat.xor_comm (part y (i.val+1)),← Nat.xor_assoc,
        Nat.xor_self,Nat.zero_xor]
    · rw [if_neg hj,if_neg hj,Nat.xor_zero]

theorem transpose_rows (i j : A) (y : ℕ) :
    part (transpose i j y) 0 = part y 0 ∧
    ∀ a : A, part (transpose i j y) (a.val+1) = part y (((Equiv.swap i j) a).val+1) := by
  constructor
  · rw [transpose_part,if_neg (by omega),if_neg (by omega)]
  · intro a
    rw [transpose_part,Equiv.swap_apply_def]
    by_cases hai : a = i
    · rw [if_pos hai,if_pos (by rw [hai])]
    · rw [if_neg hai,if_neg (show a.val+1 ≠ i.val+1 from fun e => hai (Fin.ext (Nat.add_right_cancel e)))]
      by_cases haj : a = j
      · rw [if_pos haj,if_pos (by rw [haj])]
      · rw [if_neg haj,if_neg (show a.val+1 ≠ j.val+1 from fun e => haj (Fin.ext (Nat.add_right_cancel e)))]

abbrev Code := List (ℕ × ℕ × ℕ)

def compile (ss : Shuffle.Plan) : Code :=
  ss.map fun s => (128*s.src,128*s.dst,spread s.mask)

def run (cs : Code) (x y : ℕ) : Bool :=
  cs.all fun s => ((x >>> s.1) &&& s.2.2) == ((y >>> s.2.1) &&& s.2.2)

theorem run_eq (ss : Shuffle.Plan) (x y : ℕ) :
    run (compile ss) x y = matching ss x y := by
  simp only [run,compile,List.all_map,Function.comp_def,matching]

def quick (cs : Code) (p : Fin N) : Bool :=
  let q := f p
  if p.val ≤ q.val then
    let b := t.atom p
    let c := t.atom q
    let ρ := Auto.invol f hi
    b.scale == c.scale &&
    run cs b.payload (transpose i j c.payload) &&
    links ρ b.sk c.sk &&
    Numeric.axes.all fun a => links ρ (b.rd a) (c.rd (Equiv.swap i j a))
  else true

theorem quick_sound {ss : Shuffle.Plan} {cs : Code}
    (hr : regular ss = true) (hc : cs = compile ss)
    (hb : Batch.Block (quick t i j f hi cs) 0 N) :
    Batch.Block (Auto.half t.tab i j f hi ss) 0 N := by
  subst cs
  intro p h0 hn
  have h := hb p h0 hn
  simp only [quick,run_eq] at h
  rw [Auto.half]
  split
  · rename_i hp
    rw [if_pos hp] at h
    simp only [Bool.and_eq_true,List.all_eq_true] at h
    obtain ⟨⟨⟨hs,hm⟩,hl⟩,hd⟩ := h
    have ha := transpose_rows i j (t.atom (f p)).payload
    have hsk := extract hr hm (by decide : 0 < 6)
    rw [ha.1] at hsk
    simp only [Frame.rowCheck,Shuffle.sameRow,Shuffle.sameBranch,Bool.and_eq_true,List.all_eq_true]
    refine ⟨⟨hs,hsk,links_sound hl⟩, fun a hmem => ⟨?_,links_sound (hd a hmem)⟩⟩
    have hrd := extract hr hm (by omega : a.val+1 < 6)
    rw [ha.2] at hrd
    exact hrd
  · rfl

def quickGen {i j : A} {f : Fin N → Fin N} {ss : Shuffle.Plan} {cs : Code}
    (hi : Function.Involutive f) (hv : Shuffle.valid ss (Equiv.swap i j) = true)
    (hr : regular ss = true) (hc : cs = compile ss)
    (hb : Batch.Block (quick t i j f hi cs) 0 N) : Auto.group t.tab :=
  Auto.halfGen t.tab hi hv (quick_sound t i j f hi hr hc hb)

end CF6753.Sparse.Whole
