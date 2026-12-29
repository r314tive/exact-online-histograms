import extras.Whole
import Sparse.Bucket

/-! Block transfer equality via packed coefficients at absolute destination
indices relative to an untrusted offset. Supports do not have to be ordered.
Neither an inverse table nor an injectivity assumption is needed. -/
namespace CF6753.Sparse.Split
open Packed Bucket
variable {N K : Nat}

def exactAt (l : Nat) (b c : Bag (Fin N)) :=
  let v : Fin N → Nat := fun _ => 1
  let k := fun i : Fin N => i.val - l
  b.all (fun e => decide (l ≤ e.1.val)) &&
  c.all (fun e => decide (l ≤ e.1.val)) &&
  decide (total v b < radix) && decide (total v c < radix) &&
  (word k v b == word k v c)

theorem atIndex (l : Nat) (b : Bag (Fin N)) (i : Fin N)
    (h : b.all (fun e => decide (l ≤ e.1.val)) = true) :
    Bag.coeff b i = if l ≤ i.val then
      readback (fun j => j.val-l) (fun _ => 1) (i.val-l) b else 0 := by
  induction b with
  | nil => simp [Bag.coeff,readback]
  | cons a t ih =>
    obtain ⟨j,n⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Bag.coeff_cons,ih h.2,readback,mul_one]
    by_cases hj : j = i
    · subst j
      simp only [h.1,↓reduceIte]
    · have hji : j.val ≠ i.val := fun e => hj (Fin.ext e)
      by_cases hl : l ≤ i.val
      · simp only [hl,hj,if_neg (show ¬ j.val-l = i.val-l by omega),↓reduceIte]
      · simp [hj,hl]

theorem exactAt_sound {l : Nat} {b c : Bag (Fin N)}
    (h : exactAt l b c = true) (i : Fin N) : Bag.coeff b i = Bag.coeff c i := by
  simp only [exactAt,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hb,hc⟩,ht⟩,hu⟩,he⟩ := h
  rw [atIndex l b i hb,atIndex l c i hc,← read_word _ _ _ _ ht,
      ← read_word _ _ _ _ hu,he]

def links (l : Nat) (ρ : Equiv.Perm (Fin N)) (b c : Bag (Fin N)) :=
  match b,c with
  | [],[] => true
  | [(x,m)],[(y,n)] => ((ρ x).val == y.val) && (m == n)
  | b,c => exactAt l b (Frame.pull ρ c)

theorem links_sound {l : Nat} {ρ : Equiv.Perm (Fin N)} {b c : Bag (Fin N)}
    (h : links l ρ b c = true) : Shuffle.sameBag ρ b c = true := by
  unfold links at h
  split at h
  · exact Whole.links_sound rfl
  · exact Whole.links_sound h
  · have eq := exactAt_sound h
    simp only [Frame.coeff_pull] at eq
    simp only [Shuffle.sameBag,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
    exact ⟨fun x _ => (eq x.1).symm,fun x _ => by rw [eq,Equiv.apply_symm_apply]⟩


open Whole
variable (t : Plan N K) (off : Fin N → ℕ) (i j : A)
  (f : Fin N → Fin N) (hi : Function.Involutive f)

def quick (cs : Code) (p : Fin N) : Bool :=
  let q := f p
  if p.val ≤ q.val then
    let b := t.atom p
    let c := t.atom q
    let ρ := Auto.invol f hi
    b.scale == c.scale &&
    run cs b.payload (transpose i j c.payload) &&
    links (off p) ρ b.sk c.sk &&
    Numeric.axes.all fun a => links (off p) ρ (b.rd a) (c.rd (Equiv.swap i j a))
  else true

theorem quick_sound {ss : Shuffle.Plan} {cs : Code}
    (hr : regular ss = true) (hc : cs = compile ss)
    (hb : Batch.Block (quick t off i j f hi cs) 0 N) :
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
    (hb : Batch.Block (quick t off i j f hi cs) 0 N) : Auto.group t.tab :=
  Auto.halfGen t.tab hi hv (quick_sound t off i j f hi hr hc hb)

end CF6753.Sparse.Split
