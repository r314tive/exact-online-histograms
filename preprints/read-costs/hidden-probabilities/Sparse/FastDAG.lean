import Sparse.FastGoals
/-!
Generate the fixed 5-letter, degree-5 packed polynomial by reusing its
suffix degrees. The recurrence, lengths and equality with the literal
Horner form are checked by Lean. No reliance on generator correctness.
-/
namespace CF6753.Packed
open Numeric
namespace DAG
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def enc : List ℕ → ℕ
  | [] => 0
  | x :: xs => radix * enc xs + x

theorem enc_append (xs ys : List ℕ) :
    enc (xs ++ ys) = enc xs + radix ^ xs.length * enc ys := by
  induction xs with
  | nil => simp [enc]
  | cons x xs ih =>
    rw [List.cons_append,enc,enc,ih,List.length_cons,Nat.pow_succ]
    ring

theorem c0 (n : ℕ) : pick n 0 = 1 := by simp [pick,fall]
theorem c1 (n : ℕ) : pick n 1 = n := by
  change ((n - 0) * 1) / 1 = n
  simp

theorem c2 (n : ℕ) : pick n 2 = (((n - 1) * n) / 2) := by
  conv_lhs => unfold pick; simp only [fall,Nat.sub_zero,Nat.mul_one]

theorem c3 (n : ℕ) : pick n 3 = (((n - 2) * ((n - 1) * n)) / 6) := by
  conv_lhs => unfold pick; simp only [fall,Nat.sub_zero,Nat.mul_one]

theorem c4 (n : ℕ) : pick n 4 = (((n - 3) * ((n - 2) * ((n - 1) * n))) / 24) := by
  conv_lhs => unfold pick; simp only [fall,Nat.sub_zero,Nat.mul_one]

theorem c5 (n : ℕ) : pick n 5 = (((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n)))) / 120) := by
  conv_lhs => unfold pick; simp only [fall,Nat.sub_zero,Nat.mul_one]

def d40 (p e : ℕ) : List ℕ := [p * pick e 0]
theorem s40 (p e : ℕ) : (d40 p e).length = 1 := rfl
theorem v40 (p e : ℕ) : enc (d40 p e) = p * 1 := by
  simp only [d40,enc,Nat.mul_zero,Nat.zero_add,c0]

def d41 (p e : ℕ) : List ℕ := [p * pick e 1]
theorem s41 (p e : ℕ) : (d41 p e).length = 1 := rfl
theorem v41 (p e : ℕ) : enc (d41 p e) = p * e := by
  simp only [d41,enc,Nat.mul_zero,Nat.zero_add,c1]

def d42 (p e : ℕ) : List ℕ := [p * pick e 2]
theorem s42 (p e : ℕ) : (d42 p e).length = 1 := rfl
theorem v42 (p e : ℕ) : enc (d42 p e) = p * (((e - 1) * e) / 2) := by
  simp only [d42,enc,Nat.mul_zero,Nat.zero_add,c2]

def d43 (p e : ℕ) : List ℕ := [p * pick e 3]
theorem s43 (p e : ℕ) : (d43 p e).length = 1 := rfl
theorem v43 (p e : ℕ) : enc (d43 p e) = p * (((e - 2) * ((e - 1) * e)) / 6) := by
  simp only [d43,enc,Nat.mul_zero,Nat.zero_add,c3]

def d44 (p e : ℕ) : List ℕ := [p * pick e 4]
theorem s44 (p e : ℕ) : (d44 p e).length = 1 := rfl
theorem v44 (p e : ℕ) : enc (d44 p e) = p * (((e - 3) * ((e - 2) * ((e - 1) * e))) / 24) := by
  simp only [d44,enc,Nat.mul_zero,Nat.zero_add,c4]

def d45 (p e : ℕ) : List ℕ := [p * pick e 5]
theorem s45 (p e : ℕ) : (d45 p e).length = 1 := rfl
theorem v45 (p e : ℕ) : enc (d45 p e) = p * (((e - 4) * ((e - 3) * ((e - 2) * ((e - 1) * e)))) / 120) := by
  simp only [d45,enc,Nat.mul_zero,Nat.zero_add,c5]

def d30 (p d e : ℕ) : List ℕ :=
  d40 (p * pick d 0) e
theorem s30 (p d e : ℕ) : (d30 p d e).length = 1 := rfl
theorem v30 (p d e : ℕ) : enc (d30 p d e) = p * 1 := by
  simp only [d30,v40,c0]
  all_goals ring

def d31 (p d e : ℕ) : List ℕ :=
  d40 (p * pick d 1) e ++
  d41 (p * pick d 0) e
theorem s31 (p d e : ℕ) : (d31 p d e).length = 2 := rfl
def m31 (d e : ℕ) : ℕ :=
  (d + radix ^ 1 * e)
theorem v31 (p d e : ℕ) : enc (d31 p d e) = p * m31 d e := by
  simp only [d31,List.append_assoc,enc_append,s40,v40,v41,m31,c0,c1]
  all_goals ring

def d32 (p d e : ℕ) : List ℕ :=
  d40 (p * pick d 2) e ++
  d41 (p * pick d 1) e ++
  d42 (p * pick d 0) e
theorem s32 (p d e : ℕ) : (d32 p d e).length = 3 := rfl
def m32 (d e : ℕ) : ℕ :=
  ((((d - 1) * d) / 2) + radix ^ 1 * (d * e + radix ^ 1 * (((e - 1) * e) / 2)))
theorem v32 (p d e : ℕ) : enc (d32 p d e) = p * m32 d e := by
  simp only [d32,List.append_assoc,enc_append,s40,s41,v40,v41,v42,m32,c0,c1,c2]
  all_goals ring

def d33 (p d e : ℕ) : List ℕ :=
  d40 (p * pick d 3) e ++
  d41 (p * pick d 2) e ++
  d42 (p * pick d 1) e ++
  d43 (p * pick d 0) e
theorem s33 (p d e : ℕ) : (d33 p d e).length = 4 := rfl
def m33 (d e : ℕ) : ℕ :=
  ((((d - 2) * ((d - 1) * d)) / 6) + radix ^ 1 * ((((d - 1) * d) / 2) * e + radix ^ 1 * (d * (((e - 1) * e) / 2) + radix ^ 1 * (((e - 2) * ((e - 1) * e)) / 6))))
theorem v33 (p d e : ℕ) : enc (d33 p d e) = p * m33 d e := by
  simp only [d33,List.append_assoc,enc_append,s40,s41,s42,v40,v41,v42,v43,m33,c0,c1,c2,c3]
  all_goals ring

def d34 (p d e : ℕ) : List ℕ :=
  d40 (p * pick d 4) e ++
  d41 (p * pick d 3) e ++
  d42 (p * pick d 2) e ++
  d43 (p * pick d 1) e ++
  d44 (p * pick d 0) e
theorem s34 (p d e : ℕ) : (d34 p d e).length = 5 := rfl
def m34 (d e : ℕ) : ℕ :=
  ((((d - 3) * ((d - 2) * ((d - 1) * d))) / 24) + radix ^ 1 * ((((d - 2) * ((d - 1) * d)) / 6) * e + radix ^ 1 * ((((d - 1) * d) / 2) * (((e - 1) * e) / 2) + radix ^ 1 * (d * (((e - 2) * ((e - 1) * e)) / 6) + radix ^ 1 * (((e - 3) * ((e - 2) * ((e - 1) * e))) / 24)))))
theorem v34 (p d e : ℕ) : enc (d34 p d e) = p * m34 d e := by
  simp only [d34,List.append_assoc,enc_append,s40,s41,s42,s43,v40,v41,v42,v43,v44,m34,c0,c1,c2,c3,c4]
  all_goals ring

def d35 (p d e : ℕ) : List ℕ :=
  d40 (p * pick d 5) e ++
  d41 (p * pick d 4) e ++
  d42 (p * pick d 3) e ++
  d43 (p * pick d 2) e ++
  d44 (p * pick d 1) e ++
  d45 (p * pick d 0) e
theorem s35 (p d e : ℕ) : (d35 p d e).length = 6 := rfl
def m35 (d e : ℕ) : ℕ :=
  ((((d - 4) * ((d - 3) * ((d - 2) * ((d - 1) * d)))) / 120) + radix ^ 1 * ((((d - 3) * ((d - 2) * ((d - 1) * d))) / 24) * e + radix ^ 1 * ((((d - 2) * ((d - 1) * d)) / 6) * (((e - 1) * e) / 2) + radix ^ 1 * ((((d - 1) * d) / 2) * (((e - 2) * ((e - 1) * e)) / 6) + radix ^ 1 * (d * (((e - 3) * ((e - 2) * ((e - 1) * e))) / 24) + radix ^ 1 * (((e - 4) * ((e - 3) * ((e - 2) * ((e - 1) * e)))) / 120))))))
theorem v35 (p d e : ℕ) : enc (d35 p d e) = p * m35 d e := by
  simp only [d35,List.append_assoc,enc_append,s40,s41,s42,s43,s44,v40,v41,v42,v43,v44,v45,m35,c0,c1,c2,c3,c4,c5]
  all_goals ring

def d20 (p c d e : ℕ) : List ℕ :=
  d30 (p * pick c 0) d e
theorem s20 (p c d e : ℕ) : (d20 p c d e).length = 1 := rfl
theorem v20 (p c d e : ℕ) : enc (d20 p c d e) = p * 1 := by
  simp only [d20,v30,c0]
  all_goals ring

def d21 (p c d e : ℕ) : List ℕ :=
  d30 (p * pick c 1) d e ++
  d31 (p * pick c 0) d e
theorem s21 (p c d e : ℕ) : (d21 p c d e).length = 3 := rfl
def m21 (c d e : ℕ) : ℕ :=
  (c + radix ^ 1 * (m31 d e))
theorem v21 (p c d e : ℕ) : enc (d21 p c d e) = p * m21 c d e := by
  simp only [d21,List.append_assoc,enc_append,s30,v30,v31,m21,c0,c1]
  all_goals ring

def d22 (p c d e : ℕ) : List ℕ :=
  d30 (p * pick c 2) d e ++
  d31 (p * pick c 1) d e ++
  d32 (p * pick c 0) d e
theorem s22 (p c d e : ℕ) : (d22 p c d e).length = 6 := rfl
def m22 (c d e : ℕ) : ℕ :=
  ((((c - 1) * c) / 2) + radix ^ 1 * (c * (m31 d e) + radix ^ 2 * (m32 d e)))
theorem v22 (p c d e : ℕ) : enc (d22 p c d e) = p * m22 c d e := by
  simp only [d22,List.append_assoc,enc_append,s30,s31,v30,v31,v32,m22,c0,c1,c2]
  all_goals ring

def d23 (p c d e : ℕ) : List ℕ :=
  d30 (p * pick c 3) d e ++
  d31 (p * pick c 2) d e ++
  d32 (p * pick c 1) d e ++
  d33 (p * pick c 0) d e
theorem s23 (p c d e : ℕ) : (d23 p c d e).length = 10 := rfl
def m23 (c d e : ℕ) : ℕ :=
  ((((c - 2) * ((c - 1) * c)) / 6) + radix ^ 1 * ((((c - 1) * c) / 2) * (m31 d e) + radix ^ 2 * (c * (m32 d e) + radix ^ 3 * (m33 d e))))
theorem v23 (p c d e : ℕ) : enc (d23 p c d e) = p * m23 c d e := by
  simp only [d23,List.append_assoc,enc_append,s30,s31,s32,v30,v31,v32,v33,m23,c0,c1,c2,c3]
  all_goals ring

def d24 (p c d e : ℕ) : List ℕ :=
  d30 (p * pick c 4) d e ++
  d31 (p * pick c 3) d e ++
  d32 (p * pick c 2) d e ++
  d33 (p * pick c 1) d e ++
  d34 (p * pick c 0) d e
theorem s24 (p c d e : ℕ) : (d24 p c d e).length = 15 := rfl
def m24 (c d e : ℕ) : ℕ :=
  ((((c - 3) * ((c - 2) * ((c - 1) * c))) / 24) + radix ^ 1 * ((((c - 2) * ((c - 1) * c)) / 6) * (m31 d e) + radix ^ 2 * ((((c - 1) * c) / 2) * (m32 d e) + radix ^ 3 * (c * (m33 d e) + radix ^ 4 * (m34 d e)))))
theorem v24 (p c d e : ℕ) : enc (d24 p c d e) = p * m24 c d e := by
  simp only [d24,List.append_assoc,enc_append,s30,s31,s32,s33,v30,v31,v32,v33,v34,m24,c0,c1,c2,c3,c4]
  all_goals ring

def d25 (p c d e : ℕ) : List ℕ :=
  d30 (p * pick c 5) d e ++
  d31 (p * pick c 4) d e ++
  d32 (p * pick c 3) d e ++
  d33 (p * pick c 2) d e ++
  d34 (p * pick c 1) d e ++
  d35 (p * pick c 0) d e
theorem s25 (p c d e : ℕ) : (d25 p c d e).length = 21 := rfl
def m25 (c d e : ℕ) : ℕ :=
  ((((c - 4) * ((c - 3) * ((c - 2) * ((c - 1) * c)))) / 120) + radix ^ 1 * ((((c - 3) * ((c - 2) * ((c - 1) * c))) / 24) * (m31 d e) + radix ^ 2 * ((((c - 2) * ((c - 1) * c)) / 6) * (m32 d e) + radix ^ 3 * ((((c - 1) * c) / 2) * (m33 d e) + radix ^ 4 * (c * (m34 d e) + radix ^ 5 * (m35 d e))))))
theorem v25 (p c d e : ℕ) : enc (d25 p c d e) = p * m25 c d e := by
  simp only [d25,List.append_assoc,enc_append,s30,s31,s32,s33,s34,v30,v31,v32,v33,v34,v35,m25,c0,c1,c2,c3,c4,c5]
  all_goals ring

def d10 (p b c d e : ℕ) : List ℕ :=
  d20 (p * pick b 0) c d e
theorem s10 (p b c d e : ℕ) : (d10 p b c d e).length = 1 := rfl
theorem v10 (p b c d e : ℕ) : enc (d10 p b c d e) = p * 1 := by
  simp only [d10,v20,c0]
  all_goals ring

def d11 (p b c d e : ℕ) : List ℕ :=
  d20 (p * pick b 1) c d e ++
  d21 (p * pick b 0) c d e
theorem s11 (p b c d e : ℕ) : (d11 p b c d e).length = 4 := rfl
def m11 (b c d e : ℕ) : ℕ :=
  (b + radix ^ 1 * (m21 c d e))
theorem v11 (p b c d e : ℕ) : enc (d11 p b c d e) = p * m11 b c d e := by
  simp only [d11,List.append_assoc,enc_append,s20,v20,v21,m11,c0,c1]
  all_goals ring

def d12 (p b c d e : ℕ) : List ℕ :=
  d20 (p * pick b 2) c d e ++
  d21 (p * pick b 1) c d e ++
  d22 (p * pick b 0) c d e
theorem s12 (p b c d e : ℕ) : (d12 p b c d e).length = 10 := rfl
def m12 (b c d e : ℕ) : ℕ :=
  ((((b - 1) * b) / 2) + radix ^ 1 * (b * (m21 c d e) + radix ^ 3 * (m22 c d e)))
theorem v12 (p b c d e : ℕ) : enc (d12 p b c d e) = p * m12 b c d e := by
  simp only [d12,List.append_assoc,enc_append,s20,s21,v20,v21,v22,m12,c0,c1,c2]
  all_goals ring

def d13 (p b c d e : ℕ) : List ℕ :=
  d20 (p * pick b 3) c d e ++
  d21 (p * pick b 2) c d e ++
  d22 (p * pick b 1) c d e ++
  d23 (p * pick b 0) c d e
theorem s13 (p b c d e : ℕ) : (d13 p b c d e).length = 20 := rfl
def m13 (b c d e : ℕ) : ℕ :=
  ((((b - 2) * ((b - 1) * b)) / 6) + radix ^ 1 * ((((b - 1) * b) / 2) * (m21 c d e) + radix ^ 3 * (b * (m22 c d e) + radix ^ 6 * (m23 c d e))))
theorem v13 (p b c d e : ℕ) : enc (d13 p b c d e) = p * m13 b c d e := by
  simp only [d13,List.append_assoc,enc_append,s20,s21,s22,v20,v21,v22,v23,m13,c0,c1,c2,c3]
  all_goals ring

def d14 (p b c d e : ℕ) : List ℕ :=
  d20 (p * pick b 4) c d e ++
  d21 (p * pick b 3) c d e ++
  d22 (p * pick b 2) c d e ++
  d23 (p * pick b 1) c d e ++
  d24 (p * pick b 0) c d e
theorem s14 (p b c d e : ℕ) : (d14 p b c d e).length = 35 := rfl
def m14 (b c d e : ℕ) : ℕ :=
  ((((b - 3) * ((b - 2) * ((b - 1) * b))) / 24) + radix ^ 1 * ((((b - 2) * ((b - 1) * b)) / 6) * (m21 c d e) + radix ^ 3 * ((((b - 1) * b) / 2) * (m22 c d e) + radix ^ 6 * (b * (m23 c d e) + radix ^ 10 * (m24 c d e)))))
theorem v14 (p b c d e : ℕ) : enc (d14 p b c d e) = p * m14 b c d e := by
  simp only [d14,List.append_assoc,enc_append,s20,s21,s22,s23,v20,v21,v22,v23,v24,m14,c0,c1,c2,c3,c4]
  all_goals ring

def d15 (p b c d e : ℕ) : List ℕ :=
  d20 (p * pick b 5) c d e ++
  d21 (p * pick b 4) c d e ++
  d22 (p * pick b 3) c d e ++
  d23 (p * pick b 2) c d e ++
  d24 (p * pick b 1) c d e ++
  d25 (p * pick b 0) c d e
theorem s15 (p b c d e : ℕ) : (d15 p b c d e).length = 56 := rfl
def m15 (b c d e : ℕ) : ℕ :=
  ((((b - 4) * ((b - 3) * ((b - 2) * ((b - 1) * b)))) / 120) + radix ^ 1 * ((((b - 3) * ((b - 2) * ((b - 1) * b))) / 24) * (m21 c d e) + radix ^ 3 * ((((b - 2) * ((b - 1) * b)) / 6) * (m22 c d e) + radix ^ 6 * ((((b - 1) * b) / 2) * (m23 c d e) + radix ^ 10 * (b * (m24 c d e) + radix ^ 15 * (m25 c d e))))))
theorem v15 (p b c d e : ℕ) : enc (d15 p b c d e) = p * m15 b c d e := by
  simp only [d15,List.append_assoc,enc_append,s20,s21,s22,s23,s24,v20,v21,v22,v23,v24,v25,m15,c0,c1,c2,c3,c4,c5]
  all_goals ring

def d05 (a b c d e : ℕ) : List ℕ :=
  d10 (pick a 5) b c d e ++
  d11 (pick a 4) b c d e ++
  d12 (pick a 3) b c d e ++
  d13 (pick a 2) b c d e ++
  d14 (pick a 1) b c d e ++
  d15 (pick a 0) b c d e
theorem s05 (a b c d e : ℕ) : (d05 a b c d e).length = 126 := rfl
def m05 (a b c d e : ℕ) : ℕ :=
  ((((a - 4) * ((a - 3) * ((a - 2) * ((a - 1) * a)))) / 120) + radix ^ 1 * ((((a - 3) * ((a - 2) * ((a - 1) * a))) / 24) * (m11 b c d e) + radix ^ 4 * ((((a - 2) * ((a - 1) * a)) / 6) * (m12 b c d e) + radix ^ 10 * ((((a - 1) * a) / 2) * (m13 b c d e) + radix ^ 20 * (a * (m14 b c d e) + radix ^ 35 * (m15 b c d e))))))
theorem v05 (a b c d e : ℕ) : enc (d05 a b c d e) = m05 a b c d e := by
  simp only [d05,List.append_assoc,enc_append,s10,s11,s12,s13,s14,v10,v11,v12,v13,v14,v15,m05,c0,c1,c2,c3,c4,c5]
  all_goals ring


theorem blocks_eq (n : V) :
    enc (d05 (n 0) (n 1) (n 2) (n 3) (n 4)) = baseWord n := by rfl

def poly (n : V) := m05 (n 0) (n 1) (n 2) (n 3) (n 4)

theorem poly_eq (n : V) : poly n = baseWord n :=
  (v05 _ _ _ _ _).symm.trans (blocks_eq n)

def sw (n : V) (u : ℕ) := factor n u * poly n + radix ^ 49 * extra n u
def goalsDAG (n : V) (u : ℕ) : ℕ × (Fin 5 → ℕ) :=
  (sw n u, fun a => factor n u * poly (bump n a) - sw n u)

theorem goalsDAG_eq (n : V) (u : ℕ) : goalsDAG n u = goals n u := by
  rw [← fastGoals_eq_all n u]
  simp only [goalsDAG,sw,fastGoals,fastSkip,poly_eq]

end DAG
end CF6753.Packed

namespace CF6753.Packed
namespace DAG
open Numeric

def small (a b c d e : ℕ) : ℕ :=
  min (min (min (min (b*c*d*e) (a*c*d*e)) (a*b*d*e)) (a*b*c*e)) (a*b*c*d)

theorem weighted (n : V) (u : ℕ) (a : A) :
    weight n u ones a = factor n u *
      ((n 0 * n 1 * n 2 * n 3 * n 4) + (vec (n 1*n 2*n 3*n 4)
      (n 0*n 2*n 3*n 4) (n 0*n 1*n 3*n 4) (n 0*n 1*n 2*n 4)
      (n 0*n 1*n 2*n 3) a)) := by
  change factor n u * baseCoeff (bump n a) ones = factor n u * _
  congr 1
  simp only [baseCoeff,prod,ones,c1,bump]
  fin_cases a <;> simp +decide [vec] <;> ring

theorem extra_eq (n : V) (u : ℕ) :
    extra n u = factor n u * small (n 0) (n 1) (n 2) (n 3) (n 4) := by
  rw [extra,skipWeight,tab_eq,low]
  simp only [weighted, Nat.mul_min_mul_left, Nat.add_min_add_left]
  simp only [baseCoeff,prod,ones,c1]
  rw [Nat.mul_add,Nat.add_sub_cancel_left]
  rfl

def skipCore (f a b c d e : ℕ) := f * (m05 a b c d e + (radix ^ 49 * small a b c d e))

def core (f a b c d e : ℕ) : ℕ × V :=
  let sk := skipCore f a b c d e
  (sk, vec
    (f * m05 (a+1) b c d e - sk)
    (f * m05 a (b+1) c d e - sk)
    (f * m05 a b (c+1) d e - sk)
    (f * m05 a b c (d+1) e - sk)
    (f * m05 a b c d (e+1) - sk))

def direct (n : V) (u : ℕ) : ℕ × V :=
  core (factor n u) (n 0) (n 1) (n 2) (n 3) (n 4)

theorem skipCore_eq (n : V) (u : ℕ) :
    skipCore (factor n u) (n 0) (n 1) (n 2) (n 3) (n 4) = sw n u := by
  rw [skipCore,sw,extra_eq,poly,Nat.mul_add,Nat.mul_left_comm (factor n u) (radix ^ 49)]

theorem direct_eq (n : V) (u : ℕ) : direct n u = goals n u := by
  rw [← goalsDAG_eq n u,direct,core,skipCore_eq]
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  fin_cases i <;> rfl

end DAG
end CF6753.Packed
