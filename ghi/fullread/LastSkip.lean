import Cylinder

/-!
The joint probability of reading an entire prefix, then skipping
and giving a fixed answer. This is a joint mass before conditioning.
-/
namespace Draws.Cylinder
open Finset CF6753
variable {A Y S : Type} [Fintype S]

def dot (u v : S → ℚ) : ℚ := ∑ s, u s * v s

def send (M : Matrix A S) (u : S → ℚ) (a : A) (t : S) :=
  ∑ s, u s * M s a t

def path (M : Matrix A S) (u : S → ℚ) (w : List A) : S → ℚ :=
  w.foldl (send M) u

theorem path_step (M : Matrix A S) (u : S → ℚ) (w : List A) (a : A) :
    path M u (w++[a]) = send M (path M u w) a := by
  simp [path,List.foldl_append]

theorem dual (M : Matrix A S) (a : A) (u v : S → ℚ) :
    dot (send M u a) v = dot u (fun s => ∑ t, M s a t * v t) := by
  simp only [dot,send,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem all_path (q : Policy A Y S) (w : List A) : path (law q) q.init w = q.reach w := rfl

def observed (q : Policy A Y S) (w : List A) := path (read q) q.init w

def joint (q : Policy A Y S) (y : Y) (w : List A) :=
  dot (observed q w) (fun s => (q.step s).stopSkip y)

def last (q : Policy A Y S) [Fintype Y] (w : List A) := ∑ y, joint q y w

variable [Fintype Y] {q : Policy A Y S}

theorem seen_nn (hl : q.legal) (w : List A) (s : S) : 0 ≤ observed q w s := by
  induction w using List.reverseRecOn generalizing s with
  | nil => exact hl.1.1 _
  | append_singleton w a ih =>
    rw [observed,path_step]
    exact sum_nonneg fun t _ => mul_nonneg (ih t) (read_nn hl t a s)

theorem joint_nn (hl : q.legal) (y : Y) (w : List A) : 0 ≤ joint q y w :=
  sum_nonneg fun s _ => mul_nonneg (seen_nn hl w s) ((hl.2 s).1 _)

theorem joint_le (hl : q.legal) (y : Y) (w : List A) : joint q y w ≤ last q w :=
  single_le_sum (f:=fun a => joint q a w) (fun _ _ => joint_nn hl _ w) (mem_univ y)

variable {m : ℕ} {g : Pay (Fin m) ℚ}

theorem integrate (M : Matrix (Fin m) S) (u v : S → ℚ) (g : Pay (Fin m) ℚ)
    (k : ℕ) (w : Input m) :
    dot (path M u w) (back M v g k (hist w)) =
      avg (fair (Fin m) ℚ) k (fun z => g (hist z) * dot (path M u z) v) w := by
  induction k generalizing w with
  | zero =>
    simp only [dot,back,avg,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | succ k ih =>
    rw [avg]
    simp only [← ih,extend,path_step,dual]
    simp only [dot,back,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype Y] in
theorem integrate_zero (M : Matrix (Fin m) S) (u v : S → ℚ) (k : ℕ) (g : Pay (Fin m) ℚ) :
    dot u (back M v g k 0) =
      avg (fair (Fin m) ℚ) k (fun z => g (hist z) * dot (path M u z) v) [] := by
  have hh : hist ([] : Input m) = 0 := by ext; simp [hist]
  rw [← integrate,hh]; rfl

theorem weighted (q : Policy (Fin m) Y S) (hl : q.legal) (y : Y) (k : ℕ)
    (hx : signTest g k 0) :
    avg (fair (Fin m) ℚ) k (fun w => g (hist w) * q.skip w y) [] ≤
      avg (fair (Fin m) ℚ) k (fun w => g (hist w) * joint q y w) [] := by
  let v := fun s => (q.step s).stopSkip y
  have hv : ∀ s, 0 ≤ v s := fun s => (hl.2 s).1 y
  have he : dot q.init (back (law q) v g k 0) ≤ dot q.init (back (read q) v g k 0) :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (deletion hl hv k hx s) (hl.1.1 s)
  rw [integrate_zero,integrate_zero] at he
  exact he

end Draws.Cylinder
