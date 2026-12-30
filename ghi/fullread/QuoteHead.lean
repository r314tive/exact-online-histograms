import Quote00005
import Quote00014
import Quote00023
import Quote00113
import Quote00122
import Quote01112
import Quote11111

namespace Draws.Cylinder
open Five CF6753

private theorem q0 : front 0 ![0,0,0,0,5] (384/279296875) :=
  ⟨_, S00005.quote⟩

private theorem q1 : front 0 ![0,0,0,1,4] (25488/1955078125) :=
  ⟨_, S00014.quote⟩

private theorem q2 : front 0 ![0,0,0,2,3] (114612/1955078125) :=
  ⟨_, S00023.quote⟩

private theorem q3 : front 0 ![0,0,1,1,3] (12164982/155568359375) :=
  ⟨_, S00113.quote⟩

private theorem q4 : front 0 ![0,0,1,2,2] (3791644/29326171875) :=
  ⟨_, S00122.quote⟩

private theorem q5 : front 0 ![0,1,1,1,2] (35828388/197462890625) :=
  ⟨_, S01112.quote⟩

private theorem q6 : front 0 ![1,1,1,1,1] (98961/391015625) :=
  ⟨_, S11111.quote⟩

private theorem q7 : front 1 ![0,0,0,0,4] (20928/1955078125) :=
  front_close
    (front_child 3 q1 (by decide +kernel))
    (front_child 3 q1 (by decide +kernel))
    (front_child 3 q1 (by decide +kernel))
    (front_child 3 q1 (by decide +kernel))
    (front_child 4 q0 (by decide +kernel))
    (by decide +kernel)

private theorem q8 : front 1 ![0,0,0,1,3] (333500322/5444892578125) :=
  front_close
    (front_child 2 q3 (by decide +kernel))
    (front_child 2 q3 (by decide +kernel))
    (front_child 2 q3 (by decide +kernel))
    (front_child 3 q2 (by decide +kernel))
    (front_child 4 q1 (by decide +kernel))
    (by decide +kernel)

private theorem q9 : front 1 ![0,0,0,2,2] (379828/3759765625) :=
  front_close
    (front_child 2 q4 (by decide +kernel))
    (front_child 2 q4 (by decide +kernel))
    (front_child 2 q4 (by decide +kernel))
    (front_child 4 q2 (by decide +kernel))
    (front_child 4 q2 (by decide +kernel))
    (by decide +kernel)

private theorem q10 : front 1 ![0,0,1,1,2] (1154315030606/8249012255859375) :=
  front_close
    (front_child 1 q5 (by decide +kernel))
    (front_child 1 q5 (by decide +kernel))
    (front_child 3 q4 (by decide +kernel))
    (front_child 3 q4 (by decide +kernel))
    (front_child 4 q3 (by decide +kernel))
    (by decide +kernel)

private theorem q11 : front 1 ![0,1,1,1,1] (193288857/987314453125) :=
  front_close
    (front_child 0 q6 (by decide +kernel))
    (front_child 4 q5 (by decide +kernel))
    (front_child 4 q5 (by decide +kernel))
    (front_child 4 q5 (by decide +kernel))
    (front_child 4 q5 (by decide +kernel))
    (by decide +kernel)

private theorem q12 : front 2 ![0,0,0,0,3] (1392285768/27224462890625) :=
  front_close
    (front_child 3 q8 (by decide +kernel))
    (front_child 3 q8 (by decide +kernel))
    (front_child 3 q8 (by decide +kernel))
    (front_child 3 q8 (by decide +kernel))
    (front_child 4 q7 (by decide +kernel))
    (by decide +kernel)

private theorem q13 : front 2 ![0,0,0,1,2] (1600516482564/13748353759765625) :=
  front_close
    (front_child 2 q10 (by decide +kernel))
    (front_child 2 q10 (by decide +kernel))
    (front_child 2 q10 (by decide +kernel))
    (front_child 3 q9 (by decide +kernel))
    (front_child 4 q8 (by decide +kernel))
    (by decide +kernel)

private theorem q14 : front 2 ![0,0,1,1,1] (2230933964096/13748353759765625) :=
  front_close
    (front_child 1 q11 (by decide +kernel))
    (front_child 1 q11 (by decide +kernel))
    (front_child 4 q10 (by decide +kernel))
    (front_child 4 q10 (by decide +kernel))
    (front_child 4 q10 (by decide +kernel))
    (by decide +kernel)

private theorem q15 : front 3 ![0,0,0,0,2] (7105170243096/68741768798828125) :=
  front_close
    (front_child 3 q13 (by decide +kernel))
    (front_child 3 q13 (by decide +kernel))
    (front_child 3 q13 (by decide +kernel))
    (front_child 3 q13 (by decide +kernel))
    (front_child 4 q12 (by decide +kernel))
    (by decide +kernel)

private theorem q16 : front 3 ![0,0,0,1,1] (9893834857416/68741768798828125) :=
  front_close
    (front_child 2 q14 (by decide +kernel))
    (front_child 2 q14 (by decide +kernel))
    (front_child 2 q14 (by decide +kernel))
    (front_child 4 q13 (by decide +kernel))
    (front_child 4 q13 (by decide +kernel))
    (by decide +kernel)

private theorem q17 : front 4 ![0,0,0,0,1] (9336101934552/68741768798828125) :=
  front_close
    (front_child 3 q16 (by decide +kernel))
    (front_child 3 q16 (by decide +kernel))
    (front_child 3 q16 (by decide +kernel))
    (front_child 3 q16 (by decide +kernel))
    (front_child 4 q15 (by decide +kernel))
    (by decide +kernel)

private theorem q18 : front 5 ![0,0,0,0,0] (9336101934552/68741768798828125) :=
  front_close
    (front_child 4 q17 (by decide +kernel))
    (front_child 4 q17 (by decide +kernel))
    (front_child 4 q17 (by decide +kernel))
    (front_child 4 q17 (by decide +kernel))
    (front_child 4 q17 (by decide +kernel))
    (by decide +kernel)

theorem combined_head : front 5 0 (9336101934552/68741768798828125) := by
  rw [show (0 : X) = ![0,0,0,0,0] by decide +kernel]
  exact q18

end Draws.Cylinder
