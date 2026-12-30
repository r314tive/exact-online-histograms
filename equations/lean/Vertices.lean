import Directions

set_option autoImplicit false
noncomputable section
namespace CubicGrid

def vertices : List (ℝ × ℝ × ℝ) :=
  [(0,0,0), (-1,0,0), (1,0,0), (0,-1,0),
   (0,1,0), (0,0,-1), (0,0,1), (-1,-1,0),
   (1,-1,0), (0,-1,-1), (0,1,-1), (-1,0,-1),
   (-1,0,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)]

def Node (x y z : ℝ) : Prop := (x,y,z) ∈ vertices

theorem vertexCount : vertices.length = 16 := rfl

set_option maxHeartbeats 3200000 in
theorem distinctVertices : vertices.Nodup := by
  simp only [vertices,List.nodup_cons,List.mem_cons,Prod.mk.injEq]
  norm_num

theorem gRoots {x : ℝ} (h : G x = 0) : x = -1 ∨ x = 0 ∨ x = 1 := by
  rw [show G x = x*(x-1)*(x+1) by unfold G;ring,mul_eq_zero,mul_eq_zero] at h
  rcases h with (h|h)|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl (by linarith)

set_option maxHeartbeats 5000000 in
theorem atVertex {x y z : ℝ} (n : Node x y z) :
    InBox x y z ∧ G x = 0 ∧ G y = 0 ∧ G z = 0 ∧ H x y z = 0 := by
  simp [Node,vertices] at n
  rcases n with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    norm_num [InBox,G,H]

set_option maxHeartbeats 5000000 in
theorem vertexIff (x y z : ℝ) :
    Node x y z ↔ G x = 0 ∧ G y = 0 ∧ G z = 0 ∧ H x y z = 0 := by
  constructor
  · exact fun n => (atVertex n).2
  rintro ⟨hx,hy,hz,h⟩
  rcases gRoots hx with rfl|rfl|rfl <;> rcases gRoots hy with rfl|rfl|rfl <;>
    rcases gRoots hz with rfl|rfl|rfl <;> norm_num [H] at h <;> norm_num [Node,vertices]

end CubicGrid
