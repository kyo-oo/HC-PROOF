module
public import GSTIncidenceFold
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Ring

/-!
# Three divisors in the October 22 pairwise-integral example

Use the quadric equation on Q^4 times a projective line. Here x,y
are x0,y0. The interior levels live over the original fivefold.
The second result checks the recovery arithmetic for one graph orbit.
-/
public section
namespace GSTIncidenceFold

theorem three_edges {R : Type*} [CommRing R]
    (x y x1 y1 x2 y2 u v : R) (quad : x*y + x1*y1 + x2*y2 = 0) :
    let a := u*(x+y)
    let b := u*(x-y)
    let F := a^2 + 4*u^2*x1*y1
    let K := b^2 + 4*u*v*x1*x2
    F - a^2 = y1*(4*u^2*x1) ∧
    K - F = (u*y2 + v*x1)*(4*u*x2) ∧
    b^2 - K = v*(-4*u*x1*x2) := by
  dsimp only
  refine ⟨by ring, ?_, by ring⟩
  apply sub_eq_zero.mp
  calc
    _ = -4*u^2*(x*y + x1*y1 + x2*y2) := by ring
    _ = 0 := by rw [quad, mul_zero]

/-- Simultaneous reconstruction in coordinates (A,B,C).
Successive columns of the graph orbit are (0,1,1), (1,0,2), (0,1,4).
The graph action and identification of the classes are in the proof note. -/
theorem one_graph_coefficients (a b c : ℚ) :
    let r := (c-2*a-b)/3
    let k := b-r
    (k*0 + a*1 + r*0 = a) ∧
    (k*1 + a*0 + r*1 = b) ∧
    (k*1 + a*2 + r*4 = c) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

#print axioms three_edges
#print axioms one_graph_coefficients
end GSTIncidenceFold
