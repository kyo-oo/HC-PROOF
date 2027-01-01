import Std

/-!
SRC-02 B. The sixteen sections on the finite projection to projective
four-space have degree 10k. This file checks the exact monomial threshold
including arbitrary generator shifts. The sheaf comparison and geometric
trace are separate arguments in the joint receipt.
-/
namespace GSTIncidenceDirections

/-- Five pure powers, ten products, and the balanced monomial. -/
def covered (k a b c d e : Nat) : Prop :=
  10*k ≤ a ∨ 10*k ≤ b ∨ 10*k ≤ c ∨ 10*k ≤ d ∨ 10*k ≤ e ∨
  (5*k ≤ a ∧ 5*k ≤ b) ∨ (5*k ≤ a ∧ 5*k ≤ c) ∨
  (5*k ≤ a ∧ 5*k ≤ d) ∨ (5*k ≤ a ∧ 5*k ≤ e) ∨
  (5*k ≤ b ∧ 5*k ≤ c) ∨ (5*k ≤ b ∧ 5*k ≤ d) ∨
  (5*k ≤ b ∧ 5*k ≤ e) ∨ (5*k ≤ c ∧ 5*k ≤ d) ∨
  (5*k ≤ c ∧ 5*k ≤ e) ∨ (5*k ≤ d ∧ 5*k ≤ e) ∨
  (2*k ≤ a ∧ 2*k ≤ b ∧ 2*k ≤ c ∧ 2*k ≤ d ∧ 2*k ≤ e)

set_option maxHeartbeats 4000000 in
theorem coverage {k a b c d e : Nat}
    (h : 27*k < a+b+c+d+e+5) : covered k a b c d e := by
  unfold covered
  omega

theorem sharp (k : Nat) (pos : 0 < k) :
    let a := 10*k-1
    let b := 5*k-1
    let e := 2*k-1
    a+b+b+b+e+5 = 27*k ∧ ¬ covered k a b b b e := by
  dsimp [covered]
  omega

/-- A shifted homogeneous generator of degree j leaves 30k-j powers
to distribute. The bound works for every generator with j ≤ 3k+4. -/
theorem shifted (k a b c d e : Nat) (j : Int) (bound : j ≤ 3*(k : Int)+4)
    (deg : (↑(a+b+c+d+e) : Int)+j = 30*(k : Int)) :
    covered k a b c d e := by
  apply coverage
  omega

#print axioms coverage
#print axioms sharp
#print axioms shifted
end GSTIncidenceDirections
