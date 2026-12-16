import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Field.Rat

/- Arithmetic and projector layer of the ample-cover trace barrier.
   No geometric vanishing is asserted by this module. -/
namespace GSTAmpleCoverTraceBudget

theorem two_moving_degrees_not_below_top (n i j rest : ℕ)
    (hi : n ≤ i) (hj : n ≤ j) : 2 * n ≤ i + j + rest := by omega

theorem only_top_with_two_moving_degrees (n i j rest : ℕ)
    (hi : n ≤ i) (hj : n ≤ j) (hdegree : i + j + rest ≤ 2 * n) :
    i = n ∧ j = n ∧ rest = 0 := by omega

section Linear
variable {M N : Type*} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]
variable (pull : M →ₗ[ℚ] N) (trace : N →ₗ[ℚ] M) (avg : N →ₗ[ℚ] N)
variable (d : ℚ)

theorem trace_kills_moving
    (h : ∀ x, trace (avg x) = trace x) (x : N) :
    trace (x - avg x) = 0 := by
  rw [map_sub, h, sub_self]

theorem invariant_descends
    (hd : d ≠ 0) (h : ∀ x, pull (trace x) = d • avg x)
    (x : N) (hx : avg x = x) :
    pull (d⁻¹ • trace x) = x := by
  rw [map_smul, h, hx, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem defect_retract
    (hd : d ≠ 0) (h : ∀ x, trace (pull x) = d • x) (x : M) :
    d⁻¹ • trace (pull x) = x := by
  rw [h, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem invariant_operator_preserves_zero_readout
    (h : ∀ x, trace (avg x) = trace x)
    (op : N →ₗ[ℚ] N) (comm : ∀ x, avg (op x) = op (avg x))
    (x : N) (hx : avg x = 0) : trace (op x) = 0 := by
  rw [← h (op x), comm, hx, map_zero, map_zero]

end Linear

#print axioms only_top_with_two_moving_degrees
#print axioms invariant_descends
#print axioms invariant_operator_preserves_zero_readout

end GSTAmpleCoverTraceBudget
