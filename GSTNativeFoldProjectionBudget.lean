import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace GSTNativeFoldProjectionBudget
open scoped BigOperators
theorem negative_jacobian_estimate (a L s delta beta : ℝ)
    (h : a^2 - a * (L * s) ≤ beta) (hs : s^2 ≤ 2*delta) :
    -beta ≤ L^2 * delta / 2 := by
  have h1 : -beta ≤ (L*s)^2/4 := by
    nlinarith [sq_nonneg (2*a-L*s)]
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg L)
  have h2 : (L*s)^2/4 ≤ L^2*delta/2 := by nlinarith
  exact h1.trans h2
theorem weighted_fiber_balance {I : Type*} [Fintype I]
    (pos neg d : I → ℕ) (h : ∀ i, pos i = d i + neg i) :
    (∑ i, (pos i + neg i)) = (∑ i, d i) + 2*(∑ i, neg i) := by
  simp_rw [h, Nat.add_assoc, Finset.sum_add_distrib]
  omega
end GSTNativeFoldProjectionBudget
