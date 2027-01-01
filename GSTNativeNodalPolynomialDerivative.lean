import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

namespace GSTNativeNodalPolynomialDerivative
open MvPolynomial
open scoped BigOperators

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

noncomputable def quadraticPolynomial (B : I → I → K) : MvPolynomial I K :=
  ∑ i, ∑ j, C (B i j) * (X i * X j)

theorem derivative_formula (B : I → I → K) (hs : ∀ i j, B i j = B j i) (k : I) :
    pderiv k (quadraticPolynomial B) = (2 : MvPolynomial I K) *
      ∑ j, C (B k j) * X j := by
  unfold quadraticPolynomial
  simp only [map_sum, pderiv_mul, pderiv_C, pderiv_X, zero_mul, zero_add, mul_add]
  simp only [Finset.sum_add_distrib]
  conv_lhs =>
    congr
    · rw [Finset.sum_comm]
  simp [Pi.single_apply, hs, two_mul, mul_ite, ite_mul, eq_comm, mul_comm]

end GSTNativeNodalPolynomialDerivative
