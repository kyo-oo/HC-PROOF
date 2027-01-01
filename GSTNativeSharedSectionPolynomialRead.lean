import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic
namespace GSTNativeSharedSectionPolynomialRead
open scoped BigOperators Polynomial
open Polynomial
theorem reciprocal_coefficient (P : ℚ[X]) (k : ℕ) (x : ℚ) (hx : x≠0)
    (hdeg : P.natDegree < k+1) :
    (∑ i ∈ Finset.range (k+1), P.coeff i * x^(k-i)) = x^k * P.eval x⁻¹ := by
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_left_comm]
  congr 1
  have hp : x^k = x^(k-i)*x^i := by rw [← pow_add]; congr 1; omega
  rw [hp, inv_pow]
  field_simp
theorem exact_factored_read (k : ℕ) (e d : ℚ) (he : e≠0) :
    ((-e)^(k+1))*(((1:ℚ[X])+X)^k*(1+C d*X)).eval (-e)⁻¹ =
      (1-e)^k*(d-e) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C]
  have h1 : -e * (1+(-e)⁻¹) = 1-e := by field_simp <;> ring
  have h2 : -e * (1+d*(-e)⁻¹) = d-e := by field_simp <;> ring
  rw [← h1, ← h2, mul_pow, pow_succ]
  ring
end GSTNativeSharedSectionPolynomialRead
