import Mathlib.Tactic
namespace GSTNativeNegativeBankCompletion
variable {I V : Type*} [Fintype I] [AddCommGroup V]
open scoped BigOperators
theorem coefficient_cover (a : I → ℤ) (M : ℤ) (hM : ∀ i, -a i ≤ M) : ∀ i, 0 ≤ a i + M := by intro i; linarith [hM i]
theorem simultaneous_shift (Z : I → V) (R W H : V) (d M : ℤ) (a : I → ℤ)
    (hW : W = R + ∑ i, Z i) (hH : W = d • H) :
    (∑ i, a i • Z i) + (M*d) • H = M • R + ∑ i, (a i+M) • Z i := by
  rw [mul_smul, ← hH, hW, smul_add, Finset.smul_sum]
  simp_rw [add_smul]
  rw [Finset.sum_add_distrib]
  abel
end GSTNativeNegativeBankCompletion
