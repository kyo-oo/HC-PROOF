import Mathlib.Tactic
import Mathlib.Analysis.Normed.Field.Basic
namespace GSTNativeNewtonMomentStability
open scoped BigOperators
variable {I K : Type*} [Fintype I] [NormedField K]
/-- One actual Newton recursion step: bounded coefficient banks and
small genuine moment errors bound the difference of their convolution. -/
theorem convolution_bound (a b s t : I → K) (A S C ε : ℝ)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hb : ∀ i, ‖b i‖≤A) (hs : ∀ i, ‖s i‖≤S)
    (hab : ∀ i, ‖a i-b i‖≤C*ε) (hst : ∀ i, ‖s i-t i‖≤ε) :
    ‖(∑ i,a i*s i) - ∑ i,b i*t i‖ ≤ (Fintype.card I : ℝ)*(C*S+A)*ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i, (a i*s i-b i*t i)‖ ≤ ∑ i, ‖a i*s i-b i*t i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, (C*S+A)*ε := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖a i*s i-b i*t i‖ = ‖(a i-b i)*s i+b i*(s i-t i)‖ := by congr 1; ring
        _ ≤ ‖(a i-b i)*s i‖ + ‖b i*(s i-t i)‖ := norm_add_le _ _
        _ = ‖a i-b i‖*‖s i‖ + ‖b i‖*‖s i-t i‖ := by rw [norm_mul,norm_mul]
        _ ≤ (C*ε)*S + A*ε := by
          exact add_le_add
            (mul_le_mul (hab i) (hs i) (norm_nonneg _) (mul_nonneg hC he))
            (mul_le_mul (hb i) (hst i) (norm_nonneg _) hA)
        _ = (C*S+A)*ε := by ring
    _ = _ := by simp; ring
theorem iterate_constant (A S C : ℝ) (hA : 0 ≤ A) (hS : 0 ≤ S) (hC : A ≤ C) :
    C*S+A ≤ (S+1)*C := by nlinarith
end GSTNativeNewtonMomentStability
