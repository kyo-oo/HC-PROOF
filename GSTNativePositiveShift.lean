import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativePositiveShift
open scoped BigOperators
variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
theorem finite_positive_shift (B : I → V) (c : I → ℝ) (α H : V)
    (hA : α = ∑ i, c i • B i) (hH : H = ∑ i, B i) :
    ∃ m : ℕ, ∃ b : I → ℝ, (∀ i, 0 < b i) ∧
      α + (m : ℝ) • H = ∑ i, b i • B i := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (∑ i, |c i|)
  refine ⟨m, fun i => c i + m, ?_, ?_⟩
  · intro i
    have hsi : |c i| ≤ ∑ j, |c j| := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
    have ha := neg_abs_le (c i)
    linarith
  · rw [hA, hH, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_smul]
end GSTNativePositiveShift
