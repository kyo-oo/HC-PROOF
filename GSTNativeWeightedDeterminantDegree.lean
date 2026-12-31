import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
open scoped BigOperators Matrix
noncomputable section
namespace GSTNativeWeightedDeterminantDegree
open MvPolynomial
variable {I σ K : Type*} [Fintype I] [DecidableEq I] [CommRing K]

/-- Exact weighted degree budget for the native contact Sylvester ledger.
Only nonzero selected entries need obey the signed row/column budget.
This avoids the loose product of independent coefficient degree bounds. -/
theorem weighted_det_degree (A:Matrix I I (MvPolynomial σ K)) (row col:I→ℤ) (D:ℕ)
    (hentry : ∀ i j, A i j ≠ 0 → ((A i j).totalDegree : ℤ) ≤ row i+col j)
    (hbudget : (∑ i,row i)+(∑ j,col j) ≤ (D:ℤ)) :
    A.det.totalDegree≤D := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro π _
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  by_cases hz : ∏ i, A (π i) i = 0
  · rw [hz,totalDegree_zero]
    exact Nat.zero_le _
  have hnon : ∀ i, A (π i) i ≠ 0 := by
    intro i h
    apply hz
    exact Finset.prod_eq_zero (Finset.mem_univ i) h
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  have hsum : (∑ i, ((A (π i) i).totalDegree:ℤ)) ≤ ∑ i, (row (π i)+col i) :=
    Finset.sum_le_sum (fun i _ => hentry _ _ (hnon i))
  rw [Finset.sum_add_distrib,Equiv.sum_comp π row] at hsum
  exact_mod_cast hsum.trans hbudget

#print axioms weighted_det_degree
end GSTNativeWeightedDeterminantDegree
