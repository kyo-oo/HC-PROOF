import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeSeamRepairPacketBudget
open scoped BigOperators
variable {I : Type*} [Fintype I]
theorem positive_small_defect (q d : I → ℝ) (Q ε : ℝ)
    (hQ : 0 ≤ Q) (hε : 0 < ε) (hq : ∀ i, q i ≤ Q)
    (hd : ∀ i, 0 ≤ d i)
    (hs : Q * (∑ i, d i) < ε * (∑ i, q i)) :
    ∃ i, 0 < q i ∧ d i < ε := by
  classical
  by_contra hn
  push_neg at hn
  have hh : ∀ i, ε * q i ≤ Q * d i := by
    intro i
    by_cases hqi : 0 < q i
    · have hdi := hn i hqi
      calc
        ε * q i ≤ ε * Q := mul_le_mul_of_nonneg_left (hq i) hε.le
        _ = Q * ε := mul_comm _ _
        _ ≤ Q * d i := mul_le_mul_of_nonneg_left hdi hQ
    · exact (mul_nonpos_of_nonneg_of_nonpos hε.le (le_of_not_gt hqi)).trans (mul_nonneg hQ (hd i))
  have hsum : (∑ i, ε * q i) ≤ ∑ i, Q * d i := Finset.sum_le_sum (fun i _ => hh i)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact (not_lt_of_ge hsum) hs
theorem repair_tail (p r c : I → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hp : ∀ i, p i ≤ R) (hr : ∀ i, 0 ≤ r i)
    (hc : ∀ i, c i ≤ p i + r i) :
    (∑ i ∈ Finset.univ.filter (fun i => R+1<c i), c i) ≤ (R+1)*(∑ i, r i) := by
  classical
  let S := Finset.univ.filter (fun i => R+1<c i)
  calc
    (∑ i ∈ S, c i) ≤ ∑ i ∈ S, (R+1)*r i := by
      apply Finset.sum_le_sum
      intro i hi
      have hci : R+1<c i := (Finset.mem_filter.mp hi).2
      have hri : 1≤r i := by linarith [hp i,hc i]
      have hh := mul_le_mul_of_nonneg_left hri hR
      nlinarith [hp i,hc i]
    _ ≤ ∑ i, (R+1)*r i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => mul_nonneg (by linarith) (hr i))
    _ = (R+1)*(∑ i,r i) := by rw [Finset.mul_sum]
end GSTNativeSeamRepairPacketBudget
