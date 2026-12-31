import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open scoped BigOperators
/-! Exact arithmetic receipts for actual diagonal normal seam weights.
Actual normal forms, projected gradients, DVR determinants and proper
grade source are independent geometry. Research draft, uncompiled. -/
namespace GSTNativeDiagonalSeam

theorem product_split {I : Type*} [DecidableEq I] (s : Finset I)
    (a : I → ℕ) (i : I) (hi : i ∈ s) :
    (∏ j ∈ s, (a j-1)) = (a i-1)*(∏ j ∈ s.erase i, (a j-1)) := by
  have hs : insert i (s.erase i) = s := Finset.insert_erase hi
  conv_lhs => rw [← hs, Finset.prod_insert (Finset.notMem_erase _ _)]

theorem seam_weight {I : Type*} [DecidableEq I] (s : Finset I)
    (a : I → ℕ) (i : I) (hi : i ∈ s) (ha : 2 ≤ a i) :
    ((∏ j ∈ s, (a j-1))/(a i-1))*a i =
      a i*(∏ j ∈ s.erase i, (a j-1)) := by
  rw [product_split s a i hi]
  have hp : 0 < a i-1 := by omega
  rw [Nat.mul_div_cancel_left _ hp, mul_comm]

theorem kernel_line_gap (p j : ℕ) :
    (j+1)*(p+j)-j = p+j*(p+j) := by
  have h : (j+1)*(p+j)=p+j*(p+j)+j := by ring
  omega

theorem kernel_line_strict (p j : ℕ) (hj : 0 < j) :
    p < (j+1)*(p+j)-j := by
  rw [kernel_line_gap]
  have hp := Nat.mul_pos hj (show 0 < p+j by omega)
  omega

theorem singular_corank_gap (p j : ℕ) (hp : 2 ≤ p) (hj : 0 < j) :
    j < j*(p-1+j) := by
  have h : 1 < p-1+j := by omega
  have h' := Nat.mul_lt_mul_of_pos_left h hj
  simpa using h'

theorem quadratic_weight (p : ℕ) : ((1:ℕ)^p)*2 = 2 := by simp
theorem cusp_weight : (((2:ℕ)-1)*(3-1)/(3-1))*3 = 3 := by norm_num

section Read
variable {A H I : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H]
theorem weighted_seam_read (F : A →ₗ[ℚ] H) (s : Finset I)
    (z : I → A) (w : I → ℕ) :
    F (∑ i ∈ s, (w i : ℚ) • z i) = ∑ i ∈ s, (w i : ℚ) • F (z i) := by
  simp only [map_sum, map_smul]
end Read

/-- Distinguish regular projected seam multiplicity from the Jacobian
length of the whole normal packet. -/
theorem seam_minus_jacobian {I : Type*} [DecidableEq I] (s : Finset I)
    (a : I → ℕ) (i : I) (hi : i ∈ s) (ha : 2 ≤ a i) :
    (((∏ j ∈ s, (a j-1))/(a i-1))*a i) - (∏ j ∈ s, (a j-1)) =
      ∏ j ∈ s.erase i, (a j-1) := by
  rw [seam_weight s a i hi ha, product_split s a i hi]
  let r := ∏ j ∈ s.erase i, (a j-1)
  change a i * r - (a i - 1) * r = r
  have h : (a i - 1 + 1) * r = a i * r := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a i)]
  rw [Nat.add_mul, one_mul] at h
  omega

end GSTNativeDiagonalSeam
