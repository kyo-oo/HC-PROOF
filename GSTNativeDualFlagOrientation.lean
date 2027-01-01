import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Arithmetic orientation normalization for native dual-block incidence.
The actual maximal-flag boundary identity remains a geometric receipt;
this removes the dimension-dependent sign without altering support. -/
namespace GSTNativeDualFlagOrientation
open scoped BigOperators

def orient : ℕ → ℚ
  | 0 => 1
  | k+1 => (-1)^(k+1) * orient k

theorem orientation_square (k : ℕ) : orient k * orient k = 1 := by
  induction k with
  | zero => norm_num [orient]
  | succ k ih =>
    rw [orient]
    calc
      _ = ((-1:ℚ)^(k+1)*(-1)^(k+1)) * (orient k*orient k) := by ring
      _ = 1 := by rw [←mul_pow,ih]; norm_num

theorem orientation_shift (k : ℕ) : orient k * (-1)^(k+1) = orient (k+1) := by
  rw [orient]; ring

/-- The actual signed boundary receipt for one dual block, after
normalizing source and all incident cofaces, is ordinary incidence. -/
theorem normalize_boundary {M : Type*} [AddCommGroup M] [Module ℚ M]
    {I : Type*} (S : Finset I) (k : ℕ) (coeff : I→ℚ) (D : I→M) :
    orient k • (((-1:ℚ)^(k+1)) • (∑ i∈S, coeff i • D i)) =
      ∑ i∈S, coeff i • (orient (k+1) • D i) := by
  rw [smul_smul, orientation_shift, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_smul,smul_smul,mul_comm]

/-- Opposite actual incidence contributions of an interior flag cancel
before the normal-weight transport, at all grades. -/
theorem interior_flag_cancel {M : Type*} [AddCommGroup M] [Module ℚ M]
    (k : ℕ) (a : ℚ) (D : M) :
    orient k • (a • D + (-a) • D) = 0 := by
  rw [←add_smul,add_neg_cancel,zero_smul,smul_zero]

#print axioms orientation_square
#print axioms normalize_boundary
#print axioms interior_flag_cancel
end GSTNativeDualFlagOrientation
