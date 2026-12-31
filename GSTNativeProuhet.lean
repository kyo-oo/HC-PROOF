import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Polynomial
open scoped BigOperators
/-! Exact shifted binary-parity generating polynomial. Actual source
reads and the oriented kernel incidence are independently proved.
Research draft, uncompiled. -/
namespace GSTNativeProuhet
noncomputable section

def geom : ℕ → Polynomial ℚ
  | 0 => 0
  | n+1 => (1+X)*geom n+1

theorem geom_identity (n : ℕ) :
    (1+X : Polynomial ℚ)^n = 1+X*geom n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [pow_succ', ih, geom]
    ring

@[simp] theorem geom_eval_zero (n : ℕ) :
    (geom n).eval 0 = (n : ℚ) := by
  induction n with
  | zero => simp [geom]
  | succ n ih => simp [geom, ih, Nat.cast_succ]

def parity : ℕ → Polynomial ℚ
  | 0 => 1
  | k+1 => parity k * (1-(1+X)^(2^k))

def cofactor : ℕ → Polynomial ℚ
  | 0 => 1
  | k+1 => cofactor k * geom (2^k)

theorem parity_factor (k : ℕ) :
    parity k = (-X)^k * cofactor k := by
  induction k with
  | zero => simp [parity, cofactor]
  | succ k ih =>
    rw [parity, cofactor, ih, geom_identity (2^k), pow_succ]
    ring

theorem parity_product (k : ℕ) :
    parity k = ∏ i ∈ Finset.range k, (1-(1+X)^(2^i)) := by
  induction k with
  | zero => simp [parity]
  | succ k ih => rw [parity, Finset.prod_range_succ, ih]

theorem cofactor_eval_zero (k : ℕ) :
    (cofactor k).eval 0 = ∏ i ∈ Finset.range k, (2:ℚ)^i := by
  induction k with
  | zero => simp [cofactor]
  | succ k ih =>
    simp [cofactor, ih, Finset.prod_range_succ]

theorem cofactor_nonzero_at_origin (k : ℕ) : (cofactor k).eval 0 ≠ 0 := by
  rw [cofactor_eval_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))

theorem exact_order_certificate (k : ℕ) :
    ∃ Q : Polynomial ℚ, parity k = (-X)^k * Q ∧ Q.eval 0 ≠ 0 :=
  ⟨cofactor k, parity_factor k, cofactor_nonzero_at_origin k⟩

theorem parity_X_factor (k : ℕ) :
    parity k = X^k * (C ((-1 : ℚ)^k) * cofactor k) := by
  rw [parity_factor, ← neg_one_mul (X : Polynomial ℚ), mul_pow]
  simp only [map_pow, map_neg, map_one]
  ring

theorem parity_coeff_below (k d : ℕ) (h : d < k) : (parity k).coeff d = 0 := by
  rw [parity_X_factor, coeff_X_pow_mul', if_neg (not_le.mpr h)]

theorem parity_coeff_pivot (k : ℕ) :
    (parity k).coeff k = (-1 : ℚ)^k * (∏ i ∈ Finset.range k, (2:ℚ)^i) := by
  rw [parity_X_factor, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_C_mul, coeff_zero_eq_eval_zero, cofactor_eval_zero]

theorem parity_coeff_pivot_ne_zero (k : ℕ) : (parity k).coeff k ≠ 0 := by
  rw [parity_coeff_pivot]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by norm_num)))

end
end GSTNativeProuhet
