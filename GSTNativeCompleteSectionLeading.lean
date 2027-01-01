import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic
namespace GSTNativeCompleteSectionLeading
open scoped BigOperators Polynomial
open Polynomial
noncomputable def normalRead (k c : ℕ) (a : Fin (k+1) → ℚ) : ℚ[X] :=
  ∑ i : Fin (k+1), monomial (k-i.val) (a i * (-1:ℚ)^(k-i.val) * (Nat.choose (c+k-i.val-1) (k-i.val):ℚ))
theorem exact_leading_coefficient (k c : ℕ) (a : Fin (k+1) → ℚ) (ha : a 0=1) :
    (normalRead k c a).coeff k = (-1:ℚ)^k * (Nat.choose (c+k-1) k : ℚ) := by
  classical
  unfold normalRead
  rw [finsetSum_coeff]
  simp_rw [coeff_monomial]
  rw [Finset.sum_eq_single (0 : Fin (k+1))]
  · simp [ha]
  · intro i _ hi
    have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext (by simpa using h)))
    have hib := i.isLt
    have hlt : k - i.val < k := by omega
    simp [Nat.ne_of_lt hlt]
  · simp
theorem nonzero_read_polynomial (k c : ℕ) (hc : 0<c) (a : Fin (k+1) → ℚ) (ha : a 0=1) :
    normalRead k c a ≠ 0 := by
  intro h
  have hz := exact_leading_coefficient k c a ha
  rw [h,coeff_zero] at hz
  have choosepos : 0<Nat.choose (c+k-1) k := Nat.choose_pos (by omega)
  have hchoose : (Nat.choose (c+k-1) k : ℚ) ≠ 0 := by exact_mod_cast choosepos.ne'
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hchoose) hz.symm
end GSTNativeCompleteSectionLeading
