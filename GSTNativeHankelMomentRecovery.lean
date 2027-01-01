import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
noncomputable section
open scoped BigOperators Matrix
namespace GSTNativeHankelMomentRecovery
variable {K : Type*} [Field K]
def moment {n : ℕ} (a c : Fin n → K) (j : ℕ) : K := ∑ i, c i * a i ^ j
def hankel {n : ℕ} (a c : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => moment a c (i.val+j.val)
theorem hankel_factor {n : ℕ} (a c : Fin n → K) :
    hankel a c = (Matrix.vandermonde a)ᵀ * Matrix.diagonal c * Matrix.vandermonde a := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [hankel,moment, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring
theorem hankel_det {n : ℕ} (a c : Fin n → K) :
    (hankel a c).det = (Matrix.vandermonde a).det ^ 2 * ∏ i, c i := by
  rw [hankel_factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  ring
theorem hankel_det_nonzero {n : ℕ} (a c : Fin n → K)
    (ha : Function.Injective a) (hc : ∀ i, c i ≠ 0) :
    (hankel a c).det ≠ 0 := by
  rw [hankel_det]
  apply mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i))
  exact Matrix.det_vandermonde_ne_zero_iff.mpr ha
theorem recurrence_from_roots {n r : ℕ} (a c : Fin n → K) (p : Fin (r+1) → K)
    (hp : ∀ i, ∑ j, p j * a i ^ j.val = 0) (k : ℕ) :
    ∑ j, p j * moment a c (k+j.val) = 0 := by
  unfold moment
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  calc
    (∑ j : Fin (r+1), p j * (c i * a i ^ (k+j.val))) =
      c i * a i^k * ∑ j : Fin (r+1), p j * a i^j.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ = 0 := by rw [hp i,mul_zero]
end GSTNativeHankelMomentRecovery
