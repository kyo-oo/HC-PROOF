import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Eval.Defs
noncomputable section
namespace GSTNativePolynomialProjectionFamily
open Matrix Polynomial
variable {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
/-- A polynomial family of actual coefficient maps, surjective at its
marked parameter, has one determinant certificate and polynomial right
inverse up to that scalar on a whole principal base open. -/
theorem polynomial_right_inverse_certificate (M : Matrix m n (Polynomial K))
    (hzero : Function.Surjective (M.map (Polynomial.evalRingHom 0)).mulVec) :
    ∃ (Δ : Polynomial K) (R : Matrix n m (Polynomial K)),
     Δ.eval 0 = 1 ∧ M * R = Δ • (1 : Matrix m m (Polynomial K)) ∧
       ∀ t : K, Δ.eval t ≠ 0 → Function.Surjective (M.map (Polynomial.evalRingHom t)).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hzero
  let B' : Matrix n m (Polynomial K) := B.map (Polynomial.C : K →+* Polynomial K)
  let Δ := (M * B').det
  have hmap (t : K) : Δ.eval t = ((M.map (Polynomial.evalRingHom t)) * B).det := by
    change Polynomial.evalRingHom t ((M * B').det) = _
    rw [RingHom.map_det]
    change ((M * B').map (Polynomial.evalRingHom t)).det = _
    have hBmap : B'.map (Polynomial.evalRingHom t) = B := by
      ext i j
      change (Polynomial.C (B i j)).eval t = B i j
      exact Polynomial.eval_C
    rw [Matrix.map_mul,hBmap]
  refine ⟨Δ, B' * (M * B').adjugate, ?_, ?_, ?_⟩
  · rw [hmap,hB,Matrix.det_one]
  · rw [← Matrix.mul_assoc,Matrix.mul_adjugate]
  · intro t ht
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    let A := M.map (Polynomial.evalRingHom t)
    have hdet : (A*B).det ≠ 0 := by simpa only [hmap, A] using ht
    have hunit : IsUnit (A*B).det := isUnit_iff_ne_zero.mpr hdet
    refine ⟨B*(A*B)⁻¹,?_⟩
    change A*(B*(A*B)⁻¹)=1
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ hunit
#print axioms polynomial_right_inverse_certificate
end GSTNativePolynomialProjectionFamily
