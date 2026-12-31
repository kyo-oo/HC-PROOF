import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import GSTNativePolynomialAnalyticJet

/-! The genuine submersive affine presentation has nonvanishing
analytic Jacobian minor at every complex point. -/
noncomputable section
open MvPolynomial
namespace GSTNativeSubmersivePointMinor
variable {ι σ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [CommRing A] [Algebra ℂ A]

variable (P : Algebra.SubmersivePresentation ℂ A ι σ) (e : A →ₐ[ℂ] ℂ)

def pointCoordinates : ι → ℂ := fun i => e (P.val i)

theorem pointEval (f : MvPolynomial ι ℂ) :
  eval (pointCoordinates P e) f = e (aeval P.val f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pointCoordinates]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, pointCoordinates]

theorem pointMinor :
  Matrix.det (fun j i => eval (pointCoordinates P e)
    (pderiv (P.map i) (P.relation j)) : Matrix σ σ ℂ) ≠ 0 := by
  let M : Matrix σ σ ℂ := fun j i => eval (pointCoordinates P e)
    (pderiv (P.map i) (P.relation j))
  have hM : M.transpose = P.jacobiMatrix.map
      (e.toRingHom.comp (algebraMap P.Ring A)) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, M, pointEval,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, RingHom.comp_apply]
    rw [P.algebraMap_eq]
    rfl
  have hdet : M.det = e P.jacobian := by
    rw [← Matrix.det_transpose M, hM]
    change ((e.toRingHom.comp (algebraMap P.Ring A)).mapMatrix P.jacobiMatrix).det = _
    rw [← RingHom.map_det]
    rw [P.jacobian_eq_jacobiMatrix_det]
    rfl
  change M.det ≠ 0
  rw [hdet]
  exact (P.jacobian_isUnit.map e.toRingHom).ne_zero

#print axioms pointEval
#print axioms pointMinor
end GSTNativeSubmersivePointMinor
