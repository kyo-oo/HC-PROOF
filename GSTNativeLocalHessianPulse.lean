import GSTNativeHessianUnitPulse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Length

/-! Actual local row inverse from residue determinant. This closes the
unit normal Hessian local ideal comparison without a completion step. -/
namespace GSTNativeJacobianPulse
open scoped BigOperators
variable {R I : Type*} [CommRing R] [IsLocalRing R] [Fintype I] [DecidableEq I]

theorem unit_normal_hessian_of_residue {D : Type*}
    (f : R) (x : I → R) (g : D → R) (sel : I → D)
    (A : Matrix I I R) (hf : f ∈ Ideal.span (Set.range x))
    (hall : ∀ d, g d ∈ Ideal.span (Set.range x))
    (rows : ∀ i, g (sel i) = ∑ j, A i j * x j)
    (hdet : IsLocalRing.residue R A.det ≠ 0) :
    jacIdeal f g = Ideal.span (Set.range x) := by
  have hu : IsUnit A.det := (IsLocalRing.residue_ne_zero_iff_isUnit A.det).mp hdet
  apply unit_normal_hessian_full_jacIdeal f x g sel A (A⁻¹ : Matrix I I R) hf hall rows
  intro k j
  have h := congrArg (fun M : Matrix I I R => M k j) (Matrix.nonsing_inv_mul A hu)
  simpa only [Matrix.mul_apply, Matrix.one_apply] using h

theorem unit_normal_hessian_maximal {D : Type*}
    (f : R) (x : I → R) (g : D → R) (sel : I → D)
    (A : Matrix I I R) (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hf : f ∈ IsLocalRing.maximalIdeal R) (hall : ∀ d, g d ∈ IsLocalRing.maximalIdeal R)
    (rows : ∀ i, g (sel i) = ∑ j, A i j * x j)
    (hdet : IsLocalRing.residue R A.det ≠ 0) :
    jacIdeal f g = IsLocalRing.maximalIdeal R := by
  rw [← hx] at hf hall ⊢
  exact unit_normal_hessian_of_residue f x g sel A hf hall rows hdet

/-- Unit local length over the *actual local ring*, not base-field finrank. -/
theorem jacobian_length_one_of_maximal {D : Type*}
    (f : R) (g : D → R) (h : jacIdeal f g = IsLocalRing.maximalIdeal R) :
    Module.length R (R ⧸ jacIdeal f g) = 1 := by
  rw [h]
  apply Module.length_eq_one_iff.mpr
  exact isSimpleModule_iff_quot_maximal.mpr
    ⟨IsLocalRing.maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩

end GSTNativeJacobianPulse
