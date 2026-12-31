import GSTNativeCommonLinearAxis
import GSTNativeLinearAxisJacobianSheaf

/-! The native projective encoder uses one common bank axis alongside all
ordinary axes. This is an actual finite affine cover of the original scheme,
not a new world or a replacement variety. -/
noncomputable section
namespace GSTNativeAugmentedAxisCover
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeLinearAxisJacobianSheaf GSTNativeLinearAxisChart
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K] [Infinite K] [Finite σ] {X : Scheme.{u}}

def axes (ell : MvPolynomial σ K) : Option σ → MvPolynomial σ K
  | none => ell
  | some i => MvPolynomial.X i

theorem axes_homogeneous (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1) :
    ∀ i, (axes ell i).IsHomogeneous 1 := by
  intro i
  cases i with
  | none => exact hell
  | some a => exact isHomogeneous_X K a

theorem actual_standard_axis_exists (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (x : X) :
    ∃ a : σ, x ∈ e ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a) := by
  obtain ⟨a,ha⟩ := GSTNativeCommonLinearAxis.projective_point_variable_avoidance (e x)
  exact ⟨a,ha⟩

theorem augmented_axis_cover
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1) (x : X) :
    ∃ i : Option σ, x ∈ (chart e (axes ell) (axes_homogeneous ell hell) i).1 := by
  obtain ⟨a,ha⟩ := actual_standard_axis_exists e x
  exact ⟨some a,ha⟩

#print axioms augmented_axis_cover
end GSTNativeAugmentedAxisCover
