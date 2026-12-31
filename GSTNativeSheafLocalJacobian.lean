import GSTNativeLinearAxisJacobianSheaf
import GSTNativeJacobianLocalization

/-! Exact actual localized ideal of the glued homogeneous Jacobian
subscheme. The localized quotient is the genuine intrinsic local ring
quotient, not an abstract multiplicity label. -/
noncomputable section
namespace GSTNativeSheafLocalJacobian
open AlgebraicGeometry CategoryTheory
open GSTNativeLinearAxisJacobianSheaf GSTNativeJacobianSmoothGlue
open GSTNativeProjectiveOverlapJacobian GSTNativeJacobianLocalization
universe u
variable {K : Type u} [CommRing K] {X : Scheme.{u}}

theorem localize_chartJac (g : X ⟶ Spec (.of K)) [Smooth g]
    (U : X.affineOpens) (f : Γ(X,U.1)) (P : Ideal Γ(X,U.1)) [P.IsPrime] :
    letI : Algebra K Γ(X,U.1) := sectionAlgebra (baseScalar g) U.1
    Ideal.map (algebraMap Γ(X,U.1) (Localization.AtPrime P)) (chartJac (baseScalar g) U f) =
    intrinsicJacobian (K:=K) (algebraMap Γ(X,U.1) (Localization.AtPrime P) f) := by
  letI : Algebra K Γ(X,U.1) := sectionAlgebra (baseScalar g) U.1
  letI : Algebra.Smooth K Γ(X,U.1) := (scalarMap_smooth g U).toAlgebra
  letI : Algebra.FormallyEtale Γ(X,U.1) (Localization.AtPrime P) :=
    Algebra.FormallyEtale.of_isLocalization P.primeCompl
  exact intrinsic_map_etale f

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type u} {J : Type*} [Finite J] [X.IsSeparated]

theorem localize_actual_linear_axis_sheaf
    (e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (a : J → MvPolynomial σ K) (ha : ∀ j, (a j).IsHomogeneous 1)
    (g : X ⟶ Spec (.of K)) [Smooth g]
    (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) (i : J)
    (P : Ideal Γ(X,(chart e a ha i).1)) [P.IsPrime] :
    letI : Algebra K Γ(X,(chart e a ha i).1) :=
      sectionAlgebra (baseScalar g) (chart e a ha i).1
    Ideal.map (algebraMap Γ(X,(chart e a ha i).1) (Localization.AtPrime P))
      ((nativeJacobianSheaf e a ha g n f hf).ideal (chart e a ha i)) =
    intrinsicJacobian (K:=K) (algebraMap Γ(X,(chart e a ha i).1) (Localization.AtPrime P)
      (localSection e a ha i n f hf)) := by
  rw [nativeJacobianSheaf_ideal]
  exact localize_chartJac g (chart e a ha i) (localSection e a ha i n f hf) P

end GSTNativeSheafLocalJacobian
