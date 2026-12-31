import GSTNativeEmbeddedLinearAxisPencil
noncomputable section
namespace GSTNativePositiveDegreeChart
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K]
variable {X : Scheme.{u}} (e : X ⟶ Proj (grade (σ:=σ) (K:=K)))

/-- Actual coordinate restriction from a positive-degree homogeneous
ambient chart, not only a linear coordinate chart. -/
def actualDegreeChartMap (a : MvPolynomial σ K) :
    HomogeneousLocalization.Away (grade (σ:=σ) (K:=K)) a →+*
      Γ(X,e ⁻¹ᵁ Proj.basicOpen _ a) :=
  (e.app (Proj.basicOpen _ a)).hom.comp (Proj.awayToSection _ a).hom

theorem actualDegreeChartMap_surjective [IsClosedImmersion e]
    (a : MvPolynomial σ K) (N : ℕ) (ha : a.IsHomogeneous N) (hN : 0<N) :
    Function.Surjective (actualDegreeChartMap e a) := by
  exact (e.app_surjective (Proj.basicOpen _ a)
    (Proj.isAffineOpen_basicOpen _ _ ha hN)).comp
    ((ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway
      (grade (σ:=σ) (K:=K)) a ha hN).hom).2)

#print axioms actualDegreeChartMap_surjective
end GSTNativePositiveDegreeChart
