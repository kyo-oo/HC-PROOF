import GSTNativeJacobianSheafGlue
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

namespace GSTNativeJacobianSmoothGlue
open CategoryTheory AlgebraicGeometry GSTNativeJacobianSheafGlue
open GSTNativeProjectiveOverlapJacobian GSTNativeJacobianLocalization
open scoped AlgebraicGeometry
noncomputable section
universe u
variable {X : Scheme.{u}} {K : Type u} [CommRing K]

abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X,U) →+* Γ(X,V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- Scalar map from the global structure algebra, restricted to the true sections. -/
def scalarMap (s : K →+* Γ(X,⊤)) (U : X.Opens) : K →+* Γ(X,U) :=
  (res le_top).comp s

@[instance_reducible] def sectionAlgebra (s : K →+* Γ(X,⊤)) (U : X.Opens) : Algebra K Γ(X,U) :=
  (scalarMap s U).toAlgebra

-- Explicit scalar tower, with no arbitrary independent choices of chart algebra.
theorem resTower (s : K →+* Γ(X,⊤)) {U V : X.Opens} (h : V ≤ U) :
    @IsScalarTower K Γ(X,U) Γ(X,V)
      (sectionAlgebra s U).toSMul (res h).toAlgebra.toSMul (sectionAlgebra s V).toSMul := by
  letI : Algebra K Γ(X,U) := sectionAlgebra s U
  letI : Algebra K Γ(X,V) := sectionAlgebra s V
  letI : Algebra Γ(X,U) Γ(X,V) := (res h).toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  change scalarMap s V = (res h).comp (scalarMap s U)
  unfold scalarMap
  rw [← RingHom.comp_assoc,← CommRingCat.hom_comp,← Functor.map_comp]
  rfl

/-- Restriction between affine opens in the actual scheme is étale. -/
theorem resEtale {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (res h).Etale := by
  have e : (𝟙 X : X ⟶ X).appLE U V (by simpa using h) = X.presheaf.map (homOfLE h).op := by
    simp [Scheme.Hom.appLE]
    exact Category.id_comp _
  change (X.presheaf.map (homOfLE h).op).hom.Etale
  rw [← e]
  exact (𝟙 X : X ⟶ X).etale_appLE hU hV _

/-- The true affine chart scalar Jacobian (equation plus all derivations). -/
def chartJac (s : K →+* Γ(X,⊤)) (U : X.affineOpens) (f : Γ(X,U.1)) : Ideal Γ(X,U.1) :=
  @intrinsicJacobian K Γ(X,U.1) _ _ (sectionAlgebra s U.1) f

/-- Smooth chart algebra supplied by the original morphism, rather than
an abstract smoothness receipt. -/
def baseScalar (g : X ⟶ Spec (CommRingCat.of K)) : K →+* Γ(X,⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom

theorem scalarMap_smooth (g : X ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (U : X.affineOpens) : (scalarMap (baseScalar g) U.1).Smooth := by
  have e := g.smooth_appLE (isAffineOpen_top _) U.2 (le_top.trans (by simp))
  have e' : (scalarMap (baseScalar g) U.1) =
      (g.appLE ⊤ U.1 (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom := by
    ext k
    rfl
  rw [e']
  exact (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.bijective).comp e

set_option backward.isDefEq.respectTransparency false in
theorem chartJac_map (g : X ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (U V : X.affineOpens) (h : V.1 ≤ U.1) (f : Γ(X,U.1)) :
    (chartJac (baseScalar g) U f).map (res h) = chartJac (baseScalar g) V (res h f) := by
  letI : Algebra K Γ(X,U.1) := sectionAlgebra (baseScalar g) U.1
  letI : Algebra K Γ(X,V.1) := sectionAlgebra (baseScalar g) V.1
  letI : Algebra Γ(X,U.1) Γ(X,V.1) := (res h).toAlgebra
  haveI : IsScalarTower K Γ(X,U.1) Γ(X,V.1) := resTower (baseScalar g) h
  haveI : Algebra.Etale Γ(X,U.1) Γ(X,V.1) := (resEtale U.2 V.2 h).toAlgebra
  haveI : Algebra.Smooth K Γ(X,U.1) := (scalarMap_smooth g U).toAlgebra
  exact intrinsic_map_etale f

variable [X.IsSeparated]

theorem affineInclusion (U : X.affineOpens) : IsAffineHom U.1.ι := by
  constructor
  intro V hV
  apply (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U.1.ι).mp
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact U.2.inf hV

abbrev overlapAffine (U V : X.affineOpens) : X.affineOpens :=
  ⟨overlap U V, by rw [overlap_eq]; exact U.2.inf V.2⟩

variable {ι : Type*} [Finite ι]

/-- The original scheme's closed Jacobian subscheme, built from its native
local equations. Local equation changes by units do not affect this ideal. -/
def smoothJacobianSheaf (g : X ⟶ Spec (CommRingCat.of K))
    (U : ι → X.affineOpens) (f : ∀ i, Γ(X,(U i).1)) : X.IdealSheafData :=
  glued U (fun i => chartJac (baseScalar g) (U i) (f i))

set_option backward.isDefEq.respectTransparency false in
theorem smoothJacobianSheaf_ideal (g : X ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (U : ι → X.affineOpens) (f : ∀ i, Γ(X,(U i).1))
    (htrans : ∀ i j, ∃ a b : Γ(X,overlap (U j) (U i)), a*b=1 ∧
      fromRight (U j) (U i) (f i) = a*fromLeft (U j) (U i) (f j))
    (i : ι) : (smoothJacobianSheaf g U f).ideal (U i) = chartJac (baseScalar g) (U i) (f i) := by
  haveI : ∀ j, IsAffineHom (U j).1.ι := fun j => affineInclusion (U j)
  unfold smoothJacobianSheaf
  apply glued_ideal U _ _ i
  intro i j
  let W := overlapAffine (U j) (U i)
  have hi : W.1 ≤ (U i).1 := by change overlap (U j) (U i) ≤ _; rw [overlap_eq]; exact inf_le_right
  have hj : W.1 ≤ (U j).1 := by change overlap (U j) (U i) ≤ _; rw [overlap_eq]; exact inf_le_left
  change (chartJac (baseScalar g) (U i) (f i)).map (res hi) =
      (chartJac (baseScalar g) (U j) (f j)).map (res hj)
  rw [chartJac_map g (U i) W hi, chartJac_map g (U j) W hj]
  obtain ⟨a,b,hab,he⟩ := htrans i j
  change res hi (f i) = a * res hj (f j) at he
  rw [he]
  letI : Algebra K Γ(X,W.1) := sectionAlgebra (baseScalar g) W.1
  exact intrinsicJacobian_mul_unit a b _ hab

/-- The support is closed on the prescribed original smooth separated scheme;
chartwise it is the genuine scalar Jacobian zero locus, not a formal readout. -/
theorem smoothJacobianSheaf_support (g : X ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (U : ι → X.affineOpens) (f : ∀ i, Γ(X,(U i).1))
    (htrans : ∀ i j, ∃ a b : Γ(X,overlap (U j) (U i)), a*b=1 ∧
      fromRight (U j) (U i) (f i) = a*fromLeft (U j) (U i) (f j))
    (i : ι) (x : X) (hx : x ∈ (U i).1) :
    x ∈ (smoothJacobianSheaf g U f).support ↔
      x ∈ X.zeroLocus (U := (U i).1) (chartJac (baseScalar g) (U i) (f i)) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx,
    smoothJacobianSheaf_ideal g U f htrans]

end
end GSTNativeJacobianSmoothGlue
#print axioms GSTNativeJacobianSmoothGlue.chartJac_map
#print axioms GSTNativeJacobianSmoothGlue.smoothJacobianSheaf_ideal
#print axioms GSTNativeJacobianSmoothGlue.smoothJacobianSheaf_support
