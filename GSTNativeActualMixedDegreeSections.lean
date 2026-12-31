import GSTNativeMixedDegreeOverlap
import GSTNativePositiveDegreeChart
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open GSTNativeLinearAxisChart GSTNativeMixedDegreeOverlap
noncomputable section
namespace GSTNativeActualMixedDegreeSections
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [CommRing K] {Y : Scheme.{u}}
variable (e : Y ⟶ Proj (grade (σ:=σ) (K:=K)))
variable (a b : MvPolynomial σ K) (N : ℕ) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous N)
abbrev W := (e ⁻¹ᵁ Proj.basicOpen _ a) ⊓ (e ⁻¹ᵁ Proj.basicOpen _ b)

theorem W_le : W e a b ≤ e ⁻¹ᵁ Proj.basicOpen _ (a*b) := by
  rw [Proj.basicOpen_mul,Scheme.Hom.preimage_inf]

def overlapSectionMap : Overlap a b →+* Γ(Y,W e a b) :=
  (Proj.awayToSection _ (a*b) ≫ e.appLE (Proj.basicOpen _ (a*b)) (W e a b) (W_le e a b)).hom

set_option backward.isDefEq.respectTransparency false in
theorem actual_left (g : MvPolynomial σ K) (hg:g.IsHomogeneous N) :
    overlapSectionMap e a b (leftMap a b N hb (frac a ha N g hg)) =
    (Y.presheaf.map (homOfLE (inf_le_left : W e a b ≤ e ⁻¹ᵁ Proj.basicOpen _ a)).op).hom
      ((e.app (Proj.basicOpen _ a)).hom ((Proj.awayToSection _ a).hom (frac a ha N g hg))) := by
  have H : (CommRingCat.ofHom (leftMap a b N hb) ≫ Proj.awayToSection _ (a*b) ≫
      e.appLE (Proj.basicOpen _ (a*b)) (W e a b) (W_le e a b)) =
      Proj.awayToSection _ a ≫ e.app (Proj.basicOpen _ a) ≫
        Y.presheaf.map (homOfLE (inf_le_left : W e a b ≤ e ⁻¹ᵁ Proj.basicOpen _ a)).op := by
    rw [← Category.assoc]
    unfold leftMap
    rw [Proj.awayMap_awayToSection,Category.assoc,e.map_appLE,e.app_eq_appLE,e.appLE_map]
  exact congrArg (fun φ => φ.hom (frac a ha N g hg)) H

set_option backward.isDefEq.respectTransparency false in
theorem actual_right (g : MvPolynomial σ K) (hg:g.IsHomogeneous N) :
    overlapSectionMap e a b (rightMap a b ha (degreeRatio b N hb g hg)) =
    (Y.presheaf.map (homOfLE (inf_le_right : W e a b ≤ e ⁻¹ᵁ Proj.basicOpen _ b)).op).hom
      ((e.app (Proj.basicOpen _ b)).hom ((Proj.awayToSection _ b).hom (degreeRatio b N hb g hg))) := by
  have H : (CommRingCat.ofHom (rightMap a b ha) ≫ Proj.awayToSection _ (a*b) ≫
      e.appLE (Proj.basicOpen _ (a*b)) (W e a b) (W_le e a b)) =
      Proj.awayToSection _ b ≫ e.app (Proj.basicOpen _ b) ≫
        Y.presheaf.map (homOfLE (inf_le_right : W e a b ≤ e ⁻¹ᵁ Proj.basicOpen _ b)).op := by
    rw [← Category.assoc]
    unfold rightMap
    rw [Proj.awayMap_awayToSection,Category.assoc,e.map_appLE,e.app_eq_appLE,e.appLE_map]
  exact congrArg (fun φ => φ.hom (degreeRatio b N hb g hg)) H

/-- Equality of the actual restricted ideal spans, in the section ring of
original X. This preserves local lengths after any germ/localization map. -/
theorem actual_overlap_ideal {I:Type*} (g:I→MvPolynomial σ K) (hg:∀ i,(g i).IsHomogeneous N) :
    Ideal.span (Set.range (fun i => (Y.presheaf.map (homOfLE (inf_le_left : W e a b ≤ e ⁻¹ᵁ Proj.basicOpen _ a)).op).hom
      ((e.app (Proj.basicOpen _ a)).hom ((Proj.awayToSection _ a).hom (frac a ha N (g i) (hg i)))))) =
    Ideal.span (Set.range (fun i => (Y.presheaf.map (homOfLE (inf_le_right : W e a b ≤ e ⁻¹ᵁ Proj.basicOpen _ b)).op).hom
      ((e.app (Proj.basicOpen _ b)).hom ((Proj.awayToSection _ b).hom (degreeRatio b N hb (g i) (hg i)))))) := by
  simp_rw [← actual_left e a b N ha hb,← actual_right e a b N ha hb]
  exact mapped_overlap_ideal_eq a b N ha hb g hg (overlapSectionMap e a b)

#print axioms actual_left
#print axioms actual_right
#print axioms actual_overlap_ideal
end GSTNativeActualMixedDegreeSections
