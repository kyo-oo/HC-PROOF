import GSTNativeJacobianLocalization
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Separated

namespace GSTNativeJacobianSheafGlue
open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
noncomputable section
universe u
variable {X : Scheme.{u}}

/-- Extend the actual affine chart ideal via the genuine chart inclusion. -/
def chartExtension (U : X.affineOpens) (J : Ideal Γ(X,U.1)) : X.IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop (J.map U.1.topIso.inv.hom)).map U.1.ι

abbrev overlap (U V : X.affineOpens) : X.Opens := U.1.ι ''ᵁ U.1.ι ⁻¹ᵁ V.1

theorem overlap_eq (U V : X.affineOpens) : overlap U V = U.1 ⊓ V.1 := by
  simp [overlap, Scheme.Hom.image_preimage_eq_opensRange_inf]

noncomputable def fromLeft (U V : X.affineOpens) : Γ(X,U.1) →+* Γ(X,overlap U V) :=
  (X.presheaf.map (homOfLE (by rw [overlap_eq]; exact inf_le_left)).op).hom
noncomputable def fromRight (U V : X.affineOpens) : Γ(X,V.1) →+* Γ(X,overlap U V) :=
  (X.presheaf.map (homOfLE (by rw [overlap_eq]; exact inf_le_right)).op).hom

set_option backward.isDefEq.respectTransparency false in
theorem chartExtension_ideal (U V : X.affineOpens) [IsAffineHom U.1.ι]
    (J : Ideal Γ(X,U.1)) :
    (chartExtension U J).ideal V = (J.map (fromLeft U V)).comap (fromRight U V) := by
  rw [chartExtension, Scheme.IdealSheafData.ideal_map_of_isAffineHom,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  rw [Ideal.map_map]
  congr 1
  · unfold fromLeft
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.toScheme_presheaf_map,
      ← CommRingCat.hom_comp, ← Functor.map_comp]
    congr 2

set_option backward.isDefEq.respectTransparency false in
theorem chartExtension_self (U : X.affineOpens) [IsAffineHom U.1.ι]
    (J : Ideal Γ(X,U.1)) : (chartExtension U J).ideal U = J := by
  rw [chartExtension_ideal]
  have e : overlap U U = U.1 := by simp [overlap_eq]
  have h : fromLeft U U = fromRight U U := rfl
  rw [h]
  exact Ideal.comap_map_of_bijective _ (by
    unfold fromRight
    have he : homOfLE (show overlap U U ≤ U.1 from e.le) = eqToHom e := Subsingleton.elim _ _
    rw [he]
    exact (X.presheaf.mapIso (eqToIso e).op).commRingCatIsoToRingEquiv.bijective)

variable {ι : Type*} [Finite ι]
/-- Finite actual chart extensions glued as an intersection of ideal sheaves. -/
def glued (U : ι → X.affineOpens) (J : ∀ i, Ideal Γ(X,(U i).1)) : X.IdealSheafData :=
  ⨅ i, chartExtension (U i) (J i)

/-- Exact local charts (not merely radical supports) once actual overlap
map equality has been verified; extension does not lose multiplicities. -/
theorem glued_ideal (U : ι → X.affineOpens) (J : ∀ i, Ideal Γ(X,(U i).1))
    [∀ i, IsAffineHom (U i).1.ι]
    (hcompat : ∀ i j, (J i).map (fromRight (U j) (U i)) =
      (J j).map (fromLeft (U j) (U i))) (i : ι) :
    (glued U J).ideal (U i) = J i := by
  rw [glued, Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  apply le_antisymm
  · rw [← chartExtension_self (U i) (J i)]
    exact iInf_le (fun j => (chartExtension (U j) (J j)).ideal (U i)) i
  · apply le_iInf
    intro j
    rw [chartExtension_ideal, ← Ideal.map_le_iff_le_comap, hcompat i j]

/-- Closed support of the glued native ideals agrees exactly with each
original chart's zero-locus when that chart contains the point. -/
theorem glued_support_iff (U : ι → X.affineOpens) (J : ∀ i, Ideal Γ(X,(U i).1))
    [∀ i, IsAffineHom (U i).1.ι]
    (hcompat : ∀ i j, (J i).map (fromRight (U j) (U i)) =
      (J j).map (fromLeft (U j) (U i))) (i : ι) (x : X) (hx : x ∈ (U i).1) :
    x ∈ (glued U J).support ↔ x ∈ X.zeroLocus (U := (U i).1) (J i) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, glued_ideal U J hcompat]

end
end GSTNativeJacobianSheafGlue
#print axioms GSTNativeJacobianSheafGlue.glued_ideal
#print axioms GSTNativeJacobianSheafGlue.glued_support_iff
