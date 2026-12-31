import GSTNativeCechSimplicialBand
open CategoryTheory Simplicial AlgebraicTopology SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechActualVerticalSquare
open GSTNativeActualCechFaces GSTNativeCechSimplicialBand
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

def actualComplex := (alternatingFaceMapComplex (ModuleCat.{0} ℚ)).obj (actualBand U W)

theorem actual_d (n:ℕ) :
    ((actualComplex U W).d (n+1) n).hom = vertical U W n := by
  rw [show (actualComplex U W).d (n+1) n =
    AlternatingFaceMapComplex.objD (actualBand U W) n from alternatingFaceMapComplex_obj_d _ _]
  unfold AlternatingFaceMapComplex.objD vertical
  change (∑ i:Fin (n+2), (-1:ℤ)^i.val • ModuleCat.ofHom (actualFace U W i)).hom = _
  rw [ModuleCat.hom_sum]
  simp only [ModuleCat.hom_zsmul,←Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,Int.cast_one]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem actual_vertical_squared (n:ℕ) :
    (vertical U W n).comp (vertical U W (n+1))=0 := by
  rw [←actual_d,←actual_d]
  have he := (actualComplex U W).d_comp_d (n+2) (n+1) n
  exact congrArg ModuleCat.Hom.hom he

#print axioms actual_d
#print axioms actual_vertical_squared
end GSTNativeCechActualVerticalSquare
