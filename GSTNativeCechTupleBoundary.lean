import GSTNativeCechTupleVertical
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechTupleBoundary
open GSTNativeCechSimplicialBand GSTNativeCechTupleCoordinates GSTNativeCechTupleDirectSum
open GSTNativeCechTupleVertical GSTNativeActualCechFaces
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

def rowBoundary (n:ℕ) (l:List L) : Row U W (Opposite.op ⦋n+1⦌) l→ₗ[ℚ] Row U W (Opposite.op ⦋n⦌) l :=
  ∑ i:Fin (n+2), (-1:ℚ)^i.val • rowFace U W (SimplexCategory.δ i).op l

set_option backward.isDefEq.respectTransparency false in
theorem tuple_boundary (n:ℕ) (z:GSTNativeDependentCechLabels.Band (@GSTNativeActualCechFaces.labels X L U W (n+1))) :
    tupleDecomposition U W (Opposite.op ⦋n⦌) (vertical U W n z)=
      DFinsupp.mapRange.linearMap (rowBoundary U W n) (tupleDecomposition U W (Opposite.op ⦋n+1⦌) z) := by
  calc
    _ = ∑ i : Fin (n+2), (-1:ℚ)^i.val • tupleDecomposition U W (Opposite.op ⦋n⦌) (actualFace U W i z) := by
      unfold vertical
      simp only [LinearMap.sum_apply,LinearMap.smul_apply]
      change (tupleDecomposition U W (Opposite.op ⦋n⦌)).toLinearMap _ = _
      rw [map_sum]
      simp only [map_smul,LinearEquiv.coe_coe]
    _ = _ := by
      apply DFinsupp.ext
      intro l
      simp only [DFinsupp.finsetSum_apply,DFinsupp.smul_apply]
      change _ = rowBoundary U W n l ((tupleDecomposition U W (Opposite.op ⦋n+1⦌) z) l)
      unfold rowBoundary
      simp only [LinearMap.sum_apply,LinearMap.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      have he := LinearMap.congr_fun (tuple_map_natural U W (SimplexCategory.δ i).op) z
      change tupleDecomposition U W (Opposite.op ⦋n⦌) (actualFace U W i z)=_ at he
      rw [he]
      rfl

#print axioms tuple_boundary
end GSTNativeCechTupleBoundary
