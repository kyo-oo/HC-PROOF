import GSTNativeCechTupleBoundary
import GSTNativeCoordinateSupport
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechActualRowProjection
open GSTNativeCechSimplicialBand GSTNativeCechTupleDirectSum GSTNativeCechTupleVertical
open GSTNativeCechTrueIntersection GSTNativeCechTupleBoundary
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift GSTNativeChainCoordinates
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)
abbrev B (l:List L):=tupleIntersection U l
abbrev D (l:List L):= B U l ⊓ W
def rowUnit {a:SimplexCategoryᵒᵖ} (l:List L) (x:(B U l).toFunctor.obj a) : Row U W a l := by
  classical
  exact if h:x.val∉W.obj a then Finsupp.single ⟨⟨x.val,x.property.1,h⟩,x.property.2⟩ 1 else 0
def project (l:List L) (n:ℕ) : GSTNativeChainCoordinates.C (B U l).toFunctor n →ₗ[ℚ] Row U W (Opposite.op ⦋n⦌) l :=
  (Finsupp.llift _ ℚ ℚ _ (rowUnit U W l)).comp (toCoords _ n)

@[simp] theorem project_gen (l:List L) (n:ℕ) (x:(B U l).toFunctor _⦋n⦌) :
  project U W l n (gen _ n x)=rowUnit U W l x := by
  classical
  simp [project]

set_option backward.isDefEq.respectTransparency false in
theorem project_surj (l:List L) (n:ℕ) : Function.Surjective (project U W l n) := by
  classical
  let f : Row U W (Opposite.op ⦋n⦌) l →ₗ[ℚ] GSTNativeChainCoordinates.C (B U l).toFunctor n :=
    Finsupp.llift _ ℚ ℚ _ (fun x=>gen _ n ⟨x.val.val,x.val.property.1,x.property⟩)
  have hf : (project U W l n).comp f=LinearMap.id := by
    apply (Finsupp.llift _ ℚ ℚ _).symm.injective
    funext x
    simp only [Finsupp.llift_symm_apply,LinearMap.comp_apply,LinearMap.id_apply]
    have hfx : f (Finsupp.single x 1)=gen (B U l).toFunctor n ⟨x.val.val,x.val.property.1,x.property⟩ := by simp [f]
    rw [hfx]
    change project U W l n (gen (B U l).toFunctor n ⟨x.val.val,x.val.property.1,x.property⟩)=_
    rw [project_gen]
    simp [rowUnit,x.val.property.2]
  intro z
  exact ⟨f z,LinearMap.congr_fun hf z⟩

set_option backward.isDefEq.respectTransparency false in
theorem project_face {a b:SimplexCategoryᵒᵖ} (l:List L) (f:a⟶b) (x:(B U l).toFunctor.obj a) :
    rowFace U W f l (rowUnit U W l x)=rowUnit U W l ((B U l).toFunctor.map f x) := by
  classical
  by_cases h:x.val∈W.obj a
  · have hm : X.map f x.val ∈ W.obj b := W.map f h
    have hm' : ((B U l).toFunctor.map f x).val ∈ W.obj b := hm
    simp [rowUnit,h,hm,hm']
  · by_cases hf:X.map f x.val∈W.obj b
    · have hf' : ((B U l).toFunctor.map f x).val ∈ W.obj b := hf
      simp [rowUnit,h,rowFace_unit,rowFace0,survives,hf,hf']
    · have hf' : ((B U l).toFunctor.map f x).val ∉ W.obj b := hf
      simp [rowUnit,h,rowFace_unit,rowFace0,survives,hf,hf',target]

theorem gen_boundary (Y:SSet.{0}) (n:ℕ) (x:Y _⦋n+1⦌) :
  ((rationalChains.obj Y).d (n+1) n).hom (gen Y (n+1) x) =
    ∑ i:Fin (n+2),(-1:ℚ)^i.val • gen Y n (Y.δ i x) := by
  change ((Y.chainComplex (ModuleCat.of ℚ ℚ)).d (n+1) n).hom ((Y.ιChainComplex (R:=ModuleCat.of ℚ ℚ) x).hom 1) = _
  rw [←LinearMap.comp_apply,←ModuleCat.hom_comp,Y.ιChainComplex_d]
  simp only [ModuleCat.hom_sum,LinearMap.sum_apply,ModuleCat.hom_smul,LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Int.cast_smul_eq_zsmul ℚ]
  push_cast
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem project_boundary (l:List L) (n:ℕ) (c:GSTNativeChainCoordinates.C (B U l).toFunctor (n+1)) :
  project U W l n (((rationalChains.obj (B U l).toFunctor).d (n+1) n).hom c) =
    rowBoundary U W n l (project U W l (n+1) c) := by
  let Y := (B U l).toFunctor
  have h : (project U W l n).comp ((rationalChains.obj Y).d (n+1) n).hom =
    (rowBoundary U W n l).comp (project U W l (n+1)) := by
    apply LinearMap.ext
    intro c'
    rw [←(LinearEquiv.symm_apply_apply (coordEquiv Y (n+1)) c')]
    generalize (coordEquiv Y (n+1)) c'=z
    change ((project U W l n).comp ((rationalChains.obj Y).d (n+1) n).hom) (fromCoords Y (n+1) z)=_
    have hh : ((project U W l n).comp ((rationalChains.obj Y).d (n+1) n).hom).comp (fromCoords Y (n+1)) =
      ((rowBoundary U W n l).comp (project U W l (n+1))).comp (fromCoords Y (n+1)) := by
      apply (Finsupp.llift _ ℚ ℚ _).symm.injective
      funext x
      change project U W l n (((rationalChains.obj (B U l).toFunctor).d (n+1) n).hom (fromCoords (B U l).toFunctor (n+1) (Finsupp.single x 1))) = rowBoundary U W n l (project U W l (n+1) (fromCoords (B U l).toFunctor (n+1) (Finsupp.single x 1)))
      rw [fromCoords_single,gen_boundary,project_gen,map_sum]
      simp only [map_smul,project_gen]
      unfold rowBoundary
      simp only [LinearMap.sum_apply,LinearMap.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [project_face]
      rfl
    exact LinearMap.congr_fun hh z
  exact LinearMap.congr_fun h c

#print axioms project_surj
#print axioms project_face
#print axioms project_boundary
end GSTNativeCechActualRowProjection
