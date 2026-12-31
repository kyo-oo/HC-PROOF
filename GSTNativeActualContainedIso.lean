import GSTNativeSafeSimplicialSubcomplex
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativePLInterpolation GSTNativePLSimplicialCylinder GSTNativeSafeSimplicialSubcomplex
noncomputable section
namespace GSTNativeActualContainedIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (V : Set E)

/-- The actual singular simplicial set of the genuine open/subspace V
is precisely the ambient subcomplex consisting of simplices with range
in V. Both directions use the original continuous maps. -/
def simplexEquiv (a:SimplexCategoryᵒᵖ) : (contained V).toFunctor.obj a ≃ (SE ↥V).obj a where
  toFun x := ((TopCat.of ↥V).toSSetObjEquiv a).symm
    ⟨fun w => ⟨read x.val w,x.property w⟩,(read x.val).continuous.subtype_mk _⟩
  invFun y := ⟨((TopCat.of E).toSSetObjEquiv a).symm
    ⟨fun w => ((TopCat.of ↥V).toSSetObjEquiv a y w : E),
    continuous_subtype_val.comp ((TopCat.of ↥V).toSSetObjEquiv a y).continuous⟩,by
      intro w
      exact (((TopCat.of ↥V).toSSetObjEquiv a y) w).property⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    apply ((TopCat.of ↥V).toSSetObjEquiv a).injective
    ext w
    rfl

def actualIso : (contained V).toFunctor ≅ SE ↥V :=
  NatIso.ofComponents (fun a => (simplexEquiv V a).toIso) (by
    intro a b h
    apply ConcreteCategory.ext_apply
    intro x
    apply ((TopCat.of ↥V).toSSetObjEquiv b).injective
    ext w
    rfl)

#print axioms simplexEquiv
#print axioms actualIso
end GSTNativeActualContainedIso
