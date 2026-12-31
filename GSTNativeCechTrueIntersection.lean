import GSTNativeCechTupleDirectSum
import GSTNativeSupportedQuotientCoordinates
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechTrueIntersection
open GSTNativeCechSimplicialBand GSTNativeCechTupleDirectSum
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

/-- Actual simultaneous containment in the genuine ordered open tuple.
The smallness condition matters exactly for the empty tuple. -/
def tupleIntersection (l:List L) : X.Subcomplex where
  obj a := {x | (∃ i,x∈(U i).obj a) ∧ (∀ i∈l,x∈(U i).obj a)}
  map f := by
    intro x hx
    refine ⟨?_,?_⟩
    · obtain ⟨i,hi⟩:=hx.1
      exact ⟨i,(U i).map f hi⟩
    · intro i hi
      exact (U i).map f (hx.2 i hi)

def rowBasisEquiv (a:SimplexCategoryᵒᵖ) (l:List L) :
    {x:Surv U W a // ∀ i∈l,x.val∈(U i).obj a} ≃
      ↥((tupleIntersection U l).obj a \ W.obj a) where
  toFun x := ⟨x.val.val,⟨⟨x.val.property.1,x.property⟩,x.val.property.2⟩⟩
  invFun x := ⟨⟨x.val,⟨x.property.1.1,x.property.2⟩⟩,x.property.1.2⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

/-- Actual vertical tuple row is exactly the surviving basis quotient
of the true intersection by the true complement, expressed in the
genuine chain coordinates. -/
def rowQuotientEquiv (a:SimplexCategoryᵒᵖ) (l:List L) :
    (Finsupp.supported ℚ ℚ ((tupleIntersection U l).obj a) ⧸
      (Finsupp.supported ℚ ℚ (W.obj a)).comap (Finsupp.supported ℚ ℚ ((tupleIntersection U l).obj a)).subtype)
      ≃ₗ[ℚ] Row U W a l :=
  (GSTNativeSupportedQuotientCoordinates.quotientEquiv _ _).trans
    (Finsupp.domLCongr (rowBasisEquiv U W a l).symm)

#print axioms rowBasisEquiv
#print axioms rowQuotientEquiv
end GSTNativeCechTrueIntersection
