import GSTNativeCechActualRowKernel
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
noncomputable section
namespace GSTNativeCechRowFill
open GSTNativeCechSimplicialBand GSTNativeCechTupleDirectSum GSTNativeCechTupleBoundary
open GSTNativeCechActualRowProjection GSTNativeCechActualRowKernel GSTNativeCechTrueIntersection
open GSTNativeRestrictedRationalPrism GSTNativeChainCoordinates
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)
abbrev bd (Y:SSet.{0}) (n:ℕ) := ((rationalChains.obj Y).d (n+1) n).hom

theorem row_exact (l:List L) (n:ℕ)
    (fill:∀ c:GSTNativeChainCoordinates.C (B U l).toFunctor (n+1),∀ η:GSTNativeChainCoordinates.C (D U W l).toFunctor n,
      bd (B U l).toFunctor n c=includeComplement U W l n η→
      ∃ b:GSTNativeChainCoordinates.C (B U l).toFunctor (n+2),∃ a:GSTNativeChainCoordinates.C (D U W l).toFunctor (n+1),
        c=bd (B U l).toFunctor (n+1) b+includeComplement U W l (n+1) a)
    (z:Row U W (Opposite.op ⦋n+1⦌) l) (hz:rowBoundary U W n l z=0) :
    ∃ y:Row U W (Opposite.op ⦋n+2⦌) l,rowBoundary U W (n+1) l y=z := by
  obtain ⟨c,hc⟩:=project_surj U W l (n+1) z
  have hbd : project U W l n (bd (B U l).toFunctor n c)=0 := by
    rw [project_boundary,hc,hz]
  obtain ⟨η,hη⟩:=(project_kernel U W l n _).mp hbd
  obtain ⟨b,a,he⟩:=fill c η hη.symm
  refine ⟨project U W l (n+2) b,?_⟩
  rw [←project_boundary,←hc,he,map_add,project_kills_complement,add_zero]

theorem row_zero (l:List L)
    (fill:∀ c:GSTNativeChainCoordinates.C (B U l).toFunctor 0,
      ∃ b:GSTNativeChainCoordinates.C (B U l).toFunctor 1,∃ a:GSTNativeChainCoordinates.C (D U W l).toFunctor 0,
        c=bd (B U l).toFunctor 0 b+includeComplement U W l 0 a)
    (z:Row U W (Opposite.op ⦋0⦌) l) :
    ∃ y:Row U W (Opposite.op ⦋1⦌) l,rowBoundary U W 0 l y=z := by
  obtain ⟨c,hc⟩:=project_surj U W l 0 z
  obtain ⟨b,a,he⟩:=fill c
  refine ⟨project U W l 1 b,?_⟩
  rw [←project_boundary,←hc,he,map_add,project_kills_complement,add_zero]

#print axioms row_exact
#print axioms row_zero
end GSTNativeCechRowFill
