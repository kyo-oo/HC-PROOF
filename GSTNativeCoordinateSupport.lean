import GSTNativeChainSubcomplexInjectivity
import Mathlib.LinearAlgebra.Finsupp.Span
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift GSTNativeChainCoordinates
noncomputable section
namespace GSTNativeCoordinateSupport
variable {X:SSet.{0}}

theorem inclusion_coordinate_range (B:X.Subcomplex) (n:ℕ) :
    LinearMap.range ((toCoords X n).comp ((rationalChains.map B.ι).f n).hom) =
    Finsupp.supported ℚ ℚ (B.obj (Opposite.op ⦋n⦌)) := by
  rw [coordinate_map B.ι n,LinearMap.range_comp]
  have hr : LinearMap.range (toCoords B.toFunctor n)=⊤ := LinearMap.range_eq_top.mpr (coordEquiv B.toFunctor n).surjective
  rw [hr,Submodule.map_top,Finsupp.range_lmapDomain,Finsupp.supported_eq_span_single]
  congr 1
  ext p
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b.val,b.property,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨⟨b,hb⟩,rfl⟩

theorem bankSpan_coordinate (B:X.Subcomplex) (n:ℕ) :
    (bankSpan B n).map (toCoords X n) =
    Finsupp.supported ℚ ℚ (B.obj (Opposite.op ⦋n⦌)) := by
  rw [bankSpan,Submodule.map_span,Finsupp.supported_eq_span_single]
  congr 1
  ext v
  constructor
  · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(toCoords_gen X n x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨gen X n x,⟨x,hx,rfl⟩,toCoords_gen X n x⟩

theorem bankSpan_eq_range (B:X.Subcomplex) (n:ℕ) :
    bankSpan B n=LinearMap.range ((rationalChains.map B.ι).f n).hom := by
  apply Submodule.map_injective_of_injective (coordEquiv X n).injective
  change (bankSpan B n).map (toCoords X n)=_
  change _=(LinearMap.range ((rationalChains.map B.ι).f n).hom).map (toCoords X n)
  rw [bankSpan_coordinate,←LinearMap.range_comp,inclusion_coordinate_range]

theorem coordinate_support_iff (B:X.Subcomplex) (n:ℕ) (c:C X n) :
    c ∈ bankSpan B n ↔ toCoords X n c ∈ Finsupp.supported ℚ ℚ (B.obj (Opposite.op ⦋n⦌)) := by
  rw [←bankSpan_coordinate]
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · rintro ⟨z,hz,he⟩
    have hz' : z=c := (coordEquiv X n).injective he
    simpa [hz'] using hz

#print axioms inclusion_coordinate_range
#print axioms bankSpan_eq_range
#print axioms coordinate_support_iff
end GSTNativeCoordinateSupport
