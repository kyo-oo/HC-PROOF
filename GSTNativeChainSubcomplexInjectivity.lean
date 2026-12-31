import GSTNativeChainCoordinates
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift GSTNativeChainCoordinates
noncomputable section
namespace GSTNativeChainSubcomplexInjectivity
variable {X:SSet.{0}}

theorem inclusion_injective (B:X.Subcomplex) (n:ℕ) :
    Function.Injective ((rationalChains.map B.ι).f n).hom := by
  intro x y hxy
  apply (coordEquiv B.toFunctor n).injective
  have hx := LinearMap.congr_fun (coordinate_map B.ι n) x
  have hy := LinearMap.congr_fun (coordinate_map B.ι n) y
  change toCoords X n (((rationalChains.map B.ι).f n).hom x) =
      Finsupp.mapDomain (B.ι.app (Opposite.op ⦋n⦌)) (toCoords B.toFunctor n x) at hx
  change toCoords X n (((rationalChains.map B.ι).f n).hom y) =
      Finsupp.mapDomain (B.ι.app (Opposite.op ⦋n⦌)) (toCoords B.toFunctor n y) at hy
  rw [hxy,hy] at hx
  apply Finsupp.mapDomain_injective (f:=fun z:(B.toFunctor.obj (Opposite.op ⦋n⦌)) => z.val) Subtype.val_injective
  exact hx.symm

theorem nested_inclusion_injective {B D:X.Subcomplex} (h:B≤D) (n:ℕ) :
    Function.Injective ((rationalChains.map (Subfunctor.homOfLe h)).f n).hom := by
  intro x y he
  apply inclusion_injective B n
  have hh : (Subfunctor.homOfLe h) ≫ D.ι=B.ι := Subfunctor.homOfLe_ι h
  rw [←hh,Functor.map_comp]
  change ((rationalChains.map D.ι).f n).hom (((rationalChains.map (Subfunctor.homOfLe h)).f n).hom x)=_
  rw [he]
  rfl
#print axioms inclusion_injective
#print axioms nested_inclusion_injective
end GSTNativeChainSubcomplexInjectivity
