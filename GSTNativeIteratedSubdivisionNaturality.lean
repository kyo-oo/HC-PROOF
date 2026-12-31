import HamSandwich.SphereOddDegree.AlgebraicTopology.BarycentricSubdivisionIter
import HamSandwich.SphereOddDegree.AlgebraicTopology.BarycentricSubdivisionHomotopyFormula

/-! Common iteration and accumulated homotopy for genuine subspace maps.
A single native subdivision exponent is used for the actual complement
boundary as well as ambient filling. -/
open CategoryTheory AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
namespace GSTNativeIteratedSubdivisionNaturality

theorem sdIter_nat (R:Type) [CommRing R] {X Y:TopCat.{0}} (f:X⟶Y) (N n:ℕ)
    (c:singularChainGroup R X n) :
    (singularChainMap R f n).hom (barycentricSubdivisionIterLinearMap R X N n c)=
    barycentricSubdivisionIterLinearMap R Y N n ((singularChainMap R f n).hom c) := by
  induction N generalizing c with
  | zero => simp only [barycentricSubdivisionIterLinearMap_zero]
  | succ N ih =>
    rw [barycentricSubdivisionIterLinearMap_succ,ih,singularChainMap_barycentricSubdivision,barycentricSubdivisionIterLinearMap_succ]

theorem HIter_nat (R:Type) [CommRing R] {X Y:TopCat.{0}} (f:X⟶Y) (N n:ℕ)
    (c:singularChainGroup R X n) :
    (singularChainMap R f (n+1)).hom (barycentricSubdivisionIterHomotopyLinearMap R X N n c)=
    barycentricSubdivisionIterHomotopyLinearMap R Y N n ((singularChainMap R f n).hom c) := by
  induction N generalizing c with
  | zero => simp [barycentricSubdivisionIterHomotopyLinearMap_zero]
  | succ N ih =>
    rw [barycentricSubdivisionIterHomotopyLinearMap_succ,map_add,ih,sdIter_nat,
      singularChainMap_barycentricHomotopy,barycentricSubdivisionIterHomotopyLinearMap_succ]
#print axioms sdIter_nat
#print axioms HIter_nat
end GSTNativeIteratedSubdivisionNaturality
