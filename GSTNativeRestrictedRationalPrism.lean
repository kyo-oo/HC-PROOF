import GSTNativeRestrictedPrism
import GSTNativeActualContainedIso
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! The translated safe-chart prism induces a chain homotopy on actual
rational singular chains through the actual contained-subspace equivalence. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativePLInterpolation GSTNativePLSimplicialCylinder
open GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedPrism
noncomputable section
namespace GSTNativeRestrictedRationalPrism
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rationalChains := (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)

def rationalPrism (V:Set E) (shift:E) :
    Homotopy (rationalChains.map (start V shift)) (rationalChains.map (finish V shift)) :=
  ((chartPrism V shift).whiskerRight (sigmaConst.obj (ModuleCat.of ℚ ℚ))).toChainHomotopy

/-- The target is canonically the actual singular chain complex of the
chart subset, not a substitute model. -/
def actualTargetIso (V:Set E) : rationalChains.obj (contained V).toFunctor ≅ rationalChains.obj (SE ↥V) :=
  rationalChains.mapIso (GSTNativeActualContainedIso.actualIso V)

#print axioms rationalPrism
#print axioms actualTargetIso
end GSTNativeRestrictedRationalPrism
