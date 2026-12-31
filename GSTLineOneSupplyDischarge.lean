import GSTProjectivePrimeBound
import GSTBlockPairLetterFiberRows
import GSTFiniteLineCapacityChart

/-! Discharge the prime-pair premise in the actual block correspondence.
The conclusion is about the original single-letter span at the line datum. -/

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

noncomputable section
open GSTProjectiveOverC GSTSingularCohomologyMaps GSTSphereUnionComponents
open GSTFiniteLineOverBase GSTFiniteLineChartBasis GSTFiniteLineHonestHodgeData
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra GSTClassicalHodgeFiberedCosmology
open GSTPersistentHilbertReturn GSTUniversalGenuineClosure GSTLiveChartCollapse
open GSTBlockPairLetterFiberRows GSTWeaponPackaging

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTFiniteLineCapacityChart

theorem projectiveLinePrimePair (Q : ProjectiveSpectrum (ProjectiveGrading 1)) :
    GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair Q :=
  GSTProjectivePrimeBound.line_prime_pair (K := ℂ) Q

/-- The weight-one fold of GSTFiniteLineCapacityChart, with no letter inputs. -/
theorem lineOne_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  blockPairLetter_fold_supply_of_primePair M hM ω hω
    (fun _ _ => projectiveLinePrimePair _)

theorem lineOne_fold_supply_allM (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  by_cases hM : 2 ≤ M
  · exact lineOne_fold_supply M hM ω hω
  · have hpos := Nat.pos_of_neZero M
    have h : M = 1 := by omega
    subst M
    exact GSTLineOneFoldSupply.lineOne_fold_supply_M_one ω hω

theorem lineOne_liveCapacityChart (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  lineOne_liveCapacityChart_of_supply M ω hω (lineOne_fold_supply_allM M ω hω)

/-- Every weight of this world, including the dead weights. -/
theorem line_capacity_rows (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)] :
    ∀ p : ℕ,
      Subsingleton (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q
        (finiteLineWorld M) (lineDatum M ω) p :=
  GSTWeightZeroFoldSupply.lineChart_weapon_rows_hT0 M ω hω q
    (lineOne_fold_supply_allM M ω hω)

#check lineOne_fold_supply
#check line_capacity_rows
#print axioms projectiveLinePrimePair
#print axioms lineOne_fold_supply
#print axioms lineOne_fold_supply_allM
#print axioms lineOne_liveCapacityChart
#print axioms line_capacity_rows
end GSTFiniteLineCapacityChart
end
