import GSTCanonicalGenuineFamily
import GSTG0BArbitraryWorld
import GSTProjectivePointsGate
import GSTHodgeProofScope
import GSTComponentCohomologyZero
import GSTWeightZeroGateDischarge
import GSTTwelvePointAnalytification

/-! Check the quantifier on the exact family assembly. An erased input is
a negative control only. It is never used to construct genuine geometry. -/

noncomputable section
open AlgebraicTopology GSTProjectiveOverC GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTCanonicalGenuineFamily
open GSTClassicalHodgeGeometricCycleClassSpine GSTHodgeProofSpine
open GSTComponentCohomologyZero GSTWeightZeroGateDischarge
open GSTTwelvePointWorldCarrier GSTTwelvePointAnalytification
open GSTG0BArbitraryWorld GSTProjectivePointsGate

namespace GSTPermanentDivision.S.InputAudit

/-- The input type permits erasure even with the original analytification
and every independently supplied target component kept verbatim. -/
def erased (data : HodgeDataFamily) : ClassicalG0Inputs where
  analytification := fun V => (data V).analytification
  hodgeBigrading := fun V => (data V).hodgeBigrading
  cycleClass := fun _ _ => 0
  spine := fun V => zeroCycleClassSpine (data V)

/-- At degree zero every component signal must be obtainable, including
the constant-one signal. This tests the map independently of its image. -/
theorem component_receipt (inp : ClassicalG0Inputs)
    (law : GSTHypothesis (canonicalGenuineFamilyOf inp))
    (V : SmoothProjectiveComplexScheme)
    (f : ZerothHomotopy ↥(inp.analytification V).space → ℚ) :
    ∃ Z, componentCohomologyZeroEquiv (inp.analytification V) (inp.cycleClass V 0 Z) = f := by
  let E := componentCohomologyZeroEquiv (inp.analytification V)
  obtain ⟨Z,hZ⟩ := (closeAt (law V)).1 0 (E.symm f)
    (mem_weight_zero_fiber V (canonicalGenuineFamilyOf inp V) (E.symm f))
  exact ⟨Z,(congrArg E hZ).trans (E.apply_symm_apply f)⟩

theorem erased_fails (data : HodgeDataFamily) :
    ¬ GSTHypothesis (canonicalGenuineFamilyOf (erased data)) := by
  intro law
  let A := (erased data).analytification twelvePointWorld
  let c : ZerothHomotopy ↥A.space :=
    ZerothHomotopy.mk (A.pointsEquiv (pointSection (0 : Fin 12)))
  obtain ⟨Z,h⟩ := component_receipt (erased data) law twelvePointWorld (fun _ => 1)
  change componentCohomologyZeroEquiv A 0 = (fun _ => (1 : ℚ)) at h
  have h0 := map_zero (componentCohomologyZeroEquiv A).toLinearMap
  exact one_ne_zero (congrFun (h.symm.trans h0) c)

/-- A counterexample to quantifying over the bare record. The topology
is the repository's constructed one. The zero cycle map is not genuine. -/
theorem not_all_records :
    ¬ ∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp) := by
  let data : HodgeDataFamily :=
    fun V => pureG0BDatum V (g0A_analytification_unconditional V) (fun _ => 0)
  exact fun all => erased_fails data (all (erased data))

#print axioms component_receipt
#print axioms erased_fails
#print axioms not_all_records
end GSTPermanentDivision.S.InputAudit
end
