/-
GLM-PROPOSED — PROVED-CI: elaborated by GitHub Actions on every run of session 037 (latest
53108040899 on 136ef5b9, job verify-glm-proposed-repo (GLMProposed.GLMW62)); axioms
[propext, Classical.choice, Quot.sound]. No sorry/admit/native_decide/new axioms.

Wave 6, audit 2 — original-X geometry.  Exhibit: a `ClassicalG0Inputs` record
built from free data (honest analytification, stash bigrading, zero cycle-class
map) whose `spine` field is the corpus' own `zeroCycleClassSpine`
(GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181).  The canonical family
of that record is its own zero-cycle-class erasure (`rfl`), so the corpus'
refutation engine `not_GSTHypothesis_of_zeroCycleClass_at_live_world`
(GSTDegenerateFamilyRefutation.lean:240-252) applies verbatim.

Every component is an existing corpus definition; the two new steps are the
`rfl` identifications noted inline.
-/
import Mathlib
import GSTCanonicalGenuineFamily
import GSTClassicalHodgeGeometricCycleClassSpine
import GSTClassicalHodgeStage2GSemanticRigidity
import GSTPositiveDimensionalLiveCoreKit
import GSTProjectivePointsGate
import GSTG0GateDischargeGAGA
import GSTG0CArbitraryWorld
import GSTWeightZeroGateDischarge
import GSTDegenerateFamilyRefutation
import GSTHodgeProofSpine
import GSTTwelvePointAnalytification

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTCanonicalGenuineFamily
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeStage2GSemanticRigidity
open GSTPositiveDimensionalLiveCoreKit
open GSTProjectivePointsGate
open GSTG0GateDischargeGAGA
open GSTG0CArbitraryWorld
open GSTWeightZeroGateDischarge
open GSTDegenerateFamilyRefutation
open GSTHodgeProofSpine
open GSTTwelvePointAnalytification
open GSTTwelvePointWorldCarrier

namespace GLMW62

/-- The analytification field: the wave-8 construction at arbitrary `V`. -/
noncomputable def glmAnalytification (V : SmoothProjectiveComplexScheme) :
    AnalytificationData V :=
  g0A_analytification_unconditional V

/-- The bigrading field: the stash bigrading `(⊤, ⊥, …, ⊥)` — legal at every
degree, with `(p,p)`-slot `⊥` for every `p > 0`
(`stashBigrading_ppComponent_eq_bot`, GSTPositiveDimensionalLiveCoreKit.lean:225). -/
noncomputable def glmHodgeBigrading (V : SmoothProjectiveComplexScheme) (p : Nat) :
    HodgeBigrading (RationalSingularCohomology (glmAnalytification V) (2 * p)) (2 * p) :=
  stashBigrading (RationalSingularCohomology (glmAnalytification V) (2 * p)) (2 * p)

/-- The assembled datum with the zero cycle-class map. -/
noncomputable def glmDatum (V : SmoothProjectiveComplexScheme) :
    HodgeBigradedBettiData V :=
  canonicalGenuineHodgeDataOf glmAnalytification glmHodgeBigrading (fun _ _ => 0) V

/-- A legal `ClassicalG0Inputs` with zero cycle-class map.  The `spine` field has
type `GeometricCycleClassSpine V (canonicalGenuineHodgeDataOf … (fun _ _ => 0) V)`
and `zeroCycleClassSpine (glmDatum V)` has type
`GeometricCycleClassSpine V (zeroCycleClassData (glmDatum V))`; these are
definitionally equal (structure eta + projection of the literal `0`), the same
`rfl` the corpus uses in `zeroCycleClassData_degenerateFamily`
(GSTDegenerateFamilyRefutation.lean:132-134). -/
noncomputable def glmZeroInputs : ClassicalG0Inputs where
  analytification := glmAnalytification
  hodgeBigrading := glmHodgeBigrading
  cycleClass := fun _ _ => 0
  spine := fun V => zeroCycleClassSpine (glmDatum V)

/-- The canonical family of `glmZeroInputs` is its own zero-cycle-class erasure
(definitional; same eta/projection reduction as the corpus precedent). -/
theorem glmZeroInputs_zeroCycleClassData (V : SmoothProjectiveComplexScheme) :
    zeroCycleClassData (canonicalGenuineFamilyOf glmZeroInputs V) =
      canonicalGenuineFamilyOf glmZeroInputs V := rfl

/-- At every nonempty world the canonical family of `glmZeroInputs` fails
`GSTHypothesis`: weight `0`, the nonzero fundamental class, the zero class map.
REPAIR (session 037, W08): the forbidden heartbeat-limit option line is gone (it also broke
the docstring attachment), and the Hodge datum is passed EXPLICITLY to `mem_weight_zero_fiber`
(the `_` left `?H` unassigned while the class argument was checked, which forced the unifier to
unfold the abbreviation `RationalSingularCohomology` — the deterministic `whnf` timeout). -/
theorem glmZeroInputs_not_GSTHypothesis (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(glmAnalytification V).space) :
    ¬ GSTHypothesis (canonicalGenuineFamilyOf glmZeroInputs) :=
  not_GSTHypothesis_of_zeroCycleClass_at_live_world
    (canonicalGenuineFamilyOf glmZeroInputs) V
    (glmZeroInputs_zeroCycleClassData V) 0
    (arbitraryFundamentalClass V (glmAnalytification V))
    (mem_weight_zero_fiber V (canonicalGenuineFamilyOf glmZeroInputs V)
      (arbitraryFundamentalClass V (glmAnalytification V)))
    (arbitraryFundamentalClass_ne_zero V (glmAnalytification V) hne)

/-- The record type `ClassicalG0Inputs` does not exclude the zero-cycle-class
input, so `GSTHypothesis (canonicalGenuineFamilyOf inp)` is not a theorem for an
arbitrary `inp : ClassicalG0Inputs`; any such theorem must carry a hypothesis
that rules out this record.  Instantiated at the twelve-point world. -/
theorem glm_not_forall_inputs :
    ¬ ∀ inp : ClassicalG0Inputs,
      GSTHypothesis (canonicalGenuineFamilyOf inp) := by
  intro hall
  have hpts : Nonempty (ComplexPoint twelvePointWorld) := ⟨pointSection (0 : Fin 12)⟩
  have hne : Nonempty ↥(glmAnalytification twelvePointWorld).space :=
    analytificationOfGate_nonempty theProjectivePointsGate twelvePointWorld hpts
  exact glmZeroInputs_not_GSTHypothesis twelvePointWorld hne (hall glmZeroInputs)

end GLMW62

#check GLMW62.glmZeroInputs
#check GLMW62.glmZeroInputs_zeroCycleClassData
#check GLMW62.glmZeroInputs_not_GSTHypothesis
#check GLMW62.glm_not_forall_inputs
#print axioms GLMW62.glmZeroInputs_zeroCycleClassData
#print axioms GLMW62.glmZeroInputs_not_GSTHypothesis
#print axioms GLMW62.glm_not_forall_inputs
