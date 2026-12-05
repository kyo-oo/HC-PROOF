import GSTHodgeProofScope
import GSTHypothesisSpanningProof
import GSTTwelvePointLawLanding
import GSTClayClosureOfGST

/-! Research receipts, deliberately separate from the public implication.
`#check` displays the actual type; the Lean compiler checks the imports and
the finite-line application below forces the new public interface to agree
with the released GST proof. -/

open GSTFiniteLinePointsGateDischarge GSTFiniteLineHonestHodgeData GSTFiniteLineOverBase
open GSTSingularCohomologyMaps GSTSphereUnionComponents
open GSTClassicalHodgeExactClayStatement
open GSTClayClosureOfGST GSTHypothesisSpanning
open GSTProjectiveOverC GSTGeometricRealizationStage2G GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeStage2GSemanticRigidity
open GSTTwelvePointWorldCarrier GSTTwelvePointHodgeData GSTTwelvePointLawLanding

namespace GSTHodgeProofSpine

theorem finiteLineReceipt (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    EveryHodgeClassIsRationalAlgebraic
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω) ∧
    EveryHodgeClassIsFiniteRationalCombination
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω) :=
  closeAt (native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree M ω)

/-- Counterexample to quantifying over every bare datum, supplied by the
owner's existing native twelve-point world. This does not refute the law for
its correctly assembled Hodge datum or for any canonical geometric datum. -/
theorem not_all_bare_hodge_data_admit_GST :
    ¬ (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
      NativeGSTSingleFoldOrbitLaw V H) := by
  intro h
  exact noOrbitLawForZeroCycleClass twelvePointHodgeData 0
    (twelvePointHodgeData.cycleClass 0 twelvePointSeedCycle)
    twelvePointSeed_hodge twelvePointSeed_class_ne_zero
    (h twelvePointWorld (zeroCycleClassData twelvePointHodgeData))

#check gst_hypothesis_complete_world
#check GSTTwelvePointLawLanding.twelvePointCertificate_isKrylovCyclic
#check clay_native_family
#check clay_quadric_of_gates_word
#print axioms gst_hypothesis_complete_world
#print axioms finiteLineReceipt
#print axioms not_all_bare_hodge_data_admit_GST
#print axioms clay_native_family
#print axioms clay_quadric_of_gates_word

end GSTHodgeProofSpine
