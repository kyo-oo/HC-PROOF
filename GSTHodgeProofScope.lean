import GSTHodgeProofSpine
import GSTClassicalHodgeStage2GSemanticRigidity

/-! Negative control for the quantifiers of the final proof. Reuse the
corpus's existing semantic countermodel, then apply the actual GST implication. -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTHodgeSingleHypothesisConditional GSTClassicalHodgeExactClayStatement
open GSTClassicalHodgeStage2GSemanticRigidity

namespace GSTHodgeProofSpine

theorem noOrbitLawForZeroCycleClass
    {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    (p : ℕ) (a : RationalSingularCohomology H.analytification (2 * p))
    (ha : a ∈ rationalHodgeSubspace (H.hodgeBigrading p)) (hne : a ≠ 0) :
    ¬ NativeGSTSingleFoldOrbitLaw V (zeroCycleClassData H) := by
  intro h
  obtain ⟨Z, hZ⟩ := (closeAt h).1 p a ha
  exact (nonzero_hodge_not_in_zero_cycleClass_range H p a hne) ⟨Z, hZ⟩

#print axioms noOrbitLawForZeroCycleClass

end GSTHodgeProofSpine
