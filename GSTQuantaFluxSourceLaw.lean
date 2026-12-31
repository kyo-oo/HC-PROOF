import GSTGlobalPulseSeparation

/-! # GST Quanta-Flux Source Law (QFSL)

This is the renamed source-first target. The existing GST hypothesis and
Astra's proved conditional Quanta-Flux orbit/escape modules are preserved.
This file consumes actual globally authenticated pulses; it does not turn
arbitrary admitted sets into geometry. The original GPS API remains for
compatibility while this is the canonical source-search name.

The authentic Quanta-Flux scheduling/orbit/escape modules are currently on
research/gst-s-field-dot, not imported on this branch until the actual
dependencies are integrated. This bridge uses the shared verified Hodge
spine; no fake schedule, word or new source premise hidden as a proof.
-/
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeExactClayStatement GSTGlobalPulseSeparation

namespace GSTQuantaFluxSourceLaw
variable {V : SmoothProjectiveComplexScheme}
variable (H : HodgeBigradedBettiData V)

abbrev SourceLaw (P : ∀ p : Nat, Set (codimensionCycles V.X p)) : Prop :=
  GPS H P

theorem source_span (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (h : SourceLaw H P) (p : Nat) :
    rationalHodgeSubspace (H.hodgeBigrading p) ≤
      Submodule.span ℚ ((H.cycleClass p) '' P p) :=
  gps_pulseSpan H P h p

theorem source_to_hodge (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (h : SourceLaw H P) : EveryHodgeClassIsRationalAlgebraic H :=
  gps_to_hodge H P h

abbrev UniversalSourceLaw (data : GSTHodgeProofSpine.HodgeDataFamily)
    (P : FamilyPulseCollection) : Prop :=
  ∀ V, SourceLaw (data V) (P V)

theorem universal_source_to_hodge
    (data : GSTHodgeProofSpine.HodgeDataFamily) (P : FamilyPulseCollection)
    (h : UniversalSourceLaw data P) :
    GSTHodgeProofSpine.HodgeConclusion data :=
  gps_family_to_hodge data P h

/-- Exact comparison under the independently established pulse-range receipt.
This theorem DOES NOT construct any pulse or claim the receipt has been
established for arbitrary X. -/
theorem hodge_to_source_of_range
    (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (hodge : EveryHodgeClassIsRationalAlgebraic H)
    (rangeCover : ∀ p, LinearMap.range (H.cycleClass p) ≤
      Submodule.span ℚ ((H.cycleClass p) '' P p)) :
    SourceLaw H P := by
  classical
  intro p ell alpha ha hSee
  by_contra hnone
  have hzero : ∀ Z ∈ P p, ell (H.cycleClass p Z) = 0 := by
    intro Z hZ
    by_contra hne
    exact hnone ⟨Z, hZ, hne⟩
  have hkill : Submodule.span ℚ ((H.cycleClass p) '' P p) ≤
      LinearMap.ker ell := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Z, hZ, rfl⟩
    exact hzero Z hZ
  obtain ⟨Z, hZ⟩ := hodge p alpha ha
  have hin : alpha ∈ LinearMap.range (H.cycleClass p) := ⟨Z, hZ⟩
  exact hSee (hkill (rangeCover p hin))

theorem originalGST_to_source_of_range
    (data : GSTHodgeProofSpine.HodgeDataFamily) (P : FamilyPulseCollection)
    (gst : GSTHodgeProofSpine.GSTHypothesis data)
    (rangeCover : ∀ V p, LinearMap.range ((data V).cycleClass p) ≤
      Submodule.span ℚ (((data V).cycleClass p) '' P V p)) :
    UniversalSourceLaw data P := by
  intro V
  exact hodge_to_source_of_range (data V) (P V)
    (GSTHodgeProofSpine.closeFamily data gst V).1 (rangeCover V)

#print axioms universal_source_to_hodge
#print axioms originalGST_to_source_of_range
end GSTQuantaFluxSourceLaw
