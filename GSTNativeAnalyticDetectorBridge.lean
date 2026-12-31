import GSTNativeSingularDetectorChain
import GSTGeometricRealizationStage2G

/-! UNCOMPILED RESEARCH DRAFT — excluded from the verified aggregate.
 Owner Stage2F/2G bridge. The light singular-chain presentation is
definitionally the same as the existing genuine analytification
cochain complex. This file requires the existing Stage2G import cone. -/
noncomputable section
namespace GSTNativeAnalyticDetectorBridge
open GSTNativeSingularDetectorChain
open GSTProjectiveOverC GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G

variable {V : SmoothProjectiveComplexScheme}

theorem exact_chains (A : AnalytificationData V) :
    singularChainsOf A.space = rationalSingularChains A := rfl
theorem exact_cochains (A : AnalytificationData V) :
    singularCochainsOf A.space = rationalSingularCochains A := rfl
theorem exact_cohomology (A : AnalytificationData V) (n : ℕ) :
    singularCohomologyOf A.space n = RationalSingularCohomology A n := rfl

/-- A prescribed original-chart detector is evaluation on one actual
singular rational cycle of its analytic carrier, using the unchanged
owner cohomology. No equality with an algebraic class is assumed. -/
theorem actual_hodge_detector_chain (H : HodgeBigradedBettiData V) (p : ℕ)
    [FiniteDimensional ℚ (RationalSingularCohomology H.analytification (2*p))]
    (q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) :
    ∃ z : cycles H.analytification.space (2*p),
      ∀ φ : cocycles H.analytification.space (2*p),
        q (classOfCocycle H.analytification.space (2*p) φ) = φ.val.hom z :=
  actual_singular_detector H.analytification.space (2*p) q

#print axioms actual_hodge_detector_chain
end GSTNativeAnalyticDetectorBridge
