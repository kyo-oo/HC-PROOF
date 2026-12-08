import GSTHodgeTriangularDischarge
import GSTNativeCurvaturePath

/-! The owner GST one-curvature recurrence instantiated in the unchanged
strict correspondence certificate. The cyclic word and seed must be
actual; an abstract N-hole operator alone cannot populate this record. -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional GSTClassicalHodgeExactClayStatement

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- A native instance of the owner all-N nearest-neighbor curvature
law gives the original one-word declaration. -/
theorem curvature_path_discharges_weight
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (g : ℕ → ℚ) (v : ℕ → ClassicalHodgeFiber V H p) (r : ℕ)
    (hzero : v 0 = 0) (hseed : v 1 = C.seed)
    (hgap : ∀ k, k < r → g (k + 1) ≠ 0)
    (hedge : ∀ k, k < r → C.hodgeOperator (v (k + 1)) =
      g (k + 1) • v (k + 2) - g k • v k)
    (hcover : GSTTriangularNativeOrbit.channelPrefix (fun k => v (k + 1)) (r + 1) = ⊤) :
    ∃ C' : RealizedCorrespondenceKrylovCertificate V H p, C'.IsKrylovCyclic := by
  exact ⟨C, GSTNativeCurvaturePath.curvature_orbit_spans C.hodgeOperator g v C.hodgeOrbit r
    hzero hseed (fun _ => rfl) hgap hedge hcover⟩

#print axioms curvature_path_discharges_weight

end GSTHodgeProofSpine
