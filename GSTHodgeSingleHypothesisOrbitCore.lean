import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
import GSTClassicalHodgeExactClayStatement

/-! Rank-free GST orbit hypothesis and the existing exact Hodge implication.
The determinant route remains in GSTHodgeSingleHypothesisConditional.lean.
The namespace, types and proof bodies are unchanged. -/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000
noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeExactClayStatement

namespace GSTHodgeSingleHypothesisConditional

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}

/-- The ONE source-bearing GST geometric hypothesis: a realized native fold
correspondence with a cyclic algebraic orbit in every Hodge weight.

The realized correspondence certificate contains an actual native cycle
operator and an exact cycle-class commuting square, not a free linear
operator or a preselected Hodge-to-Chow inverse. -/
def NativeGSTSingleFoldOrbitLaw
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat,
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.IsKrylovCyclic

/-- CONDITIONAL EXACT HODGE: one GST orbit law implies that each prescribed
rational (p,p) class is the class of an actual native codimension-p cycle.
No global native-mass law, per-weight arbitrary basis cycles, two-generator
self-map family, or separate geometric spine is assumed here. -/
theorem exactHodge_of_one_GST_fold_orbit
    (h : NativeGSTSingleFoldOrbitLaw V H) :
    EveryHodgeClassIsRationalAlgebraic H := by
  intro p alpha halpha
  obtain ⟨C, hcyc⟩ := h p
  exact C.exists_cycle hcyc alpha halpha

/-- The literal finite-rational-algebraic-cycle wording from the SAME
single hypothesis. -/
theorem finiteRationalCombination_of_one_GST_fold_orbit
    (h : NativeGSTSingleFoldOrbitLaw V H) :
    EveryHodgeClassIsFiniteRationalCombination H := by
  exact (rationalAlgebraic_iff_finiteRationalCombination H).mp
    (exactHodge_of_one_GST_fold_orbit h)

end GSTHodgeSingleHypothesisConditional
