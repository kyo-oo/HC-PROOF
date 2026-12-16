import GSTHodgeSingleHypothesisOrbitCore

/-! The public GST implication. All names below use the very same `V` and `H`.
The family parameter selects the independently justified Hodge data; passing a
family to this API is not itself evidence that those data are canonical. -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTHodgeSingleHypothesisConditional GSTClassicalHodgeExactClayStatement

namespace GSTHodgeProofSpine

abbrev HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V

def GSTHypothesis (data : HodgeDataFamily) : Prop :=
  ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)

def HodgeConclusion (data : HodgeDataFamily) : Prop :=
  ∀ V, EveryHodgeClassIsRationalAlgebraic (data V) ∧
    EveryHodgeClassIsFiniteRationalCombination (data V)

theorem closeAt
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h : NativeGSTSingleFoldOrbitLaw V H) :
    EveryHodgeClassIsRationalAlgebraic H ∧ EveryHodgeClassIsFiniteRationalCombination H :=
  ⟨exactHodge_of_one_GST_fold_orbit h, finiteRationalCombination_of_one_GST_fold_orbit h⟩

theorem closeFamily (data : HodgeDataFamily) (h : GSTHypothesis data) :
    HodgeConclusion data :=
  fun V => closeAt (h V)

theorem stage2G_of_GST (data : HodgeDataFamily) (h : GSTHypothesis data) :
    ∀ V, BigradedBettiHodgeStatement V (data V) :=
  fun V => (everyHodgeClassIsRationalAlgebraic_iff_stage2G (data V)).mp
    (closeFamily data h V).1

#print axioms closeFamily
#print axioms stage2G_of_GST

end GSTHodgeProofSpine
