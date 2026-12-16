import Mathlib
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricClassScaffold
import GSTQuadricRulingInvolution
import GSTQuadricRulingAction
import GSTQuadricHodgeData
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
import GSTFiniteLineCycleCorrespondenceAction

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE3-GATE-W — THE RULING-SWAP REALIZED WORD

THE TARGET (the gates `(W : RealizedCorrespondenceWord (quadricWorld m) H m)`,
`(W_hodge)`, `(hconj)` of `quadric_world_hodge_closure`,
`GSTQuadricHodgeData.lean:983-1001`):

* the realized word `W` built from the ruling-swap involution
  `quadricRulingInvolution m` (`GSTQuadricRulingInvolution.lean:427` — a
  `ComplexSchemeEndomorphism (quadricWorld m)` over the base, an involution,
  an isomorphism) through the graph-correspondence template
  (`RealizedFiniteClosedCorrespondence.graphCorrespondence`,
  `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean`);
* `W_hodge`: the cohomology operator of the word preserves the rational Hodge
  subspace at the middle weight (the realized-word range stability
  `realizedWord_range_stable` + the W-links of `GSTQuadricRulingAction.lean`);
* `hconj`: the middle-atlas conjugation — the word acts as the swap letter
  `rulingSwapLetter` through `quadricMiddleAtlas` (the green swap-operator
  links `quadricSwapOperator_α/_β/_swap` of `GSTQuadricRulingAction.lean`).
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld GSTQuadricSeeds
open GSTQuadricClassScaffold GSTQuadricRulingInvolution GSTQuadricRulingAction
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTQuadricHodgeData
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeGeometricCycleClassSpine
open CategoryTheory


namespace GSTQuadricRulingWord

/-! ## §1 The one-letter word packaging -/

/-- **THE ONE-LETTER WORD** — the word of a single rationally-unit-weight
realized correspondence (the packaging layer: the realized word's pair is
the correspondence's operator pair). -/
noncomputable def quadricOneLetterWord {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (R : RealizedFiniteClosedCorrespondence V H p) :
    RealizedCorrespondenceWord V H p :=
  [(1, R)]

/-- **THE ONE-LETTER WORD'S PAIR IS THE CORRESPONDENCE'S OPERATOR** — the
packaging receipt: the unit weight adds nothing and the empty tail is zero. -/
theorem quadricOneLetterWord_cohomologyOperator
    {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (R : RealizedFiniteClosedCorrespondence V H p) :
    (realizedWordPair (quadricOneLetterWord R)).cohomologyOperator =
      R.cohomologyOperator := by
  show (CycleClassOperatorPair.add
      (CycleClassOperatorPair.smul 1 R.operatorPair)
      (realizedWordPair [])).cohomologyOperator = _
  simp [CycleClassOperatorPair.add, CycleClassOperatorPair.smul,
    CycleClassOperatorPair.zero, realizedWordPair]

/-! ## §2 The ruling word from the geometric spine (the reduction) -/

/-- **THE RULING WORD OF A SPINE** — given the geometric cycle-class spine at
the assembled quadric Hodge data, the ruling-swap involution's graph
realization packaged as the one-letter word.  This is the W-gate's reduction:
the word EXISTS as soon as the spine does (the corpus map's verdict — no
spine instance exists yet; Route C's redesign is the successor front). -/
noncomputable def quadricRulingWordOfSpine (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap)) :
    RealizedCorrespondenceWord (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  quadricOneLetterWord
    (RealizedFiniteClosedCorrespondence.graphRealized (p := m) G
      (quadricRulingInvolution m))

/-! ## Receipts -/

#check quadricOneLetterWord
#check quadricOneLetterWord_cohomologyOperator
#check quadricRulingWordOfSpine
#check GeometricCycleClassSpine
#check RealizedFiniteClosedCorrespondence.graphRealized
#check quadricRulingInvolution

end GSTQuadricRulingWord


end -- noncomputable section
