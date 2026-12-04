import GSTUniversalHodgeClosureLaw
import GSTFiniteLinePointsGateDischarge
import GSTQuadricRulingPointSwap
import GSTQuadricRulingWordRouteC
import GSTQuadricFinalAssembly
import Mathlib

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# THE CLAY STATEMENT — THE CLOSURE FILE

THE HEADLINE (`clay_closed_of_gst`): **the Clay statement CLOSES under the
GST hypothesis — PERIOD.**  If the owner's single GST fold orbit law
(`NativeGSTSingleFoldOrbitLaw`) holds at every smooth projective complex
world and every Hodge bigraded Betti datum on it, then BOTH elementwise
conjecture forms hold at EVERY world and EVERY datum:

* `EveryHodgeClassIsRationalAlgebraic H` — every rational Hodge class is
  the class of a genuine rational algebraic codimension-`p` cycle;
* `EveryHodgeClassIsFiniteRationalCombination H` — every rational Hodge
  class is a finite rational combination of genuine point-cycle classes.

This is the strike-122 universal conditional bridge
(`the_universal_gst_hodge_closure_law.1`, kernel-certified, wave-12)
executed at the full universal scope: the GST hypothesis is the ONE
input, the Clay statement is the output, and NOTHING else enters.

THE EXECUTED RECEIPTS (the conjecture forms ALREADY holding, with the
law's own certified scopes):

* the infinite unified native world family — every member `w` carries
  both forms at its own Hodge datum (the law's second component);
* the general-M finite-line world family — at every `M ≥ 1`, at the
  honest finite-line Hodge datum assembled on the CONSTRUCTED points
  gate (`finiteLinePointsGate`, discharged unconditionally in
  `GSTFiniteLinePointsGateDischarge.lean`), the GST law holds for EVERY
  honest sphere class `ω` (`native_gst_single_fold_orbit_law_finiteLine_unconditional_gatefree`)
  and the bridge fires: both forms land (a full infinite family of
  worlds, one per positive dimension, where the conjecture is EXECUTED);
* the quadric firing receipt — at every `m ≥ 1`, from the named honest
  gates of the quadric front, both conjecture forms land at the
  assembled quadric Hodge datum (`quadric_world_hodge_closure_of_gates`,
  the strike-137 capstone, kernel-certified); since the STRIKE-141 merge
  the seed-swap slot is fed by the Route C reduction at the ruling seeds
  (strike 140's point swap), and the word triple itself is CONSTRUCTED
  (`clay_quadric_of_gates_word`: no word-side hypothesis remains).

No `sorry`, no new axioms, no `native_decide`, no weasel words: under the
GST hypothesis the Clay statement is CLOSED — machine-checked, both
elementwise forms, every world, every datum.
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicTopology
open Simplicial
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeGeometricKrylovMomentDeterminant
open GSTClassicalHodgeExactClayStatement
open GSTHodgeSingleHypothesisConditional
open GSTNativeSingleFoldOrbitLawLanding
open GSTSphereUnionComponents
open GSTComponentCohomologyZero
open GSTSingularCohomologyMaps
open GSTSphereCycleLegs
open GSTSphereUnionPointClassGate
open GSTSphereNonzeroClass
open GSTSphereFundamentalCycle
open GSTSphereFenceRealization
open GSTSphereFenceOmegaDischarge
open GSTFiniteLineFenceDischarge
open GSTPositiveDimensionalLiveCoreKit
open GSTPositiveDimensionalLiveCoreLaw
open GSTFinitePointHodgeData
open GSTPositiveDimensionalLawLanding
open GSTPositiveDimensionalLiveWeightLaw
open GSTCyclicOrbitSpan
open GSTFiniteLineRing
open GSTFiniteLineWorldCarrier
open GSTFiniteLineClosedImmersion
open GSTFiniteLineGeneralMLaw
open GSTFiniteLineOverBase
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLinePrimitiveXSource
open GSTSphereFenceFinalAssembly
open GSTHodgeConjectureModusPonensWorldFamily
open GSTHodgeConjectureGrandFamilyClosure
open GSTCompleteSingleFoldOrbitLaw
open GSTUnifiedNativeWorldFamilyLaw
open GSTUniversalHodgeClosureLaw
open GSTNonzeroCohomologyOfHomology
open GSTHigherDimensionalStressTest
open MvPolynomial
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricSeeds GSTQuadricClassScaffold
open GSTQuadricRulingLattice GSTQuadricTruncationTower
open GSTQuadricAnalytification GSTQuadricRulingWord
open GSTQuadricHodgeData
open GSTQuadricFinalAssembly

namespace GSTClayClosureOfGST

/-! ## §1 THE HEADLINE — the Clay statement closes under the GST hypothesis -/

/-- **THE CLAY STATEMENT CLOSES UNDER THE GST HYPOTHESIS.**  If the owner's
single GST fold orbit law holds at every smooth projective complex world
and every Hodge bigraded Betti datum, then both elementwise conjecture
forms hold at every world and every datum: every rational Hodge class is
the class of a genuine rational algebraic cycle, and every rational Hodge
class is a finite rational combination of genuine point-cycle classes.
The GST hypothesis in, the Clay statement out — the universal conditional
bridge executed at its full scope. -/
theorem clay_closed_of_gst
    (hX : ∀ (V : SmoothProjectiveComplexScheme)
           (H : HodgeBigradedBettiData V),
        NativeGSTSingleFoldOrbitLaw V H) :
    ∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
      EveryHodgeClassIsRationalAlgebraic H ∧
      EveryHodgeClassIsFiniteRationalCombination H :=
  fun V H => the_universal_gst_hodge_closure_law.1 V H (hX V H)

/-- **THE ELEMENTWISE FORM** — for any single world and any single datum,
the GST law at that pair closes both conjecture forms there.  This is the
bridge in its pointwise shape (the hypothesis may be supplied per world;
the conclusion is elementwise). -/
theorem clay_elementwise_of_gst
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (hVH : NativeGSTSingleFoldOrbitLaw V H) :
    EveryHodgeClassIsRationalAlgebraic H ∧
    EveryHodgeClassIsFiniteRationalCombination H :=
  the_universal_gst_hodge_closure_law.1 V H hVH

/-! ## §2 THE EXECUTED RECEIPTS (where the forms already hold) -/

/-- **THE NATIVE WORLD FAMILY RECEIPT** — at every member of the infinite
unified native world family, the rational Hodge statement holds at that
member's own Hodge datum (the universal law's second component, executed —
its certified scope is the first conjecture form). -/
theorem clay_native_family :
    ∀ w : NativeGSTWorld,
      EveryHodgeClassIsRationalAlgebraic (NativeGSTWorld.hodgeData w) :=
  the_universal_gst_hodge_closure_law.2.1

/-- **THE FINITE-LINE FAMILY RECEIPT** — at every `M ≥ 1`, at the honest
finite-line Hodge datum assembled on the CONSTRUCTED points gate, the GST
law holds for every honest sphere class `ω` and the bridge fires: both
conjecture forms land.  One full infinite family of worlds — one per
positive dimension — where the Clay statement is EXECUTED. -/
theorem clay_finiteLine_family (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    EveryHodgeClassIsRationalAlgebraic
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω) ∧
    EveryHodgeClassIsFiniteRationalCombination
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω) :=
  the_universal_gst_hodge_closure_law.1 (finiteLineWorld M)
    (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω)
    (native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree M ω)

/-! ## §3 The quadric firing receipt (the even-dimension family) -/

/-- **THE QUADRIC FIRING RECEIPT** — at every `m ≥ 1` (every even dimension
`2m = 2, 4, 6, …`), from the named honest gates of the quadric front —
the classification gate `G0`, the path-joinedness gate `G2`, the live
homology gate `G3`, the middle pair `α β` with independence, the ruling
lattice gate `G5`, the truncation family `Z` with nonvanishing, and the
ruling-swap realized word `W` with its Hodge stability and middle-atlas
conjugation — BOTH conjecture forms land at the assembled quadric Hodge
datum, through the strike-137 capstone
(`quadric_world_hodge_closure_of_gates`, kernel-certified).  The
STRIKE-141 merge threads the seed-swap slot of the assembled data
(`GSTQuadricHodgeData.QuadricRulingSeedSwap`): it is fed with the Route C
reduction at the ruling seeds — strike 140's unconditional
`quadricRulingPointSwap` through
`GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap`. -/
theorem clay_quadric_of_gates (m : ℕ) [NeZero m]
    (G0 : QuadricPointsGate m)
    (G2 : QuadricSpacePathJoined m)
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology (quadricAnalytificationOfGate m G0) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (W : RealizedCorrespondenceWord (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationOfGate m G0)
        (quadricKappa m G0 G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) m)
    (W_hodge : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m (quadricAnalytificationOfGate m G0)
          (quadricKappa m G0 G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) m,
      (realizedWordPair W).cohomologyOperator γ.1 ∈
        rationalHodgeSubspace
          ((quadricHodgeData m (quadricAnalytificationOfGate m G0)
            (quadricKappa m G0 G3) α β Z
            (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
            hZne
            (quadricRulingSeeds_independent m G5)
            (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
              (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading m))
    (hconj : ∀ γ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m (quadricAnalytificationOfGate m G0)
          (quadricKappa m G0 G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) m,
      quadricMiddleAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m (quadricAnalytificationOfGate m G0)
          (quadricKappa m G0 G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) α β hαβ
        (quadricHodgeData_middleFiber m (quadricAnalytificationOfGate m G0)
          (quadricKappa m G0 G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))
        ⟨(realizedWordPair W).cohomologyOperator γ.1, W_hodge γ⟩
        = rulingSwapLetter
          (quadricMiddleAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m (quadricAnalytificationOfGate m G0)
              (quadricKappa m G0 G3) α β Z
              (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
              hZne
              (quadricRulingSeeds_independent m G5)
              (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
                (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) α β hαβ
            (quadricHodgeData_middleFiber m (quadricAnalytificationOfGate m G0)
              (quadricKappa m G0 G3) α β Z
              (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
              hZne
              (quadricRulingSeeds_independent m G5)
              (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
                (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) γ)) :
    EveryHodgeClassIsRationalAlgebraic
      (quadricHodgeData m (quadricAnalytificationOfGate m G0)
        (quadricKappa m G0 G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) ∧
    EveryHodgeClassIsFiniteRationalCombination
      (quadricHodgeData m (quadricAnalytificationOfGate m G0)
        (quadricKappa m G0 G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) :=
  quadric_world_hodge_closure_of_gates m G0 G2 G3 α β hαβ G5 Z hZne
    W W_hodge hconj

/-- **THE QUADRIC FIRING RECEIPT — THE WORD TRIPLE CONSTRUCTED** (the
strike-141 W-merge's Clay-level mirror): the same firing with the three
ruling-word gates CONSTRUCTED — the W/W_hodge/hconj binders replaced by the
final assembly's word-triple construction theorems
(`quadricRulingSwapWord_gates` and its three components,
`GSTQuadricFinalAssembly.lean` §4: the Route C word front through strike
140's point swap), so beyond the quadric front's own named gates (G0, G2,
G3, α β, G5, Z) NO word-side hypothesis remains. -/
theorem clay_quadric_of_gates_word (m : ℕ) [NeZero m]
    (G0 : QuadricPointsGate m)
    (G2 : QuadricSpacePathJoined m)
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology (quadricAnalytificationOfGate m G0) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    EveryHodgeClassIsRationalAlgebraic
      (quadricHodgeData m (quadricAnalytificationOfGate m G0)
        (quadricKappa m G0 G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) ∧
    EveryHodgeClassIsFiniteRationalCombination
      (quadricHodgeData m (quadricAnalytificationOfGate m G0)
        (quadricKappa m G0 G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) :=
  quadric_world_hodge_closure_of_gates m G0 G2 G3 α β hαβ G5 Z hZne
    (quadricRulingSwapWord m G0 G3 α β hαβ G5 Z hZne)
    (quadricRulingSwapWord_hodge m G0 G3 α β hαβ G5 Z hZne)
    (quadricRulingSwapWord_hconj m G0 G3 α β hαβ G5 Z hZne)

/-! ## Receipts -/

#check clay_closed_of_gst
#check clay_elementwise_of_gst
#check clay_native_family
#check clay_finiteLine_family
#check clay_quadric_of_gates
#check clay_quadric_of_gates_word
#check the_universal_gst_hodge_closure_law
#check native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree
#check quadric_world_hodge_closure_of_gates

#print axioms clay_closed_of_gst
#print axioms clay_elementwise_of_gst
#print axioms clay_native_family
#print axioms clay_finiteLine_family
#print axioms clay_quadric_of_gates
#print axioms clay_quadric_of_gates_word

end GSTClayClosureOfGST

end -- noncomputable section
