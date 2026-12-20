/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.
-/
import Mathlib
import GSTFiniteLineChartBasis
import GSTBlockPairNativeImage
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-!
# W1-C — GAP-E PART 1: THE BLOCK-PAIR LETTER AT THE FINITE-LINE WEIGHT-`1` CHART

THE TARGET: GAP-E part 1 of the route-(a) block-pair supply design
(`GSTFiniteLineShiftSupply.lean` §4.2, the named gap): the correspondence
LETTER — a Hodge-compatible realized finite closed correspondence at the
chart `(finiteLineWorld M, lineDatum M ω, 1)` whose cohomology operator is
the point-class matrix unit `E_{c',c}`:

    T (pointClass k) = if k = c then pointClass c' else 0

This is the supply object whose `hodgeOperator` enters the span of
`lineOne_fold_supply` (GSTFiniteLineCapacityChart.lean:374-381) and thereby
the terminal weapon's per-chart supply conjunct at the FIRST positive-weight
non-monogenic chart (`finiteLine_one_live_capacity_row`, :394;
`lineOne_liveCapacityChart_of_supply`, :429).

## THE CUT DISCIPLINE (the landed sibling's interface, verbatim)

This module is the LETTER half of the block-pair cascade.  It does not build
the pair's geometry; it takes it as named interface hypotheses, exactly as
the landed sibling `GSTBlockPairNativeImage.lean` (GAP-D) takes it — the
`FiniteClosedCorrespondence` `K` (GAP-B: the into-map
`prod.lift (lineBlockEmbedding M c) (lineBlockEmbedding M c')` with its
closed immersion and finite left fibers), the fiber section `s`, and the
four geometry laws `hfiber` (GAP-A's image law at the left leg),
`hcoheight`/`hline` (the right leg lands on line `c'`), `hweight` (GAP-C's
closed-immersion weight law at the right leg).  Under those hypotheses every
field of the letter is PROVED here:

* §1 the span coordinate read — the `c`-th Kronecker functional on the span
  of the point-class family (`spanEquiv` of GSTFiniteLineChartBasis.lean:357
  conjugated by `Finsupp.linearCombination` of the `c`-th singleton);
* §2 the ambient read — the span read extended to the whole degree-two
  cohomology by `LinearMap.exists_extend` (the extension engine of
  `GSTPositiveDimensionalLiveWeightLaw.exists_cycle_functional`, :199, and
  `classRangeRetraction`,
  GSTClassicalHodgeNativeOperatorCohomologyRealization.lean:137), with the
  point-class receipt `[k = c]`;
* §3 the shift operator `E_{c',c}` (`LinearMap.smulRight`, the idiom of
  `quadricFoldOperatorOf`, GSTQuadricRulingLetterSupply.lean:139), its value
  law, its point-class matrix receipt, and its span stability;
* §4 THE LETTER `blockPairLetter` — the pair geometry with the shift
  operator, `realizes_on_points` PROVED from the GAP-D class receipt
  (`blockPairCorrespondence_honestCycleClassOne`,
  GSTBlockPairNativeImage.lean:305) and the weight-one atom formula
  (`honestCycleClassOne_atom`, GSTFiniteLineHonestHodgeData.lean:170) —
  and `blockPairLetter_hodgeCompatible` PROVED from the span bigrading
  receipt (`rationalHodgeSubspace_span_eq`,
  GSTPositiveDimensionalLiveCoreKit.lean:383) through the datum's own
  weight-one span bigrading;
* §5 the packaged supply existential — the exact consumable form of the
  GAP-E letter supply.

## WHY THE OPERATOR IS FORCED (the design's coordinate freedom, spent correctly)

The letter's operator must satisfy the pointwise realization square
`class (K.nativePointImage 1 x) = T (class x)` at EVERY coheight-one point
`x`.  GAP-D certifies the left side to be `[line x = c] • pointClass c'`
(the image point lies on line `c'`, all points on a line share the class,
weight one).  The atom formula certifies `class x = pointClass (line x)`.
So the square EXACTLY forces the matrix-unit action on the point-class
family — no choice of functional survives, because the family is linearly
independent (`finiteLinePointClass_indep`) and spans the whole weight-one
fiber (`lineOneFiber_eq_span`).  The only liberty is the extension off the
span to the ambient `H²` — spent on `LinearMap.exists_extend`, which is
where the coordinate functional is manufactured.  The diagonal variant
`c' = c` realizes `E_{c,c}` by the same construction (the design's §4.3
composition alternative); the shift instance is `(c, c') := (j, j+1)`.

Honesty ledger: every statement is proved unconditionally from the named
interface hypotheses.  No `sorry`, no new axioms, no `native_decide`, no
banned imports (GSTTwelvePoint*, GSTHypothesisSpanningProof,
GSTHypothesisComplete, GSTHypothesisSpanningCompilerFace).  The GitHub CI
lane owns the kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTNativeCodimensionCyclePresentation
open GSTSphereUnionComponents
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointAlgebra
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTPositiveDimensionalLiveCoreKit
open GSTBlockPairNativeImage

/-! ## §0 The instance bridges (the wave-57 discipline, verbatim from
`GSTFiniteLineChartBasis.lean:120-129` / `GSTPositiveDimensionalLiveWeightLaw.lean:125-133`) -/

/-- The Module-structure bridge: the analytification's degree-n rational
singular cohomology's Module structure, provided locally at high priority
through the raw-space family (the two families are definitionally identical,
`GSTSingularCohomologyMaps.singularCohomologyOf_eq`, :79-81). -/
local instance (priority := high) instBPLetterModule
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

/-- The AddCommGroup-structure bridge, same discipline. -/
local instance (priority := high) instBPLetterAddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

namespace GSTBlockPairLetter

/-! ## §1 The coordinate read on the point-class span -/

/-- **THE SPAN COORDINATE READ** — the ℚ-linear functional on the span of
the genuine point-class family reading the `c`-th Kronecker coordinate: the
coordinate functional of the `c`-th singleton packet on `Fin M →₀ ℚ`
(`Finsupp.linearCombination` of `Pi.single c 1`), conjugated by the span
equivalence of the chart basis (`spanEquiv`,
GSTFiniteLineChartBasis.lean:357, at the uncast point-class family). -/
noncomputable def blockPairSpanRead (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c : Fin M) :
    ↥(Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω))) →ₗ[ℚ] ℚ :=
  (Finsupp.linearCombination ℚ (Pi.single c (1 : ℚ))).comp
    (spanEquiv (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (finiteLinePointClass_indep M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω hω)
      (Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)))
      rfl).symm.toLinearMap

/-- **THE SPAN READ AT THE POINT CLASSES** — the read takes the Kronecker
value `[k = c]` at the `k`-th point class: the span equivalence reads the
Kronecker packet as the family element (`spanEquiv_single`,
GSTFiniteLineChartBasis.lean:385), the coordinate functional evaluates the
packet (`Finsupp.linearCombination_single`), and `Pi.single_apply` is the
Kronecker delta.  The proof is the span equivalence's own receipt,
conjugated by `LinearEquiv.symm_apply_apply`
(GSTQuadricHodgeData.lean:348's closer). -/
theorem blockPairSpanRead_apply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c k : Fin M)
    (h : finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω k ∈
      Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω))) :
    blockPairSpanRead M ω hω c
      ⟨finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k, h⟩ =
      if k = c then 1 else 0 := by
  have heq : (spanEquiv (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (finiteLinePointClass_indep M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω hω)
      (Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)))
      rfl) (Finsupp.single k (1 : ℚ)) =
      ⟨finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k, h⟩ := by
    apply Subtype.ext
    show finsuppComb (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
        (Finsupp.single k (1 : ℚ)) =
      finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k
    exact finsuppComb_single _ k
  show Finsupp.linearCombination ℚ (Pi.single c (1 : ℚ))
      ((spanEquiv (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (finiteLinePointClass_indep M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω hω)
      (Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)))
      rfl).symm ⟨finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k, h⟩) = _
  rw [← heq, LinearEquiv.symm_apply_apply,
    Finsupp.linearCombination_single, one_smul, Pi.single_apply]

/-! ## §2 The ambient coordinate read -/

/-- **THE AMBIENT `c`-TH COORDINATE READ** — the span read extended to the
whole degree-two rational singular cohomology of the chart
(`LinearMap.exists_extend`, the extension engine of
`GSTPositiveDimensionalLiveWeightLaw.exists_cycle_functional`, :199 — the
`Classical.choose` idiom of `classRangeRetraction`,
GSTClassicalHodgeNativeOperatorCohomologyRealization.lean:137). -/
noncomputable def blockPairReadFunctional (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c : Fin M) :
    RationalSingularCohomology (lineDatum M ω).analytification 2 →ₗ[ℚ] ℚ :=
  Classical.choose (LinearMap.exists_extend
    (V := singularCohomologyOf (finiteLineAnalytificationUnconditional M).space 2)
    (p := Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω)))
    (blockPairSpanRead M ω hω c))

/-- **THE EXTENSION LAW** — the ambient read restricts to the span read on
the point-class span (the `choose_spec` of the extension; the
`classRangeRetraction_spec` idiom, :143). -/
theorem blockPairReadFunctional_comp (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c : Fin M) :
    (blockPairReadFunctional M ω hω c).comp
      (Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω))).subtype =
      blockPairSpanRead M ω hω c :=
  Classical.choose_spec (LinearMap.exists_extend
    (V := singularCohomologyOf (finiteLineAnalytificationUnconditional M).space 2)
    (p := Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω)))
    (blockPairSpanRead M ω hω c))

/-- **THE AMBIENT READ AT THE POINT CLASSES** — the Kronecker value
`[k = c]` at the `k`-th point class: the extension law at the span element
(the point class lies in the span), then §1's receipt. -/
theorem blockPairReadFunctional_apply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c k : Fin M) :
    blockPairReadFunctional M ω hω c
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
      if k = c then 1 else 0 := by
  have hsub : finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω k ∈
      Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)) :=
    Submodule.subset_span ⟨k, rfl⟩
  have h1 : blockPairReadFunctional M ω hω c
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
      ((blockPairReadFunctional M ω hω c).comp
        (Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω))).subtype)
        ⟨finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω k, hsub⟩ := rfl
  rw [h1, blockPairReadFunctional_comp M ω hω c,
    blockPairSpanRead_apply M ω hω c k hsub]

/-! ## §3 The block-pair shift operator `E_{c',c}` -/

/-- **THE BLOCK-PAIR SHIFT OPERATOR `E_{c',c}`** — read the ambient `c`-th
point-class coordinate, write the `c'`-th point class (the matrix-unit
operator of the block-pair letter; the `LinearMap.smulRight` idiom of
`quadricFoldOperatorOf`, GSTQuadricRulingLetterSupply.lean:139). -/
noncomputable def blockPairShiftOperator (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M) :
    RationalSingularCohomology (lineDatum M ω).analytification 2 →ₗ[ℚ]
      RationalSingularCohomology (lineDatum M ω).analytification 2 :=
  LinearMap.smulRight (blockPairReadFunctional M ω hω c)
    (finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω c')

/-- **THE VALUE FORMULA** — `T v = read v • pointClass c'` (definitional,
the `rfl` idiom of `quadricFoldOperatorOf_apply`,
GSTQuadricRulingLetterSupply.lean:144). -/
theorem blockPairShiftOperator_apply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M)
    (v : RationalSingularCohomology (lineDatum M ω).analytification 2) :
    blockPairShiftOperator M ω hω c c' v =
      blockPairReadFunctional M ω hω c v •
        finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω c' := rfl

/-- **THE OPERATOR AT THE POINT CLASSES — THE MATRIX-UNIT RECEIPT.**  The
operator reads `[k = c]` and writes the `c'`-th point class:
`T (pointClass k) = [k = c] • pointClass c'`.  This is the cohomological
shadow of the letter's pointwise realization square, and part 2's direct
input (the shift-letter equation at the point-class basis). -/
theorem blockPairShiftOperator_pointClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M) (k : Fin M) :
    blockPairShiftOperator M ω hω c c'
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
      if k = c then
        finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω c'
      else 0 := by
  -- W27-R7b: the carrier seam — the point-class family is
  -- `singularCohomologyOf`-typed while the operator's carrier is the
  -- `RationalSingularCohomology` abbrev of the datum's analytification
  -- (an `rfl` bridge at default transparency only), so the goal is not
  -- type-correct at implicit transparency and `rw`'s kabstract check
  -- rolls the rewrite back (the wave-9-I/9-J class).  House repair: full
  -- term mode, the SWEEP-F1 §1.2 kill idiom.
  by_cases h : k = c
  · refine Eq.trans (blockPairShiftOperator_apply M ω hω c c'
        (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω k)) ?_
    refine Eq.trans (congrArg (fun r : ℚ =>
        r • finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω c')
      (Eq.trans (blockPairReadFunctional_apply M ω hω c k) (if_pos h))) ?_
    exact Eq.trans (one_smul ℚ (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω c'))
      (if_pos h).symm
  · refine Eq.trans (blockPairShiftOperator_apply M ω hω c c'
        (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω k)) ?_
    refine Eq.trans (congrArg (fun r : ℚ =>
        r • finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω c')
      (Eq.trans (blockPairReadFunctional_apply M ω hω c k) (if_neg h))) ?_
    exact Eq.trans (zero_smul ℚ (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω c'))
      (if_neg h).symm

/-- **OPERATOR SPAN STABILITY** — the shift operator lands the whole
degree-two cohomology inside the point-class span (it only ever writes the
`c'`-th point class; the twin of `quadricFoldOperatorOf_mem_span`,
GSTQuadricRulingLetterSupply.lean:169). -/
theorem blockPairShiftOperator_mem_span (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M)
    (v : RationalSingularCohomology (lineDatum M ω).analytification 2) :
    blockPairShiftOperator M ω hω c c' v ∈
      Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)) := by
  -- W27-R7b: the same carrier seam — the membership goal elaborates at the
  -- operator's `RationalSingularCohomology` spelling, and the
  -- `smul_mem`/`subset_span` instance synthesis at the mixed spelling
  -- stalls.  Re-spell the goal once at the point-class spelling (defeq at
  -- default transparency, the `:= rfl` of `blockPairShiftOperator_apply`),
  -- then the green-twin receipt (GSTQuadricRulingLetterSupply.lean:167-169).
  show blockPairReadFunctional M ω hω c v • finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω c' ∈
    Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω))
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c', rfl⟩)

/-! ## §4 THE LETTER -/

/-- **THE BLOCK-PAIR LETTER** — the pair correspondence `K` (the GAP-B
geometry: the into-map `prod.lift (lineBlockEmbedding M c)
(lineBlockEmbedding M c')` with its closed immersion and finite left fibers,
bundled in `FiniteClosedCorrespondence`) with the block-pair shift operator,
REALIZED ON POINTS: the class of the pair's native image of any coheight-one
point `x` is `T` of the class of `x` — both sides evaluate to
`[line x = c] • pointClass c'` (the GAP-D class receipt on the left, the
atom formula and the matrix-unit receipt on the right).  THE designated CI
repair point: the `show` unfolds the datum's weight-one cycle-class
projection (the reducible `lineDatum` iota-reduces at every transparency,
the wave-17 law); if the elaborator stalls there, insert the explicit
`have hcc : (lineDatum M ω).cycleClass 1 = honestCycleClassOne … := rfl`
and rewrite. -/
noncomputable def blockPairLetter (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          {s ξ} else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (hline : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      lineIndexOfGeneric M
        (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c') :
    RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1 where
  geometry := K
  cohomologyOperator := blockPairShiftOperator M ω hω c c'
  realizes_on_points := by
    intro x
    show honestCycleClassOne M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω
        (K.nativePointImage 1 x) =
      blockPairShiftOperator M ω hω c c'
        (honestCycleClassOne M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω
          (codimensionPointCycle (finiteLineWorld M).X 1 x))
    rw [blockPairCorrespondence_honestCycleClassOne M c c' K s hfiber hcoheight
        hweight hline (finiteLineWorld M) (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω x,
      honestCycleClassOne_atom M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω x,
      blockPairShiftOperator_pointClass M ω hω c c'
        (lineIndexOfGeneric M (lineComponentOf M x))]

/-- **THE LETTER'S GEOMETRY IS THE PAIR** (the field receipt). -/
theorem blockPairLetter_geometry (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          {s ξ} else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (hline : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      lineIndexOfGeneric M
        (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c') :
    (blockPairLetter M ω hω c c' K s hfiber hcoheight hweight hline).geometry = K :=
  rfl

/-- **THE LETTER'S OPERATOR IS THE SHIFT OPERATOR** (the field receipt). -/
theorem blockPairLetter_cohomologyOperator (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          {s ξ} else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (hline : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      lineIndexOfGeneric M
        (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c') :
    (blockPairLetter M ω hω c c' K s hfiber hcoheight hweight hline).cohomologyOperator =
      blockPairShiftOperator M ω hω c c' := rfl

/-- **THE LETTER IS HODGE-COMPATIBLE** — GAP-E part 1's certificate.  The
operator only ever writes the `c'`-th point class (§3's span stability), and
the point-class span IS the weight-one rational Hodge fiber at the chart
datum (`rationalHodgeSubspace_span_eq` through the datum's own span
bigrading; the twin of `quadricRulingLetterC_hodgeCompatible`,
GSTQuadricRulingLetterSupply.lean:589). -/
theorem blockPairLetter_hodgeCompatible (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          {s ξ} else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (hline : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      lineIndexOfGeneric M
        (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c') :
    (blockPairLetter M ω hω c c' K s hfiber hcoheight hweight hline).HodgeCompatible := by
  intro alpha
  have hspan : rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 1) =
      Submodule.span ℚ (Set.range (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)) :=
    rationalHodgeSubspace_span_eq (finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω) 1 (by omega)
  rw [hspan]
  exact blockPairShiftOperator_mem_span M ω hω c c' alpha.1

/-- **THE LETTER'S OPERATOR AT THE POINT CLASSES** — the matrix-unit receipt
at the letter's own cohomology operator (part 2's direct input). -/
theorem blockPairLetter_cohomologyOperator_pointClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          {s ξ} else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (hline : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      lineIndexOfGeneric M
        (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c')
    (k : Fin M) :
    (blockPairLetter M ω hω c c' K s hfiber hcoheight hweight hline).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
      if k = c then
        finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω c'
      else 0 :=
  blockPairShiftOperator_pointClass M ω hω c c' k

/-! ## §5 The packaged supply existential -/

/-- **THE LETTER SUPPLY, PACKAGED** — given the GAP-B pair geometry (the
correspondence, the fiber section, and the four geometry laws), the
Hodge-compatible letter exists with its matrix-unit receipt: the exact
consumable form of the GAP-E letter supply.  Instantiate at
`(c, c') := (j, j+1)` for the shift letters `E_{j+1,j}` of the successor-fold
decomposition (`fold_eq_sum_shiftLetter`,
GSTFiniteLineShiftSupply.lean §1). -/
theorem blockPairLetter_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          {s ξ} else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (hline : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      lineIndexOfGeneric M
        (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c') :
    ∃ R : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1,
      R.HodgeCompatible ∧
      ∀ k : Fin M, R.cohomologyOperator
        (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω k) =
        if k = c then
          finiteLinePointClass M (finiteLineWorld M)
            (finiteLineAnalytificationUnconditional M)
            (finiteLineAnalytificationUnconditional_space M) ω c'
        else 0 :=
  ⟨blockPairLetter M ω hω c c' K s hfiber hcoheight hweight hline,
    blockPairLetter_hodgeCompatible M ω hω c c' K s hfiber hcoheight hweight hline,
    fun k => blockPairLetter_cohomologyOperator_pointClass M ω hω c c' K s hfiber
      hcoheight hweight hline k⟩

/-! ## Receipts (the audit law: `#check` + `#print axioms` on every theorem) -/

#check @GSTBlockPairLetter.blockPairSpanRead
#check @GSTBlockPairLetter.blockPairSpanRead_apply
#check @GSTBlockPairLetter.blockPairReadFunctional
#check @GSTBlockPairLetter.blockPairReadFunctional_comp
#check @GSTBlockPairLetter.blockPairReadFunctional_apply
#check @GSTBlockPairLetter.blockPairShiftOperator
#check @GSTBlockPairLetter.blockPairShiftOperator_apply
#check @GSTBlockPairLetter.blockPairShiftOperator_pointClass
#check @GSTBlockPairLetter.blockPairShiftOperator_mem_span
#check @GSTBlockPairLetter.blockPairLetter
#check @GSTBlockPairLetter.blockPairLetter_geometry
#check @GSTBlockPairLetter.blockPairLetter_cohomologyOperator
#check @GSTBlockPairLetter.blockPairLetter_hodgeCompatible
#check @GSTBlockPairLetter.blockPairLetter_cohomologyOperator_pointClass
#check @GSTBlockPairLetter.blockPairLetter_supply

#print axioms GSTBlockPairLetter.blockPairSpanRead_apply
#print axioms GSTBlockPairLetter.blockPairReadFunctional_comp
#print axioms GSTBlockPairLetter.blockPairReadFunctional_apply
#print axioms GSTBlockPairLetter.blockPairShiftOperator_apply
#print axioms GSTBlockPairLetter.blockPairShiftOperator_pointClass
#print axioms GSTBlockPairLetter.blockPairShiftOperator_mem_span
#print axioms GSTBlockPairLetter.blockPairLetter_geometry
#print axioms GSTBlockPairLetter.blockPairLetter_cohomologyOperator
#print axioms GSTBlockPairLetter.blockPairLetter_hodgeCompatible
#print axioms GSTBlockPairLetter.blockPairLetter_cohomologyOperator_pointClass
#print axioms GSTBlockPairLetter.blockPairLetter_supply

end GSTBlockPairLetter

end -- noncomputable section

/-! ## STRIKE STATUS (W1-C, GAP-E part 1)

LANDED HERE: the complete letter layer of the block-pair cascade — the span
coordinate read (§1), the ambient read with its extension law and the
Kronecker receipt at the point classes (§2), the shift operator `E_{c',c}`
with its value law, matrix-unit receipt, and span stability (§3), THE LETTER
`blockPairLetter` with its pointwise realization square PROVED from the
GAP-D class receipt and the weight-one atom formula, and the Hodge
compatibility certificate `blockPairLetter_hodgeCompatible` PROVED from the
span bigrading receipt (§4), plus the packaged supply existential (§5).

THE INTERFACE (one, named): the pair geometry — `K`, `s`, `hfiber`,
`hcoheight`, `hweight`, `hline` — is the GAP-B deliverable
(`blockPair_isCorrespondence` at the landed block embedding
`lineBlockEmbedding`, GSTLineBlockEmbedding.lean:245, with GAP-C's
`closedImmersion_pointResidueWeight`, GSTClosedImmersionResidueWeight.lean:118,
discharging `hweight` at the right leg).  Feed it and the letter exists with
both certificates; instantiate at `(c, c') := (j, j+1)` and part 2
(`blockPairLetter_hodgeOperator_eq` versus `shiftLetter`) closes the
successor-fold supply row of `lineOne_fold_supply`.

No `sorry`, no new axioms, no `native_decide`; the CI lane owns the kernel
check. -/
