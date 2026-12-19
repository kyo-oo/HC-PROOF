import Mathlib
import GSTFiniteLineHonestHodgeData
import GSTClassicalHodgeFiniteClosedCorrespondence

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# GST BLOCK PAIR NATIVE IMAGE — GAP-D (strike S1-D1)

The point-action receipt of the route-(a) block-pair letters
(GSTFiniteLineShiftSupply.lean §4.2, GAP-D): the native point image of the
pair correspondence

    (blockPairCorrespondence M c c').nativePointImage 1 x =
      if lineIndexOfGeneric M (lineComponentOf M x) = c then
        ⟨e_{c'} t_x⟩ with weight pointResidueWeight e_{c'} t_x   ( = 1, GAP-C)
      else 0

i.e. the left fiber over a coheight-one point `x` is a singleton exactly
when `x` lies on line `c` (GAP-A image law), empty otherwise; at that
singleton the right image is the point `e_{c'} t_x` on line `c'` carrying
the residue weight of the right projection (GAP-C).

## The cut discipline (the S1 interface)

This module is the UNFOLDING HALF of the receipt.  It does not build the
pair's geometry; it takes it as named hypotheses, exactly as the sibling
strikes produce it:

* `K : FiniteClosedCorrespondence (finiteLineWorld M)` — the pair
  correspondence: the into-map `prod.lift (lineBlockEmbedding M c)
  (lineBlockEmbedding M c')` with its closed immersion and the finiteness
  of the left fibers (S1-B1, GAP-B; the structure
  `GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence`
  bundles exactly these three fields);

* `hfiber` — the fiber half of the image law (S1-B1 + S1-A2): the left
  fiber over a coheight-one point is the singleton `{s ξ}` when `ξ` lies
  on line `c` and empty otherwise (`s` is the parameter-section of the
  fiber; at the instance it is `t_x ↦ (e_c)⁻¹ x`);

* `hcoheight` — the image law's codimension half (S1-A2): the right
  image of the section stays in the coheight-one stratum (the right leg
  lands on line `c'`);

* `hweight` — the weight law (S1-C1, GAP-C): the right projection
  carries residue weight one (at the instance `K.right = e_{c'}` is a
  closed immersion, and a closed immersion has bijective residue field
  maps, so `pointResidueWeight = 1`);

* `hline` — the right-leg landing law (S1-A2/S1-B1): the right image of
  the section lies ON line `c'` (needed only by the class-side receipt).

Under these hypotheses the module proves the receipt at BOTH levels of
the corpus's own twin idiom (`pointPushforwardPresentation_eq_single`
versus `nativePointPushforward_eq`,
GSTClassicalHodgeProjectivePointTransport.lean:71/:141):

* the PRESENTATION twin `blockPairCorrespondence_transition` — the sum
  over the left fiber of `targetAtomPresentation` collapses to the single
  `Finsupp` atom of the image point weighted by the residue weight
  (the literal shape of the GAP-D target);

* the CYCLE twin `blockPairCorrespondence_nativePointImage` — the
  realized native codimension-one cycle: `pointResidueWeight K.right
  (s x) • codimensionPointCycle … ⟨K.right (s x), _⟩` when `x` lies on
  line `c`, and `0` otherwise;

* the WEIGHT-ONE specialization
  `blockPairCorrespondence_nativePointImage_one` — GAP-C substituted,
  the exact atom the class side consumes;

* the CLASS-SIDE receipt `blockPairCorrespondence_honestCycleClassOne`
  — the honest weight-one cycle-class map of the world applied to the
  native point image is `[line x = c] • pointClass c'`: the GAP-E
  consumption of this receipt through `honestCycleClassOne_atom`
  (GSTFiniteLineHonestHodgeData.lean:170), which is where the campaign's
  class side is already certified.

The generic fiber lemmas (§1) are stated for an arbitrary smooth
projective world and an arbitrary finite closed correspondence; they are
the empty/singleton fiber twins of the corpus's own green graph instance
`graphCorrespondence_leftFiberFinset` /
`graphCorrespondence_transition_eq_pointPushforward` /
`graphCorrespondence_nativePointImage_eq`
(GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:143/:172/:191).

## Instance-level assembly (once S1-B1 lands)

Instantiate `K := blockPairCorrespondence M c c'`; the section `s` is the
fiber inverse of the left leg (`s x = t_x` with
`lineBlockEmbedding M c t_x = x`); `hfiber` follows from the GAP-A image
law (`lineBlockEmbedding_image`: `∃ t, e_c t = x ↔` the line-index test)
plus the injectivity of the closed immersion `e_c`; `hcoheight`/`hline`
follow from the image of `e_{c'}` lying inside line `c'` (all its
coheight-one points); `hweight` is GAP-C at the closed immersion
`e_{c'}` transported along `K.right = e_{c'}` (from
`into = prod.lift e_c e_{c'}`).  The weight displayed by the target as
`pointResidueWeight e_{c'} t_x` is `pointResidueWeight K.right (s x)`
under that same transport.

Honesty ledger: every statement is proved unconditionally from the named
hypotheses.  No `sorry`, no `admit`, no new axioms, no `native_decide`,
no banned imports (GSTTwelvePoint*, GSTHypothesisSpanningProof,
GSTHypothesisComplete, GSTHypothesisSpanningCompilerFace).  The GitHub CI
lane owns the kernel check.
-/

set_option maxHeartbeats 70000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeProjectivePointTransport
open GSTSphereUnionComponents
open GSTSingularCohomologyMaps
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointAlgebra
open GSTFiniteLineHonestHodgeData

namespace GSTBlockPairNativeImage

/-! ## §1 The generic fiber receipts (any world, any correspondence) -/

/-- **EMPTY-FIBER TRANSITION.**  If the left fiber of a finite closed
correspondence over a codimension-p point is empty, the transition (the
sum over the left fiber of `targetAtomPresentation`) is zero. -/
theorem transition_of_empty_fiber
    {V : SmoothProjectiveComplexScheme} (K : FiniteClosedCorrespondence V)
    {p : Nat} (x : CodimensionPoint V.X p)
    (hempty : K.leftFiberFinset x.1 = ∅) :
    K.transition p x = 0 := by
  rw [FiniteClosedCorrespondence.transition_eq_fiber_sum, hempty]
  exact Finset.sum_eq_zero fun i hi => absurd hi (Finset.notMem_empty i)

/-- **EMPTY-FIBER NATIVE POINT IMAGE.**  An empty left fiber contributes
the zero codimension-p cycle. -/
theorem nativePointImage_of_empty_fiber
    {V : SmoothProjectiveComplexScheme} (K : FiniteClosedCorrespondence V)
    {p : Nat} (x : CodimensionPoint V.X p)
    (hempty : K.leftFiberFinset x.1 = ∅) :
    K.nativePointImage p x = 0 := by
  show realizeFiniteCodimensionPresentation V.X p (K.transition p x) = 0
  rw [transition_of_empty_fiber K x hempty]
  exact realizeFiniteCodimensionPresentation_zero V.X p

/-- **SINGLETON-FIBER TRANSITION.**  If the left fiber over a
codimension-p point is the singleton `{z}`, the transition is the target
atom at `z` alone. -/
theorem transition_of_singleton_fiber
    {V : SmoothProjectiveComplexScheme} (K : FiniteClosedCorrespondence V)
    {p : Nat} (x : CodimensionPoint V.X p) (z : K.carrier)
    (hsingle : K.leftFiberFinset x.1 = Finset.singleton z) :
    K.transition p x = K.targetAtomPresentation p z := by
  rw [FiniteClosedCorrespondence.transition_eq_fiber_sum, hsingle]
  refine Finset.sum_eq_single z ?_ ?_
  · intro b hb hne
    exact absurd (Finset.mem_singleton.mp hb) hne
  · intro hcon
    exact absurd (Finset.mem_singleton.mpr rfl) hcon

/-- **SINGLETON-FIBER NATIVE POINT IMAGE.**  If the left fiber over a
codimension-p point is the singleton `{z}` and the right image of `z`
stays in codimension p, the native point image is the residue-weighted
unit cycle at that image point — the correspondence-layer twin of
`nativePointPushforward_eq`
(GSTClassicalHodgeProjectivePointTransport.lean:141). -/
theorem nativePointImage_of_singleton_fiber
    {V : SmoothProjectiveComplexScheme} (K : FiniteClosedCorrespondence V)
    {p : Nat} (x : CodimensionPoint V.X p) (z : K.carrier)
    (hsingle : K.leftFiberFinset x.1 = Finset.singleton z)
    (hcoheight : Order.coheight (K.right z) = p) :
    K.nativePointImage p x =
      pointResidueWeight K.right z •
        codimensionPointCycle V.X p ⟨K.right z, hcoheight⟩ := by
  show realizeFiniteCodimensionPresentation V.X p (K.transition p x) = _
  rw [transition_of_singleton_fiber K x z hsingle,
    FiniteClosedCorrespondence.targetAtomPresentation_eq_single K p z hcoheight,
    realizeFiniteCodimensionPresentation_single]

/-! ## §2 The parameterized block-pair receipt (GAP-D) -/

/-- **THE BLOCK-PAIR TRANSITION — the presentation twin of GAP-D.**
Under the named geometry hypotheses (S1-B1's correspondence `K` with the
fiber structure `hfiber`, S1-A2's image law `hcoheight`), the sum over
the left fiber of `targetAtomPresentation` collapses to the single
`Finsupp` atom: supported at the right image of the section point
`s x` (the point `e_{c'} t_x` at the instance) with coefficient the
residue weight of the right projection, when `x` lies on line `c`, and to
`0` otherwise.  This is the literal presentation-level shape of the GAP-D
target statement. -/
theorem blockPairCorrespondence_transition
    (M : ℕ) [NeZero M] (c : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          Finset.singleton (s ξ) else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (x : CodimensionPoint (finiteLineWorld M).X 1) :
    K.transition 1 x =
      if lineIndexOfGeneric M (lineComponentOf M x) = c then
        Finsupp.single ⟨K.right (s x), hcoheight x⟩
          (pointResidueWeight K.right (s x))
      else 0 := by
  by_cases hx : lineIndexOfGeneric M (lineComponentOf M x) = c
  · have hsingle : K.leftFiberFinset x.1 = Finset.singleton (s x) := by
      rw [hfiber x, if_pos hx]
    rw [if_pos hx, transition_of_singleton_fiber K x (s x) hsingle]
    exact FiniteClosedCorrespondence.targetAtomPresentation_eq_single
      K 1 (s x) (hcoheight x)
  · have hempty : K.leftFiberFinset x.1 = ∅ := by
      rw [hfiber x, if_neg hx]
    rw [if_neg hx]
    exact transition_of_empty_fiber K x hempty

/-- **THE BLOCK-PAIR NATIVE POINT IMAGE — GAP-D, the cycle twin.**
Under the named geometry hypotheses the native point image of the pair
correspondence is the residue-weighted unit cycle at the right image
`K.right (s x)` (the point `e_{c'} t_x` at the instance) when the source
point lies on line `c`, and the zero codimension-one cycle otherwise.
The weight is displayed symbolically; GAP-C's value `1` is substituted
by `blockPairCorrespondence_nativePointImage_one` below. -/
theorem blockPairCorrespondence_nativePointImage
    (M : ℕ) [NeZero M] (c : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          Finset.singleton (s ξ) else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (x : CodimensionPoint (finiteLineWorld M).X 1) :
    K.nativePointImage 1 x =
      if lineIndexOfGeneric M (lineComponentOf M x) = c then
        pointResidueWeight K.right (s x) •
          codimensionPointCycle (finiteLineWorld M).X 1
            ⟨K.right (s x), hcoheight x⟩
      else 0 := by
  by_cases hx : lineIndexOfGeneric M (lineComponentOf M x) = c
  · have hsingle : K.leftFiberFinset x.1 = Finset.singleton (s x) := by
      rw [hfiber x, if_pos hx]
    rw [if_pos hx]
    exact nativePointImage_of_singleton_fiber K x (s x) hsingle (hcoheight x)
  · have hempty : K.leftFiberFinset x.1 = ∅ := by
      rw [hfiber x, if_neg hx]
    rw [if_neg hx]
    exact nativePointImage_of_empty_fiber K x hempty

/-- **THE WEIGHT-ONE SPECIALIZATION (GAP-C substituted).**  With S1-C1's
weight law — the right projection of the pair (the block embedding
`e_{c'}` at the instance) carries residue weight one at every
correspondence point — the native point image of the pair is exactly the
unit cycle at the image point when `x` lies on line `c`, and zero
otherwise.  This is the atom the class side consumes. -/
theorem blockPairCorrespondence_nativePointImage_one
    (M : ℕ) [NeZero M] (c : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          Finset.singleton (s ξ) else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (x : CodimensionPoint (finiteLineWorld M).X 1) :
    K.nativePointImage 1 x =
      if lineIndexOfGeneric M (lineComponentOf M x) = c then
        codimensionPointCycle (finiteLineWorld M).X 1
          ⟨K.right (s x), hcoheight x⟩
      else 0 := by
  rw [blockPairCorrespondence_nativePointImage M c K s hfiber hcoheight x]
  by_cases hx : lineIndexOfGeneric M (lineComponentOf M x) = c
  · rw [if_pos hx, if_pos hx, hweight (s x), one_smul]
  · rw [if_neg hx, if_neg hx]

/-! ## §3 The class-side receipt (the GAP-E consumption) -/

/-- **THE HONEST CLASS OF THE NATIVE PAIR IMAGE — the pointwise realized
matrix unit.**  Under the same named geometry hypotheses, plus the
right-leg landing law `hline` (the right image of the section lies on
line `c'`) and S1-C1's weight law, the honest weight-one cycle-class map
of the finite-line world (GSTFiniteLineHonestHodgeData.lean:159) sends
the native point image of the pair to `pointClass c'` when `x` lies on
line `c`, and to `0` otherwise — the pointwise realization equation
`[line x = c] • pointClass c'` that GAP-E's letter assembly needs.  The
chain is the corpus's own weight-one letter route: the image atom is
`honestCycleClassOne_atom` (GSTFiniteLineHonestHodgeData.lean:170), the
index is `hline`, and the closing `congrArg` is the corpus's own
world/scheme point-transport idiom
(GSTFiniteLineCycleCorrespondence.lean:141-143). -/
theorem blockPairCorrespondence_honestCycleClassOne
    (M : ℕ) [NeZero M] (c c' : Fin M)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          Finset.singleton (s ξ) else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (hline : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      lineIndexOfGeneric M
        (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c')
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (x : CodimensionPoint (finiteLineWorld M).X 1) :
    honestCycleClassOne M V A hspace ω (K.nativePointImage 1 x) =
      if lineIndexOfGeneric M (lineComponentOf M x) = c then
        finiteLinePointClass M V A hspace ω c'
      else 0 := by
  by_cases hx : lineIndexOfGeneric M (lineComponentOf M x) = c
  · rw [if_pos hx]
    rw [blockPairCorrespondence_nativePointImage_one M c K s hfiber
      hcoheight hweight x, if_pos hx]
    rw [honestCycleClassOne_atom M V A hspace ω ⟨K.right (s x), hcoheight x⟩]
    exact congrArg (fun i => finiteLinePointClass M V A hspace ω i) (hline x)
  · rw [if_neg hx]
    rw [blockPairCorrespondence_nativePointImage_one M c K s hfiber
      hcoheight hweight x, if_neg hx]
    exact map_zero _

end GSTBlockPairNativeImage

end -- noncomputable section
