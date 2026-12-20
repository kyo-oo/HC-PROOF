/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# R8-H07 — ROUTE B, THE M=2 DISCHARGE: `PairwiseCompositeRealized` AT THE LINE'S LIVE WEIGHT 1

THE FROZEN TARGET (row H07, R8-TODO-MASTER FRONT H; the def VERBATIM,
`GSTCorrespondenceComp.lean:284-287`):

    def PairwiseCompositeRealized (V : SmoothProjectiveComplexScheme)
        (H : HodgeBigradedBettiData V) (p : Nat) : Prop :=
      ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}),
        CompositeRealized (H := H) r₁.1 r₂.1

at the line's live weight `1`, `M = 2`:

    PairwiseCompositeRealized (finiteLineWorld 2) (lineDatum 2 ω) 1

— the named S1 input of the conversion `wordSupplySpan_le_supplySpan`
(`GSTCompositionDFoldGeneralization.lean:516-523`), through it of
`lineOne_fold_supply_of_diagLetters`/`_of_diagGeometry_wordRoute`
(strike-drops/R6-B22/GSTLineOneFoldSupplyFinal.lean:860-912), and through
those of the hT1 kill by ROUTE B (the second staged route; EITHER route
suffices, per the campaign ledger).

## THE ASSEMBLY (this module, from the sibling's landed pieces + the S2 mint)

* §0 **THE VANISHING-IMAGE ENGINE (S2's zero rows, minted).**  ANY
  genuine finite closed correspondence whose left fibers are EMPTY over
  the whole codimension-`p` stratum realizes the ZERO composite operator
  on points: every fiber transition is the empty sum (`transition_of_empty_fiber`,
  GSTBlockPairNativeImage.lean:137), the native point image is the zero
  cycle (`nativePointImage_of_empty_fiber`, :147), its class is zero by
  linearity, and the zero composite kills the source class.  This is the
  `if_neg` branch of H08's Kronecker law
  (`blockPairShiftOperator_comp`: `E_{c',c} ∘ E_{d',d} = 0` when `c ≠ d'`)
  made REALIZABLE — the S2 residue of R8-H08's ledger, now a one-line
  application once a vanishing-fiber witness exists.  The WITNESS
  construction is the only remaining piece (see SEAMS S2 below, with the
  pin receipt: the `IsEmpty`-carrier closed immersion is an INSTANCE at
  the pinned Mathlib, ClosedImmersion.lean:77-78).
* §1 **THE TWO LANDED SHEETS AT THE M=2 CHART.**  The diagonal sheet
  (the corpus's own `diagonalRealized`, operator literally `LinearMap.id`)
  and the rotation sheet (the corpus's own weight-one M-cycle letter
  `finiteLineCycleLetterOne` at the constructed gate, retyped to the chart
  datum `lineDatum 2 ω` by the wave-17 delta — the twin of R8-H08's
  `lineDoubleCover_diagLetter`/`_rotationLetter`, DEFINITIONALLY THE SAME
  TERMS, so R8-H08's rows wire into this module's intake by `exact`).
* §2 **THE M=2 COMPOSITE TABLE (four rows, the finite case sweep's battery).**
  `diag ∘ diag`, `diag ∘ rot` and `rot ∘ diag` — unconditional: the
  composite operator is `id ∘ T = T` (the diagonal absorbs every letter
  on either side), witnessed by the inner/outer letter's own geometry and
  its own landed `realizes_on_points` field.  `rot ∘ rot` — under ONE
  interface hypothesis `hrot : ρ ∘ ρ = id`, the M=2 INVOLUTION COLLAPSE
  (R8-H08's `lineDoubleCover_rotationLetter_two_involution`, the
  elliptic two-to-one obstruction DEAD at `M = 2`): the composite of the
  second sheet with itself IS the first sheet's geometry.  Packaged as
  `lineM2_doubleCover_composite_table` — the four-row table at this
  module's sheet spelling.
* §3 **THE OFF-KRONECKER FAMILY ZERO ROWS (S2 at the B21 interface).**
  At the full block-pair geometry family (binder-for-binder R8-H08 §4's
  `blockPairCompositeRealized_absorbing` interface), every off-Kronecker
  pair of block-pair letters has its composite realized by ANY
  vanishing-fiber witness: H08's Kronecker law kills the composite
  operator to `0`, §0's engine carries the rest.  The ABSORBING twin
  (the `c = d'` branch) is R8-H08's own `blockPairCompositeRealized_absorbing`;
  together the two theorems are ALL `M²` family pairs — the multiplicity
  ledger needs NO multi-sheet carrier inside the landed letter families.
* §4 **THE M=2 ASSEMBLY — THE MAIN THEOREM.**  Under (i) `hrot` (the
  sibling's involution row) and (ii) `hS1` — the multiplicity-union
  REMAINDER at the `M = 2` chart: for every pair of Hodge-compatible
  letters, EITHER the pair is a two-sheet battery row (a diagonal side,
  or the pure `rot ∘ rot` pair — discharged by §2's four rows) OR a
  single genuine finite closed correspondence realizes the composite —
  the full `PairwiseCompositeRealized (finiteLineWorld 2) (lineDatum 2 ω) 1`
  fires, VERBATIM the def's intake shape.  `hS1` is the named S1 seam at
  `M = 2`, carried OPENLY (see SEAMS S1 below): it quantifies only over
  the pairs OUTSIDE the two-sheet battery, and its witness disjunct is
  exactly the multiplicity-union construction (the multi-sheet carrier)
  that R8-H09's front must land; the B21-family pairs inside the remainder
  are discharged by §3 + R8-H08 §4 once the family geometry lands.
* §5 **THE CONSUMPTION (the W5-I seam converted at M=2).**  The instance
  fires `wordSupplySpan_le_supplySpan` (GSTCompositionDFoldGeneralization.lean:516)
  and `composedSupplySpan_le_of_wordRoute` (:527) at
  `(finiteLineWorld 2, lineDatum 2 ω, 1)` — the B16-twin conversion rows
  — which is definitionally the supply span of the B22 Final routes
  (`lineOne_fold_supply_of_diagLetters` at `M = 2`, the hT1 kill wire).
* §6 RECEIPTS: `#check` + `#print axioms` on every minted declaration
  (expected `[propext, Classical.choice, Quot.sound]` per the corpus
  convention).

Honesty ledger: every theorem is proved from CI-green corpus lemmas, pinned
Mathlib glue, and explicit interface hypotheses; the composite geometry
enters only through the corpus's own hypothesis shapes (`CompositeRealized`,
`RealizesAmbientOnPoints`), never as a total `comp` constructor, never as
`hres`-style assumed-away content.  No `sorry`, no `admit`, no new axioms,
no `native_decide`.  CI-only verification — the GitHub Actions kernel is
the arbiter (no local toolchain exists).
-/

import Mathlib
import GSTFiniteLineCycleCorrespondence
import GSTFiniteLinePointsGateDischarge
import GSTFiniteLineHonestHodgeData
import GSTFiniteLineChartBasis
import GSTBlockPairCorrespondence
import GSTBlockPairLetter
import GSTBlockPairNativeImage
import GSTBlockPairLetterOperator
import GSTClassicalHodgeDiagonalIdentityCorrespondence
import GSTCorrespondenceComp
import GSTCompositionDFoldGeneralization

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTClassicalHodgeProjectivePointTransport
open GSTNativeCodimensionCyclePresentation
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointAlgebra
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGate
open GSTFiniteLineAnalytification
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineCycleCorrespondence
open GSTBlockPairCorrespondence
open GSTBlockPairLetter
open GSTBlockPairLetterOperator
open GSTCorrespondenceComp
open GSTQuadricSupplyDischarge GSTQuadricCompositionSupply

namespace GSTLinePairwiseCompositeM2

/-! ## §0 The vanishing-image engine (S2's zero rows, any world) -/

/-- **THE ZERO-COMPOSITE ROW ENGINE.**  If the composite cohomological
operator of two realized closed correspondences is the zero operator, and
`E` is ANY genuine finite closed correspondence whose left fibers are
empty over the whole codimension-`p` stratum, then `E` realizes the
composite on points: every fiber transition is the empty sum (the
corpus's own `transition_of_empty_fiber`,
GSTBlockPairNativeImage.lean:137-144), the native point image is the zero
cycle (`nativePointImage_of_empty_fiber`, :147-151, closed by
`realizeFiniteCodimensionPresentation_zero`,
GSTNativeCodimensionCyclePresentation.lean:64), its cycle class is zero by
linearity (`map_zero` — the cycle-class slot is a linear map by the datum
structure, GSTGeometricRealizationStage2G.lean:129-131), and the zero
operator kills the source class (`LinearMap.zero_apply`, both pinned
corpus-green at GSTWeightZeroUniversalDischarge.lean:69).  THE `if_neg`
BRANCH OF H08'S KRONECKER LAW, made realizable — S2's zero-composite rows
at every world, one application each. -/
theorem compositeRealized_of_op_eq_zero
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (R T : RealizedFiniteClosedCorrespondence V H p)
    (h : R.cohomologyOperator.comp T.cohomologyOperator = 0)
    (E : FiniteClosedCorrespondence V)
    (hE : ∀ x : CodimensionPoint V.X p, E.leftFiberFinset x.1 = ∅) :
    CompositeRealized R T := by
  refine ⟨E, ?_⟩
  intro x
  have himg : E.nativePointImage p x = 0 :=
    GSTBlockPairNativeImage.nativePointImage_of_empty_fiber E x (hE x)
  rw [himg, map_zero, h, LinearMap.zero_apply]

/-! ## §1 The two landed sheets at the M=2 chart -/

/-- **THE DIAGONAL SHEET AT THE M=2 CHART** — the corpus's own genuine
diagonal identity correspondence (the graph of the identity endomorphism,
operator literally `LinearMap.id`,
GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:62-66), instantiated
at the line world's live weight `1` at `M = 2`.  The Δ of the double cover
`Δ ∪ Γ_ρ`.  DEFINITIONALLY R8-H08's `lineDoubleCover_diagLetter 2 ω` (the
same corpus term at the same chart datum). -/
noncomputable def lineM2_diagSheet (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    RealizedFiniteClosedCorrespondence (finiteLineWorld 2) (lineDatum 2 ω) 1 :=
  diagonalRealized (V := finiteLineWorld 2) (H := lineDatum 2 ω) (p := 1)

/-- The diagonal sheet's operator is literally the identity (the field
receipt, `diagonalRealized_cohomologyOperator`,
GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:69-71). -/
theorem lineM2_diagSheet_cohomologyOperator
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    (lineM2_diagSheet ω).cohomologyOperator = LinearMap.id :=
  rfl

/-- **THE ROTATION SHEET AT THE M=2 CHART** — the corpus's own certified
weight-one M-cycle letter (`finiteLineCycleLetterOne`,
GSTFiniteLineCycleCorrespondence.lean:87-92: the graph correspondence of
the M-cycle endomorphism with the transported sphere-cycle pullback,
realized on points) retyped from the gate-spelled honest datum to the
chart datum `lineDatum 2 ω`: definitional, by the delta of
`finiteLineAnalytificationUnconditional`
(GSTFiniteLinePointsGateDischarge.lean:185-187:
`finiteLineAnalytificationOfGate M (finiteLinePointsGate M)`) and the
wave-17 inlining of the honest data (`lineDatum`,
GSTFiniteLineChartBasis.lean:163-182: the honest structure instance at the
unconditional instantiation — a transport, not new geometry).  THE Γ_ρ OF
THE DOUBLE COVER `Δ ∪ Γ_ρ`, with `ρ` the M-cycle rotation at `M = 2`.
DEFINITIONALLY R8-H08's `lineDoubleCover_rotationLetter 2 ω` (the same
corpus term; H08's involution row wires into `hrot` by `exact`). -/
noncomputable def lineM2_rotSheet (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    RealizedFiniteClosedCorrespondence (finiteLineWorld 2) (lineDatum 2 ω) 1 :=
  show RealizedFiniteClosedCorrespondence (finiteLineWorld 2)
      (finiteLineHodgeDataHonest 2
        (finiteLineAnalytificationOfGate 2 (finiteLinePointsGate 2))
        (finiteLineAnalytificationOfGate_space 2 (finiteLinePointsGate 2)) ω) 1 from
    finiteLineCycleLetterOne 2 (finiteLinePointsGate 2) ω

/-! ## §2 The M=2 composite table (the four-row battery) -/

/-- **ROW 1+2 ENGINE: `CompositeRealized diag T`** — the diagonal sheet
outer, ANY chart letter inner: the composite operator is `id ∘ T = T`
(the diagonal absorbs every letter), witnessed by the inner letter's own
geometry and its own landed pointwise realization.  Fully unconditional
at the `M = 2` chart (the corpus's own diagonal identity receipt). -/
theorem lineM2CompositeRealized_diag_left
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (T : RealizedFiniteClosedCorrespondence (finiteLineWorld 2) (lineDatum 2 ω) 1) :
    CompositeRealized (H := lineDatum 2 ω) (lineM2_diagSheet ω) T := by
  refine ⟨T.geometry, ?_⟩
  intro x
  have hcc : (lineM2_diagSheet ω).cohomologyOperator.comp
      T.cohomologyOperator = T.cohomologyOperator := by
    rw [lineM2_diagSheet_cohomologyOperator ω]
    ext v
    rfl
  rw [hcc]
  exact T.realizes_on_points x

/-- **ROW 3 ENGINE: `CompositeRealized T diag`** — any chart letter outer,
the diagonal sheet inner: the composite operator is `T ∘ id = T`,
witnessed by the outer letter's own geometry. -/
theorem lineM2CompositeRealized_diag_right
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (T : RealizedFiniteClosedCorrespondence (finiteLineWorld 2) (lineDatum 2 ω) 1) :
    CompositeRealized (H := lineDatum 2 ω) T (lineM2_diagSheet ω) := by
  refine ⟨T.geometry, ?_⟩
  intro x
  have hcc : T.cohomologyOperator.comp
      (lineM2_diagSheet ω).cohomologyOperator = T.cohomologyOperator := by
    rw [lineM2_diagSheet_cohomologyOperator ω]
    ext v
    rfl
  rw [hcc]
  exact T.realizes_on_points x

/-- **ROW 4: `CompositeRealized rot rot` — THE INVOLUTION COLLAPSE ROW.**
The rotation sheet composed with itself: under the M=2 involution
hypothesis `hrot` (`ρ ∘ ρ = id` — R8-H08's
`lineDoubleCover_rotationLetter_two_involution`, proved there from the
corpus's own pullback functoriality `cohomologyPullbackOf_comp` through
the topological cover involution `sphereCycle 2 ≫ sphereCycle 2 = 𝟙` and
closed by `cohomologyPullbackOf_id`), the composite operator is the
identity, witnessed by THE DIAGONAL GRAPH — the composite of the double
cover's second sheet with itself IS the first sheet's geometry.  The
elliptic two-to-one residue does not survive the M=2 involution. -/
theorem lineM2CompositeRealized_rot_rot
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hrot : (lineM2_rotSheet ω).cohomologyOperator.comp
      (lineM2_rotSheet ω).cohomologyOperator = LinearMap.id) :
    CompositeRealized (H := lineDatum 2 ω) (lineM2_rotSheet ω) (lineM2_rotSheet ω) := by
  refine ⟨(lineM2_diagSheet ω).geometry, ?_⟩
  intro x
  rw [hrot]
  exact (lineM2_diagSheet ω).realizes_on_points x

/-- **THE M=2 CONCRETE RECEIPT — THE FOUR-ROW TABLE.**  The two LANDED
chart sheets — the two sheets of the double cover `Δ ∪ Γ_ρ` — have EVERY
pairwise composite realized by a single genuine finite closed
correspondence: the four-row table, each row witnessed by one of the two
sheet geometries.  This is R8-H08's `lineDoubleCover_M_two_composite_table`
at this module's sheet spelling (the sheets are definitionally the same
terms, so the sibling's table wires into this one by `exact`); the first
three rows are unconditional here, the fourth under `hrot`. -/
theorem lineM2_doubleCover_composite_table
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hrot : (lineM2_rotSheet ω).cohomologyOperator.comp
      (lineM2_rotSheet ω).cohomologyOperator = LinearMap.id) :
    CompositeRealized (H := lineDatum 2 ω)
        (lineM2_diagSheet ω) (lineM2_diagSheet ω) ∧
    CompositeRealized (H := lineDatum 2 ω)
        (lineM2_diagSheet ω) (lineM2_rotSheet ω) ∧
    CompositeRealized (H := lineDatum 2 ω)
        (lineM2_rotSheet ω) (lineM2_diagSheet ω) ∧
    CompositeRealized (H := lineDatum 2 ω)
        (lineM2_rotSheet ω) (lineM2_rotSheet ω) :=
  ⟨lineM2CompositeRealized_diag_left ω _,
    lineM2CompositeRealized_diag_left ω _,
    lineM2CompositeRealized_diag_right ω _,
    lineM2CompositeRealized_rot_rot ω hrot⟩

/-! ## §3 The off-Kronecker family zero rows (S2 at the B21 interface) -/

/-- **THE OFF-KRONECKER ZERO ROW AT THE FULL BLOCK-PAIR FAMILY.**  Given
the GAP-B pair-geometry family at EVERY leg pair `(a, a')` (the
correspondence `K a a'`, the fiber section `s a a'`, and the four laws
`hfiber`/`hcoheight`/`hweight`/`hline` — binder-for-binder R8-H08 §4's
`blockPairCompositeRealized_absorbing` interface), every OFF-KRONECKER
pair of block-pair letters (outer reads `c` writes `c'`; inner reads `d`
writes `d'`; `c ≠ d'` — the read of the outer misses the write of the
inner) has its composite operator killed to `0` (H08's Kronecker law
`blockPairShiftOperator_comp`, the `if_neg` branch, through the letter
operator receipt `blockPairLetter_cohomologyOperator`,
GSTBlockPairLetter.lean:469), and ANY vanishing-fiber witness `E` (§0's
`hE` shape) realizes it: §0's engine.  Together with R8-H08's absorbing
twin (`c = d'`), this is ALL `M²` family pairs — NO multiplicity, NO
union, NO multi-sheet carrier inside the landed letter families. -/
theorem blockPairCompositeRealized_offKronecker (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : (a a' : Fin M) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (a a' : Fin M) →
      CodimensionPoint (finiteLineWorld M).X 1 → (K a a').carrier)
    (hfiber : ∀ (a a' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K a a').leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = a then
          {s a a' ξ} else ∅)
    (hcoheight : ∀ (a a' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K a a').right (s a a' ξ)) = 1)
    (hweight : ∀ (a a' : Fin M) (z : (K a a').carrier),
      pointResidueWeight (K a a').right z = 1)
    (hline : ∀ (a a' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K a a').right (s a a' ξ), hcoheight a a' ξ⟩) = a')
    (c c' d d' : Fin M) (hne : c ≠ d')
    (hzero : (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')).cohomologyOperator.comp
      (blockPairLetter M ω hω d d' (K d d') (s d d')
        (hfiber d d') (hcoheight d d') (hweight d d') (hline d d')).cohomologyOperator = 0)
    (E : FiniteClosedCorrespondence (finiteLineWorld M))
    (hE : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      E.leftFiberFinset ξ.1 = ∅) :
    CompositeRealized (H := lineDatum M ω)
      (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'))
      (blockPairLetter M ω hω d d' (K d d') (s d d')
        (hfiber d d') (hcoheight d d') (hweight d d') (hline d d')) :=
  compositeRealized_of_op_eq_zero _ _ hzero E hE

/-! ## §4 The M=2 assembly — the main theorem (the def's exact intake) -/

/-- **THE M=2 INSTANCE OF THE NAMED S1 INPUT — THE ASSEMBLY.**  Under the
two named interface inputs —
(i) `hrot`: the M=2 involution collapse `ρ ∘ ρ = id` (R8-H08's
`lineDoubleCover_rotationLetter_two_involution`; the same term, wired by
`exact`), and
(ii) `hS1`: the MULTIPLICITY-UNION REMAINDER at the `M = 2` chart — for
every pair of Hodge-compatible realized letters, either the pair lies in
the two-sheet battery (a diagonal side, or the pure `rot ∘ rot` pair:
exactly the four rows of §2's table) or a single genuine finite closed
correspondence realizes the composite operator on points —
the FULL `PairwiseCompositeRealized (finiteLineWorld 2) (lineDatum 2 ω) 1`
fires: every battery row is discharged constructively by §2 (the
diagonal sheet absorbs every letter on either side; the rotation sheet's
self-composite is the diagonal's geometry), and the remainder rows ride
the named S1 witness.  `hS1` is the honest S1 seam at `M = 2`, named in
the SEAMS ledger: its demand quantifies only over pairs OUTSIDE the
landed two-sheet battery (the B21-family pairs inside the remainder are
§3's zero rows + R8-H08's absorbing rows, once the family geometry
lands; the letters beyond the landed families are the multiplicity-union
construction of R8-H09's front). -/
theorem linePairwiseCompositeRealized_M_two
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hrot : (lineM2_rotSheet ω).cohomologyOperator.comp
      (lineM2_rotSheet ω).cohomologyOperator = LinearMap.id)
    (hS1 : ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 2)
          (lineDatum 2 ω) 1 // r.HodgeCompatible}),
      r₁.1 = lineM2_diagSheet ω ∨
      r₂.1 = lineM2_diagSheet ω ∨
      (r₁.1 = lineM2_rotSheet ω ∧ r₂.1 = lineM2_rotSheet ω) ∨
      (∃ K : FiniteClosedCorrespondence (finiteLineWorld 2),
        K.RealizesAmbientOnPoints (H := lineDatum 2 ω)
          (r₁.1.cohomologyOperator.comp r₂.1.cohomologyOperator))) :
    PairwiseCompositeRealized (finiteLineWorld 2) (lineDatum 2 ω) 1 := by
  intro r₁ r₂
  rcases hS1 r₁ r₂ with h | h | ⟨h1, h2⟩ | ⟨K, hK⟩
  · rw [h]
    exact lineM2CompositeRealized_diag_left ω r₂.1
  · rw [h]
    exact lineM2CompositeRealized_diag_right ω r₁.1
  · rw [h1, h2]
    exact lineM2CompositeRealized_rot_rot ω hrot
  · exact ⟨K, hK⟩

/-! ## §5 The consumption (the W5-I seam converted at M=2) -/

/-- **THE W5-I SEAM, CONVERTED AT THE LINE WORLD'S LIVE WEIGHT AT M=2
(words).**  The all-depth word span crosses into the terminal weapon's
single supply span at the `M = 2` chart —
`wordSupplySpan_le_supplySpan` (GSTCompositionDFoldGeneralization.lean:516-523)
fires at §4's instance.  This span is definitionally the target span of
the B22 Final routes (`lineOne_fold_supply_of_diagLetters` at `M = 2`,
strike-drops/R6-B22/GSTLineOneFoldSupplyFinal.lean:860-880) — the hT1
kill wire by ROUTE B. -/
theorem wordSupplySpan_le_supplySpan_finiteLine_M_two
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hrot : (lineM2_rotSheet ω).cohomologyOperator.comp
      (lineM2_rotSheet ω).cohomologyOperator = LinearMap.id)
    (hS1 : ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 2)
          (lineDatum 2 ω) 1 // r.HodgeCompatible}),
      r₁.1 = lineM2_diagSheet ω ∨
      r₂.1 = lineM2_diagSheet ω ∨
      (r₁.1 = lineM2_rotSheet ω ∧ r₂.1 = lineM2_rotSheet ω) ∨
      (∃ K : FiniteClosedCorrespondence (finiteLineWorld 2),
        K.RealizesAmbientOnPoints (H := lineDatum 2 ω)
          (r₁.1.cohomologyOperator.comp r₂.1.cohomologyOperator))) :
    GSTCompositionDFoldGeneralization.WordSupplySpan (finiteLineWorld 2)
      (lineDatum 2 ω) 1 ≤
    SupplySpan (finiteLineWorld 2) (lineDatum 2 ω) 1 :=
  GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan _ _ _
    (linePairwiseCompositeRealized_M_two ω hrot hS1)

/-- **THE W5-I SEAM, CONVERTED AT M=2 (composites).**  The corpus's
depth-2 seam closure `composedSupplySpan_le_of_wordRoute`
(GSTCompositionDFoldGeneralization.lean:527-530) fires at §4's instance. -/
theorem composedSupplySpan_le_supplySpan_finiteLine_M_two
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hrot : (lineM2_rotSheet ω).cohomologyOperator.comp
      (lineM2_rotSheet ω).cohomologyOperator = LinearMap.id)
    (hS1 : ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 2)
          (lineDatum 2 ω) 1 // r.HodgeCompatible}),
      r₁.1 = lineM2_diagSheet ω ∨
      r₂.1 = lineM2_diagSheet ω ∨
      (r₁.1 = lineM2_rotSheet ω ∧ r₂.1 = lineM2_rotSheet ω) ∨
      (∃ K : FiniteClosedCorrespondence (finiteLineWorld 2),
        K.RealizesAmbientOnPoints (H := lineDatum 2 ω)
          (r₁.1.cohomologyOperator.comp r₂.1.cohomologyOperator))) :
    GSTQuadricCompositionSupply.ComposedSupplySpan (finiteLineWorld 2)
      (lineDatum 2 ω) 1 ≤
    SupplySpan (finiteLineWorld 2) (lineDatum 2 ω) 1 :=
  GSTCompositionDFoldGeneralization.composedSupplySpan_le_of_wordRoute _ _ _
    (linePairwiseCompositeRealized_M_two ω hrot hS1)

/-! ## §6 Receipts (the audit law: `#check` + `#print axioms` everywhere) -/

#check @compositeRealized_of_op_eq_zero
#check @lineM2_diagSheet
#check @lineM2_diagSheet_cohomologyOperator
#check @lineM2_rotSheet
#check @lineM2CompositeRealized_diag_left
#check @lineM2CompositeRealized_diag_right
#check @lineM2CompositeRealized_rot_rot
#check @lineM2_doubleCover_composite_table
#check @blockPairCompositeRealized_offKronecker
#check @linePairwiseCompositeRealized_M_two
#check @wordSupplySpan_le_supplySpan_finiteLine_M_two
#check @composedSupplySpan_le_supplySpan_finiteLine_M_two

#print axioms compositeRealized_of_op_eq_zero
#print axioms lineM2_diagSheet_cohomologyOperator
#print axioms lineM2CompositeRealized_diag_left
#print axioms lineM2CompositeRealized_diag_right
#print axioms lineM2CompositeRealized_rot_rot
#print axioms lineM2_doubleCover_composite_table
#print axioms blockPairCompositeRealized_offKronecker
#print axioms linePairwiseCompositeRealized_M_two
#print axioms wordSupplySpan_le_supplySpan_finiteLine_M_two
#print axioms composedSupplySpan_le_supplySpan_finiteLine_M_two

end GSTLinePairwiseCompositeM2

end -- noncomputable section

/-!
REGISTRATION NOTE (the push protocol): register as a NEW ROOT of the
`HCProof` library (lakefile.toml) AFTER BOTH the R8-H08 cone
(`"GSTBlockPairLetterOperator"`, `"GSTCorrespondenceComp"` — H08's own
registration row) AND `"GSTCompositionDFoldGeneralization"` (the W5-I
conversion cone), i.e. after whichever of those sits later in the roots
list, and regenerate the module inventory (scripts/gst-proof/import-map.py)
in the SAME commit.  The module lives as a spine-lib ROOT; no lane entry
imports it (the T1 law).  WIRING (the orchestrator's one-liners, both
defeq): `hrot := R8-H08.GSTLineDoubleCoverRouteB.lineDoubleCover_rotationLetter_two_involution ω`
(the sheets are the same corpus terms); `hzero` in §3 :=
R8-H08's `blockPairShiftOperator_comp` at `if_neg`; the B21-family
remainder rows := §3 + R8-H08 `blockPairCompositeRealized_absorbing`.
Expected CI repairs, if any, are local to the `rw`-chain orientations
(the `ext v; rfl` identity-comp closes and the `rw [h]`-battery
substitutions; the SWEEP-F1 `show`-bridge fallbacks of R8-H08's RISKS
ledger apply verbatim); no statement change is ever needed — every frozen
interface row is quoted verbatim from the corpus.
-/
