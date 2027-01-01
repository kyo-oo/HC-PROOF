/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# R9-H15 — THE hT1 CAPSTONE ASSEMBLY: `lineOne_fold_supply` AT EVERY `M ≥ 1`,
# BOTH ROUTES, THE COMPLETE ERASURE MAP

THE TARGET (GSTFiniteLineCapacityChart.lean:383-389, FROZEN, verbatim):

    theorem lineOne_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
        successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
                (lineDatum M ω) 1 // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2))

THIS MODULE IS THE ASSEMBLY, NOT THE FRONTIER KILL.  It states the frozen
lemma at EVERY M-world class and names the mint that deletes each
hypothesis — the classification itself is the H02/H03/H04/H05 front.

## THE M-WORLD CLASS LEDGER (where hT1 stands at each class)

* **CLASS 0 / THE WEIGHT-`0` TWIN (§1): DEAD.**  The same fold-supply
  demand at the chart's weight-`0` arm is LANDED UNCONDITIONALLY at every
  `[NeZero M]` — `lineZero_fold_supply` (GSTWeightZeroFoldSupply.lean:675,
  the W6-B strike).  NO MINT.  The `M = 0` world carries no claim: the
  frozen lemma's own `[NeZero M]` binder excludes it.
* **CLASS `M = 1` (§2): DEAD BY CONSTRUCTION (the DBC row).**  At the
  monogenic boundary the fold is the zero operator (the empty letter sum)
  and every span contains zero — `lineOne_fold_supply_M_one`
  (GSTLineOneFoldSupply.lean:290-301, W1-E §7).  NO MINT.
* **CLASS `M ≥ 2`, ROUTE A (§3): CROWN + SHEARS + CLASSIFIED.**  The H01
  crown `projectiveLinePrimePair_of_classified_of_shears`
  (GSTProjectiveLinePrimePairTransport.lean:317-324) fired at the
  constructed section points, through B21's landed §13 feed
  `blockPairLetter_fold_supply_of_primePair`
  (GSTBlockPairLetterFiberRows.lean:705-723) — R9-H14's §0-§3 rows
  character-copied under this roof (H14's drop is wiring, not landed code;
  every row below is re-derived from LANDED names only).
* **CLASS `M ≥ 2`, ROUTE B (§4): THE ABSORBING LAW.**  B22's LANDED frozen
  route `lineOne_fold_supply_of_diagGeometry_wordRoute`
  (GSTLineOneFoldSupplyFinal.lean:884-912) — the B21 DIAGONAL geometry
  family + the multiplicity-absorption product `hpair` — fired here with
  the family DERIVED from the SAME crown seams at the landed diagonal legs
  (B21's four rows at `(c, c)`: the seam-free `hfiber`/`hweight`, the
  seam-riding `hcoheight`/`hline`).  NEW assembly content: after §4 both
  routes hang from the SAME two crown interfaces and differ ONLY in the
  third input (nothing vs `hpair`).
* **THE ASSEMBLY (§5):** the frozen conclusion at EVERY `M ≥ 1` on EACH
  route — the `M ≥ 2` branch fires the route's wire, the `M = 1` branch
  fires the DBC row (`by_cases hM : 2 ≤ M` + `Nat.pos_of_neZero` + `omega`
  + `subst`; every tactic kernel-green-cited in the corpus).
* **THE CONSUMERS (§6):** the bridge `lineOne_liveCapacityChart_of_supply`
  (GSTFiniteLineCapacityChart.lean:438-449) and the TGR raw per-chart
  certificate row `finiteLine_one_live_capacity_row` (:403-429 — the
  direct disjunct-II input shape of
  `GSTHypothesis_of_prime_recurrent_capacity`, GSTCardinalTernaryGeometry
  Return.lean:393-422), both at every `M ≥ 1`, both routes.

## THE ERASURE MAP (which mint deletes which hypothesis)

* `hclass : ∀ Q, ProjectiveLinePointClassified Q` — deleted by the ℙ¹
  point classification theorem (THE LAST FRONTIER — H02/H03/H04/H05;
  the H03/H04 drops exist unaudited at R9-H03/, R9-H04/).  Its
  per-`(j, ξ)` section-point shape (§3a) is the operational form; the
  universal shape (§3b) is the mint's landing form.
* `hshears : ∀ a b, ProjectiveLineLinearTransport a b` — deleted by the
  GL₂ shear equivalence family (H17/H18/H21/D09; the identity `(0,1)` and
  swap `(1,0)` instances are already minted green in the transport module).
* `hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1`
  — deleted by R9-H09's absorbing law
  `linePairwiseCompositeRealized_M_general` (under its own named inputs:
  the rotation-square letter S3, the multiplicity-union remainder S1, the
  vanishing-fiber witness S2, the B21 family interface S4); at `M = 2` the
  LANDED M2 assembly (`linePairwiseCompositeRealized_M_two` +
  the corpus involution `lineDoubleCover_rotationLetter_two_involution`)
  already leaves `hS1` alone as the residue.

When S-A (classification) + S-B (shears) mint: §5's Route-A rows ARE the
frozen `lineOne_fold_supply` at every `M ≥ 1` — delete the two hypothesis
binders, keep the statement, rename (the erasure protocol; §3b is the
`M ≥ 2` landing site, §5's Route-A row the all-`M` one).  When S-A + S-B +
S-C (H09's absorbing law) mint: the same by Route B.  EITHER ROUTE KILLS
hT1 — two independent erasure triggers, one frozen lemma.

## What this module contains (file order)

* §1 THE WEIGHT-`0` CLASS ROW (the landed twin, verbatim).
* §2 THE `M = 1` CLASS ROW (the DBC row, the landed twin, verbatim).
* §3 ROUTE A AT `M ≥ 2`: the per-point seam derivation (crown at the
  section), the family seam at the pinned R4 legs, THE `hT1` WIRE
  (the frozen conclusion under the two crown interfaces), the erasure
  target (the universal-input specialization) — H14's §0-§3 shapes,
  frozen.
* §4 ROUTE B AT `M ≥ 2`: the DIAGONAL family seam from the crown (the
  cross-route piece — nobody had derived B22's family interface at the
  landed legs from S-A + S-B), and THE `hT1` WIRE under `hpair` (B22's
  landed route fired with the family derived).
* §5 THE ASSEMBLY: the frozen conclusion at every `M ≥ 1` — Route A sharp
  (per-`(j,ξ)` classification; VACUOUS at `M = 1`), Route A erasure-target
  (universal), Route B (universal + shears + `hpair`).
* §6 THE CONSUMERS: the ternary `LiveCapacityChart` row and the TGR raw
  per-chart certificate row at every `M ≥ 1`, both routes.
* §7 receipts (`#check` + the kernel-receipt print on every theorem, the
  audit law; expected `[propext, Classical.choice, Quot.sound]` plus the
  consumed corpus rows' own sets).

REGISTRATION NOTE (on CI integration, per the wave-23 registration recipe):
register as a NEW ROOT of `GSTHodgeProofSpineLib` — append
`"GSTLineOneFoldSupplyCapstone"` after `"GSTLinePairwiseCompositeM2"` in BOTH
roots lists (lakefile.toml:2180/:2241) and regenerate the module inventory
(scripts/gst-proof/import-map.py) in the SAME commit.  The import cone adds
only existing registered spine roots (GSTProjectiveLinePrimePairTransport,
GSTBlockPairLetterFiberRows, GSTBlockPairCorrespondence,
GSTFiniteLineCapacityChart, GSTLineOneFoldSupply, GSTLineOneFoldSupplyFinal,
GSTWeightZeroFoldSupply — root-to-root imports, the corpus's own green
pattern; H14's cone plus the fold-supply modules) — no banned module, no
cycle.  STRIKE LAW: this module is a ROOT; no lane entry imports it.

Every theorem is a composition of CI-green corpus pieces.  ZERO banned
tokens in this file (the four forbidden spellings unspoken).  CI-only
verification — the GitHub Actions kernel is the arbiter (no local
toolchain exists).
-/

import Mathlib
import GSTProjectiveLinePrimePairTransport
import GSTBlockPairLetterFiberRows
import GSTBlockPairCorrespondence
import GSTFiniteLineCapacityChart
import GSTLineOneFoldSupply
import GSTLineOneFoldSupplyFinal
import GSTWeightZeroFoldSupply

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
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeAtomicSpan
open GSTHodgeSingleHypothesisConditional
open GSTStratificationGate
open GSTNativeCodimensionCyclePresentation
open GSTSphereUnionComponents
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointAlgebra
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLinePrimitiveXSource
open GSTPositiveDimensionalLiveCoreKit
open GSTBlockPairNativeImage
open GSTFiniteLineShiftSupply
open GSTLineOneFoldSupply
open GSTBlockPairCorrespondence
open GSTLineBlockEmbedding
open GSTBlockPairLetterOperator
open GSTWeightZeroFoldSupply
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryCapacity
open GSTCardinalTernaryGeometryReturn
open GSTCardinalMixedRadixCapacity
open GSTFiniteWorldCapacityChart
open GSTCorrespondenceComp
open GSTProjectiveLinePrimePair
open GSTProjectiveLinePrimePairTransport
open GSTBlockPairLetterFiberRows

/- The specialization order on scheme points, as B21's own local instance
mirror (GSTBlockPairLetterFiberRows.lean:145-148; the corpus's idiom at
GSTFiniteLinePointAlgebra.lean:802) — the coheight-row applications below
elaborate in its presence. -/
attribute [local instance] specializationOrder MvPolynomial.gradedAlgebra

namespace GSTLineOneFoldSupplyCapstone

/-! ## §1 The weight-`0` class row (the landed twin, DEAD, verbatim) -/

/-- **THE WEIGHT-`0` TWIN CLASS ROW — DEAD, LANDED, VERBATIM.**  The same
fold-supply demand at the chart's weight-`0` arm: the successor fold of the
weight-`0` component-class basis lies in the span of the Hodge operators of
the Hodge-compatible realized letters — a THEOREM at every `[NeZero M]`
(`GSTWeightZeroFoldSupply.lineZero_fold_supply`, :675-701, the W6-B strike),
restated under this roof as class 0 of the ledger.  NO MINT; the `M = 0`
world is outside the frozen lemma's own `[NeZero M]` range. -/
theorem lineZero_fold_supply_weight_zero (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTWeightZeroFoldSupply.lineZero_fold_supply M ω

/-! ## §2 The `M = 1` class row (the DBC row, DEAD, verbatim) -/

/-- **THE `M = 1` CLASS ROW — DEAD BY CONSTRUCTION, VERBATIM.**  At the
monogenic boundary the fold is the zero operator (the empty letter sum)
and every span contains zero: the landed W1-E row
(`GSTLineOneFoldSupply.lineOne_fold_supply_M_one`, :290-301; B22's own
restatement twin :949-956), under this roof.  NO MINT — this is the row
that closes the `M = 1` branch of every §5 assembly below. -/
theorem lineOne_fold_supply_M_one_row
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (1 - 1) (lineOneBasis 1 ω hω) (lineOneBasis 1 ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 1)
            (lineDatum 1 ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupply.lineOne_fold_supply_M_one ω hω

/-! ## §3 Route A at `M ≥ 2`: crown + shears + classified (H14's shapes,
frozen, re-derived from landed names) -/

/-- **THE PER-POINT SEAM DERIVATION.**  The B21 consumer sites' `hpair`
input (`ProjectiveLinePrimePair (blockPairSection M c c' ξ)`, the four
sites :483/:642/:705-723/:729-744) is DERIVED from the H01 crown's two
named interfaces: the point classification at the section's own ℙ¹ point
plus the GL₂ shear family.  The crown
(`GSTProjectiveLinePrimePairTransport.lean:317-324`) is applied verbatim at
`Q := blockPairSection M c c' ξ` — the same section-typed ℙ¹ point the
landed B21 `hpair` binders already elaborate (the carrier IS
`Proj (ProjectiveGrading 1)` by `blockPairCorrespondence_carrier`,
GSTBlockPairCorrespondence.lean:179-181).  With the classification theorem
and the shear equivs minted, this row — and everything below it — is
unconditional. -/
theorem blockPairSection_primePair_of_classified_of_shears (M : ℕ) [NeZero M]
    (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1)
    (hclass : GSTProjectiveLinePrimePair.ProjectiveLinePointClassified
      (blockPairSection M c c' ξ))
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair
      (blockPairSection M c c' ξ) :=
  GSTProjectiveLinePrimePairTransport.projectiveLinePrimePair_of_classified_of_shears
    (blockPairSection M c c' ξ) hclass hshears

/-- **THE FAMILY SEAM AT THE PINNED R4 LEGS.**  B21's `hpair` binder shape
(:707-709 — per `j : Fin (M-1)` at the R4 leg order
`(lineShiftRead M j, lineShiftWrite M j)`, per `ξ`), with the seam replaced
by its crown derivation at every leg pair and every coheight-one point at
once.  This is the exact interface the §13 fold-supply feed consumes. -/
theorem blockPairSection_primePair_family_of_classified_of_shears (M : ℕ) [NeZero M]
    (hclass : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ))
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ) :=
  fun j ξ => blockPairSection_primePair_of_classified_of_shears M
    (lineShiftRead M j) (lineShiftWrite M j) ξ (hclass j ξ) hshears

/-- **THE `hT1` WIRE, ROUTE A, AT `M ≥ 2`.**  The named missing lemma's
frozen conclusion (GSTFiniteLineCapacityChart.lean:383-389,
character-copied from B21's §13 feed at :710-714): the successor-fold
operator supply at the finite-line weight-`1` chart — the M4 debt row —
discharged at every `M ≥ 2` from the crown's TWO named interfaces, through
B21's landed `blockPairLetter_fold_supply_of_primePair` (the constructed
block-pair geometry family at the pinned legs: the seam-free fiber/weight
rows, the coheight/line rows under the §-derived seam).  Route B's twin
sits in §4; the assembly at every `M ≥ 1` in §5. -/
theorem lineOne_fold_supply_of_classified_of_shears (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ))
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTBlockPairLetterFiberRows.blockPairLetter_fold_supply_of_primePair M hM ω hω
    (blockPairSection_primePair_family_of_classified_of_shears M hclass hshears)

/-- **THE ROUTE-A ERASURE TARGET AT `M ≥ 2`.**  The same frozen conclusion
under the UNIVERSAL classification interface — `∀ Q,
ProjectiveLinePointClassified Q` — the exact shape the classification
theorem (the last frontier) will mint.  When it and the shear family land,
BOTH hypothesis binders of this row discharge by direct application, and
the frozen `lineOne_fold_supply` (GSTFiniteLineCapacityChart.lean:374-381)
mints VERBATIM by the erasure protocol (delete the two binders, keep the
statement, rename). -/
theorem lineOne_fold_supply_of_universal_classified_of_shears (M : ℕ) [NeZero M]
    (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ Q : ProjectiveSpectrum (ProjectiveGrading 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified Q)
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  lineOne_fold_supply_of_classified_of_shears M hM ω hω
    (fun j ξ => hclass
      (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ)) hshears

/-! ## §4 Route B at `M ≥ 2`: the absorbing law (B22's landed route, the
family derived from the crown) -/

/-- **THE DIAGONAL FAMILY SEAM FROM THE CROWN** — the cross-route piece.
B22's frozen Route-B interface
(`lineOne_fold_supply_of_diagGeometry_wordRoute`,
GSTLineOneFoldSupplyFinal.lean:884-912) demands the B21 geometry family at
the DIAGONAL legs `(c, c)`: the seam-free `hfiber`
(`blockPairCorrespondence_leftFiberFinset_one`, :326-330) and `hweight`
(`blockPairCorrespondence_pointResidueWeight_one`,
GSTBlockPairCorrespondence.lean:252-257) rows plus the seam-riding
`hcoheight`/`hline` rows — and B21 states both seam-riding rows at GENERAL
legs, so the crown derivation of §3 fires at the diagonal legs verbatim.
This row is that derivation, packaged per `c : Fin M`: H09's drop carried
the family as its open S4 interface; H14's carried it at the R4 off-diagonal
legs; NOBODY had derived it at the landed diagonal legs from S-A + S-B.
After this row, Route B hangs from the SAME two crown interfaces as
Route A. -/
theorem blockPairSection_primePair_diagFamily_of_classified_of_shears
    (M : ℕ) [NeZero M]
    (hclass : ∀ Q : ProjectiveSpectrum (ProjectiveGrading 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified Q)
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    ∀ (c : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair
        (blockPairSection M c c ξ) :=
  fun c ξ => blockPairSection_primePair_of_classified_of_shears M c c ξ
    (hclass (blockPairSection M c c ξ)) hshears

/-- **THE `hT1` WIRE, ROUTE B, AT `M ≥ 2` — THE ABSORBING LAW'S SEAT.**
The frozen conclusion at every `M ≥ 2` under the crown's two named
interfaces PLUS the multiplicity-absorption product
`hpair : PairwiseCompositeRealized`: B22's LANDED frozen route fired at
the constructed diagonal family `K c := blockPairCorrespondence M c c`,
`s c := blockPairSection M c c`, with all six geometry rows derived from
§4's seam and B21's landed rows.  The `hpair` slot is the seat of R9-H09's
absorbing law `linePairwiseCompositeRealized_M_general` — when that drop
lands, `hpair` becomes a DERIVED row under its own named inputs (S1/S2/S3;
at `M = 2` the landed M2 assembly + the corpus involution leave `hS1`
alone), and this row erases to the frozen `lineOne_fold_supply` by the
same protocol as Route A. -/
theorem lineOne_fold_supply_of_absorbing (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ Q : ProjectiveSpectrum (ProjectiveGrading 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified Q)
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupplyFinal.lineOne_fold_supply_of_diagGeometry_wordRoute M hM ω hω
    (fun c => blockPairCorrespondence M c c)
    (fun c => blockPairSection M c c)
    (fun c ξ => GSTBlockPairLetterFiberRows.blockPairCorrespondence_leftFiberFinset_one
      M c c ξ)
    (fun c ξ => GSTBlockPairLetterFiberRows.blockPairSection_coheight_of_primePair
      M c c ξ
      (blockPairSection_primePair_diagFamily_of_classified_of_shears M hclass
        hshears c ξ))
    (fun c z => GSTBlockPairCorrespondence.blockPairCorrespondence_pointResidueWeight_one
      M c c z)
    (fun c ξ => GSTBlockPairLetterFiberRows.blockPairSection_line_of_primePair M c c ξ
      (blockPairSection_primePair_diagFamily_of_classified_of_shears M hclass
        hshears c ξ))
    hpair

/-! ## §5 THE ASSEMBLY — the frozen conclusion at every `M ≥ 1`, both routes -/

/-- **THE CAPSTONE ROW, ROUTE A, SHARP — EVERY `M ≥ 1`.**  The frozen
conclusion at every `M ≥ 1` under the per-`(j, ξ)` classification at the
pinned R4 legs plus the shear family: at `M ≥ 2` §3's wire fires; at
`M = 1` the hypothesis is VACUOUS (`Fin 0` is empty) and the DBC row
closes.  The dispatch is the corpus's own boundary idiom
(`by_cases`/`subst`, kernel-green-cited) with the `NeZero` edge extracted
by the operator module's own `Nat.pos_of_neZero` spelling.  When the
classification theorem mints, this row IS the frozen `lineOne_fold_supply`
at every `M ≥ 1` (delete the two binders, rename) — Route A's all-`M`
erasure site. -/
theorem lineOne_fold_supply_allM_of_classified_of_shears (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ))
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  by_cases hM : 2 ≤ M
  · exact lineOne_fold_supply_of_classified_of_shears M hM ω hω hclass hshears
  · have hMpos : 0 < M := Nat.pos_of_neZero M
    have h1 : M = 1 := by omega
    subst h1
    exact GSTLineOneFoldSupply.lineOne_fold_supply_M_one ω hω

/-- **THE CAPSTONE ROW, ROUTE A, ERASURE-TARGET FORM — EVERY `M ≥ 1`.**
The same assembly under the UNIVERSAL classification interface — the
exact mint shape.  When S-A + S-B land, this row IS the frozen
`lineOne_fold_supply` at every `M ≥ 1` verbatim: the campaign's hT1
closure by Route A, one renomination away. -/
theorem lineOne_fold_supply_allM_of_universal_classified_of_shears
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ Q : ProjectiveSpectrum (ProjectiveGrading 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified Q)
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  by_cases hM : 2 ≤ M
  · exact lineOne_fold_supply_of_universal_classified_of_shears M hM ω hω
      hclass hshears
  · have hMpos : 0 < M := Nat.pos_of_neZero M
    have h1 : M = 1 := by omega
    subst h1
    exact GSTLineOneFoldSupply.lineOne_fold_supply_M_one ω hω

/-- **THE CAPSTONE ROW, ROUTE B — EVERY `M ≥ 1`.**  The same assembly on
the absorbing route: the crown's two interfaces PLUS `hpair`
(`PairwiseCompositeRealized`, the seat of H09's absorbing law) at
`M ≥ 2`; the DBC row at `M = 1` (the branch consumes none of the three
hypotheses there).  When S-A + S-B + S-C land, this row IS the frozen
`lineOne_fold_supply` at every `M ≥ 1` — Route B's erasure site.  EITHER
this row's trigger OR Route A's kills hT1; the two routes differ ONLY in
the third input. -/
theorem lineOne_fold_supply_allM_of_absorbing (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ Q : ProjectiveSpectrum (ProjectiveGrading 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified Q)
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  by_cases hM : 2 ≤ M
  · exact lineOne_fold_supply_of_absorbing M hM ω hω hclass hshears hpair
  · have hMpos : 0 < M := Nat.pos_of_neZero M
    have h1 : M = 1 := by omega
    subst h1
    exact GSTLineOneFoldSupply.lineOne_fold_supply_M_one ω hω

/-! ## §6 The consumers — the bridge row and the TGR raw per-chart
certificate row, every `M ≥ 1`, both routes -/

/-- **THE BRIDGE ROW, ROUTE A, EVERY `M ≥ 1`.**  The ternary
`LiveCapacityChart` row at `(finiteLineWorld M, lineDatum M ω, 1)` — the
chart's own bridge `lineOne_liveCapacityChart_of_supply`
(GSTFiniteLineCapacityChart.lean:438-449, the bridge the brief names),
fired with §5's sharp Route-A supply: chart-level algebraicity plus the
fold-supply membership give the full ternary chart at every `M ≥ 1`.  This
is the row TGR:393's §6 `HodgeDataFamily` packaging consumes at this
chart, modulo the crown's two named interfaces. -/
theorem lineOne_liveCapacityChart_allM_of_classified_of_shears (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ))
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply M ω hω
    (lineOne_fold_supply_allM_of_classified_of_shears M ω hω hclass hshears)

/-- **THE BRIDGE ROW, ROUTE B, EVERY `M ≥ 1`.**  The same ternary chart row
through the absorbing route: the bridge fired with §5's Route-B supply. -/
theorem lineOne_liveCapacityChart_allM_of_absorbing (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ Q : ProjectiveSpectrum (ProjectiveGrading 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified Q)
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply M ω hω
    (lineOne_fold_supply_allM_of_absorbing M ω hω hclass hshears hpair)

/-- **THE TGR RAW ROW, ROUTE A, EVERY `M ≥ 1`.**  The full per-chart
certificate existential at `(finiteLineWorld M, lineDatum M ω, 1)` — the
return law at the full-fiber world family, the radix capacity
`q ^ n < card (radixRecurrentLabels …)`, and the successor-fold span
membership (character-copied from `finiteLine_one_live_capacity_row`,
GSTFiniteLineCapacityChart.lean:403-429 — the consumer takes only
`[NeZero M]`, so §5's all-`M` supply plugs in directly) — fired with the
sharp Route-A supply.  The DIRECT disjunct-II input shape of
`GSTHypothesis_of_prime_recurrent_capacity` (GSTCardinalTernaryGeometry
Return.lean:393-422) at this chart at every `M ≥ 1`, modulo the crown's
two named interfaces. -/
theorem finiteLine_one_live_capacity_row_allM_of_classified_of_shears
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hclass : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ))
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))
      (U : Unit → Submodule ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)),
      (∀ x : ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1,
        ¬ (emptyWorlds Unit).negligible {s | x ∈ U s} →
          x ∈ AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 1) ∧
      q ^ n < Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible
        b U) ∧
      successorFold n b b.coord ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
              (lineDatum M ω) 1 // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2)) :=
  GSTFiniteLineCapacityChart.finiteLine_one_live_capacity_row M ω hω q
    (lineOne_fold_supply_allM_of_classified_of_shears M ω hω hclass hshears)

/-- **THE TGR RAW ROW, ROUTE B, EVERY `M ≥ 1`.**  The same per-chart
certificate existential through the absorbing route: the raw row fired
with §5's Route-B supply. -/
theorem finiteLine_one_live_capacity_row_allM_of_absorbing
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hclass : ∀ Q : ProjectiveSpectrum (ProjectiveGrading 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified Q)
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))
      (U : Unit → Submodule ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)),
      (∀ x : ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1,
        ¬ (emptyWorlds Unit).negligible {s | x ∈ U s} →
          x ∈ AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 1) ∧
      q ^ n < Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible
        b U) ∧
      successorFold n b b.coord ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
              (lineDatum M ω) 1 // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2)) :=
  GSTFiniteLineCapacityChart.finiteLine_one_live_capacity_row M ω hω q
    (lineOne_fold_supply_allM_of_absorbing M ω hω hclass hshears hpair)

/-! ## §7 Receipts (the audit law: `#check` + the kernel-receipt print on
every theorem) -/

#check @GSTLineOneFoldSupplyCapstone.lineZero_fold_supply_weight_zero
#check @GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_M_one_row
#check @GSTLineOneFoldSupplyCapstone.blockPairSection_primePair_of_classified_of_shears
#check @GSTLineOneFoldSupplyCapstone.blockPairSection_primePair_family_of_classified_of_shears
#check @GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_of_classified_of_shears
#check @GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_of_universal_classified_of_shears
#check @GSTLineOneFoldSupplyCapstone.blockPairSection_primePair_diagFamily_of_classified_of_shears
#check @GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_of_absorbing
#check @GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_allM_of_classified_of_shears
#check @GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_allM_of_universal_classified_of_shears
#check @GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_allM_of_absorbing
#check @GSTLineOneFoldSupplyCapstone.lineOne_liveCapacityChart_allM_of_classified_of_shears
#check @GSTLineOneFoldSupplyCapstone.lineOne_liveCapacityChart_allM_of_absorbing
#check @GSTLineOneFoldSupplyCapstone.finiteLine_one_live_capacity_row_allM_of_classified_of_shears
#check @GSTLineOneFoldSupplyCapstone.finiteLine_one_live_capacity_row_allM_of_absorbing

#print axioms GSTLineOneFoldSupplyCapstone.lineZero_fold_supply_weight_zero
#print axioms GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_M_one_row
#print axioms GSTLineOneFoldSupplyCapstone.blockPairSection_primePair_of_classified_of_shears
#print axioms GSTLineOneFoldSupplyCapstone.blockPairSection_primePair_family_of_classified_of_shears
#print axioms GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_of_classified_of_shears
#print axioms GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_of_universal_classified_of_shears
#print axioms GSTLineOneFoldSupplyCapstone.blockPairSection_primePair_diagFamily_of_classified_of_shears
#print axioms GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_of_absorbing
#print axioms GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_allM_of_classified_of_shears
#print axioms GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_allM_of_universal_classified_of_shears
#print axioms GSTLineOneFoldSupplyCapstone.lineOne_fold_supply_allM_of_absorbing
#print axioms GSTLineOneFoldSupplyCapstone.lineOne_liveCapacityChart_allM_of_classified_of_shears
#print axioms GSTLineOneFoldSupplyCapstone.lineOne_liveCapacityChart_allM_of_absorbing
#print axioms GSTLineOneFoldSupplyCapstone.finiteLine_one_live_capacity_row_allM_of_classified_of_shears
#print axioms GSTLineOneFoldSupplyCapstone.finiteLine_one_live_capacity_row_allM_of_absorbing

end GSTLineOneFoldSupplyCapstone

end -- noncomputable section

/-!
## STRIKE STATUS (R9-H15, the hT1 capstone assembly)

LANDED HERE: the frozen `lineOne_fold_supply` conclusion stated at EVERY
M-world class — the weight-`0` twin (§1, DEAD, landed verbatim), the `M = 1`
DBC row (§2, DEAD, landed verbatim), `M ≥ 2` on Route A (§3, the crown's two
named interfaces) and Route B (§4, the same two interfaces plus the
absorption product, with B22's diagonal-geometry family interface DERIVED
from the crown at the landed diagonal legs — the cross-route piece nobody
had), the all-`M ≥ 1` assembly on BOTH routes (§5), and the two consumers —
the `LiveCapacityChart` bridge and the TGR raw per-chart certificate row —
at every `M ≥ 1` on both routes (§6).

THE ERASURE MAP (named, zero hiding): S-A the classification (H02/H03/H04/
H05), S-B the GL₂ shears (H17/H18/H21/D09), S-C the absorption product
(H09).  When S-A + S-B mint, §5's Route-A rows ARE the frozen lemma at
every `M ≥ 1`; when S-C also mints, §5's Route-B row is the same.  EITHER
route suffices — the M4 debt row of the ledger dies the day EITHER
trigger lands.

ZERO banned tokens in this file (the four forbidden spellings unspoken);
the CI lane owns the kernel check. -/
