/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# R9-H14 — THE CONSUMER WIRING: THE CROWN'S PRIME-PAIR PRODUCT → THE §13
# FOLD-SUPPLY FEED → THE `hT1` ROW → THE TGR BRIDGE

THE CHAIN (R9-BRIEF's weapon chain, verbatim): blockPair_isCorrespondence →
blockPairLetter + hodgeCompatible + hodgeOperator_eq → **lineOne_fold_supply
(hT1 — THE named missing lemma)** → lineOne_liveCapacityChart_of_supply
(GSTFiniteLineCapacityChart.lean:429-449) → the §6 HodgeDataFamily packaging →
TGR:393 → GSTHypothesis.  THIS DROP wires the ONE segment that had no module:
from the crown's product (`ProjectiveLinePrimePair Q`) to the fold-supply row
the terminal weapon's per-chart certificate consumes.

## WHAT LANDED UPSTREAM (read end-to-end this round, HEAD `337766c`)

* **B21 (R6)** — `GSTBlockPairLetterFiberRows.lean`: the constructed section
  `blockPairSection` (:232-241), the seam-free fiber/weight rows, and the four
  consumer sites under the seam `ProjectiveLinePrimePair` (:449-453): the
  coheight row `blockPairSection_coheight_of_primePair` (:481), the line row
  `blockPairSection_line_of_primePair` (:640), and BOTH §13 feeds —
  **`blockPairLetter_fold_supply_of_primePair` (:705-723 — the named hT1 row
  of the TODO, LANDED, consuming the six geometry rows per `j : Fin (M-1)`
  at the R4 leg order)** and `blockPairLetter_liveCapacityChart_of_primePair`
  (:729-744 — the ternary row).
* **H01 CROWN (R8)** — `GSTProjectiveLinePrimePair.lean` (mint one: the
  `(X₁)` descent + the classification interface `ProjectiveLinePointClassified`
  :244-250) + `GSTProjectiveLinePrimePairTransport.lean` (mint two: the
  equiv-transport law, the `(X₀)` row, the shear residue
  `ProjectiveLineLinearTransport` :195-199) → **THE ASSEMBLY CROWN
  `projectiveLinePrimePair_of_classified_of_shears` (:317-324)**: the FULL
  frozen seam at every `Q : ProjectiveSpectrum (ProjectiveGrading 1)` under
  EXACTLY TWO named interfaces — the classification at `Q` + the GL₂ shear
  family.  The crown's own header names the four B21 consumer sites as its
  intake (:315).
* **H09 (R9, Route B)** — `GSTLineDoubleCoverGeneralM.lean` §5: the SAME
  frozen fold-supply conclusion wired from the absorption route
  (`hrot2`+`hS1`), at every `M ≥ 2`.  Route B's twin of this module's §2.

## WHAT THIS MODULE WIRES (the kill — every row one frozen composition)

* §0 **THE PER-POINT SEAM DERIVATION**: the crown FIRED at the section's own
  ℙ¹ point — `blockPairSection_primePair_of_classified_of_shears`.  The
  B21 consumer sites' `hpair` input becomes a derived row under the crown's
  two named interfaces.
* §1 **THE FAMILY SEAM AT THE PINNED LEGS**: the per-`j`-`ξ` packaging —
  B21's `hpair` binder shape (:707-709) with `ProjectiveLinePrimePair`
  replaced by its crown derivation.
* §2 **THE `hT1` WIRE — ROUTE A**: `lineOne_fold_supply_of_classified_of_
  shears` — the `lineOne_fold_supply` frozen conclusion
  (GSTFiniteLineCapacityChart.lean:383-389, the named missing lemma)
  character-copied, discharged from the crown's two interfaces through B21's
  landed §13 feed.  This is Route A's twin of H09's §5 wire; H15's capstone
  consumes EITHER.
* §3 **THE ERASURE TARGET**: `lineOne_fold_supply_of_universal_classified_
  of_shears` — the same conclusion under the UNIVERSAL classification input
  (`∀ Q, ProjectiveLinePointClassified Q`).  When the classification theorem
  (the last frontier) and the shear equivs mint, BOTH hypothesis binders
  discharge and this row IS the frozen `lineOne_fold_supply` verbatim — the
  erasure protocol's designated landing site.
* §4 **THE TERNARY ROW, BOTH ROUTES**: `LiveCapacityChart (finiteLineWorld M)
  (lineDatum M ω) 1` — (a) the direct B21 §13 feed
  (`blockPairLetter_liveCapacityChart_of_primePair`), (b) **THE BRIDGE**
  `lineOne_liveCapacityChart_of_supply` (GSTFiniteLineCapacityChart.
  lean:438-449) fired with the §2-derived `hT` — the row TGR:393's §6
  packaging consumes.
* §5 **THE TGR RAW ROW**: `finiteLine_one_live_capacity_row_of_classified_
  of_shears` — the weapon-grade per-chart certificate existential
  (GSTFiniteLineCapacityChart.lean:403-429: the return law, the radix
  capacity `q ^ n < card`, the successor-fold span membership) fired with
  the §2-derived `hT` — the DIRECT disjunct-II input shape of
  `GSTHypothesis_of_prime_recurrent_capacity` (GSTCardinalTernaryGeometry
  Return.lean:393-422) at this chart.
* §6 receipts (`#check` + `#print axioms` on every theorem, the audit law).

## THE SEAMS (named, carried openly, zero hiding)

Exactly the crown's two, restated at the section points — NOTHING else
enters anywhere: **(A)** `ProjectiveLinePointClassified` per `(j, ξ)` — THE
LAST FRONTIER (H02/H04 fronts); **(B)** `ProjectiveLineLinearTransport` per
`(a, b)` — the GL₂ shear residue (H17/H18/D09 fronts; the identity `(0,1)`
and swap `(1,0)` instances are minted green in the transport module).  The
B21 geometry (section, fiber, weight, and the coheight/line rows under the
seam) is LANDED content; the chart's three world-system rows are LANDED
content; this module adds ONLY the wiring between them.  Statements FROZEN:
every conclusion is character-copied from the landed B21/chart rows — zero
quantifier drift, zero strengthening.

Honesty ledger: every proof is a term-mode composition of CI-green corpus
theorems — zero new geometry, zero new ideal theory, zero new Mathlib
surface beyond the names the frozen conclusions already spell (all
kernel-green-cited through the landed chart module).  ZERO banned tokens in
this file (the four forbidden spellings unspoken).  CI-only verification —
the GitHub Actions kernel is the arbiter (no local toolchain exists).
-/

import Mathlib
import GSTProjectiveLinePrimePairTransport
import GSTBlockPairLetterFiberRows
import GSTFiniteLineCapacityChart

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
open GSTProjectiveLinePrimePair
open GSTProjectiveLinePrimePairTransport
open GSTBlockPairLetterFiberRows
attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTBlockPairLetterFoldSupply

/-! ## §0 The per-point seam derivation (the crown fired at the section) -/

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

/-! ## §1 The family seam at the pinned R4 legs -/

/-- **THE FAMILY SEAM AT THE PINNED LEGS.**  B21's `hpair` binder shape
(:707-709 — per `j : Fin (M-1)` at the R4 leg order
`(lineShiftRead M j, lineShiftWrite M j)`, per `ξ`), with the seam replaced
by its crown derivation at every leg pair and every coheight-one point at
once.  This is the exact interface both §13 feeds consume. -/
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

/-! ## §2 The `hT1` wire — Route A (the frozen `lineOne_fold_supply`
conclusion, discharged from the crown) -/

/-- **THE `hT1` WIRE, ROUTE A.**  The named missing lemma's frozen
conclusion (GSTFiniteLineCapacityChart.lean:383-389, character-copied from
B21's §13 feed at :710-714): the successor-fold operator supply at the
finite-line weight-`1` chart — the M4 debt row — discharged at every
`M ≥ 2` from the crown's TWO named interfaces, through B21's landed
`blockPairLetter_fold_supply_of_primePair` (the constructed block-pair
geometry family at the pinned legs: the seam-free fiber/weight rows, the
coheight/line rows under the §1-derived seam).  Route B's twin: H09's
`lineOne_fold_supply_of_diagGeometry_wordRoute_of_absorbing` (the same
conclusion under `hrot2`+`hS1`).  H15's capstone consumes EITHER route. -/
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

/-! ## §3 The erasure target (the universal-input specialization) -/

/-- **THE ERASURE TARGET.**  The same frozen conclusion under the UNIVERSAL
classification interface — `∀ Q, ProjectiveLinePointClassified Q` — the exact
shape the classification theorem (the last frontier) will mint.  When it and
the shear family land, BOTH hypothesis binders of this row discharge by
direct application, and the frozen `lineOne_fold_supply`
(GSTFiniteLineCapacityChart.lean:374-381) mints VERBATIM by the erasure
protocol (delete the two binders, keep the statement, rename).  This row is
Route A's supply to H15's capstone assembly. -/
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

/-! ## §4 The ternary live-capacity-chart row (both routes) -/

/-- **THE TERNARY ROW, DIRECT ROUTE.**  `LiveCapacityChart` at
`(finiteLineWorld M, lineDatum M ω, 1)` (GSTUniversalGenuineClosure.lean:
194-208) — B21's landed §13 capstone feed
`blockPairLetter_liveCapacityChart_of_primePair` (:729-744), with the seam
derived from the crown. -/
theorem blockPairLetter_liveCapacityChart_of_classified_of_shears (M : ℕ) [NeZero M]
    (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ))
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTBlockPairLetterFiberRows.blockPairLetter_liveCapacityChart_of_primePair M hM ω hω
    (blockPairSection_primePair_family_of_classified_of_shears M hclass hshears)

/-- **THE TERNARY ROW, THE BRIDGE.**  The same `LiveCapacityChart` row via
the chart's own bridge `lineOne_liveCapacityChart_of_supply`
(GSTFiniteLineCapacityChart.lean:438-449) — the bridge the brief names —
fired with the §2-derived `hT`: chart-level algebraicity (the non-circular
ROW 1) plus the fold-supply membership give the full ternary chart.  This is
the row TGR:393's §6 HodgeDataFamily packaging consumes at this chart. -/
theorem lineOne_liveCapacityChart_of_classified_of_shears (M : ℕ) [NeZero M]
    (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hclass : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      GSTProjectiveLinePrimePair.ProjectiveLinePointClassified
        (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ))
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
      GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply M ω hω
    (lineOne_fold_supply_of_classified_of_shears M hM ω hω hclass hshears)

/-! ## §5 The TGR raw row (the weapon-grade per-chart certificate) -/

/-- **THE TGR RAW ROW.**  The full per-chart certificate existential at
`(finiteLineWorld M, lineDatum M ω, 1)` — the return law at the full-fiber
world family, the radix capacity `q ^ n < card (radixRecurrentLabels …)`,
and the successor-fold span membership (character-copied from
`finiteLine_one_live_capacity_row`, GSTFiniteLineCapacityChart.lean:403-429)
— fired with the §2-derived `hT`.  This is the DIRECT disjunct-II input
shape of `GSTHypothesis_of_prime_recurrent_capacity` (GSTCardinalTernary
GeometryReturn.lean:393-422) at the finite-line weight-`1` chart, modulo the
crown's two named interfaces. -/
theorem finiteLine_one_live_capacity_row_of_classified_of_shears (M : ℕ) [NeZero M]
    (hM : 2 ≤ M)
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
    (lineOne_fold_supply_of_classified_of_shears M hM ω hω hclass hshears)

/-! ## §6 Receipts (the audit law: `#check` + `#print axioms` on every
theorem) -/

#check @GSTBlockPairLetterFoldSupply.blockPairSection_primePair_of_classified_of_shears
#check @GSTBlockPairLetterFoldSupply.blockPairSection_primePair_family_of_classified_of_shears
#check @GSTBlockPairLetterFoldSupply.lineOne_fold_supply_of_classified_of_shears
#check @GSTBlockPairLetterFoldSupply.lineOne_fold_supply_of_universal_classified_of_shears
#check @GSTBlockPairLetterFoldSupply.blockPairLetter_liveCapacityChart_of_classified_of_shears
#check @GSTBlockPairLetterFoldSupply.lineOne_liveCapacityChart_of_classified_of_shears
#check @GSTBlockPairLetterFoldSupply.finiteLine_one_live_capacity_row_of_classified_of_shears

#print axioms GSTBlockPairLetterFoldSupply.blockPairSection_primePair_of_classified_of_shears
#print axioms GSTBlockPairLetterFoldSupply.blockPairSection_primePair_family_of_classified_of_shears
#print axioms GSTBlockPairLetterFoldSupply.lineOne_fold_supply_of_classified_of_shears
#print axioms GSTBlockPairLetterFoldSupply.lineOne_fold_supply_of_universal_classified_of_shears
#print axioms GSTBlockPairLetterFoldSupply.blockPairLetter_liveCapacityChart_of_classified_of_shears
#print axioms GSTBlockPairLetterFoldSupply.lineOne_liveCapacityChart_of_classified_of_shears
#print axioms GSTBlockPairLetterFoldSupply.finiteLine_one_live_capacity_row_of_classified_of_shears

end GSTBlockPairLetterFoldSupply

end -- noncomputable section

/-! ## STRIKE STATUS (R9-H14, the consumer wiring)

LANDED HERE: the full wiring from the H01 crown's product to the TGR-facing
rows — the per-point seam derivation (§0), the family seam at the pinned R4
legs (§1), the `hT1` fold-supply wire on Route A (§2 — the frozen
`lineOne_fold_supply` conclusion under the crown's two named interfaces),
the erasure target (§3 — the universal-input specialization), the ternary
`LiveCapacityChart` row on BOTH routes (§4 — the direct B21 feed and the
chart bridge `lineOne_liveCapacityChart_of_supply`), and the TGR raw
per-chart certificate row (§5).  Every proof is a term-mode composition of
landed CI-green rows; every conclusion character-copied from B21 or the
chart.

THE SEAM LEDGER (named, open): (A) the ℙ¹ point classification at the
section points — the last frontier; (B) the GL₂ shear family.  Both enter
ONLY as explicit named hypotheses; with the classification theorem + the
shear equivs minted, §3 IS the frozen `lineOne_fold_supply` verbatim (the
erasure protocol), and §4-§5 become unconditional rows of the §6 packaging
that feeds TGR:393 through `GSTHypothesis_of_chartDischarge`.

ZERO banned tokens in this file (the four forbidden spellings unspoken);
the CI lane owns the kernel check. -/
