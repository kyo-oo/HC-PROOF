/-
Copyright (c) 2026 The HC-Proof owner's GST hypothesis program.

# G5-8 — GL-2 AT RANK ≥ 2: THE SHIFT-LETTER SUPPLY'S NAMED INSTANCES AT THE MODEL WORLDS' CHARTS

THE CHARTER (SWARM-G5, task G5-8): "GL-2 AT RANK ≥ 2: the shift-letter
supply's named instances at the model worlds' rank ≥ 2 charts (the letters
from G5-1/G5-6)."  GL-2 is the named gate `CanonicalShiftLetterSupply`
(W2-D, `GSTCanonicalGraphLetterSupply.lean:458-464`, HC-grade — "the live
rank ≥ 2 source birth, the chart face of S-2"): every shift letter
`E_{j+1,j}` of the chart basis is the Hodge operator of a Hodge-compatible
realized closed correspondence.  This module lands the gate's INSTANCES at
the model worlds' charts whose rank is ≥ 2 — the charts where the shift
letters genuinely exist — from the letters of G5-1 (the block-pair
instantiation interface) and G5-6 (the word-route conversion), plus the
corpus's own landed letters.

## THE RANK ≥ 2 INVENTORY (the model worlds' charts, audited)

| Chart | Basis | Rank | Rank ≥ 2 at | Letters consumed |
|---|---|---|---|---|
| line world, weight 1 (`lineDatum M ω`) | `lineOneBasis M ω hω` | `M` | `M ≥ 2` | the block-pair letters at the GAP-B geometry-family interface (G5-1's frozen names; `blockPairShiftLetterSupply`, W2-B §4) — ONE application when G5-1's discharge lands |
| line world, weight 0 (`lineDatum M ω`) | `lineZeroBasis M ω` | `M` | `M ≥ 2` | the LANDED weight-0 block-pair letters (`lineZeroPairLetter`, W6-B) — UNCONDITIONAL |
| finite-point world, weight 0 (`fatDatum M hbig hcl`) | `corePointClassBasis M hbig hcl` | `M+1` | `M ≥ 1` | the LANDED point-pair letters (`corePointPairLetter`, wave-13/42) — UNCONDITIONAL, and they realize EVERY chart matrix unit, landing the S-2 spanning face `SupplySpan = ⊤` |
| ℙⁿ (any datum, any weight) | — | `1` | never | no rank ≥ 2 chart exists (the `Fin 1`-fiber); the vacuity row `datumShiftLetterSupply_zero` is the boundary receipt |
| twelve-point world, weight 0 | — | — | — | the matrix-unit letters EXIST (`pointPairLetter r c`, GSTTwelvePointFoldWord.lean:856); the chart BASIS is the named missing door — recorded in the drop notes for the supply ledger (G5-10), not constructed here |

The dead weights (finite-point/twelve-point at p ≥ 1) carry subsingleton
fibers, hence no `Fin (n+1)`-basis at all — no chart, and the (iii) row can
never be the obstruction there (W6-G's dead-weight receipts).

## WHAT IS PROVED HERE (all GREEN, zero `sorry`/`admit`/new `axiom`/`native_decide`)

* §1 THE UNIFICATION LEDGER: the three GL-2 spellings — W1-E's
  `ShiftLetterSupply` (the line weight-1 instrument), W6-G's
  `DatumShiftLetterSupply` (the datum-level gate), W2-D's
  `CanonicalShiftLetterSupply` (the record-level gate) — are ONE gate
  (`Iff.rfl` bridges).
* §2 THE LINE WORLD'S WEIGHT-0 INSTANCE (UNCONDITIONAL): the named GL-2 gate
  at `(finiteLineWorld M, lineDatum M ω, 0, M-1, lineZeroBasis M ω)` from
  the landed weight-0 letters at the R4-pinned legs; the fold row re-derived
  through the named gate (the packaging receipt over W6-B's direct proof);
  the rank-2 source-birth receipt; the `M = 1` vacuity boundary.
* §3 THE LINE WORLD'S WEIGHT-1 INSTANCE (the G5-1 interface, verbatim
  binder-for-binder): the named GL-2 gate from the GAP-B geometry family —
  W2-B's `blockPairShiftLetterSupply` repackaged at the datum spelling; the
  cast lemma consuming ANY `ShiftLetterSupply`-shaped supply (G5-1's landing
  shape, whatever construction it lands); the fold row and the rank-2
  source-birth receipt; the `M = 1` vacuity.
* §4 THE FINITE-POINT WORLD'S WEIGHT-0 INSTANCE (UNCONDITIONAL) — THE NEW
  OPERATOR IDENTIFICATION: `(corePointPairLetter … r c).hodgeOperator … =
  chartMatrixUnit (corePointClassBasis …) r c` (`Module.Basis.ext` + the
  assembly's own point-class receipts + the matrix-unit point-class laws);
  hence the named GL-2 gate AND the datum-level matrix-unit gate
  `DatumMatrixUnitLetterSupply` (minted here, twin of W2-D's
  `CanonicalMatrixUnitLetterSupply`), whose S-2 corollary lands
  `SupplySpan (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0 = ⊤` — the
  spanning face the BBHS assembler consumes (GSTHypothesisBBHSAssembler.lean:116-127)
  — at a model world's chart; the fold row (the packaging receipt over the
  corpus's `finite_chart_fold_supply`); the rank-2 source-birth receipt.
* §5 THE WORD-ROUTE INSTANCE (the G5-6 interface): under the corpus's named
  S1 input `PairwiseCompositeRealized`, every finite letter-WORD whose
  composite operator is a shift letter becomes a single Hodge-compatible
  letter realizing it (W2-D's `supplySpan_of_compositeWord` iterated) — the
  word-route GL-2 instance constructor, plus its line weight-1 application
  shape; the rank-1 vacuity row at every datum.
* §6 THE CANONICAL RECORD (the seam carried, never hidden): the gate bridges
  at the record's own datum; the C-2(iii) conjunct, the S-2 spanning face and
  the `LiveCapacityChart` assembly from the datum-level gates (one
  application each of W2-D's landed rows); the DATUM-EQUALITY TRANSPORT
  (`canonicalGenuineFamilyOf_eq_of_fields` — the wave-11 field equations
  `hA`/`hbig`/`hcl`, the exact premises of `canonical_orbitLaw_of_identification`)
  turning the model worlds' datum instances into the record's chart and
  spanning rows; the per-world canonical rows: the line world's weight-0
  chart, the line world's weight-1 chart (through the G5-1 interface), the
  finite-point world's weight-0 chart, and the finite-point world's
  `SupplySpan = ⊤` at the record.

## THE HONESTY LEDGER

Zero `sorry`, zero `admit`, zero new `axiom`, zero `native_decide`
(grep-verified; hits are docstring prose and `#print axioms` receipts).
Every Mathlib name is consumed at a CI-green corpus idiom (the twin-idiom
law); every corpus name is read at its declaration.  The line weight-1
instance rides the GAP-B geometry family AS THE FROZEN INTERFACE (W2-B's
cut, binder-for-binder) — G5-1's discharge plugs in by ONE application; the
word-route instance rides `PairwiseCompositeRealized` AS THE FROZEN
INTERFACE — G5-6's discharge plugs in by ONE application.  The weight-0
instances and the finite-point weight-0 instance are UNCONDITIONAL
(constructed letters, proven operator equations).  No `GSTHypothesis` claim
is made anywhere.  No new gate is introduced beyond the datum-level twin of
W2-D's matrix-unit gate (a spelling, not a gate).
-/

import Mathlib
import GSTFiniteLineShiftSupply
import GSTFiniteLineChartBasis
import GSTBlockPairLetterOperator
import GSTLineOneFoldSupply
import GSTWeightZeroFoldSupply
import GSTFinitePointCapacityAssembly
import GSTFiniteWorldCapacityChart
import GSTFinitePointShiftWord
import GSTFinitePointHodgeData
import GSTFinitePointCohomology
import GSTFinitePointWorldCarrier
import GSTFinitePointAnalytification
import GSTGraphLetterLiaisonModelWorlds
import GSTCanonicalGraphLetterSupply
import GSTCorrespondenceComp
import GSTCanonicalGenuineFamily
import GSTCanonicalOrbitLaws
import GSTQuadricSupplyDischarge
import GSTPersistentHilbertReturn
import GSTUniversalGenuineClosure
import GSTHilbertFamilyReturn
import GSTCardinalTernaryCapacity
import GSTClassicalHodgeRankFreeArsenalIrreducibility

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointAlgebra
open GSTFiniteLinePrimitiveXSource
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTBlockPairNativeImage
open GSTBlockPairLetter
open GSTBlockPairLetterOperator
open GSTFiniteLineShiftSupply
open GSTLineOneFoldSupply
open GSTWeightZeroFoldSupply
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure
open GSTCanonicalGenuineFamily
open GSTCanonicalOrbitLaws
open GSTQuadricSupplyDischarge
open GSTCanonicalGraphLetterSupply
open GSTGraphLetterLiaisonModelWorlds
open GSTCorrespondenceComp
open GSTFinitePointCapacityAssembly
open GSTFiniteWorldCapacityChart
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointShiftWord

namespace GSTGL2Instances

/-! ## §0 The instance bridges (the wave-57 discipline, verbatim from
`GSTFiniteLineChartBasis.lean:120-129` / `GSTBlockPairLetter.lean:121-130`
/ `GSTWeightZeroFoldSupply.lean` §0) -/

/-- The Module-structure bridge: the analytification's degree-n rational
singular cohomology's Module structure, provided locally at high priority
through the raw-space family (the two families are definitionally identical,
`GSTSingularCohomologyMaps.singularCohomologyOf_eq`, :79-81). -/
local instance (priority := high) instGL2Module
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

/-- The AddCommGroup-structure bridge, same discipline. -/
local instance (priority := high) instGL2AddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

/-! ## §1 The unification ledger — the three GL-2 spellings are ONE gate -/

/-- **THE LINE-SPELLING BRIDGE.**  W1-E's packaged instrument
`ShiftLetterSupply` (GSTLineOneFoldSupply.lean:116-122) and W6-G's
datum-level gate `DatumShiftLetterSupply` (GSTGraphLetterLiaisonModelWorlds.lean:460-463)
are the SAME predicate at the weight-one line chart: both unfold to
`∀ j : Fin (M-1), ∃ R, ∃ hR, R.hodgeOperator hR = shiftLetter (lineOneBasis M ω hω) j`.
The bridge is definitional. -/
theorem lineOne_shiftLetterSupply_iff (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    GSTLineOneFoldSupply.ShiftLetterSupply M ω hω ↔
      DatumShiftLetterSupply (finiteLineWorld M) (lineDatum M ω) 1 (M - 1)
        (lineOneBasis M ω hω) :=
  Iff.rfl

/-- **THE RECORD-SPELLING BRIDGE.**  W2-D's record-level gate
`CanonicalShiftLetterSupply` (GSTCanonicalGraphLetterSupply.lean:458-464)
and the datum-level gate at the record's own datum are the SAME predicate —
definitional.  Consumers holding a datum-level instance at the record's
datum hand it to W2-D's battery through this bridge. -/
theorem canonicalShiftLetterSupply_iff_datum (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    CanonicalShiftLetterSupply inp V p n b ↔
      DatumShiftLetterSupply V (canonicalGenuineFamilyOf inp V) p n b :=
  Iff.rfl

/-- **THE MATRIX-UNIT RECORD-SPELLING BRIDGE.**  The same bridge for the S-2
face: W2-D's `CanonicalMatrixUnitLetterSupply`
(GSTCanonicalGraphLetterSupply.lean:566-573) IS the datum-level gate
`DatumMatrixUnitLetterSupply` (§4 below) at the record's own datum. -/
theorem canonical_matrixUnitLetterSupply_iff_datum (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    CanonicalMatrixUnitLetterSupply inp V p n b ↔
      DatumMatrixUnitLetterSupply V (canonicalGenuineFamilyOf inp V) p n b :=
  Iff.rfl

/-! ## §2 The line world's weight-0 chart — the UNCONDITIONAL instance (rank ≥ 2 at M ≥ 2) -/

/-- **GL-2 AT THE LINE WORLD'S WEIGHT-0 CHART — UNCONDITIONAL.**  Every
shift letter `E_{j+1,j}` of the weight-0 component-class basis is the Hodge
operator of a Hodge-compatible realized closed correspondence of the chart:
the LANDED weight-0 block-pair letters at the R4-pinned legs
(`lineZeroPairLetter`, GSTWeightZeroFoldSupply.lean:506, the operator
equation :618-658), one application per `j`.  This is the named-instance
packaging of W6-B's letters — the gate W2-D froze, discharged at a model
world's chart by constructed letters with PROVEN operator equations.  The
spanning content is `M ≥ 2` (rank ≥ 2); at `M = 1` the row is the vacuity
receipt below. -/
theorem lineZero_shiftLetterSupply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    DatumShiftLetterSupply (finiteLineWorld M) (lineDatum M ω) 0 (M - 1)
      (lineZeroBasis M ω) :=
  fun j => ⟨lineZeroPairLetter M ω (lineShiftRead M j) (lineShiftWrite M j),
    lineZeroPairLetter_hodgeCompatible M ω (lineShiftRead M j) (lineShiftWrite M j),
    lineZeroPairLetter_hodgeOperator_eq M ω j (lineShiftRead M j) (lineShiftWrite M j)
      rfl rfl⟩

/-- **THE FOLD ROW THROUGH THE NAMED GATE** — the packaging receipt: the
weight-0 fold-supply membership (W6-B's `lineZero_fold_supply` conclusion,
GSTWeightZeroFoldSupply.lean:675-681) re-derived through the GL-2 gate +
W6-G's span triangle (`fold_mem_span_of_shiftLetterSupply`,
GSTGraphLetterLiaisonModelWorlds.lean:483-491).  Two independent routes, one
membership. -/
theorem lineZero_fold_supply_of_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_shiftLetterSupply (finiteLineWorld M) (lineDatum M ω) 0 (M - 1)
    (lineZeroBasis M ω) (lineZero_shiftLetterSupply M ω)

/-- **THE RANK-2 SOURCE-BIRTH RECEIPT (weight 0).**  At `M ≥ 2` the chart's
fiber has rank ≥ 2, the letter index type `Fin (M-1)` is inhabited, and the
gate carries a GENUINE letter: the first shift letter is the Hodge operator
of a Hodge-compatible realized closed correspondence.  This is the
non-vacuity receipt behind GL-2's HC-grade tag ("the live rank ≥ 2 source
birth"). -/
theorem lineZero_shiftLetter_exists (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ∃ R : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 0,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR = GSTFiniteLineShiftSupply.shiftLetter (lineZeroBasis M ω)
          ⟨0, by omega⟩ :=
  (lineZero_shiftLetterSupply M ω) ⟨0, by omega⟩

/-- **THE `M = 1` VACUITY BOUNDARY (weight 0).**  At the monogenic chart the
letter index type is `Fin 0`: the gate holds vacuously (the twin of
`shiftLetterSupply_M_one`, GSTLineOneFoldSupply.lean:128-130). -/
theorem lineZero_shiftLetterSupply_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    DatumShiftLetterSupply (finiteLineWorld 1) (lineDatum 1 ω) 0 (1 - 1)
      (lineZeroBasis 1 ω) := by
  intro j
  exact absurd j.2 (by omega)

/-! ## §3 The line world's weight-1 chart — the G5-1 interface (rank ≥ 2 at M ≥ 2) -/

/-- **GL-2 AT THE LINE WORLD'S WEIGHT-1 CHART FROM THE GAP-B GEOMETRY
FAMILY.**  The named datum-level gate at the campaign's flagship chart, from
the block-pair geometry family — the GAP-B interface VERBATIM
binder-for-binder as W2-B's `blockPairShiftLetterSupply`
(GSTBlockPairLetterOperator.lean:272-300) consumes it: per `j : Fin (M-1)`
the pair correspondence `K j`, the fiber section `s j`, and the four laws
at the pinned legs `(lineShiftRead M j, lineShiftWrite M j)`.  W2-B proved
the supply at the `ShiftLetterSupply` spelling; §1's bridge is
definitional, so the datum gate follows by the same term.  G5-1's
`GSTBlockPairLetterInstantiation` discharge of the geometry family
(`s`/`hfiber`/`hcoheight`/`hline` from GSTLineBlockEmbedding's fiber API +
GSTBlockPairNativeImage, with `hweight` from GAP-C) plugs in by ONE
application — the recorded assembly below. -/
theorem lineOne_shiftLetterSupply_of_geometry (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          {s j ξ} else ∅)
    (hcoheight : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K j).right (s j ξ)) = 1)
    (hweight : ∀ (j : Fin (M - 1)) (z : (K j).carrier),
      pointResidueWeight (K j).right z = 1)
    (hline : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K j).right (s j ξ), hcoheight j ξ⟩) =
        lineShiftWrite M j) :
    DatumShiftLetterSupply (finiteLineWorld M) (lineDatum M ω) 1 (M - 1)
      (lineOneBasis M ω hω) :=
  blockPairShiftLetterSupply M ω hω K s hfiber hcoheight hweight hline

/-- **THE G5-1 LANDING-SHAPE CAST.**  ANY supply at W1-E's packaged
`ShiftLetterSupply` spelling — direct block-pair letters, composed letters,
or whatever construction G5-1 lands — IS the named datum-level gate at the
weight-one line chart, by §1's definitional bridge.  One application,
construction-agnostic (the W1-E interface contract's ∃-packaged form). -/
theorem lineOne_shiftLetterSupply_of_letters (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hletters : GSTLineOneFoldSupply.ShiftLetterSupply M ω hω) :
    DatumShiftLetterSupply (finiteLineWorld M) (lineDatum M ω) 1 (M - 1)
      (lineOneBasis M ω hω) :=
  hletters

/-- **THE FOLD ROW THROUGH THE NAMED GATE (weight 1).**  The chart's `hT`
fold membership (the verbatim target of `lineOne_fold_supply`,
GSTFiniteLineCapacityChart.lean:374-381) from the GL-2 gate + the span
triangle: the packaging receipt over W2-B's direct `blockPairLetter_fold_supply`
(:308-337) and W6-G's graph-letter route (`lineDatum_fold_supply_one`,
GSTGraphLetterLiaisonModelWorlds.lean:670-685).  Three routes, one
membership; with G5-1's geometry family discharged, this row and the direct
route fire together. -/
theorem lineOne_fold_supply_of_geometry (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          {s j ξ} else ∅)
    (hcoheight : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K j).right (s j ξ)) = 1)
    (hweight : ∀ (j : Fin (M - 1)) (z : (K j).carrier),
      pointResidueWeight (K j).right z = 1)
    (hline : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K j).right (s j ξ), hcoheight j ξ⟩) =
        lineShiftWrite M j) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_shiftLetterSupply (finiteLineWorld M) (lineDatum M ω) 1 (M - 1)
    (lineOneBasis M ω hω)
    (lineOne_shiftLetterSupply_of_geometry M ω hω K s hfiber hcoheight hweight hline)

/-- **THE RANK-2 SOURCE-BIRTH RECEIPT (weight 1, the G5-1 interface).**  At
`M ≥ 2`, under the geometry family, the flagship chart's gate carries a
GENUINE letter: the first shift letter is a Hodge-compatible letter's Hodge
operator. -/
theorem lineOne_shiftLetter_exists_of_geometry (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          {s j ξ} else ∅)
    (hcoheight : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K j).right (s j ξ)) = 1)
    (hweight : ∀ (j : Fin (M - 1)) (z : (K j).carrier),
      pointResidueWeight (K j).right z = 1)
    (hline : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K j).right (s j ξ), hcoheight j ξ⟩) =
        lineShiftWrite M j) :
    ∃ R : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR = GSTFiniteLineShiftSupply.shiftLetter (lineOneBasis M ω hω)
          ⟨0, by omega⟩ :=
  (lineOne_shiftLetterSupply_of_geometry M ω hω K s hfiber hcoheight hweight hline)
    ⟨0, by omega⟩

/-- **THE `M = 1` VACUITY BOUNDARY (weight 1).**  The datum-spelling twin of
`shiftLetterSupply_M_one` (GSTLineOneFoldSupply.lean:128-130). -/
theorem lineOne_shiftLetterSupply_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    DatumShiftLetterSupply (finiteLineWorld 1) (lineDatum 1 ω) 1 (1 - 1)
      (lineOneBasis 1 ω hω) := by
  intro j
  exact absurd j.2 (by omega)

/-! ## §4 The finite-point world's weight-0 chart — the UNCONDITIONAL instance
and the S-2 spanning face (rank ≥ 2 at M ≥ 1) -/

/-- **THE POINT-PAIR LETTER'S HODGE OPERATOR IS THE CHART MATRIX UNIT — THE
OPERATOR IDENTIFICATION AT THE FINITE-POINT CHART.**  The landed point-pair
letter at the pair `(r, c)` realizes exactly the chart matrix unit
`E_{r,c} = chartMatrixUnit (corePointClassBasis …) r c` (read coordinate
`c`, write vector `r`): `Module.Basis.ext` on the point-class basis, the
assembly's own basis-value and operator-value receipts
(`corePointClassBasis_apply`, `corePointPairLetter_hodgeOp_val`, the
`hcl0`-melted `hbj` bridge — the assembly's `coreSuccessorFold_eq_letterSum`
idiom, GSTFinitePointCapacityAssembly.lean:462-468), and the matrix-unit
point-class laws (`matrixUnitOp_ptClass_eq`/`_eq_zero`,
GSTFinitePointShiftWord.lean:1127/:1096).  The letter's operator
(`matrixUnitOp`, defined through the H⁰ iso) and the chart matrix unit
(`chartMatrixUnit`, defined through the basis dual) are INDEPENDENT
constructions identified at the chart basis — the equation is proven, never
built in. -/
theorem corePointPairLetter_hodgeOperator_eq_chartMatrixUnit (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1))
    (r c : Fin (M + 1)) :
    (corePointPairLetter M hbig hcl hcl0 r c).hodgeOperator
        (corePointPairLetter_hodgeCompatible M hbig hcl hcl0 r c) =
      chartMatrixUnit (corePointClassBasis M hbig hcl) r c := by
  apply Module.Basis.ext (corePointClassBasis M hbig hcl)
  intro k
  have hbj : ∀ i : Fin (M + 1), (corePointClassBasis M hbig hcl i).1 =
      zeroCycleClass (M+1) (codimensionPointCycle (finitePointWorld (M+1)).X 0
        (finitePointPt (M+1) i)) := by
    intro i
    rw [corePointClassBasis_apply M hbig hcl hcl0]
    show hcl 0 (codimensionPointCycle (finitePointWorld (M+1)).X 0
      (finitePointPt (M+1) i)) = _
    rw [hcl0]
  rw [chartMatrixUnit_apply]
  by_cases hkc : k = c
  · rw [if_pos hkc]
    apply Subtype.ext
    -- W2-B's `show` idiom (GSTBlockPairLetterOperator.lean:637-638): the
    -- `hodgeOperator` application unfolds definitionally to the letter's
    -- `matrixUnitOp` field (delta + proj-iota, the rfl receipt
    -- `corePointPairLetter_hodgeOp_val`, GSTFinitePointCapacityAssembly.lean:413-424).
    show matrixUnitOp (M+1) r c (corePointClassBasis M hbig hcl k).1 = _
    rw [hbj k, matrixUnitOp_ptClass_eq (M+1) r c k hkc.symm, ← hbj r]
  · rw [if_neg hkc]
    apply Subtype.ext
    show matrixUnitOp (M+1) r c (corePointClassBasis M hbig hcl k).1 = _
    rw [hbj k,
      matrixUnitOp_ptClass_eq_zero (M+1) r c k (fun h => hkc h.symm),
      Submodule.coe_zero]

/-- **GL-2 AT THE FINITE-POINT WORLD'S WEIGHT-0 CHART — UNCONDITIONAL.**
Every shift letter `E_{j+1,j}` of the point-class basis is the Hodge
operator of a Hodge-compatible realized closed correspondence: the landed
point-pair letter at `(⟨j+1⟩, ⟨j⟩)`, by the operator identification above
and the unification receipt `shiftLetter_eq_chartMatrixUnit`
(GSTCanonicalGraphLetterSupply.lean:159-163, `rfl`).  The gate W2-D froze,
discharged at the corpus's FIRST non-monogenic live chart by constructed
letters.  Rank ≥ 2 at `M ≥ 1`; at `M = 0` the vacuity receipt of §5 covers
the `Fin 1` boundary. -/
theorem finitePoint_shiftLetterSupply (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    DatumShiftLetterSupply (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0 M
      (corePointClassBasis M hbig hcl) := by
  intro j
  have hu := corePointPairLetter_hodgeOperator_eq_chartMatrixUnit M hbig hcl hcl0
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  exact ⟨corePointPairLetter M hbig hcl hcl0
      ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
    corePointPairLetter_hodgeCompatible M hbig hcl hcl0
      ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩,
    hu.trans (shiftLetter_eq_chartMatrixUnit (corePointClassBasis M hbig hcl) j).symm⟩

/-- **THE FOLD ROW THROUGH THE NAMED GATE (finite-point).**  The packaging
receipt over the corpus's own `finite_chart_fold_supply`
(GSTFiniteWorldCapacityChart.lean:322-341): the same membership, now through
the GL-2 gate + the span triangle.  Two routes, one membership. -/
theorem finitePoint_fold_supply_of_supply (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    successorFold M (corePointClassBasis M hbig hcl)
        (corePointClassBasis M hbig hcl).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finitePointWorld (M+1))
            (fatDatum M hbig hcl) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_shiftLetterSupply (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0 M
    (corePointClassBasis M hbig hcl) (finitePoint_shiftLetterSupply M hbig hcl hcl0)

/-- **THE RANK-2 SOURCE-BIRTH RECEIPT (finite-point).**  At `M ≥ 1` the
chart's fiber has rank `M+1 ≥ 2` and the gate carries a GENUINE letter. -/
theorem finitePoint_shiftLetter_exists (M : ℕ) (hM : 0 < M)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    ∃ R : RealizedFiniteClosedCorrespondence (finitePointWorld (M+1))
        (fatDatum M hbig hcl) 0,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR = GSTFiniteLineShiftSupply.shiftLetter
          (corePointClassBasis M hbig hcl) ⟨0, hM⟩ :=
  (finitePoint_shiftLetterSupply M hbig hcl hcl0) ⟨0, hM⟩

/-- **THE DATUM-LEVEL MATRIX-UNIT GATE — S-2 AT A DATUM** (the twin of W2-D's
`CanonicalMatrixUnitLetterSupply`, GSTCanonicalGraphLetterSupply.lean:566-573,
at a datum): every chart matrix unit `E_{j,k}` of the chart basis is the
Hodge operator of a Hodge-compatible realized closed correspondence of the
datum.  This is the spanning premise the BBHS assembler consumes
(GSTHypothesisBBHSAssembler.lean:116-127). -/
def DatumMatrixUnitLetterSupply (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)) : Prop :=
  ∀ q : Fin (n + 1) × Fin (n + 1),
    ∃ R : RealizedFiniteClosedCorrespondence V D p,
    ∃ hR : R.HodgeCompatible,
      R.hodgeOperator hR = chartMatrixUnit b q.1 q.2

/-- **THE S-2 SPANNING FACE AT A DATUM.**  Matrix-unit letter supply ⇒ the
supply span is the FULL endomorphism algebra: every endomorphism is the
double sum of chart matrix units (`end_eq_sum_chartMatrixUnits`,
GSTCanonicalGraphLetterSupply.lean:202-225), each a supplied letter's
operator.  The datum-level twin of W2-D's
`canonical_supplySpan_eq_top_of_matrixUnitLetters` (:580-593), same proof. -/
theorem datum_supplySpan_eq_top_of_matrixUnitLetters
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V)
    (p n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (hunits : DatumMatrixUnitLetterSupply V D p n b) :
    SupplySpan V D p = ⊤ := by
  apply top_unique
  intro T _
  rw [end_eq_sum_chartMatrixUnits b T]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨R, hR, hRop⟩ := hunits (j, k)
  rw [← hRop]
  exact Submodule.subset_span (Set.mem_range_self ⟨R, hR⟩)

/-- **THE MATRIX-UNIT SUPPLY AT THE FINITE-POINT CHART — UNCONDITIONAL.**
The landed point-pair letters realize EVERY chart matrix unit `E_{j,k}` at
the point-class basis (the operator identification at arbitrary `(r, c)`),
not only the lower shifts.  The full S-2 premise at the corpus's first
non-monogenic live chart. -/
theorem finitePoint_matrixUnitLetterSupply (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    DatumMatrixUnitLetterSupply (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0 M
      (corePointClassBasis M hbig hcl) := by
  intro q
  exact ⟨corePointPairLetter M hbig hcl hcl0 q.1 q.2,
    corePointPairLetter_hodgeCompatible M hbig hcl hcl0 q.1 q.2,
    corePointPairLetter_hodgeOperator_eq_chartMatrixUnit M hbig hcl hcl0 q.1 q.2⟩

/-- **THE S-2 SPANNING FACE AT THE FINITE-POINT WORLD'S CHART —
UNCONDITIONAL.**  The supply span of Hodge-compatible letters' operators at
the finite-point weight-0 chart is the FULL endomorphism algebra of the
fiber: the point-pair letters realize every matrix unit, and the matrix
units span everything.  This is the BBHS assembler's spanning premise at a
model world's chart, by constructed letters. -/
theorem finitePoint_supplySpan_eq_top (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    SupplySpan (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0 = ⊤ :=
  datum_supplySpan_eq_top_of_matrixUnitLetters (finitePointWorld (M+1))
    (fatDatum M hbig hcl) 0 M (corePointClassBasis M hbig hcl)
    (finitePoint_matrixUnitLetterSupply M hbig hcl hcl0)

/-! ## §5 The word-route instance — the G5-6 interface (`PairwiseCompositeRealized`) -/

/-- **GL-2 FROM THE COMPOSITE-WORD ROUTE — THE G5-6 INTERFACE.**  Under the
corpus's named S1 input `PairwiseCompositeRealized`
(GSTCorrespondenceComp.lean:284-287 — G5-6's deliverable at the model
worlds), every finite WORD of Hodge-compatible letters whose composite
operator IS a shift letter supplies that shift letter as a SINGLE
Hodge-compatible letter: W2-D's `supplySpan_of_compositeWord`
(GSTCanonicalGraphLetterSupply.lean:678-699) collapses the word to one
letter, the operator hypothesis pins it to the shift letter.  The word-route
conversion of G5-6 plugs in by ONE application: any word family realizing
the shift operators yields the named GL-2 instance. -/
theorem datumShiftLetterSupply_of_compositeWord
    {V : SmoothProjectiveComplexScheme} {D : HodgeBigradedBettiData V}
    {p n : Nat} {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (hpair : PairwiseCompositeRealized V D p)
    (W : Fin n → List
      {r : RealizedFiniteClosedCorrespondence V D p // r.HodgeCompatible})
    (hop : ∀ j : Fin n,
      ((W j).map (fun r => r.1.hodgeOperator r.2)).foldr
          (fun L acc => L.comp acc) LinearMap.id
        = GSTFiniteLineShiftSupply.shiftLetter b j) :
    DatumShiftLetterSupply V D p n b := by
  intro j
  obtain ⟨R, hR, hRop⟩ := supplySpan_of_compositeWord hpair (W j)
  exact ⟨R, hR, hRop.trans (hop j)⟩

/-- **THE WORD-ROUTE INSTANCE AT THE LINE WORLD'S WEIGHT-1 CHART.**  The
G5-6 seam at the flagship chart: `PairwiseCompositeRealized` at
`(finiteLineWorld M, lineDatum M ω, 1)` (the named input G5-6 lands at the
model worlds) + word families realizing the shift operators ⇒ the named
GL-2 gate, by the composite-word collapse.  This is the composed-letter
alternative to §3's direct block-pair route — whichever letter family a
consumer constructs (direct pairs, composites, mixed), the named instance
fires. -/
theorem lineOne_shiftLetterSupply_of_wordRoute (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1)
    (W : Fin (M - 1) → List
      {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
          (lineDatum M ω) 1 // r.HodgeCompatible})
    (hop : ∀ j : Fin (M - 1),
      ((W j).map (fun r => r.1.hodgeOperator r.2)).foldr
          (fun L acc => L.comp acc) LinearMap.id
        = GSTFiniteLineShiftSupply.shiftLetter (lineOneBasis M ω hω) j) :
    DatumShiftLetterSupply (finiteLineWorld M) (lineDatum M ω) 1 (M - 1)
      (lineOneBasis M ω hω) :=
  datumShiftLetterSupply_of_compositeWord hpair W hop

/-- **THE RANK-1 VACUITY ROW AT EVERY DATUM.**  At a one-dimensional chart
the letter index type is `Fin 0`: the gate holds vacuously (the datum twin
of `canonicalGraphShiftLetterSupply_zero`, GSTCanonicalGraphLetterSupply.lean:556-562).
This is the boundary receipt for every rank-1 chart — in particular every
ℙⁿ weight, whose fibers are one-dimensional, and the `M = 0`/`M = 1`
boundaries of the model worlds' charts. -/
theorem datumShiftLetterSupply_zero {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (b : Module.Basis (Fin (0 + 1)) ℚ (ClassicalHodgeFiber V D p)) :
    DatumShiftLetterSupply V D p 0 b := by
  intro j
  exact absurd j.2 (by omega)

/-! ## §6 The canonical record — the seam carried, never hidden -/

/-- **THE C-2(iii) CONJUNCT FROM THE DATUM GATE AT THE RECORD'S OWN DATUM.**
W2-D's `canonical_fold_supply_of_shiftLetterSupply`
(GSTCanonicalGraphLetterSupply.lean:473-494) consumes the datum-level gate
at the record's datum (§1's bridge is definitional): the successor fold of
the record's chart basis lies in the weapon's exact supply span. -/
theorem canonical_fold_supply_of_datumShiftLetterSupply (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (h : DatumShiftLetterSupply V (canonicalGenuineFamilyOf inp V) p n b) :
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  canonical_fold_supply_of_shiftLetterSupply inp V p n b h

/-- The same conjunct in the corpus's named-span spelling. -/
theorem canonical_fold_mem_supplySpan_of_datumShiftLetterSupply
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (h : DatumShiftLetterSupply V (canonicalGenuineFamilyOf inp V) p n b) :
    successorFold n b b.coord ∈ SupplySpan V (canonicalGenuineFamilyOf inp V) p :=
  canonical_fold_mem_supplySpan_of_shiftLetterSupply inp V p n b h

/-- **THE S-2 SPANNING FACE FROM THE DATUM GATE AT THE RECORD'S OWN DATUM.**
W2-D's `canonical_supplySpan_eq_top_of_matrixUnitLetters` (:580-593)
consumes the datum-level matrix-unit gate: the record's supply span is the
full endomorphism algebra. -/
theorem canonical_supplySpan_eq_top_of_datumMatrixUnitLetters
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (h : DatumMatrixUnitLetterSupply V (canonicalGenuineFamilyOf inp V) p n b) :
    SupplySpan V (canonicalGenuineFamilyOf inp V) p = ⊤ :=
  canonical_supplySpan_eq_top_of_matrixUnitLetters inp V p n b h

/-- **THE CHART ASSEMBLY FROM THE DATUM GATE AT THE RECORD'S OWN DATUM.**
W2-D's `canonical_liveCapacityChart_of_shiftLetterSupply` (:610-623) consumes
the datum-level gate: rows (i) the return law and (ii) the capacity count as
premises, row (iii) the supply from the gate. -/
theorem canonical_liveCapacityChart_of_datumShiftLetterSupply
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (h : DatumShiftLetterSupply V (canonicalGenuineFamilyOf inp V) p n b)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hdesc : ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p)
    (hcap : 3 ^ n < Nat.card
      (GSTCardinalTernaryCapacity.recurrentLabels J.negligible b U)) :
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p :=
  canonical_liveCapacityChart_of_shiftLetterSupply inp V p n b S J U hdesc hcap h

/-- **THE DATUM-EQUALITY TRANSPORT (the `LiveCapacityChart` row).**  If the
record's datum at `V` IS the datum `D` (the wave-11 field equations
composed into a datum equality by `canonicalGenuineFamilyOf_eq_of_fields`,
GSTGraphLetterLiaisonModelWorlds.lean:846-866), the datum-level GL-2
instance at `D`'s chart — with rows (i)/(ii) at `D`'s spelling — assembles
the record's `LiveCapacityChart` at `V`.  The conclusion binds no basis at
the top level (the chart carries its basis inside), so the transport is a
`subst` — the exact seam discipline of
`canonicalGraphLetterHodgeLiaisonAt_of_datum_eq` (:787-792).  The
identification premises are M1 instances, carried openly, never hidden. -/
theorem canonical_liveCapacityChart_of_fieldIdentification
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (hA : inp.analytification V = D.analytification)
    (hbig : ∀ q : Nat, inp.hodgeBigrading V q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA q)
    (hcl : ∀ q : Nat, inp.cycleClass V q =
      GSTCanonicalOrbitLaws.cycleClassAlong D hA q)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (hletters : DatumShiftLetterSupply V D p n b)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V D p))
    (hdesc : ∀ x : ClassicalHodgeFiber V D p,
      ¬ J.negligible {s | x ∈ U s} → x ∈ AlgebraicHodgeSubspace V D p)
    (hcap : 3 ^ n < Nat.card
      (GSTCardinalTernaryCapacity.recurrentLabels J.negligible b U)) :
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p := by
  have hD : canonicalGenuineFamilyOf inp V = D :=
    canonicalGenuineFamilyOf_eq_of_fields inp V D hA hbig hcl
  subst hD
  exact canonical_liveCapacityChart_of_shiftLetterSupply inp V p n b S J U
    hdesc hcap hletters

/-- **THE DATUM-EQUALITY TRANSPORT (the S-2 spanning row).**  The
conclusion binds no basis (the span is the datum's), so the same `subst`
transports the datum-level matrix-unit supply into the record's S-2
spanning face: the record's supply span at `V` is the full endomorphism
algebra. -/
theorem canonical_supplySpan_eq_top_of_fieldIdentification
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (hA : inp.analytification V = D.analytification)
    (hbig : ∀ q : Nat, inp.hodgeBigrading V q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong D hA q)
    (hcl : ∀ q : Nat, inp.cycleClass V q =
      GSTCanonicalOrbitLaws.cycleClassAlong D hA q)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (hunits : DatumMatrixUnitLetterSupply V D p n b) :
    SupplySpan V (canonicalGenuineFamilyOf inp V) p = ⊤ := by
  have hD : canonicalGenuineFamilyOf inp V = D :=
    canonicalGenuineFamilyOf_eq_of_fields inp V D hA hbig hcl
  subst hD
  exact datum_supplySpan_eq_top_of_matrixUnitLetters V
    (canonicalGenuineFamilyOf inp V) p n b hunits

/-- **THE CANONICAL ROW AT THE LINE WORLD'S WEIGHT-0 CHART — THE LANDED
LETTERS THROUGH THE SEAM.**  Under the three wave-11 field equations at the
line world (`hA`/`hbig`/`hcl` — the exact premises of
`canonical_orbitLaw_of_identification`, GSTCanonicalOrbitLaws.lean:196-203),
the record's `LiveCapacityChart` at the line world's weight 0 assembles from
§2's UNCONDITIONAL datum instance and the transported rows (i)/(ii).  The
seam is carried openly; the letters are constructed at the datum. -/
theorem canonical_lineZero_liveCapacityChart (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M) = (lineDatum M ω).analytification)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (lineDatum M ω) hA q)
    (hcl : ∀ q : ℕ, inp.cycleClass (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.cycleClassAlong (lineDatum M ω) hA q)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0))
    (hdesc : ∀ x : ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 0)
    (hcap : 3 ^ (M - 1) < Nat.card
      (GSTCardinalTernaryCapacity.recurrentLabels J.negligible
        (lineZeroBasis M ω) U)) :
    LiveCapacityChart (finiteLineWorld M)
      (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 0 :=
  canonical_liveCapacityChart_of_fieldIdentification inp (finiteLineWorld M)
    (lineDatum M ω) 0 (M - 1) hA hbig hcl (lineZeroBasis M ω)
    (lineZero_shiftLetterSupply M ω) S J U hdesc hcap

/-- **THE CANONICAL ROW AT THE LINE WORLD'S WEIGHT-1 CHART — THE G5-1
INTERFACE THROUGH THE SEAM.**  The same transport at the flagship chart:
under the three field equations and the GAP-B geometry family, the record's
`LiveCapacityChart` at the line world's weight 1 assembles from §3's gate
instance.  With G5-1's discharge of the geometry family, this row fires
unconditionally at its (i)/(ii) premises.  AUDIT-W1G R2, carried openly:
`hbig` at `q = 1` is the weight-1 Hodge statement of the canonical datum at
this world — a TRANSPORT of the datum-level row, not a Hodge-content win
at the record. -/
theorem canonical_lineOne_liveCapacityChart_of_geometry (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hA : inp.analytification (finiteLineWorld M) = (lineDatum M ω).analytification)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (lineDatum M ω) hA q)
    (hcl : ∀ q : ℕ, inp.cycleClass (finiteLineWorld M) q =
      GSTCanonicalOrbitLaws.cycleClassAlong (lineDatum M ω) hA q)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          {s j ξ} else ∅)
    (hcoheight : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K j).right (s j ξ)) = 1)
    (hweight : ∀ (j : Fin (M - 1)) (z : (K j).carrier),
      pointResidueWeight (K j).right z = 1)
    (hline : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K j).right (s j ξ), hcoheight j ξ⟩) =
        lineShiftWrite M j)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))
    (hdesc : ∀ x : ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 1)
    (hcap : 3 ^ (M - 1) < Nat.card
      (GSTCardinalTernaryCapacity.recurrentLabels J.negligible
        (lineOneBasis M ω hω) U)) :
    LiveCapacityChart (finiteLineWorld M)
      (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 1 :=
  canonical_liveCapacityChart_of_fieldIdentification inp (finiteLineWorld M)
    (lineDatum M ω) 1 (M - 1) hA hbig hcl (lineOneBasis M ω hω)
    (lineOne_shiftLetterSupply_of_geometry M ω hω K s hfiber hcoheight hweight hline)
    S J U hdesc hcap

/-- **THE CANONICAL ROW AT THE FINITE-POINT WORLD'S WEIGHT-0 CHART — THE
LANDED LETTERS THROUGH THE SEAM.**  The record's `LiveCapacityChart` at the
finite-point world assembles from §4's UNCONDITIONAL datum instance: the
point-pair letters through the identification seam. -/
theorem canonical_finitePoint_liveCapacityChart (M : ℕ)
    (inp : ClassicalG0Inputs)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1))
    (hA : inp.analytification (finitePointWorld (M+1)) =
      (fatDatum M hbig hcl).analytification)
    (hbigI : ∀ q : Nat, inp.hodgeBigrading (finitePointWorld (M+1)) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (fatDatum M hbig hcl) hA q)
    (hclI : ∀ q : Nat, inp.cycleClass (finitePointWorld (M+1)) q =
      GSTCanonicalOrbitLaws.cycleClassAlong (fatDatum M hbig hcl) hA q)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ
      (ClassicalHodgeFiber (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0))
    (hdesc : ∀ x : ClassicalHodgeFiber (finitePointWorld (M+1))
        (fatDatum M hbig hcl) 0,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0)
    (hcap : 3 ^ M < Nat.card
      (GSTCardinalTernaryCapacity.recurrentLabels J.negligible
        (corePointClassBasis M hbig hcl) U)) :
    LiveCapacityChart (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) 0 :=
  canonical_liveCapacityChart_of_fieldIdentification inp (finitePointWorld (M+1))
    (fatDatum M hbig hcl) 0 M hA hbigI hclI (corePointClassBasis M hbig hcl)
    (finitePoint_shiftLetterSupply M hbig hcl hcl0) S J U hdesc hcap

/-- **THE CANONICAL S-2 ROW AT THE FINITE-POINT WORLD — `SupplySpan = ⊤` AT
THE RECORD.**  Under the field equations at the finite-point world, the
record's supply span at weight 0 is the FULL endomorphism algebra: §4's
unconditional matrix-unit supply through the seam.  The BBHS assembler's
spanning premise at the record, at a model world, by constructed letters. -/
theorem canonical_finitePoint_supplySpan_eq_top (M : ℕ)
    (inp : ClassicalG0Inputs)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1))
    (hA : inp.analytification (finitePointWorld (M+1)) =
      (fatDatum M hbig hcl).analytification)
    (hbigI : ∀ q : Nat, inp.hodgeBigrading (finitePointWorld (M+1)) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong (fatDatum M hbig hcl) hA q)
    (hclI : ∀ q : Nat, inp.cycleClass (finitePointWorld (M+1)) q =
      GSTCanonicalOrbitLaws.cycleClassAlong (fatDatum M hbig hcl) hA q) :
    SupplySpan (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) 0 = ⊤ :=
  canonical_supplySpan_eq_top_of_fieldIdentification inp (finitePointWorld (M+1))
    (fatDatum M hbig hcl) 0 M hA hbigI hclI (corePointClassBasis M hbig hcl)
    (finitePoint_matrixUnitLetterSupply M hbig hcl hcl0)

/-! ## §7 Receipts (the audit law: `#check` + `#print axioms` on every new declaration) -/

#check @GSTGL2Instances.lineOne_shiftLetterSupply_iff
#check @GSTGL2Instances.canonicalShiftLetterSupply_iff_datum
#check @GSTGL2Instances.canonical_matrixUnitLetterSupply_iff_datum
#check @GSTGL2Instances.lineZero_shiftLetterSupply
#check @GSTGL2Instances.lineZero_fold_supply_of_supply
#check @GSTGL2Instances.lineZero_shiftLetter_exists
#check @GSTGL2Instances.lineZero_shiftLetterSupply_M_one
#check @GSTGL2Instances.lineOne_shiftLetterSupply_of_geometry
#check @GSTGL2Instances.lineOne_shiftLetterSupply_of_letters
#check @GSTGL2Instances.lineOne_fold_supply_of_geometry
#check @GSTGL2Instances.lineOne_shiftLetter_exists_of_geometry
#check @GSTGL2Instances.lineOne_shiftLetterSupply_M_one
#check @GSTGL2Instances.corePointPairLetter_hodgeOperator_eq_chartMatrixUnit
#check @GSTGL2Instances.finitePoint_shiftLetterSupply
#check @GSTGL2Instances.finitePoint_fold_supply_of_supply
#check @GSTGL2Instances.finitePoint_shiftLetter_exists
#check @GSTGL2Instances.DatumMatrixUnitLetterSupply
#check @GSTGL2Instances.datum_supplySpan_eq_top_of_matrixUnitLetters
#check @GSTGL2Instances.finitePoint_matrixUnitLetterSupply
#check @GSTGL2Instances.finitePoint_supplySpan_eq_top
#check @GSTGL2Instances.datumShiftLetterSupply_of_compositeWord
#check @GSTGL2Instances.lineOne_shiftLetterSupply_of_wordRoute
#check @GSTGL2Instances.datumShiftLetterSupply_zero
#check @GSTGL2Instances.canonical_fold_supply_of_datumShiftLetterSupply
#check @GSTGL2Instances.canonical_fold_mem_supplySpan_of_datumShiftLetterSupply
#check @GSTGL2Instances.canonical_supplySpan_eq_top_of_datumMatrixUnitLetters
#check @GSTGL2Instances.canonical_liveCapacityChart_of_datumShiftLetterSupply
#check @GSTGL2Instances.canonical_liveCapacityChart_of_fieldIdentification
#check @GSTGL2Instances.canonical_supplySpan_eq_top_of_fieldIdentification
#check @GSTGL2Instances.canonical_lineZero_liveCapacityChart
#check @GSTGL2Instances.canonical_lineOne_liveCapacityChart_of_geometry
#check @GSTGL2Instances.canonical_finitePoint_liveCapacityChart
#check @GSTGL2Instances.canonical_finitePoint_supplySpan_eq_top

#print axioms GSTGL2Instances.lineOne_shiftLetterSupply_iff
#print axioms GSTGL2Instances.canonicalShiftLetterSupply_iff_datum
#print axioms GSTGL2Instances.canonical_matrixUnitLetterSupply_iff_datum
#print axioms GSTGL2Instances.lineZero_shiftLetterSupply
#print axioms GSTGL2Instances.lineZero_fold_supply_of_supply
#print axioms GSTGL2Instances.lineZero_shiftLetter_exists
#print axioms GSTGL2Instances.lineZero_shiftLetterSupply_M_one
#print axioms GSTGL2Instances.lineOne_shiftLetterSupply_of_geometry
#print axioms GSTGL2Instances.lineOne_shiftLetterSupply_of_letters
#print axioms GSTGL2Instances.lineOne_fold_supply_of_geometry
#print axioms GSTGL2Instances.lineOne_shiftLetter_exists_of_geometry
#print axioms GSTGL2Instances.lineOne_shiftLetterSupply_M_one
#print axioms GSTGL2Instances.corePointPairLetter_hodgeOperator_eq_chartMatrixUnit
#print axioms GSTGL2Instances.finitePoint_shiftLetterSupply
#print axioms GSTGL2Instances.finitePoint_fold_supply_of_supply
#print axioms GSTGL2Instances.finitePoint_shiftLetter_exists
#print axioms GSTGL2Instances.datum_supplySpan_eq_top_of_matrixUnitLetters
#print axioms GSTGL2Instances.finitePoint_matrixUnitLetterSupply
#print axioms GSTGL2Instances.finitePoint_supplySpan_eq_top
#print axioms GSTGL2Instances.datumShiftLetterSupply_of_compositeWord
#print axioms GSTGL2Instances.lineOne_shiftLetterSupply_of_wordRoute
#print axioms GSTGL2Instances.datumShiftLetterSupply_zero
#print axioms GSTGL2Instances.canonical_fold_supply_of_datumShiftLetterSupply
#print axioms GSTGL2Instances.canonical_fold_mem_supplySpan_of_datumShiftLetterSupply
#print axioms GSTGL2Instances.canonical_supplySpan_eq_top_of_datumMatrixUnitLetters
#print axioms GSTGL2Instances.canonical_liveCapacityChart_of_datumShiftLetterSupply
#print axioms GSTGL2Instances.canonical_liveCapacityChart_of_fieldIdentification
#print axioms GSTGL2Instances.canonical_supplySpan_eq_top_of_fieldIdentification
#print axioms GSTGL2Instances.canonical_lineZero_liveCapacityChart
#print axioms GSTGL2Instances.canonical_lineOne_liveCapacityChart_of_geometry
#print axioms GSTGL2Instances.canonical_finitePoint_liveCapacityChart
#print axioms GSTGL2Instances.canonical_finitePoint_supplySpan_eq_top

end GSTGL2Instances

end -- noncomputable section

/-! ## STRIKE STATUS (G5-8)

LANDED HERE: the GL-2 named instances at every model world's rank ≥ 2 chart
in the corpus — the line world's weight-0 and weight-1 charts (rank `M`) and
the finite-point world's weight-0 chart (rank `M+1`) — the three-spelling
unification ledger (`ShiftLetterSupply` = `DatumShiftLetterSupply` =
`CanonicalShiftLetterSupply` at their charts), the G5-1 interface
(the GAP-B geometry family, verbatim, one application when the
instantiation lands), the G5-6 interface (the composite-word route under
`PairwiseCompositeRealized`, one application when the conversion lands),
the UNCONDITIONAL weight-0 instances from the landed letters, the NEW
operator identification at the finite-point chart (the point-pair letters
realize EVERY chart matrix unit), the datum-level S-2 gate
`DatumMatrixUnitLetterSupply` and the spanning face
`SupplySpan = ⊤` at the finite-point chart, and the canonical-record
battery: the gate bridges at the record's own datum, the C-2(iii)
conjunct/S-2/chart assemblies from the datum gates, the datum-equality
transports, and the per-world canonical rows at the line world (both
weights) and the finite-point world.

THE NAMED RESIDUALS (recorded for the supply ledger, G5-10):
* the twelve-point world's weight-0 chart: the matrix-unit letters EXIST
  (`pointPairLetter r c`, GSTTwelvePointFoldWord.lean:856) but the corpus
  carries no `Fin 12`-indexed chart basis at that fiber — the basis
  (the wave-13 `coreBasisRepr` bijectivity chunk at the twelve-point iso)
  is the named missing door; one construction away from the same
  unconditional instances as the finite-point world.
* the line weight-1 chart's UNCONDITIONAL instance: gated on the G5-1
  geometry-family discharge (the frozen interface above); the word-route
  alternative is gated on G5-6's `PairwiseCompositeRealized` at the chart.

Zero `sorry`, zero `admit`, zero new `axiom`, zero `native_decide`; the CI
lane owns the kernel check.  The module lands as a spine-lib ROOT; no lane
entry imports it. -/
