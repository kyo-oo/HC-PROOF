/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# G4-6 — THE M3 FRONTIER CELL MAP, UPDATED (the post-wave-25 open-cell registry)

The base registry (`GSTConstructibleHCRegistry`, landed `5afdba9`) drew the
M3 map as it stood after wave-23: rows 0-5 closed (unconditional at the
honest data of the empty charts, the finite-point, finite-line and
twelve-point worlds; gated at the ambient and quadric worlds; seam-carried
at the canonical record), everything else OPEN under one name,
`M3ChartHodgeFrontier inp`.  This module is the map REDRAWN after this
round's strikes — the wave-23/24 landings (`GSTModelWorldClosure` `5afdba9`,
`GSTQuadricOrbitLawResidue`/`GSTOffWorldWeightZero` `8bd54c9`,
`GSTWeightZeroFoldSupply`/`GSTQuadricTruncationZ` `7dc47c2`,
`GSTGraphLetterLiaisonModelWorlds` `522742c`) — with every cell-status
change the round bought, stated as theorems from the repo's own roots.

## THE DELTA (what this round changed, cell by cell)

| # | (world, weight) cell | status before | status after | receipt (this module) |
|---|---|---|---|---|
| A | ANY datum, any `V`, empty `ComplexPoint V` | CLOSED | CLOSED | row 0 (`emptyChart_hcCellClosed`) |
| B | the honest columns (finite-point, finite-line, twelve-point, all weights) | CLOSED | CLOSED | `GSTConstructibleHCRegistry.constructible_HC_coverage` |
| C | canonical record, weight `0`, connected-or-empty carrier | OPEN | **CLOSED under `hconn` + the augmentation pin** (both M1 leaves) | `canonical_weightZero_hcCellClosed_of_augmentation_pin` |
| D | canonical record, weight `0`, `projectiveWorld n` | OPEN | **CLOSED under `hA` + the pin** — `hconn` is CONSTRUCTED at ℙⁿ | `canonical_projective_weightZero_hcCellClosed_of_pin` |
| E | canonical record, positive weights, `finitePointWorld N` | seam-grade (`hA`/`hgenuine` at 0 only) | **CLOSED under `hA` ALONE** (the honest vanishing) | `canonical_finitePoint_positiveWeight_hcCellClosed` |
| F | canonical record, positive weights, `twelvePointWorld` | seam-grade | **CLOSED under `hA` ALONE** | `canonical_twelvePoint_positiveWeight_hcCellClosed` |
| G | canonical record, dead weights `p > n`, `projectiveWorld n` | GATED (`B` at the honest datum only) | **CLOSED under `hA` + `B`** | `canonical_projective_deadWeight_hcCellClosed` |
| H | quadric world, EVERY weight, at the truncation-Z residue datum | row-4 gated (Z slot open) | **GATED at `{G3, α β hαβ, G5, QL, QH}` — the Z slot DISCHARGED** (`quadricZFamily`, W6-H) | `quadricResidueDatum_truncationZ_hcCellClosed` |
| H' | quadric world, every weight, the middle-homology spelling | OPEN | **GATED at `{G3, QuadricMiddleHomology, G5, QL, QH}`** | `quadricResidueDatum_truncationZ_hcCellClosed_of_middleHomology` |
| I | the landed model-world family's off-world arm, weight `0`, nonempty carrier | believed open (R-OFF(0)) | **REFUTED — the cell is FALSE** (the zero class map) | `offWorldDatum_weightZero_refuted` |
| I' | the landed model-world family's off-world arm, positive weights | gated | **CLOSED (dead, the stash bigrading)** | `offWorldDatum_positiveWeight_hcCellClosed` |
| J | the AUGMENTED off-world arm (R-OFF(0) repaired, `8bd54c9`), weight `0` | nonexistent | **CLOSED under `hconn`** (the monogenic cell row) | `offWorldDatumAugmented_weightZero_hcCellClosed` |
| J' | the augmented off-world arm, positive weights | nonexistent | **CLOSED (dead)** | `offWorldDatumAugmented_positiveWeight_hcCellClosed` |
| K | ANY datum with zero weight-`0` class map, nonempty carrier, weight 0 | unmapped | **REFUTED** (the no-go engine) | `hcCellRefuted_of_zero_cycleClass` |

## THE OPEN CELLS AFTER THIS ROUND (the surviving faces, §4)

`m3ChartHodgeFrontier_iff_three_faces`: the frontier is EXACTLY the
conjunction of three faces, and this round CLOSED the first one under the
pin:

* **FACE 1 — the weight-`0` CONNECTED column: CLOSED UNDER THE PIN**
  (`m3WeightZeroConnectedFace_of_augmentation_pin`).  The pin is the record's
  G0-C weight-`0` leaf equation (`inp.cycleClass V 0 = arbitraryCycleClassZero V
  (inp.analytification V)`), the connectivity input is `hconn`; at ℙⁿ `hconn`
  is a construction (`ambientJoinPath`, face D above).
* **FACE 2 — the weight-`0` DISCONNECTED column (π₀ ≥ 2): OPEN.**  The
  augmentation COLLAPSES component classes (`augmentation_collapses_component_classes`),
  so face 1's route dies there; the honest input is the per-component seed
  family (component-separating weight-`0` class map + per-component letters —
  the π₀ ≥ 2 row named NOT-CLAIMED at `GSTWeightZeroUniversalDischarge.lean:28-32`,
  its operator face `HasVandermondeWeightZeroChart`,
  `GSTWeightZeroVandermondeDischarge.lean:241`).  Never discharged here.
* **FACE 3 — the POSITIVE-WEIGHT column at arbitrary `V`: OPEN.**  The live
  cells of the canonical record outside the constructible identifications
  (rows E-G close the constructible worlds' share; the rest is the M1 record
  debt G0-B/C/D at arbitrary `V` plus the fold supply, M4).

Nothing here consumes an unproved Hodge statement; nothing here discharges
face 2 or face 3; the refuted cells are refuted from four corpus receipts.
ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

import Mathlib
import GSTConstructibleHCRegistry
import GSTModelWorldClosure
import GSTOffWorldWeightZero
import GSTG0CArbitraryWorld
import GSTG0DebtPn
import GSTProjectiveAnalyticConnectedness
import GSTQuadricOrbitLawResidue
import GSTQuadricTruncationZ
import GSTFinitePointCohomology
import GSTTwelvePointCohomology
import GSTWeightZeroGateDischarge

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeExactClayStatement
open GSTStratificationGate
open GSTCanonicalGenuineFamily
open GSTSphereUnionComponents
open GSTSingularCohomologyMaps
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTProjectiveHodgeBigrading
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding
open GSTComponentCohomologyZero
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTProjectivePointsGate
open GSTConstructibleHCRegistry
open GSTModelWorldClosure
open GSTOffWorldWeightZero
open GSTG0CArbitraryWorld
open GSTG0DebtPn
open GSTProjectiveAnalyticConnectedness
open GSTQuadricOrbitLawResidue
open GSTQuadricTruncationZ
open GSTQuadricWorld
open GSTQuadricAnalytification
open GSTQuadricPointsGateDischarge
open GSTQuadricSeeds
open GSTQuadricFinalAssembly
open GSTQuadricMiddlePair
open GSTHodgeSingleHypothesisConditional
open GSTWeightZeroGateDischarge

namespace GSTM3CellMap

/-! ## §0 The cell statuses and the weight-`0` no-go engine -/

/-- **THE REFUTED STATUS.**  A cell `(V, H, p)` is REFUTED when its closure
is FALSE — a negative discharge, stronger than any open-cell bookkeeping:
the cell is not waiting for a construction, it is DEAD by a corpus receipt.
This round's map carries the first refuted rows (the zero-class weight-`0`
cells, §0); the base registry had none. -/
def HCCellRefuted (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) : Prop :=
  ¬ HCCellClosed V H p

/-- **THE WEIGHT-`0` NO-GO ENGINE.**  At weight `0` the rational Hodge fiber
is the WHOLE `H⁰` (`rationalHodgeSubspace_eq_top_of_degree_zero`, the
`spans`-forcing over `Fin (2·0+1)`), so chart-HC says every degree-`0` class
lies in the range of the weight-`0` class map.  If that map is ZERO, the
range is zero — and any nonzero `H⁰` class refutes the cell.  Law-synthesis:
the degree-zero fiber law (`GSTFinitePointHodgeData.lean:460`) × the range
of the zero map × the corpus's nonzero-class witness pattern
(`arbitraryFundamentalClass_ne_zero`, `GSTG0CArbitraryWorld.lean:219`). -/
theorem not_chartHodgeStatement_of_zero_cycleClass
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h0 : H.cycleClass 0 = 0)
    (a : RationalSingularCohomology H.analytification 0) (hane : a ≠ 0) :
    ¬ ChartHodgeStatement V H 0 := by
  intro hCH
  have hmem : a ∈ rationalHodgeSubspace (H.hodgeBigrading 0) := by
    rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero H]
    exact Submodule.mem_top
  obtain ⟨Z, hZ⟩ := LinearMap.mem_range.mp (hCH hmem)
  rw [h0] at hZ
  exact hane hZ.symm

/-- **ROW K.**  The refuted status from the zero class map: a datum whose
weight-`0` class map is zero, on a carrier with a nonzero degree-`0` class,
has a REFUTED weight-`0` cell — the cell form of the corpus's
`not_GSTHypothesis_of_zeroCycleClass_at_live_world`
(`GSTDegenerateFamilyRefutation.lean:240-259`). -/
theorem hcCellRefuted_of_zero_cycleClass
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h0 : H.cycleClass 0 = 0)
    (a : RationalSingularCohomology H.analytification 0) (hane : a ≠ 0) :
    HCCellRefuted V H 0 := by
  intro hcell
  exact not_chartHodgeStatement_of_zero_cycleClass h0 a hane
    ((hcCellClosed_iff_chartHodgeStatement V H 0).mp hcell)

/-- **ROW K AT THE RECORD.**  The M1 boundary in cell form: any input record
whose weight-`0` class map at `V` is the zero map — on a world whose record
analytification carries a nonzero degree-`0` class — has a REFUTED canonical
weight-`0` cell.  The record's weight-`0` leaf MUST be a nonzero-reading map
(the constructed augmentation `arbitraryCycleClassZero`, or a
component-separating map at disconnected carriers); the zero leaf is not
open, it is false. -/
theorem canonical_weightZero_refuted_of_zero_cycleClass
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (h0 : inp.cycleClass V 0 = 0)
    (a : RationalSingularCohomology (inp.analytification V) 0) (hane : a ≠ 0) :
    HCCellRefuted V (canonicalGenuineFamilyOf inp V) 0 := by
  intro hcell
  refine not_chartHodgeStatement_of_zero_cycleClass ?_ a hane
    ((hcCellClosed_iff_chartHodgeStatement V (canonicalGenuineFamilyOf inp V) 0).mp hcell)
  rw [canonicalGenuineFamilyOf_cycleClass]
  exact h0

/-- **ROW I.**  The landed model-world family's off-world arm REFUTED at
weight `0`: `offWorldDatum`'s class map is the zero map
(`GSTModelWorldClosure.lean:187-192`), and the honest unconditional
analytification carries the nonzero augmentation class at every nonempty
carrier — so the weight-`0` chart cell of the LANDED arm is FALSE, not open.
This is AUDIT-W4I §1.1's refutation, redrawn as a cell status. -/
theorem offWorldDatum_weightZero_refuted (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    HCCellRefuted V (offWorldDatum V) 0 := by
  intro hcell
  exact not_chartHodgeStatement_of_zero_cycleClass (rfl)
    (arbitraryFundamentalClass V (g0A_analytification_unconditional V))
    (arbitraryFundamentalClass_ne_zero V (g0A_analytification_unconditional V) hne)
    ((hcCellClosed_iff_chartHodgeStatement V (offWorldDatum V) 0).mp hcell)

/-- **ROW I'.**  The landed off-world arm's POSITIVE columns are CLOSED —
the stash bigrading's `(p,p)`-slot is `⊥` at every positive weight, a dead
stratum for free (`offWorldDatum_positiveWeight_dead`,
`GSTModelWorldClosure.lean:203-220`).  The landed off-world column is
therefore sharp: closed above weight `0`, REFUTED at weight `0`. -/
theorem offWorldDatum_positiveWeight_hcCellClosed (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (hp : 0 < p) :
    HCCellClosed V (offWorldDatum V) p :=
  hcCellClosed_of_dead (offWorldDatum_positiveWeight_dead V p hp)

/-! ## §1 THE WEIGHT-`0` CONNECTED COLUMN — this round's discharge -/

/-- **THE MONOGENIC WEIGHT-`0` CELL ROW.**  At any datum, on a
connected-or-empty run: if the carrier is nonempty and the fundamental
component cycle has a NONZERO weight-`0` class, every degree-`0` class is a
rational multiple of it (`h0_monogenic_of_nonzero`,
`GSTWeightZeroGateDischarge.lean:176-181`), hence a cycle class — the cell
CLOSES.  This is the cell-form twin of the corpus's orbit-law row
`weight_zero_cyclic_of_fundamental_generator`
(`GSTWeightZeroUniversalDischarge.lean:116`): the same monogenicity closes
the chart-HC statement that the orbit row closes the certificate. -/
theorem hcCellClosed_weightZero_of_connected_nonzero_seed
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (hconn : Subsingleton (ZerothHomotopy ↥H.analytification.space))
    (hne : Nonempty ↥H.analytification.space)
    (hκ0 : H.cycleClass 0 (codimensionZeroFundamentalCycle V) ≠ 0) :
    HCCellClosed V H 0 := by
  refine hcCellClosed_of_chartHodgeStatement ?_
  intro a ha
  obtain ⟨r, hr⟩ := h0_monogenic_of_nonzero H.analytification hconn hne _ hκ0 a
  refine LinearMap.mem_range.mpr ⟨r • codimensionZeroFundamentalCycle V, ?_⟩
  rw [map_smul]
  exact hr.symm

/-- **ROW C — THE RECORD'S WEIGHT-`0` CONNECTED COLUMN, CLOSED UNDER THE
PIN.**  For any input record whose weight-`0` leaf is the constructed
augmentation at `V` (the pin — the G0-C leaf equation,
`canonical_weight_zero_generator_of_connected_augmentation_pin`'s own
premise, `GSTG0CArbitraryWorld.lean:529-533`), the canonical cell
`(V, weight 0)` closes at every connected-or-empty carrier: connected
nonempty carriers through the monogenic row (the fundamental component
class is nonzero by `arbitraryFundamentalClass_ne_zero`), empty carriers
through the registry's row 0.  The two inputs are exactly the M1 leaves —
the pin (G0-C weight-`0`) and `hconn` (the connectedness front). -/
theorem canonical_weightZero_hcCellClosed_of_augmentation_pin
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton (ZerothHomotopy ↥(inp.analytification V).space))
    (hpin : inp.cycleClass V 0 =
      arbitraryCycleClassZero V (inp.analytification V)) :
    HCCellClosed V (canonicalGenuineFamilyOf inp V) 0 := by
  by_cases hne : Nonempty ↥(inp.analytification V).space
  · refine hcCellClosed_of_chartHodgeStatement ?_
    intro a ha
    have hκ0 : (canonicalGenuineFamilyOf inp V).cycleClass 0
        (codimensionZeroFundamentalCycle V) ≠ 0 := by
      show inp.cycleClass V 0 (codimensionZeroFundamentalCycle V) ≠ 0
      rw [hpin]
      exact arbitraryFundamentalClass_ne_zero V (inp.analytification V) hne
    obtain ⟨r, hr⟩ := h0_monogenic_of_nonzero
      (canonicalGenuineFamilyOf inp V).analytification hconn hne _ hκ0 a
    refine LinearMap.mem_range.mpr ⟨r • codimensionZeroFundamentalCycle V, ?_⟩
    rw [map_smul]
    exact hr.symm
  · haveI hempty : IsEmpty ↥(inp.analytification V).space :=
      ⟨fun x => hne ⟨x⟩⟩
    haveI hcp : IsEmpty (ComplexPoint V) :=
      ⟨fun x => isEmptyElim ((inp.analytification V).pointsEquiv x)⟩
    exact emptyChart_hcCellClosed hcp _ 0

/-- **ROW D — ℙⁿ, THE FIRST WORLD WHERE THE CONNECTEDNESS DEBT IS PAID.**
At the ambient projective worlds `hconn` is a CONSTRUCTION: the carrier is
path-joined (`ambientJoinPath`,
`GSTProjectiveAnalyticConnectedness.lean:456-470`), so the path-component
quotient is subsingleton (`subsingleton_zerothHomotopy_of_pathJoined`,
:485-487).  Under the analytification identification `hA` (the record's G0-A
row at this world) and the pin, the canonical weight-`0` cell at `projectiveWorld n`
closes with NO connectedness hypothesis left. -/
theorem canonical_projective_weightZero_hcCellClosed_of_pin (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hpin : inp.cycleClass (projectiveWorld n) 0 =
      arbitraryCycleClassZero (projectiveWorld n)
        (inp.analytification (projectiveWorld n))) :
    HCCellClosed (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0 :=
  canonical_weightZero_hcCellClosed_of_augmentation_pin inp (projectiveWorld n)
    (by
      rw [hA]
      exact subsingleton_zerothHomotopy_of_pathJoined (ambientJoinPath n)) hpin

/-- **ROW J — THE AUGMENTED OFF-WORLD WEIGHT-`0` CELL.**  The repaired
off-world arm (`offWorldDatumAugmented`, the R-OFF(0) re-landing at
`8bd54c9`) closes its weight-`0` cell at every connected-or-empty carrier:
the monogenic row at nonempty carriers (the augmentation IS the
`arbitraryZeroChartDatum` weight-`0` leaf, `rfl`), row 0 at empty ones. -/
theorem offWorldDatumAugmented_weightZero_hcCellClosed (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)) :
    HCCellClosed V (offWorldDatumAugmented V) 0 := by
  by_cases hne : Nonempty ↥(g0A_analytification_unconditional V).space
  · refine hcCellClosed_of_chartHodgeStatement ?_
    intro a ha
    have hκ0 : (offWorldDatumAugmented V).cycleClass 0
        (codimensionZeroFundamentalCycle V) ≠ 0 := by
      rw [offWorldDatumAugmented_cycleClass_zero]
      exact arbitraryFundamentalClass_ne_zero V (g0A_analytification_unconditional V) hne
    obtain ⟨r, hr⟩ := h0_monogenic_of_nonzero
      (offWorldDatumAugmented V).analytification hconn hne _ hκ0 a
    refine LinearMap.mem_range.mpr ⟨r • codimensionZeroFundamentalCycle V, ?_⟩
    rw [map_smul]
    exact hr.symm
  · haveI hempty : IsEmpty ↥(g0A_analytification_unconditional V).space :=
      ⟨fun x => hne ⟨x⟩⟩
    haveI hcp : IsEmpty (ComplexPoint V) :=
      ⟨fun x => isEmptyElim ((g0A_analytification_unconditional V).pointsEquiv x)⟩
    exact emptyChart_hcCellClosed hcp _ 0

/-- **ROW J'.**  The augmented off-world arm's positive columns are CLOSED —
the fibers agree with the landed arm's (the stash bigrading), so every
positive weight is a dead stratum (`offWorldDatumAugmented_positiveWeight_dead`,
`GSTOffWorldWeightZero.lean:410-427`). -/
theorem offWorldDatumAugmented_positiveWeight_hcCellClosed
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (hp : 0 < p) :
    HCCellClosed V (offWorldDatumAugmented V) p :=
  hcCellClosed_of_dead (offWorldDatumAugmented_positiveWeight_dead V p hp)

/-- **THE OFF-WORLD CELL SEAM (rows I/J in one line).**  At every connected
nonempty off-world: the LANDED arm's weight-`0` cell is FALSE while the
AUGMENTED arm's is CLOSED — the cell-form twin of the certificate seam
`offWorld_weightZero_seam` (`GSTOffWorldWeightZero.lean:513-521`).  The
amendment was not cosmetic: it flipped the weight-`0` off-world cell from
refuted to closed. -/
theorem offWorld_weightZero_cell_seam (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space))
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    HCCellRefuted V (offWorldDatum V) 0 ∧
      HCCellClosed V (offWorldDatumAugmented V) 0 :=
  ⟨offWorldDatum_weightZero_refuted V hne,
    offWorldDatumAugmented_weightZero_hcCellClosed V hconn⟩

/-! ## §2 THE CANONICAL COLUMNS AT THE CONSTRUCTIBLE WORLDS (`hA` rows) -/

/-- **ROW E — FINITE-POINT, POSITIVE WEIGHTS, THE `hA` ROW ALONE.**  Under
the analytification identification the record's degree-`2p` cohomology IS
the honest discrete one, which vanishes — so every positive-weight cell of
the record at `finitePointWorld N` closes through the registry's dead
column, with no `hgenuine`, no `hbig`, no `hcl`.  Together with the
registry's row 1'' (weight `0` under `hA`/`hgenuine`) this pins the record's
finite-point column to ONE seam premise at weight `0`. -/
theorem canonical_finitePoint_positiveWeight_hcCellClosed (N : ℕ) [NeZero N]
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld N)
      = GSTFinitePointAnalytification.finitePointAnalytification N)
    (p : ℕ) (hp : 0 < p) :
    HCCellClosed (finitePointWorld N)
      (canonicalGenuineFamilyOf inp (finitePointWorld N)) p :=
  m3Frontier_closed_of_dead_record inp (finitePointWorld N) p
    (by
      rw [hA]
      exact GSTFinitePointCohomology.finitePointCohomology_subsingleton N (2 * p) (by omega))

/-- **ROW F — TWELVE-POINT, POSITIVE WEIGHTS, the `hA` row alone.**  The
twelve-point twin of row E: the honest twelve-point cohomology vanishes in
every nonzero degree, so the record's positive-weight cells there close
under the analytification identification alone. -/
theorem canonical_twelvePoint_positiveWeight_hcCellClosed (inp : ClassicalG0Inputs)
    (hA : inp.analytification GSTTwelvePointWorldCarrier.twelvePointWorld
      = GSTTwelvePointAnalytification.twelvePointAnalytification)
    (p : ℕ) (hp : 0 < p) :
    HCCellClosed GSTTwelvePointWorldCarrier.twelvePointWorld
      (canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld) p :=
  m3Frontier_closed_of_dead_record inp GSTTwelvePointWorldCarrier.twelvePointWorld p
    (by
      rw [hA]
      exact GSTTwelvePointCohomology.twelvePointCohomology_subsingleton (2 * p) (by omega))

/-- **ROW G — ℙⁿ, DEAD WEIGHTS, `hA` + the ambient cohomology gate.**  Above
the cutoff the ambient vanishing gate (`AmbientProjectiveCohomologyData.vanishing`,
`GSTG0DebtPn.lean:170-172`) makes the record's degree-`2p` cohomology
subsingleton under `hA`, closing every dead-weight cell of the record at
`projectiveWorld n`.  The live weights stay with the registry's row 3'
(`canonical_projective_hcCellClosed_of_rank_one`); with rows D and G the
record's ℙⁿ column is now: weight `0` under `hA`+pin, dead weights under
`hA`+`B`, live weights under `hbg`/`hne`/`hrank`. -/
theorem canonical_projective_deadWeight_hcCellClosed
    (B : GSTG0DebtPn.AmbientProjectiveCohomologyData)
    (n p : Nat) (hp : n < p) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n) :
    HCCellClosed (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p :=
  m3Frontier_closed_of_dead_record inp (projectiveWorld n) p
    (by
      rw [hA]
      exact B.vanishing n p hp)

/-! ## §3 THE QUADRIC ROW'S UPDATE — the truncation-Z residue column -/

/-- **ROW H — THE Z SLOT KILLED.**  At the truncation-Z residue datum
(`quadricResidueDatum_truncationZ`, W6-H's construction at `7dc47c2`),
EVERY weight's cell closes under the surviving interface `{G3, α β hαβ, G5,
QL, QH}`: the orbit law fires (`quadricResidueDatum_truncationZ_orbitLaw`,
the W4-C theorem re-fired at the manufactured `Z`/`hZne`), the orbit law
gives the elementwise conjecture (`exactHodge_of_one_GST_fold_orbit`), and
the registry's transport closes the cell.  The registry's row-4 `Z`/`hZne`
gate is DISCHARGED into the two lattice gates — the quadric column's
interface shrank this round from `{G3, α β hαβ, G5, Z, hZne}` to
`{G3, α β hαβ, G5, QL, QH}`. -/
theorem quadricResidueDatum_truncationZ_hcCellClosed (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m) (QH : QuadricLinearLatticeCorrected m)
    (p : Nat) :
    HCCellClosed (quadricWorld m)
      (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) p :=
  hcCellClosed_of_everyHodgeClass
    (quadricResidueDatum_truncationZ_everyHodge m G3 α β hαβ G5 QL QH).1 p

/-- **ROW H' — THE MIDDLE-HOMOLOGY SPELLING.**  The middle pair is PRODUCED
by the ML-3 gate bridge (`quadricMiddlePair_gate`,
`GSTQuadricMiddlePairPart2.lean:341`), so the quadric residue column closes
at the spelling `{G3, QuadricMiddleHomology, G5, QL, QH}` — the map's honest
ledger of the quadric front's four surviving gates (G3, the middle homology,
the ruling lattice, the two truncation lattices), everything else
manufactured. -/
theorem quadricResidueDatum_truncationZ_hcCellClosed_of_middleHomology
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m) (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m) (QH : QuadricLinearLatticeCorrected m) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        ∀ p : Nat, HCCellClosed (quadricWorld m)
          (quadricResidueDatum m G3 α β G5
            (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH)) p := by
  obtain ⟨α, β, hαβ, hlaw⟩ :=
    quadricResidueDatum_truncationZ_orbitLaw_of_middleHomology m G3 hM G5 QL QH
  exact ⟨α, β, hαβ, fun p => hcCellClosed_of_everyHodgeClass
    (exactHodge_of_one_GST_fold_orbit hlaw) p⟩

/-! ## §4 THE UPDATED FRONTIER — the three-face decomposition -/

/-- **FACE 1 — the weight-`0` CONNECTED column of the record** (named, never
discharged here): the canonical cells `(V, 0)` at the connected-or-empty
carriers.  CLOSED UNDER THE PIN this round (§1). -/
def M3WeightZeroConnectedFace (inp : ClassicalG0Inputs) : Prop :=
  ∀ V : SmoothProjectiveComplexScheme,
    Subsingleton (ZerothHomotopy ↥(inp.analytification V).space) →
      HCCellClosed V (canonicalGenuineFamilyOf inp V) 0

/-- **FACE 2 — the weight-`0` DISCONNECTED column (π₀ ≥ 2): OPEN.**  The
canonical cells `(V, 0)` at the disconnected carriers.  The augmentation
pin COLLAPSES component classes there
(`augmentation_collapses_component_classes`, `GSTG0CArbitraryWorld.lean:327`),
so face 1's route is dead here by corpus receipt; the honest inputs are the
component-separating weight-`0` leaf and the per-component seeds/letters
(the π₀ ≥ 2 row named NOT-CLAIMED at `GSTWeightZeroUniversalDischarge.lean:28-32`;
its operator face `HasVandermondeWeightZeroChart`,
`GSTWeightZeroVandermondeDischarge.lean:241`).  A NAME, not a claim. -/
def M3WeightZeroDisconnectedFace (inp : ClassicalG0Inputs) : Prop :=
  ∀ V : SmoothProjectiveComplexScheme,
    ¬ Subsingleton (ZerothHomotopy ↥(inp.analytification V).space) →
      HCCellClosed V (canonicalGenuineFamilyOf inp V) 0

/-- **FACE 3 — the POSITIVE-WEIGHT column at arbitrary `V`: OPEN.**  The
live cells of the record outside the constructible identifications — the
M1 record debt (G0-B/C/D at arbitrary `V`) plus the fold supply (M4).  The
constructible worlds' shares close under `hA` rows (§2) and the
registry's seam rows; the rest is the frontier's positive-weight content. -/
def M3PositiveWeightFace (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), 0 < p →
    HCCellClosed V (canonicalGenuineFamilyOf inp V) p

/-- **THE UPDATED `M3ChartHodgeFrontier` — THE THREE-FACE DECOMPOSITION.**
Cell by cell the frontier is the conjunction of the two weight-`0` columns
(connected ⊔ disconnected = every carrier) and the positive-weight column.
This is the map's answer to "which cells remain open": faces 2 and 3. -/
theorem m3ChartHodgeFrontier_iff_three_faces (inp : ClassicalG0Inputs) :
    M3ChartHodgeFrontier inp ↔
      M3WeightZeroConnectedFace inp ∧
        M3WeightZeroDisconnectedFace inp ∧ M3PositiveWeightFace inp := by
  constructor
  · intro h
    exact ⟨fun V _ => h V 0, fun V _ => h V 0, fun V p _ => h V p⟩
  · rintro ⟨hc, hd, hp⟩ V p
    rcases p with _ | q
    · by_cases hconn : Subsingleton (ZerothHomotopy ↥(inp.analytification V).space)
      · exact hc V hconn
      · exact hd V hconn
    · exact hp V (q + 1) (Nat.succ_pos q)

/-- **FACE 1 CLOSED UNDER THE PIN — this round's subtraction from the
frontier.**  The whole connected weight-`0` column of the canonical record
closes from the record's G0-C weight-`0` leaf equation alone; the
connectedness input is carried per world (constructed at ℙⁿ, row D). -/
theorem m3WeightZeroConnectedFace_of_augmentation_pin (inp : ClassicalG0Inputs)
    (hpin : ∀ V : SmoothProjectiveComplexScheme,
      inp.cycleClass V 0 = arbitraryCycleClassZero V (inp.analytification V)) :
    M3WeightZeroConnectedFace inp :=
  fun V hconn => canonical_weightZero_hcCellClosed_of_augmentation_pin inp V hconn (hpin V)

/-- **THE FRONTIER'S REDUCED FORM.**  After this round the frontier is
EXACTLY: the pin (the record's weight-`0` leaf, one equation per record) +
face 2 (the disconnected weight-`0` cells) + face 3 (the positive-weight
cells).  Every other packaging of M3's remaining content passes through
these three. -/
theorem m3ChartHodgeFrontier_of_pin_and_open_faces (inp : ClassicalG0Inputs)
    (hpin : ∀ V : SmoothProjectiveComplexScheme,
      inp.cycleClass V 0 = arbitraryCycleClassZero V (inp.analytification V))
    (hdis : M3WeightZeroDisconnectedFace inp) (hpos : M3PositiveWeightFace inp) :
    M3ChartHodgeFrontier inp :=
  (m3ChartHodgeFrontier_iff_three_faces inp).mpr
    ⟨m3WeightZeroConnectedFace_of_augmentation_pin inp hpin, hdis, hpos⟩

/-! ## §5 THE WAVE-25 DELTA COVERAGE — the union of this round's closed rows -/

/-- **THE POST-ROUND COVERAGE (the delta rows in one receipt).**  The six
new closed-row families of this round, as one conjunction: the generic
monogenic weight-`0` row, the record's connected weight-`0` column under
the pin, the ℙⁿ weight-`0` row, the two `hA` dead columns at the discrete
worlds, the ℙⁿ dead column, the quadric truncation-Z columns, and the two
augmented off-world columns.  The base registry's
`constructible_HC_coverage` (rows 0/1/2/5) and the seam rows 1''/3'/4 are
unchanged and not restated. -/
theorem m3CellMap_wave25_delta_coverage :
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
        Subsingleton (ZerothHomotopy ↥H.analytification.space) →
        Nonempty ↥H.analytification.space →
        H.cycleClass 0 (codimensionZeroFundamentalCycle V) ≠ 0 →
      HCCellClosed V H 0) ∧
    (∀ (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme),
        Subsingleton (ZerothHomotopy ↥(inp.analytification V).space) →
        inp.cycleClass V 0 = arbitraryCycleClassZero V (inp.analytification V) →
      HCCellClosed V (canonicalGenuineFamilyOf inp V) 0) ∧
    (∀ (n : ℕ) (inp : ClassicalG0Inputs),
        inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n →
        inp.cycleClass (projectiveWorld n) 0 =
          arbitraryCycleClassZero (projectiveWorld n)
            (inp.analytification (projectiveWorld n)) →
      HCCellClosed (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0) ∧
    (∀ (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs),
        inp.analytification (finitePointWorld N) =
          GSTFinitePointAnalytification.finitePointAnalytification N →
        ∀ p : ℕ, 0 < p →
      HCCellClosed (finitePointWorld N)
        (canonicalGenuineFamilyOf inp (finitePointWorld N)) p) ∧
    (∀ inp : ClassicalG0Inputs,
        inp.analytification GSTTwelvePointWorldCarrier.twelvePointWorld =
          GSTTwelvePointAnalytification.twelvePointAnalytification →
        ∀ p : ℕ, 0 < p →
      HCCellClosed GSTTwelvePointWorldCarrier.twelvePointWorld
        (canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld) p) ∧
    (∀ (B : GSTG0DebtPn.AmbientProjectiveCohomologyData) (n p : Nat) (inp : ClassicalG0Inputs),
        n < p →
        inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n →
      HCCellClosed (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) p) ∧
    (∀ (m : ℕ) [NeZero m] (G3 : QuadricLiveHomology m)
        (α β : RationalSingularCohomology
          (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m)),
        LinearIndependent ℚ ![α, β] →
        ∀ (G5 : QuadricRulingLattice m) (QL : QuadricTruncationLattice m)
          (QH : QuadricLinearLatticeCorrected m) (p : Nat),
      HCCellClosed (quadricWorld m)
        (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) p) ∧
    (∀ (m : ℕ) [NeZero m] (G3 : QuadricLiveHomology m) (hM : QuadricMiddleHomology m)
        (G5 : QuadricRulingLattice m) (QL : QuadricTruncationLattice m)
        (QH : QuadricLinearLatticeCorrected m),
      ∃ α β : RationalSingularCohomology
          (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
        LinearIndependent ℚ ![α, β] ∧
          ∀ p : Nat, HCCellClosed (quadricWorld m)
            (quadricResidueDatum m G3 α β G5
              (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH)) p) ∧
    (∀ V : SmoothProjectiveComplexScheme,
        Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) →
      HCCellClosed V (offWorldDatumAugmented V) 0) ∧
    (∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), 0 < p →
      HCCellClosed V (offWorldDatumAugmented V) p) :=
  ⟨fun V H hconn hne hκ0 => hcCellClosed_weightZero_of_connected_nonzero_seed hconn hne hκ0,
    fun inp V hconn hpin =>
      canonical_weightZero_hcCellClosed_of_augmentation_pin inp V hconn hpin,
    fun n inp hA hpin => canonical_projective_weightZero_hcCellClosed_of_pin n inp hA hpin,
    fun N inp hA p hp => canonical_finitePoint_positiveWeight_hcCellClosed N inp hA p hp,
    fun inp hA p hp => canonical_twelvePoint_positiveWeight_hcCellClosed inp hA p hp,
    fun B n p hp inp hA => canonical_projective_deadWeight_hcCellClosed B n p hp inp hA,
    fun m G3 α β hαβ G5 QL QH p =>
      quadricResidueDatum_truncationZ_hcCellClosed m G3 α β hαβ G5 QL QH p,
    fun m G3 hM G5 QL QH =>
      quadricResidueDatum_truncationZ_hcCellClosed_of_middleHomology m G3 hM G5 QL QH,
    fun V hconn => offWorldDatumAugmented_weightZero_hcCellClosed V hconn,
    fun V p hp => offWorldDatumAugmented_positiveWeight_hcCellClosed V p hp⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/
/-!
PORT NOTES (the designated CI repair points, in strike order):

* (P1) The `show`-defeq bridges (rows C/J, the `hκ0` blocks): the
  `canonicalGenuineFamilyOf_cycleClass` reduction is `rfl`-level
  (`GSTCanonicalGenuineFamily.lean:310-313`); if a `show` fights the
  elaborator, restate at the raw spelling `inp.cycleClass V 0
  (codimensionZeroFundamentalCycle V) ≠ 0` directly, or prepend
  `rw [canonicalGenuineFamilyOf_cycleClass]`.
* (P2) The `rw [hpin]` / `rw [offWorldDatumAugmented_cycleClass_zero]`
  rewrites: they rewrite the FUNCTION subterm inside a `≠` goal; if the
  motive fails, `rw […]` at the applied spelling first
  (`have := congrFun (congrArg DFunLike.coe …)`) or use `simp only […]
  at` with the same lemma — the corpus's `rw [h0] at hZ` precedent
  (`GSTOffWorldWeightZero.lean:261`) is the fallback shape.
* (P3) The empty-carrier blocks: `isEmptyElim ((…).pointsEquiv x)` — the
  `pointsEquiv` field is `ComplexPoint V ≃ space`
  (`GSTGeometricRealizationStage2F.lean:62-63`), so the applied value lands
  in the coerced carrier and the `IsEmpty` instance consumes it.  Fallback:
  `Equiv.symm` spelled the other way, or
  `Subsingleton.elim`-free `emptyChart_hcCellClosed` replaced by
  `hcCellClosed_of_cohomology_subsingleton` with the `componentCohomologyZeroEquiv`
  derivation of `GSTOffWorldWeightZero.fiber_subsingleton_of_isEmpty_space`
  restated at the record's analytification.
* (P4) `h0_monogenic_of_nonzero _ hconn hne _ hκ0 a`: the `κ` slot is
  inferred from `hκ0`; the analytification argument is passed as the
  datum's own projection — `(H).analytification` — against `hconn` stated
  at `inp.analytification V` / `g0A_analytification_unconditional V`; the
  bridge is the `rfl` field receipts (`canonicalGenuineFamilyOf_analytification`,
  `offWorldDatumAugmented_analytification_eq`).  If unification hesitates,
  pass the projection explicitly and `rw [canonicalGenuineFamilyOf_analytification]`
  at `hconn` first.
* (P5) The `rw [map_smul]` in the monogenic rows: the corpus's own
  value-level linearity idiom (`GSTQuadricHodgeData.lean:536-547`);
  fallback `simp only [map_smul]` then `exact hr.symm`.
* (P6) The ℙⁿ `hconn` block (`rw [hA]; exact subsingleton_zerothHomotopy_of_pathJoined
  (ambientJoinPath n)`): the defeq `ZerothHomotopy (ComplexPoint (projectiveWorld n))`
  vs `ZerothHomotopy ↥((projectiveWorldAnalytification n).space)` is the
  exact reduction `mono_zero_of_pathJoined`'s own proof performs
  (`GSTProjectiveAnalyticConnectedness.lean:507-508`); if it fights, mirror
  that proof's `have hsub := …` spelling.
* (P7) The `by omega` side goals (`2 * p ≠ 0` under `hp : 0 < p`): the
  GL-1 module's own green spellings (`GSTGraphLetterLiaisonModelWorlds.lean:918-921`).
-/

#check HCCellRefuted
#check not_chartHodgeStatement_of_zero_cycleClass
#check hcCellRefuted_of_zero_cycleClass
#check canonical_weightZero_refuted_of_zero_cycleClass
#check offWorldDatum_weightZero_refuted
#check offWorldDatum_positiveWeight_hcCellClosed
#check hcCellClosed_weightZero_of_connected_nonzero_seed
#check canonical_weightZero_hcCellClosed_of_augmentation_pin
#check canonical_projective_weightZero_hcCellClosed_of_pin
#check offWorldDatumAugmented_weightZero_hcCellClosed
#check offWorldDatumAugmented_positiveWeight_hcCellClosed
#check offWorld_weightZero_cell_seam
#check canonical_finitePoint_positiveWeight_hcCellClosed
#check canonical_twelvePoint_positiveWeight_hcCellClosed
#check canonical_projective_deadWeight_hcCellClosed
#check quadricResidueDatum_truncationZ_hcCellClosed
#check quadricResidueDatum_truncationZ_hcCellClosed_of_middleHomology
#check M3WeightZeroConnectedFace
#check M3WeightZeroDisconnectedFace
#check M3PositiveWeightFace
#check m3ChartHodgeFrontier_iff_three_faces
#check m3WeightZeroConnectedFace_of_augmentation_pin
#check m3ChartHodgeFrontier_of_pin_and_open_faces
#check m3CellMap_wave25_delta_coverage
#check M3ChartHodgeFrontier
#check HCCellClosed
#check hcCellClosed_iff_chartHodgeStatement
#check hcCellClosed_of_chartHodgeStatement
#check hcCellClosed_of_dead
#check hcCellClosed_of_everyHodgeClass
#check emptyChart_hcCellClosed
#check m3Frontier_closed_of_dead_record
#check m3ChartHodgeFrontier_iff_canonical_bigradedBettiHodge

#print axioms not_chartHodgeStatement_of_zero_cycleClass
#print axioms hcCellRefuted_of_zero_cycleClass
#print axioms canonical_weightZero_refuted_of_zero_cycleClass
#print axioms offWorldDatum_weightZero_refuted
#print axioms offWorldDatum_positiveWeight_hcCellClosed
#print axioms hcCellClosed_weightZero_of_connected_nonzero_seed
#print axioms canonical_weightZero_hcCellClosed_of_augmentation_pin
#print axioms canonical_projective_weightZero_hcCellClosed_of_pin
#print axioms offWorldDatumAugmented_weightZero_hcCellClosed
#print axioms offWorldDatumAugmented_positiveWeight_hcCellClosed
#print axioms offWorld_weightZero_cell_seam
#print axioms canonical_finitePoint_positiveWeight_hcCellClosed
#print axioms canonical_twelvePoint_positiveWeight_hcCellClosed
#print axioms canonical_projective_deadWeight_hcCellClosed
#print axioms quadricResidueDatum_truncationZ_hcCellClosed
#print axioms quadricResidueDatum_truncationZ_hcCellClosed_of_middleHomology
#print axioms m3ChartHodgeFrontier_iff_three_faces
#print axioms m3WeightZeroConnectedFace_of_augmentation_pin
#print axioms m3ChartHodgeFrontier_of_pin_and_open_faces
#print axioms m3CellMap_wave25_delta_coverage

end GSTM3CellMap

end -- noncomputable section
