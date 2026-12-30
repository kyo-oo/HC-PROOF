import Mathlib
import GSTConstructibleHCRegistry
import GSTAssemblyIntegration
import GSTFinitePointCohomology
import GSTTwelvePointCohomology
import GSTFiniteLinePointsGateDischarge
import GSTFiniteLineHonestHodgeData
import GSTSphereUnionComponents
import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
import GSTHodgeSingleHypothesisOrbitCore
import GSTNonzeroCohomologyOfHomology
import GSTQuadricOrbitLawResidue
import GSTQuadricTruncationZ

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# R6-D12 — THE M3 FRONTIER CELL MAP, EXTENDED (the wave-26 open-cell re-read)

The open-cell map is the landed registry `GSTConstructibleHCRegistry`
(`M3ChartHodgeFrontier inp`, the record's `canonical_bigradedBettiHodge`):
every cell not covered by a registry row, an identification seam, or a named
gate is OPEN.  This module is the wave-26 EXTENSION — the registry's open
cells re-read through THIS WAVE'S KILLS, each cell's status named, each
remaining cell named with its route.  The imports are repo-landed roots
ONLY; the wave's unlanded drops (B03's grading, C12's G3 ledger, D06's
middle chart, the held substrate `GSTRemainingCells`) are carried as
premise-shaped rows whose statements are frozen at their drops' exact
forms, so the integration pass discharges them verbatim.

## THE WAVE-26 DELTA (which cells CLOSED this wave, and which remain)

| cell (world / datum / weight) | before | after this wave | receipt (§) |
|---|---|---|---|
| finite-point, ANY datum (honest analytification + mass-map seam), all `p` | split (row 1' zero / pos) | **CLOSED as one row** | `anyDatum_finitePoint_hcCellClosed` (§1) |
| finite-point, canonical record, `p ≥ 1` | NO row (row 1'' is weight `0`) | **CLOSED under `hA` ALONE** (D07's point row) | `canonical_finitePoint_positiveWeight_hcCellClosed` (§1) |
| finite-point, canonical record, ALL `p` | weight `0` only (row 1'') | **CLOSED under `hA`+`hgenuine`** (the orbit-law row) | `canonical_finitePoint_hcCellClosed_of_orbitRow` (§1) |
| finite-point, canonical record, under the datum identification | seam-carried | **CLOSED at every weight** (transport of row 1) | `canonical_finitePoint_hcCellClosed_of_identification` (§1) |
| twelve-point, canonical record, `p ≥ 1` | NO row | **CLOSED under `hA` ALONE** (D07's twelve row) | `canonical_twelvePoint_positiveWeight_hcCellClosed` (§1) |
| twelve-point, canonical record, under the datum identification | seam-carried | **CLOSED at every weight** (transport of row 5) | `canonical_twelvePoint_hcCellClosed_of_identification` (§1) |
| twelve-point, honest datum, weight `0` | CLOSED (row 5) | CLOSED, and the GRADING is the remaining input (B03's census seam) | `twelvePoint_zero_hcCellClosed` + `M3TwelvePointZeroPacketSeam` (§2) |
| quadric, truncation-Z residue datum, ALL `p` | gated `{G3, αβ, G5, QL, QH}` | CLOSED (standing wave-25 row, re-derived) | `quadricResidueDatum_truncationZ_hcCellClosed` (§3) |
| quadric, truncation-Z residue datum, middle-homology spelling | gated | CLOSED (αβ produced by the ML-3 bridge) | `..._of_middleHomology` (§3) |
| quadric, the G3 slot itself | one undifferentiated gate | **RE-READ: `{low rows, top row, cap face}`** (C12's lefschetz ledger) | `quadricLiveHomology_of_lefschetzLedger` (§3) |
| quadric, ALL `p`, under the lefschetz ledger | G3-gated | **CLOSED under `{low, top, capface, αβ, G5, QL, QH}`** | `..._of_lefschetzLedger` (§3) |
| quadric, the MIDDLE cell (`p = m`) | full row-4 interface | **CLOSED at `{G3-term, αβ-term, G5, QL, QH}`** — D06's kill, premise-carried; the minimal gate ledger `{hM, G5, QL, QH}` is D06's drop's row | `M3QuadricMiddleCellD06Row` + `quadric_middleCell_of_D06Row` (§3) |
| finite-line, ANY datum, weights `0`/`1` (LIVE cells) | NO row | **CLOSED through the held substrate** (`GSTRemainingCells` §2 — premise-carried frozen) | `M3LineZeroCellHeldRow` / `M3LineOneCellHeldRow` (§4) |
| finite-line, ANY datum, `p ≥ 2` (the dead column) | NO row | **PINNED**: the FL-VANISH slot (the named remaining input) | `M3LineFLVanishGate` + `m3LineDeadColumn_of_FLVanish` (§4) |
| ANY datum, zero weight-`0` class map, nonempty `H⁰` | unmapped | **REFUTED** (the no-go engine) | `hcCellRefuted_of_zero_cycleClass` (§0) |
| canonical record, zero weight-`0` leaf, nonzero `H⁰` | unmapped | **REFUTED** (the M1 boundary in cell form) | `canonical_weightZero_refuted_of_zero_cycleClass` (§0) |

## THE REMAINING OPEN CELLS (each named, each with its route — §5)

* **FACE 2** `M3WeightZeroDisconnectedFace` — the π₀ ≥ 2 weight-`0` column.
  ROUTE: the per-component projector letters (the Vandermonde engine
  `HasVandermondeWeightZeroChart`, `GSTWeightZeroVandermondeDischarge.lean:241`)
  + the component-separating weight-`0` leaf (the augmentation collapses
  component classes, `GSTG0CArbitraryWorld.lean:328` — face 1's route is
  dead there by corpus receipt).
* **FACE 3** `M3PositiveWeightFace` — the positive-weight column at arbitrary
  `V`.  ROUTE: the M1 record debt (G0-B/C/D at arbitrary `V`) + the fold
  supply (M4, hT1 at the line world, GL-2 at rank ≥ 2).  The constructible
  worlds' share closed this wave (§1); the arbitrary-`V` share is the debt.
* **the quadric ledger** `QuadricLowRowRoute` / `QuadricTopRowRoute` /
  `QuadricCapFaceRoute` — the G3 slot's three named gates.  ROUTES: the low
  rows through the survival gate (the substrate `GSTQuadricLiveHomology`'s
  layer + neighborhood-iso + Lefschetz-hyperplane survival, `:1087`), the
  top row through the affine-chart-complement / link route (`:1103`), the
  cap face through the hyperplane cap-power isos at the quadric's homology
  rows (C12 §8's glue).
* **`M3TwelvePointZeroPacketSeam`** — the twelve-point weight-`0` basis
  packet.  ROUTE: the corpus H⁰ machine (`componentCohomologyZeroEquiv`) +
  component finiteness (`Finite (ZerothHomotopy ...)`) — the
  `GSTBettiFinitenessGate` §3 engine; B03's census consumes it as premise.
* **`M3LineFLVanishGate`** — the honest group vanishing `H^{2p} = 0` at
  `p ≥ 2` above the `M` sphere components of `sphereUnionSpace M`.  ROUTE:
  Mayer–Vietoris along the components (the `H² ≃ ℚ^M` computation).
* **FACE 1** `M3WeightZeroConnectedFace` — CLOSED under the record's G0-C
  weight-`0` pin (wave-25's kill; the monogenic H⁰ engine,
  `GSTWeightZeroGateDischarge.lean:176`); carried here as the premise of
  the coverage theorem, its route named.

Nothing here consumes an unproved Hodge statement; nothing here discharges
an open face; every gate enters as a named hypothesis with its corpus home.
ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 2100000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open CategoryTheory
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
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTFiniteLineOverBase
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTTwelvePointHodgeData
open GSTAssemblyIntegration
open GSTNonzeroCohomologyOfHomology
open GSTQuadricWorld
open GSTQuadricAnalytification
open GSTQuadricPointsGateDischarge
open GSTQuadricSeeds
open GSTQuadricMiddlePair
open GSTQuadricFinalAssembly
open GSTQuadricOrbitLawResidue
open GSTQuadricTruncationZ
open GSTConstructibleHCRegistry

namespace GSTM3FrontierCellMap

/-! ## §0 The cell statuses and the weight-`0` no-go engine -/

/-- **THE REFUTED STATUS.**  A cell `(V, H, p)` is REFUTED when its closure
is FALSE — a negative discharge, stronger than any open-cell bookkeeping:
the cell is not waiting for a construction, it is DEAD by a corpus
receipt.  (The wave-25 map minted this status; it is re-minted here in this
map's namespace so this module stands alone against the landed registry.) -/
def HCCellRefuted (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) : Prop :=
  ¬ HCCellClosed V H p

/-- **THE WEIGHT-`0` NO-GO ENGINE.**  At weight `0` the rational Hodge fiber
is the WHOLE `H⁰` (`rationalHodgeSubspace_eq_top_of_degree_zero`, the
`spans`-forcing over `Fin (2·0+1)`), so chart-HC says every degree-`0` class
lies in the range of the weight-`0` class map.  If that map is ZERO, the
range is zero — and any nonzero `H⁰` class refutes the cell.  Law-synthesis:
the degree-zero fiber law (`GSTFinitePointHodgeData.lean:460`) × the range
of the zero map × the nonzero-class witness pattern.  This engine names the
remaining "record-without-seam" family of the held substrate's frontier
(`GSTRemainingCells.NOTES.md` §8(b)): a record whose weight-`0` leaf is the
zero map does not have an OPEN weight-`0` cell — it has a FALSE one. -/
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

/-- **THE REFUTED ROW AT ANY DATUM.**  A datum whose weight-`0` class map is
zero, on a carrier with a nonzero degree-`0` class, has a REFUTED weight-`0`
cell — the cell form of the corpus's
`not_GSTHypothesis_of_zeroCycleClass_at_live_world`
(`GSTDegenerateFamilyRefutation.lean:240`). -/
theorem hcCellRefuted_of_zero_cycleClass
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h0 : H.cycleClass 0 = 0)
    (a : RationalSingularCohomology H.analytification 0) (hane : a ≠ 0) :
    HCCellRefuted V H 0 := by
  intro hcell
  exact not_chartHodgeStatement_of_zero_cycleClass h0 a hane
    ((hcCellClosed_iff_chartHodgeStatement V H 0).mp hcell)

/-- **THE REFUTED ROW AT THE RECORD.**  The M1 boundary in cell form: any
input record whose weight-`0` class map at `V` is the zero map — on a world
whose record analytification carries a nonzero degree-`0` class — has a
REFUTED canonical weight-`0` cell.  The record's weight-`0` leaf MUST be a
nonzero-reading map (the constructed augmentation, or a
component-separating map at disconnected carriers); the zero leaf is not
open, it is false. -/
theorem canonical_weightZero_refuted_of_zero_cycleClass
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (h0 : inp.cycleClass V 0 = 0)
    (a : RationalSingularCohomology (inp.analytification V) 0) (hane : a ≠ 0) :
    HCCellRefuted V (canonicalGenuineFamilyOf inp V) 0 := by
  exact hcCellRefuted_of_zero_cycleClass (V := V) (H := canonicalGenuineFamilyOf inp V) h0 a hane





/-! ## §1 THE DISCRETE WORLDS' CANONICAL COLUMNS — D07's kill, proven -/

/-- **ROW A (the held substrate's §1 row, packaged from the registry's own
row-1' cells).**  Every weight of EVERY datum of the finite-point world
carrying the honest analytification and the genuine weight-`0` mass map:
weight `0` under the mass-map seam, positive weights dead.  This is the
substrate `GSTRemainingCells`'s `anyDatum_finitePoint_hcCellClosed`
(`GSTRemainingCells.lean:232-240`), re-derived here from the two registry
rows so the map's finite-point column stands on the landed registry alone. -/
theorem anyDatum_finitePoint_hcCellClosed (M : ℕ)
    (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
    (hA : D.analytification = finitePointAnalytification (M+1))
    (hgenuine : D.cycleClass 0 =
      GSTFinitePointCapacityAssembly.zeroCycleClassAlong M hA)
    (p : Nat) : HCCellClosed (finitePointWorld (M+1)) D p := by
  rcases p with _ | q
  · exact finitePoint_anyDatum_hcCellClosed_zero M D hA hgenuine
  · exact finitePoint_anyDatum_hcCellClosed_of_pos M D hA (q + 1)
      (Nat.succ_pos q)

/-- **D07'S POINT ROW — the canonical record at the finite-point world,
positive weights, under `hA` ALONE.**  Under the analytification
identification the record's degree-`2p` cohomology IS the honest discrete
one, which vanishes — so every positive-weight cell of the record at
`finitePointWorld N` closes through the registry's dead-record row, with no
`hgenuine`, no `hbig`, no `hcl` (the bigrading field is never read).
Together with the registry's row 1'' (weight `0` under `hA`/`hgenuine`)
and §1's orbit row below, the record's finite-point column is fully mapped:
the ONLY seam is the record's own weight-`0` class-map field. -/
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
      exact GSTFinitePointCohomology.finitePointCohomology_subsingleton N
        (2 * p) (by omega))

/-- **THE ORBIT-LAW ROW — the record's whole finite-point column under the
two record-field seams.**  The corpus's canonical finite-point law
(`finite_world_orbit_law_row`, `GSTAssemblyIntegration.lean:178-185`) + the
per-chart certificate trap: one cyclic certificate per weight, each cell
closes by the certificate's own `algebraicHodgeSubspace_eq_top`.  Weight `0`
through the fired capacity engine, the dead weights through the law's own
free certificates — ALL weights at once.  This is the substrate's §1 all-weights
row (`canonical_finitePoint_hcCellClosed`, `GSTRemainingCells.lean:276-286`),
re-derived here from the landed integration row. -/
theorem canonical_finitePoint_hcCellClosed_of_orbitRow (M : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (M+1))
      = finitePointAnalytification (M+1))
    (hgenuine : inp.cycleClass (finitePointWorld (M+1)) 0
      = GSTFinitePointCapacityAssembly.zeroCycleClassAlong M hA)
    (p : Nat) :
    HCCellClosed (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) p := by
  obtain ⟨C, hcyc⟩ := finite_world_orbit_law_row M inp hA hgenuine p
  exact C.algebraicHodgeSubspace_eq_top hcyc

/-- **THE IDENTIFICATION TRANSPORT AT THE FINITE-POINT WORLD.**  If the
record's datum at `finitePointWorld (M+1)` IS the honest datum, row 1 (the
honest column, every weight) closes the record's whole column by the
registry's seam transport — the transport is free, the identification is
the M1 debt (audit W2-I R6). -/
theorem canonical_finitePoint_hcCellClosed_of_identification (M : ℕ)
    (inp : ClassicalG0Inputs)
    (h : canonicalGenuineFamilyOf inp (finitePointWorld (M+1))
      = finitePointHodgeData (M+1)) (p : Nat) :
    HCCellClosed (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) p :=
  hcCellClosed_of_canonical_identification inp (finitePointWorld (M+1))
    (finitePointHodgeData (M+1)) p h (finitePoint_honest_hcCellClosed M p)

/-- **D07'S TWELVE ROW — the canonical record at the twelve-point world,
positive weights, under `hA` ALONE.**  The twelve-point twin of the point
row: the honest twelve-point cohomology vanishes in every nonzero degree
(`twelvePointCohomology_subsingleton`, `GSTTwelvePointCohomology.lean:539`),
so the record's positive-weight cells there close under the
analytification identification alone. -/
theorem canonical_twelvePoint_positiveWeight_hcCellClosed (inp : ClassicalG0Inputs)
    (hA : inp.analytification GSTTwelvePointWorldCarrier.twelvePointWorld
      = GSTTwelvePointAnalytification.twelvePointAnalytification)
    (p : ℕ) (hp : 0 < p) :
    HCCellClosed GSTTwelvePointWorldCarrier.twelvePointWorld
      (canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld) p :=
  m3Frontier_closed_of_dead_record inp
    GSTTwelvePointWorldCarrier.twelvePointWorld p
    (by
      rw [hA]
      exact GSTTwelvePointCohomology.twelvePointCohomology_subsingleton
        (2 * p) (by omega))

/-- **THE IDENTIFICATION TRANSPORT AT THE TWELVE-POINT WORLD.**  If the
record's datum at `twelvePointWorld` IS the honest datum, row 5 (the
fold-word certificate's column, every weight) closes the record's whole
column by the registry's seam transport. -/
theorem canonical_twelvePoint_hcCellClosed_of_identification
    (inp : ClassicalG0Inputs)
    (h : canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld
      = GSTTwelvePointHodgeData.twelvePointHodgeData) (p : Nat) :
    HCCellClosed GSTTwelvePointWorldCarrier.twelvePointWorld
      (canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld) p :=
  hcCellClosed_of_canonical_identification inp
    GSTTwelvePointWorldCarrier.twelvePointWorld
    GSTTwelvePointHodgeData.twelvePointHodgeData p h
    (twelvePoint_hcCellClosed p)

/-- **ROW 5 AT WEIGHT `0` — the closed half of the census divergence.**
The twelve-point weight-`0` CELL is closed unconditionally (row 5); its
GRADING is the open input (§2's packet seam) — the one registry cell where
the closed status and the graded status diverge. -/
theorem twelvePoint_zero_hcCellClosed :
    HCCellClosed GSTTwelvePointWorldCarrier.twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData 0 :=
  twelvePoint_hcCellClosed 0

/-! ## §2 B03's grading re-read — the closed cells, channel by channel -/

/-- **THE HC CHANNEL LAW (B03 §6's twin, proven here from the landed
registry + the pinned basis laws).**  A cell with a finite packet basis
closes exactly when EVERY channel of the packet is algebraic: forward, the
closed cell puts every basis vector in `⊤`; backward, every fiber element
is the packet's linear combination of the channels, and the algebraic
subspace is a submodule.  This is the wave's B03 kill re-read at the map's
level: every cell the registry closed now reads CHANNEL BY CHANNEL, and the
open cells are exactly those without a packet or with an open channel. -/
theorem hcCellClosed_iff_all_channels_algebraic
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    HCCellClosed V H p ↔
      ∀ i : Fin (d + 1), b i ∈ AlgebraicHodgeSubspace V H p := by
  constructor
  · intro hcell i
    have htop : AlgebraicHodgeSubspace V H p = ⊤ := hcell
    rw [htop]
    exact Submodule.mem_top
  · intro hch
    refine (Submodule.eq_top_iff'
      (p := AlgebraicHodgeSubspace V H p)).mpr fun x => ?_
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hch i)

/-- **B03'S CENSUS SEAM — the twelve-point weight-`0` packet.**  The
weight-`0` chart of the twelve-point world is LIVE (rank 12,
`zeroFiber_eq_top`, `GSTTwelvePointHodgeData.lean:356`) but the corpus
supplies no `Fin`-indexed basis of that fiber; B03's graded census consumes
the packet as its named premise (`twelvePoint_zero_grading_of_packet`,
`GSTNCohomologyGradingAtCharts.lean` §7).  ROUTE (the map's name for the
remaining input): the corpus H⁰ machine `componentCohomologyZeroEquiv` +
component finiteness `Finite (ZerothHomotopy ↥(twelvePointAnalytification).space)`
— the `GSTBettiFinitenessGate` §3 engine.  The CELL is closed; the GRADING
rides this seam. -/
def M3TwelvePointZeroPacketSeam : Prop :=
  ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
    (ClassicalHodgeFiber GSTTwelvePointWorldCarrier.twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData 0))

/-! ## §3 THE QUADRIC COLUMN RE-READ — C12's G3 ledger + D06's middle cell -/

/-- **C12'S LOW-ROW GATE (the survival gate's conclusion shape).**  The live
homology rows strictly below the middle.  ROUTE (the map's name for the
remaining input): the substrate `GSTQuadricLiveHomology`'s survival gate
`QuadricRulingSurvival` (`:1087`) through the layer gate
(`QuadricProjectiveLayerHomology`, `:160`) + the neighborhood-iso gate
(`QuadricRulingNeighborhoodIso`, `:1069`) + the Lefschetz-hyperplane
survival of `ℙ^p ⊂ ℙ^m_A ⊂ Q_{2m}` — the drop-local machinery; its
conclusion is frozen here at the statable shape. -/
def QuadricLowRowRoute (m : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → p < m →
    Nontrivial ((singularChainsOf (quadricSpace m)).homology (2 * p))

/-- **C12'S TOP-ROW GATE (the fundamental-class row).**  The quadric
space's top-dimensional homology, isolated as a gate.  ROUTE: the affine
chart-complement filtration (ℂ^{2m} plus the projective cone over
`Q_{2m-2}`) or the link route (`S^{4m+1} ∩ cone` with the free `S¹`-phase
action) — the substrate `:1103`'s own route lines. -/
def QuadricTopRowRoute (m : ℕ) : Prop :=
  Nontrivial ((singularChainsOf (quadricSpace m)).homology (4 * m))

/-- **C12'S CAP-FACE GATE (the Lefschetz glue, frozen verbatim).**  The
hyperplane cap-power isomorphisms between the strictly-high rows and their
mirrored low rows.  ROUTE: the cap-product face at the quadric's homology
rows — the boss's `GSTCardinalLowHalfLefschetzTransfer` transfer pattern
(`GSTCardinalLowHalfLefschetzTransfer.lean:38-54`) instantiated at the
quadric (C12 §8's `QuadricLefschetzCapFace`). -/
def QuadricCapFaceRoute (m : ℕ) : Prop :=
  ∀ p : ℕ, m < p → p < 2 * m →
    Nonempty ((singularChainsOf (quadricSpace m)).homology (2 * p) ≅
      (singularChainsOf (quadricSpace m)).homology (2 * (2 * m - p)))

/-- **C12'S LEDGER GLUE, PROVEN — the G3 slot assembled from the three
named gates.**  `QuadricLiveHomology m` (the registry's row-4 G3 premise,
`GSTQuadricFinalAssembly.lean:108`) closes from the low rows, the top row,
and the cap face: the low rows directly, the strictly-high rows through the
cap face off the mirrored low row (`nontrivial_of_iso` transports the
mirrored row's nontriviality backwards across the face), the top row at
`p = 2m`.  This is C12's `quadricLiveHomology_of_gates_lefschetz` (§8) at
the statable ledger — the quadric column's G3 gate RE-READ through the
wave's kill: the G3 gate's surviving content is exactly the three named
routes above. -/
theorem quadricLiveHomology_of_lefschetzLedger (m : ℕ) [NeZero m]
    (hlow : QuadricLowRowRoute m) (htop : QuadricTopRowRoute m)
    (hlf : QuadricCapFaceRoute m) :
    QuadricLiveHomology m := by
  intro p h0 hple hpne
  by_cases hlt : p < m
  · exact hlow p h0 hlt
  · by_cases htop' : p < 2 * m
    · obtain ⟨e⟩ := hlf p (by omega) htop'
      exact nontrivial_of_iso e (hlow (2 * m - p) (by omega) (by omega))
    · have hp2m : p = 2 * m := by omega
      have transfer (a b : ℕ) (e : a = b)
          (h : Nontrivial ((singularChainsOf (quadricSpace m)).homology b)) :
          Nontrivial ((singularChainsOf (quadricSpace m)).homology a) := by
        subst b
        exact h
      exact transfer (2*p) (4*m) (by omega) htop

/-- **ROW H (standing) — the truncation-Z residue datum, every weight.**
The Z slot was discharged into the two lattice gates (W6-H,
`GSTQuadricTruncationZ.lean:327/:390/:408`); the every-weight column closes
under `{G3, α β hαβ, G5, QL, QH}` through the orbit law and the elementwise
conjecture form.  Re-derived here from the repo-landed truncation-Z rows so
the map's quadric column stands on the landed corpus alone. -/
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

/-- **ROW H' (standing) — the middle-homology spelling.**  The middle pair
is PRODUCED by the ML-3 gate bridge (`quadricMiddlePair_gate`,
`GSTQuadricMiddlePairPart2.lean:341`), so the quadric residue column closes
at the spelling `{G3, QuadricMiddleHomology, G5, QL, QH}`. -/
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

/-- **THE LEFSCHETZ-LEDGER COLUMN ROW — the quadric column under C12's
three named gates.**  Composing the ledger glue with the truncation-Z
column: the quadric world's every-weight column closes under `{low rows,
top row, cap face, α β hαβ, G5, QL, QH}` — the G3 gate is gone, its three
named routes remain (each with its route, above). -/
theorem quadricResidueDatum_truncationZ_hcCellClosed_of_lefschetzLedger
    (m : ℕ) [NeZero m]
    (hlow : QuadricLowRowRoute m) (htop : QuadricTopRowRoute m)
    (hlf : QuadricCapFaceRoute m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m) (QH : QuadricLinearLatticeCorrected m)
    (p : Nat) :
    HCCellClosed (quadricWorld m)
      (quadricResidueDatum_truncationZ m
        (quadricLiveHomology_of_lefschetzLedger m hlow htop hlf)
        α β G5 QL QH) p :=
  quadricResidueDatum_truncationZ_hcCellClosed m
    (quadricLiveHomology_of_lefschetzLedger m hlow htop hlf)
    α β hαβ G5 QL QH p

/-- **D06'S MIDDLE-CELL ROW — the frozen interface, premise-carried.**
D06's kill (`GSTQuadricMiddleChartHC`, land-ready) proves the quadric
MIDDLE cell (`p = m`, the `2m`-degree cell) at EVERY corpus spelling with
the gate ledger shrunk to term-parameters: no word triple, no `hαβ`, no
monogenicity, no κ — and at the minimal-gate spelling the complete interface
is `{QuadricMiddleHomology, QuadricRulingLattice, QuadricTruncationLattice,
QuadricLinearLatticeCorrected}`.  This def freezes the landing slot at the
repo-landed truncation-Z datum: when the drop lands, its
`quadricResidueDatum_truncationZ_middleChart_hcCellClosed`
(`GSTQuadricMiddleChartHC.lean:167`, the truncation-Z spelling at §5)
discharges this premise verbatim. -/
def M3QuadricMiddleCellD06Row (m : ℕ) [NeZero m] : Prop :=
  ∀ (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m),
    HCCellClosed (quadricWorld m)
      (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) m

/-- **THE MIDDLE CELL FROM D06'S ROW.**  The map's receipt that the middle
cell's content is D06's kill, not this map's: the premise carries it, the
map names where it lands. -/
theorem quadric_middleCell_of_D06Row (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m) (QH : QuadricLinearLatticeCorrected m)
    (hD06 : M3QuadricMiddleCellD06Row m) :
    HCCellClosed (quadricWorld m)
      (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) m :=
  hD06 G3 α β G5 QL QH

/-! ## §4 THE LINE WORLD — the held substrate's live cells + the FL-VANISH pin -/

/-- **THE HELD SUBSTRATE'S WEIGHT-`0` ROW, FROZEN.**  The line world's
any-datum weight-`0` cell (LIVE: `H⁰ ≃ ℚ^M`) closes under the space seam +
the weight-`0` class-map seam — the substrate's
`anyDatum_line_hcCellClosed_zero` (`GSTRemainingCells.lean:323-331`), whose
engine is the A-typed honest datum's weight-`0` source compiler
(`finiteLineSourceCompilerZero_correct`,
`GSTFiniteLinePrimitiveXSource.lean:258-286`; the honest map is the
COMPONENT mass map — the augmentation would collapse the component classes
at the disconnected carrier, `GSTG0CArbitraryWorld.lean:328`).  When
`GSTRemainingCells` lands, this premise discharges verbatim. -/
def M3LineZeroCellHeldRow (M : ℕ) [NeZero M] : Prop :=
  ∀ (D : HodgeBigradedBettiData (finiteLineWorld M))
    (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hcl0 : D.cycleClass 0 =
      (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 0),
    HCCellClosed (finiteLineWorld M) D 0

/-- **THE HELD SUBSTRATE'S WEIGHT-`1` ROW, FROZEN.**  The line world's
any-datum weight-`1` cell (LIVE: the point-class span) closes under the
space seam + the two weight-`1` seams — the substrate's
`anyDatum_line_hcCellClosed_one` (`GSTRemainingCells.lean:363-373`), whose
engine is the weight-`1` source compiler
(`finiteLineSourceCompilerOne_correct`,
`GSTFiniteLinePrimitiveXSource.lean:309-326`); no liveness fence, the
bigrading transports along `hbig1` and independence is never read. -/
def M3LineOneCellHeldRow (M : ℕ) [NeZero M] : Prop :=
  ∀ (D : HodgeBigradedBettiData (finiteLineWorld M))
    (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hbig1 : D.hodgeBigrading 1 =
      (finiteLineHodgeDataHonest M D.analytification hspace ω).hodgeBigrading 1)
    (hcl1 : D.cycleClass 1 =
      (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 1),
    HCCellClosed (finiteLineWorld M) D 1

/-- **THE DEAD COLUMN'S LOCATION PIN.**  The `p ≥ 2` cell of ANY datum at
the line world closes the moment the honest group vanishes in degree `2p`
— the registry's datum-blind dead row, restated to pin WHERE the named
classical gate FL-VANISH lands.  This row is the map's half of the pin; the
gate is the substrate §8's named classical input. -/
theorem anyDatum_line_dead_hcCellClosed_of_vanishing (M : ℕ) [NeZero M]
    (D : HodgeBigradedBettiData (finiteLineWorld M))
    (p : Nat) (hp : 1 < p)
    (hvan : Subsingleton
      (RationalSingularCohomology D.analytification (2 * p))) :
    HCCellClosed (finiteLineWorld M) D p :=
  hcCellClosed_of_cohomology_subsingleton hvan

/-- **THE FL-VANISH GATE — the line world's remaining dead-column input,
named.**  The honest group vanishing `H^{2p}(sphereUnionSpace M) = 0` at
`p ≥ 2`.  ROUTE: Mayer–Vietoris along the `M` sphere components of
`sphereUnionSpace M` (= `Sigma (fun _ : Fin M => unitSphereType)`, the
2-sphere sigma union — `H^{2p} = 0` for `p ≥ 2` is the honest computation;
the substrate §8's named classical slot, shared with the FL-H2 /
`hbig`-composite face at weight `1`). -/
def M3LineFLVanishGate (M : ℕ) [NeZero M] : Prop :=
  ∀ p : ℕ, 1 < p →
    Subsingleton (RationalSingularCohomology
      (finiteLineAnalytificationUnconditional M) (2 * p))

/-- **THE DEAD COLUMN FROM THE GATE.**  FL-VANISH + the analytification
seam discharges the line world's entire any-datum dead column. -/
theorem m3LineDeadColumn_of_FLVanish (M : ℕ) [NeZero M]
    (hfl : M3LineFLVanishGate M)
    (D : HodgeBigradedBettiData (finiteLineWorld M))
    (hA : D.analytification = finiteLineAnalytificationUnconditional M)
    (p : Nat) (hp : 1 < p) :
    HCCellClosed (finiteLineWorld M) D p :=
  anyDatum_line_dead_hcCellClosed_of_vanishing M D p hp
    (by rw [hA]; exact hfl p hp)

/-! ## §5 THE FRONTIER, RE-READ — the faces, the reduced form, the coverage -/

/-- **FACE 1 — the weight-`0` CONNECTED column of the record.**  CLOSED
UNDER THE PIN (wave-25's kill, carried here as the named premise with its
route): the record's G0-C weight-`0` leaf equation (the augmentation pin)
+ the monogenic H⁰ engine (`h0_monogenic_of_nonzero`,
`GSTWeightZeroGateDischarge.lean:176-181`) close every connected-or-empty
carrier's weight-`0` cell; `hconn` is CONSTRUCTED at ℙⁿ
(`GSTProjectiveAnalyticConnectedness.lean:456/:485`) and at the quadric
(`quadricSpacePathJoined`, `GSTQuadricPathJoined.lean:856`). -/
def M3WeightZeroConnectedFace (inp : ClassicalG0Inputs) : Prop :=
  ∀ V : SmoothProjectiveComplexScheme,
    Subsingleton (ZerothHomotopy ↥(inp.analytification V).space) →
      HCCellClosed V (canonicalGenuineFamilyOf inp V) 0

/-- **FACE 2 — the weight-`0` DISCONNECTED column (π₀ ≥ 2): OPEN.**  The
canonical cells `(V, 0)` at the disconnected carriers.  The augmentation
pin COLLAPSES component classes there
(`augmentation_collapses_component_classes`,
`GSTG0CArbitraryWorld.lean:328`), so face 1's route is dead here by corpus
receipt; the honest inputs are the component-separating weight-`0` leaf
and the per-component seeds/letters (the π₀ ≥ 2 row named NOT-CLAIMED at
`GSTWeightZeroUniversalDischarge.lean:28-32`; its operator face
`HasVandermondeWeightZeroChart`, `GSTWeightZeroVandermondeDischarge.lean:241`).
A NAME, not a claim. -/
def M3WeightZeroDisconnectedFace (inp : ClassicalG0Inputs) : Prop :=
  ∀ V : SmoothProjectiveComplexScheme,
    ¬ Subsingleton (ZerothHomotopy ↥(inp.analytification V).space) →
      HCCellClosed V (canonicalGenuineFamilyOf inp V) 0

/-- **FACE 3 — the POSITIVE-WEIGHT column at arbitrary `V`: OPEN.**  The
live cells of the record outside the constructible identifications — the
M1 record debt (G0-B/C/D at arbitrary `V`) plus the fold supply (M4).  The
constructible worlds' share closed this wave (§1); the rest is the
frontier's positive-weight content. -/
def M3PositiveWeightFace (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), 0 < p →
    HCCellClosed V (canonicalGenuineFamilyOf inp V) p

/-- **THE THREE-FACE DECOMPOSITION.**  Cell by cell the frontier is the
conjunction of the two weight-`0` columns (connected ⊔ disconnected =
every carrier) and the positive-weight column — the map's cell census:
face 1 is closed under the pin (wave-25), faces 2 and 3 are the surviving
columns. -/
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

/-- **THE FAMILY'S HC COVERAGE FROM THE CLOSED CELLS — the frontier's
reduced form.**  Given the closed weight-`0` connected column (face 1,
closed under the record's G0-C pin — wave-25's kill, the premise carried
with its route), the frontier discharges from the two named open faces
alone: the disconnected weight-`0` column and the positive-weight column.
Every other packaging of M3's remaining content passes through these
three, and the constructible worlds' shares of faces 1/3 are the closed
rows of §1-§4. -/
theorem m3ChartHodgeFrontier_of_threeFaces (inp : ClassicalG0Inputs)
    (hconn : M3WeightZeroConnectedFace inp)
    (hdis : M3WeightZeroDisconnectedFace inp)
    (hpos : M3PositiveWeightFace inp) :
    M3ChartHodgeFrontier inp :=
  (m3ChartHodgeFrontier_iff_three_faces inp).mpr ⟨hconn, hdis, hpos⟩

/-- **THE WAVE-26 COVERAGE — the family's HC coverage from the closed
cells.**  The registry's base coverage (rows 0/1/2/5, cited as its own
theorem) extended by THIS WAVE'S closed-cell families: the finite-point
any-datum column, the record's discrete-world columns (D07's rows under
`hA`/`hgenuine`; the identification transports), the twelve-point
weight-`0` cell, the quadric columns (the truncation-Z spellings, the
lefschetz-ledger spelling, D06's middle cell), and the line world's cells
(the held substrate's two live rows premise-carried; the dead column under
the FL-VANISH gate).  The premise-carried rows are the wave's unlanded
kills frozen at their drops' exact statements — the integration pass
discharges them verbatim when `GSTRemainingCells` and
`GSTQuadricMiddleChartHC` land. -/
theorem m3FrontierCellMap_wave26_delta_coverage
    (hline0 : ∀ (M : ℕ) [NeZero M], M3LineZeroCellHeldRow M)
    (hline1 : ∀ (M : ℕ) [NeZero M], M3LineOneCellHeldRow M)
    (hD06 : ∀ (m : ℕ) [NeZero m], M3QuadricMiddleCellD06Row m) :
    ((∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
        IsEmpty (ComplexPoint V) → ∀ p : Nat, HCCellClosed V H p) ∧
    (∀ (M : ℕ) (p : Nat),
        HCCellClosed (finitePointWorld (M+1)) (finitePointHodgeData (M+1)) p) ∧
    (∀ (M : ℕ) [NeZero M] (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
        (p : Nat), HCCellClosed (finiteLineWorld M) (GSTFiniteLineChartBasis.lineDatum M ω) p) ∧
    (∀ p : Nat, HCCellClosed twelvePointWorld twelvePointHodgeData p)) ∧
    (∀ (M : ℕ) (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
        (hA : D.analytification = finitePointAnalytification (M+1))
        (hgenuine : D.cycleClass 0 =
          GSTFinitePointCapacityAssembly.zeroCycleClassAlong M hA)
        (p : Nat), HCCellClosed (finitePointWorld (M+1)) D p) ∧
    (∀ (M : ℕ) (inp : ClassicalG0Inputs)
        (hA : inp.analytification (finitePointWorld (M+1))
          = finitePointAnalytification (M+1))
        (hgenuine : inp.cycleClass (finitePointWorld (M+1)) 0
          = GSTFinitePointCapacityAssembly.zeroCycleClassAlong M hA)
        (p : Nat), HCCellClosed (finitePointWorld (M+1))
          (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) p) ∧
    (∀ (N : ℕ) [NeZero N] (inp : ClassicalG0Inputs)
        (hA : inp.analytification (finitePointWorld N)
          = GSTFinitePointAnalytification.finitePointAnalytification N)
        (p : ℕ) (hp : 0 < p),
      HCCellClosed (finitePointWorld N)
        (canonicalGenuineFamilyOf inp (finitePointWorld N)) p) ∧
    (∀ (inp : ClassicalG0Inputs)
        (hA : inp.analytification GSTTwelvePointWorldCarrier.twelvePointWorld
          = GSTTwelvePointAnalytification.twelvePointAnalytification)
        (p : ℕ) (hp : 0 < p),
      HCCellClosed GSTTwelvePointWorldCarrier.twelvePointWorld
        (canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld) p) ∧
    (∀ (M : ℕ) (inp : ClassicalG0Inputs)
        (h : canonicalGenuineFamilyOf inp (finitePointWorld (M+1))
          = finitePointHodgeData (M+1)) (p : Nat),
      HCCellClosed (finitePointWorld (M+1))
        (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) p) ∧
    (∀ (inp : ClassicalG0Inputs)
        (h : canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld
          = GSTTwelvePointHodgeData.twelvePointHodgeData) (p : Nat),
      HCCellClosed GSTTwelvePointWorldCarrier.twelvePointWorld
        (canonicalGenuineFamilyOf inp GSTTwelvePointWorldCarrier.twelvePointWorld) p) ∧
    (HCCellClosed GSTTwelvePointWorldCarrier.twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData 0) ∧
    (∀ (m : ℕ) [NeZero m] (G3 : QuadricLiveHomology m)
        (α β : RationalSingularCohomology
          (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m)),
        LinearIndependent ℚ ![α, β] →
        ∀ (G5 : QuadricRulingLattice m) (QL : QuadricTruncationLattice m)
          (QH : QuadricLinearLatticeCorrected m) (p : Nat),
      HCCellClosed (quadricWorld m)
        (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) p) ∧
    (∀ (m : ℕ) [NeZero m] (G3 : QuadricLiveHomology m)
        (hM : QuadricMiddleHomology m) (G5 : QuadricRulingLattice m)
        (QL : QuadricTruncationLattice m) (QH : QuadricLinearLatticeCorrected m),
      ∃ α β : RationalSingularCohomology
          (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
        LinearIndependent ℚ ![α, β] ∧
          ∀ p : Nat, HCCellClosed (quadricWorld m)
            (quadricResidueDatum m G3 α β G5
              (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH)) p) ∧
    (∀ (m : ℕ) [NeZero m] (hlow : QuadricLowRowRoute m)
        (htop : QuadricTopRowRoute m) (hlf : QuadricCapFaceRoute m)
        (α β : RationalSingularCohomology
          (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m)),
        LinearIndependent ℚ ![α, β] →
        ∀ (G5 : QuadricRulingLattice m) (QL : QuadricTruncationLattice m)
          (QH : QuadricLinearLatticeCorrected m) (p : Nat),
      HCCellClosed (quadricWorld m)
        (quadricResidueDatum_truncationZ m
          (quadricLiveHomology_of_lefschetzLedger m hlow htop hlf)
          α β G5 QL QH) p) ∧
    (∀ (m : ℕ) [NeZero m] (G3 : QuadricLiveHomology m)
        (α β : RationalSingularCohomology
          (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
        (G5 : QuadricRulingLattice m) (QL : QuadricTruncationLattice m)
        (QH : QuadricLinearLatticeCorrected m),
      HCCellClosed (quadricWorld m)
        (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) m) ∧
    (∀ (M : ℕ) [NeZero M] (hfl : M3LineFLVanishGate M)
        (D : HodgeBigradedBettiData (finiteLineWorld M))
        (hA : D.analytification = finiteLineAnalytificationUnconditional M)
        (p : Nat) (hp : 1 < p),
      HCCellClosed (finiteLineWorld M) D p) ∧
    (∀ (M : ℕ) [NeZero M] (D : HodgeBigradedBettiData (finiteLineWorld M))
        (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
        (hcl0 : D.cycleClass 0 =
          (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 0),
      HCCellClosed (finiteLineWorld M) D 0) ∧
    (∀ (M : ℕ) [NeZero M] (D : HodgeBigradedBettiData (finiteLineWorld M))
        (hspace : D.analytification.space = TopCat.of (sphereUnionSpace M))
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
        (hbig1 : D.hodgeBigrading 1 =
          (finiteLineHodgeDataHonest M D.analytification hspace ω).hodgeBigrading 1)
        (hcl1 : D.cycleClass 1 =
          (finiteLineHodgeDataHonest M D.analytification hspace ω).cycleClass 1),
      HCCellClosed (finiteLineWorld M) D 1) :=
  ⟨GSTConstructibleHCRegistry.constructible_HC_coverage,
    fun M D hA hgenuine p => anyDatum_finitePoint_hcCellClosed M D hA hgenuine p,
    fun M inp hA hgenuine p =>
      canonical_finitePoint_hcCellClosed_of_orbitRow M inp hA hgenuine p,
    fun N _ inp hA p hp =>
      canonical_finitePoint_positiveWeight_hcCellClosed N inp hA p hp,
    fun inp hA p hp => canonical_twelvePoint_positiveWeight_hcCellClosed inp hA p hp,
    fun M inp h p => canonical_finitePoint_hcCellClosed_of_identification M inp h p,
    fun inp h p => canonical_twelvePoint_hcCellClosed_of_identification inp h p,
    twelvePoint_zero_hcCellClosed,
    fun m _ G3 α β hαβ G5 QL QH p =>
      quadricResidueDatum_truncationZ_hcCellClosed m G3 α β hαβ G5 QL QH p,
    fun m _ G3 hM G5 QL QH =>
      quadricResidueDatum_truncationZ_hcCellClosed_of_middleHomology m G3 hM G5 QL QH,
    fun m _ hlow htop hlf α β hαβ G5 QL QH p =>
      quadricResidueDatum_truncationZ_hcCellClosed_of_lefschetzLedger
        m hlow htop hlf α β hαβ G5 QL QH p,
    fun m _ G3 α β G5 QL QH => quadric_middleCell_of_D06Row m G3 α β G5 QL QH (hD06 m),
    fun M _ hfl D hA p hp => m3LineDeadColumn_of_FLVanish M hfl D hA p hp,
    fun M _ D hspace ω hcl0 => hline0 M D hspace ω hcl0,
    fun M _ D hspace ω hbig1 hcl1 => hline1 M D hspace ω hbig1 hcl1⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/
/-!
PORT NOTES (the designated CI repair points, in strike order):

* (P1) `rw [hA]` inside the dead-record rows' `by` blocks (§1): the premise
  rewrites the RECORD's analytification field to the honest one; the
  `2 * p ≠ 0` side goal closes by `omega` with `hp : 0 < p` in context
  (the registry's own row-1' idiom, `GSTConstructibleHCRegistry.lean:208-209`,
  kernel-registered; the wave-25 map's twin spelling,
  `GSTM3CellMap.lean:363-366`).  Fallback: split into `have hsub :
  Subsingleton … := by rw [hA]; exact …` then
  `exact m3Frontier_closed_of_dead_record inp _ _ hsub`.
* (P2) The orbit row's `obtain ⟨C, hcyc⟩` (§1): `finite_world_orbit_law_row`'s
  conclusion `NativeGSTSingleFoldOrbitLaw` unfolds to the ∃-certificate
  disjunction per weight; if the destruct hesitates, `rcases
  finite_world_orbit_law_row M inp hA hgenuine p with ⟨C, hcyc⟩`.
* (P3) The channel law's `Submodule.eq_top_iff'` (§2): pinned VERBATIM at
  `research/pin/mathlib-51e6992/Submodule_Lattice.lean:163` (`p = ⊤ ↔
  ∀ x, x ∈ p`).  If the named-argument `(p := …)` elaboration fights, use
  `refine (Submodule.eq_top_iff' (AlgebraicHodgeSubspace V H p)).mpr …` or
  the wave-25/B03 route `apply top_unique; intro x _` (top_unique usage:
  `GSTCardinalMixedRadixCapacity.lean:158`, replayed-green).
* (P4) The channel law's `rw [← b.sum_repr x]`: `Module.Basis.sum_repr`
  (green usage `GSTHilbertFamilyReturn.lean:460`,
  `GSTHodgeOrbitFrontier.lean:100`, both replayed-green).  If the rewrite
  motive fights the bound `x`, use `have hsum := b.sum_repr x; rw [← hsum]`
  or `conv => lhs; rw [← b.sum_repr x]`.
* (P5) The ledger glue's `rw [show 2 * p = 4 * m by omega]` (§3): the
  substrate's own closing pattern (`GSTQuadricLiveHomology.lean:1173`);
  `omega` sees `hp2m : p = 2 * m` in context.  Fallback: `subst hp2m;
  exact htop` (the `4 * m` numeral then reduces by `norm_num` — prepend
  `rw [show 2 * (2 * m) = 4 * m by ring_nf]` if needed).
* (P6) The ledger glue's iso transport: `nontrivial_of_iso e (hlow …)`
  — the pinned orientation is `(e : A ≅ B) (h : Nontrivial ↥B) :
  Nontrivial ↥A` (`GSTNonzeroCohomologyOfHomology.lean:321`), so the
  high-side goal takes the LOW row's nontriviality backwards across the
  face.  If the `Nontrivial` coercions fight, ascribe:
  `exact nontrivial_of_iso e (hlow (2 * m - p) (by omega) (by omega) :
    Nontrivial ↥((singularChainsOf (quadricSpace m)).homology
      (2 * (2 * m - p))))`.
* (P7) The def-ascription `M3QuadricMiddleCellD06Row m`'s instance binder
  and the coverage's premise applications `hD06 m`, `hline0 M`: the
  `[NeZero …]` instance binders are synthesized from the theorem's own
  instance context; if a unification gap opens, pass the instance
  explicitly via `@hD06 m _ G3 α β G5 QL QH`.
* (P8) The `open CategoryTheory` (for the `≅` in `QuadricCapFaceRoute`):
  the corpus's own green pattern (`GSTNonzeroCohomologyOfHomology.lean:33`,
  replayed-green).  If an ambiguity fires, spell the iso as
  `CategoryTheory.Iso` fully-qualified in the def and drop the open.
-/

#check HCCellRefuted
#check not_chartHodgeStatement_of_zero_cycleClass
#check hcCellRefuted_of_zero_cycleClass
#check canonical_weightZero_refuted_of_zero_cycleClass
#check anyDatum_finitePoint_hcCellClosed
#check canonical_finitePoint_positiveWeight_hcCellClosed
#check canonical_finitePoint_hcCellClosed_of_orbitRow
#check canonical_finitePoint_hcCellClosed_of_identification
#check canonical_twelvePoint_positiveWeight_hcCellClosed
#check canonical_twelvePoint_hcCellClosed_of_identification
#check twelvePoint_zero_hcCellClosed
#check hcCellClosed_iff_all_channels_algebraic
#check M3TwelvePointZeroPacketSeam
#check QuadricLowRowRoute
#check QuadricTopRowRoute
#check QuadricCapFaceRoute
#check quadricLiveHomology_of_lefschetzLedger
#check quadricResidueDatum_truncationZ_hcCellClosed
#check quadricResidueDatum_truncationZ_hcCellClosed_of_middleHomology
#check quadricResidueDatum_truncationZ_hcCellClosed_of_lefschetzLedger
#check M3QuadricMiddleCellD06Row
#check quadric_middleCell_of_D06Row
#check M3LineZeroCellHeldRow
#check M3LineOneCellHeldRow
#check anyDatum_line_dead_hcCellClosed_of_vanishing
#check M3LineFLVanishGate
#check m3LineDeadColumn_of_FLVanish
#check M3WeightZeroConnectedFace
#check M3WeightZeroDisconnectedFace
#check M3PositiveWeightFace
#check m3ChartHodgeFrontier_iff_three_faces
#check m3ChartHodgeFrontier_of_threeFaces
#check m3FrontierCellMap_wave26_delta_coverage
#check M3ChartHodgeFrontier
#check HCCellClosed
#check hcCellClosed_iff_chartHodgeStatement
#check hcCellClosed_of_chartHodgeStatement
#check hcCellClosed_of_cohomology_subsingleton
#check hcCellClosed_of_everyHodgeClass
#check hcCellClosed_of_canonical_identification
#check finitePoint_anyDatum_hcCellClosed_zero
#check finitePoint_anyDatum_hcCellClosed_of_pos
#check finitePoint_honest_hcCellClosed
#check twelvePoint_hcCellClosed
#check m3Frontier_closed_of_dead_record
#check finite_world_orbit_law_row
#check quadricResidueDatum_truncationZ_everyHodge
#check quadricResidueDatum_truncationZ_orbitLaw_of_middleHomology
#check quadricZFamily_ne_zero
#check exactHodge_of_one_GST_fold_orbit
#check nontrivial_of_iso
#check QuadricLiveHomology
#check quadricResidueDatum_truncationZ

#print axioms not_chartHodgeStatement_of_zero_cycleClass
#print axioms hcCellRefuted_of_zero_cycleClass
#print axioms canonical_weightZero_refuted_of_zero_cycleClass
#print axioms anyDatum_finitePoint_hcCellClosed
#print axioms canonical_finitePoint_positiveWeight_hcCellClosed
#print axioms canonical_finitePoint_hcCellClosed_of_orbitRow
#print axioms canonical_finitePoint_hcCellClosed_of_identification
#print axioms canonical_twelvePoint_positiveWeight_hcCellClosed
#print axioms canonical_twelvePoint_hcCellClosed_of_identification
#print axioms twelvePoint_zero_hcCellClosed
#print axioms hcCellClosed_iff_all_channels_algebraic
#print axioms quadricLiveHomology_of_lefschetzLedger
#print axioms quadricResidueDatum_truncationZ_hcCellClosed
#print axioms quadricResidueDatum_truncationZ_hcCellClosed_of_middleHomology
#print axioms quadricResidueDatum_truncationZ_hcCellClosed_of_lefschetzLedger
#print axioms quadric_middleCell_of_D06Row
#print axioms anyDatum_line_dead_hcCellClosed_of_vanishing
#print axioms m3LineDeadColumn_of_FLVanish
#print axioms m3ChartHodgeFrontier_iff_three_faces
#print axioms m3ChartHodgeFrontier_of_threeFaces
#print axioms m3FrontierCellMap_wave26_delta_coverage

end GSTM3FrontierCellMap
end -- noncomputable section
