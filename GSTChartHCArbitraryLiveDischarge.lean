import Mathlib
import GSTG0CArbitraryWorld
import GSTChartHCArbitraryLive
import GSTAmbientRankOneClosure
import GSTUniversalClosureHodgeSubsumption

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# R9-V16 — THE LIVE-CHART DISCHARGE AT ARBITRARY V
# (M3's exact content: the `hodge_of_closure_gates` certification at every live chart)

TODO-MASTER row V16 (the M3 row of the wave-27 debt ledger): the chart-HC
discharge at ARBITRARY live charts — the Hodge face for the record's family
at arbitrary charts.  The landed assembly module `GSTChartHCArbitraryLive`
(R6-D08, registered root) closes the ENTIRE frontier from the two gates C-1 +
C-2 and names the dual face of C-2 (`CanonicalLiveChartHC` + the fold
supply), but the DISCHARGE ITSELF — the term that makes C-2 true at every
live chart of the family — was the debt: "the live-chart discharge at the
unconstructed charts — M3 and M4's debts COALESCE here" (M6-DEBT-LEDGER, M3
row).  THIS module constructs it, at arbitrary `V`, from the corpus's own
machinery:

* §0 **THE GATE-BUILT RECORD'S CHART FACE** — the arbitrary-V gate term
  CONSUMED.  `GSTG0CArbitraryWorld.ArbitraryFundamentalClassData`
  (`GSTG0CArbitraryWorld.lean:396-414`, the FROZEN gate; the R9-V10 drop
  `GSTFundamentalClassWeightOne` supplies it from the D-fold birth at the
  components — `arbitraryFundamentalClassData_of_supply`, §8 of its NOTES)
  assembles a full `ClassicalG0Inputs` record through the green constructor
  `classicalG0InputsOfFundamentalClassData` (`:460-473`): the record's
  `cycleClass` field IS the gate's fundamental-class map, by the record's own
  field assignment.  At that record two chart-face receipts are GREEN: the
  class of every genuine codimension-`p` point cycle is HODGE (the record's
  own spine field G0-D through `canonical_pointClass_is_hodge`,
  `GSTCanonicalGenuineFamily.lean:331-337` — no extra input) and NONZERO (the
  gate's `point_ne_zero` field, transported through the definitional field
  receipt `canonicalGenuineFamilyOf_cycleClass`, `:310-313`).  The born seeds
  of the arbitrary-V fundamental-class supply are therefore LIVE CHART SEEDS
  of the family, at every chart, at every weight — the arbitrary-V piece.

* §1 **THE CHANNEL LAW** — the chart's Hodge face closed channel by channel,
  the D06 template (`GSTQuadricMiddleChartHC.lean:150-175`, the quadric
  middle chart: the fiber is spanned by the ruling classes and the coordinate
  combination of the two ruling-seed cycles maps onto the class by
  linearity) generalized to an arbitrary packet chart of arbitrary rank: if
  EVERY packet channel `b i` of a `Fin (d+1)` basis of the rational Hodge
  fiber carries a cycle receipt (a genuine codimension-`p` cycle whose class
  is the channel's value), then `ChartHodgeStatement` holds at the chart.
  Pure corpus glue: `Basis.sum_repr` + `map_sum` + the fiber-sum value bridge
  (`Submodule.subtype`, the `fiber_sum_val` idiom of
  `GSTVandermondeDisconnectedSupply.lean:401-408`) + `LinearMap.mem_range`.
  The monogenic face of the landed module (`chartHodgeStatement_of_C2_monogenic`,
  `GSTChartHCArbitraryLive.lean:177-190`) is the `d = 0` instance of this law.

* §2 **THE TWO NAMED COLUMNS OF THE DISCHARGE** — the honest seam split.  At
  a live chart the C-2 branch fires from EITHER column:
  - the RANK-ONE column: the capacity branch is DERIVED from ONE seed
    (`liveCapacityChart_of_finrank_one_seed`,
    `GSTAmbientRankOneClosure.lean:147-164`), the seed is the gate's born
    point-cycle class (§0), the fold supply inside the configuration is FREE
    (`successorFold_rank_one_mem_span`,
    `GSTAmbientSuccessorFoldSupply.lean:134-142`) — the rank-one column of
    the discharge costs ONE classical input: a codimension-`p` point of the
    carrier at the chart (the honest-points bridge);
  - the RANK-≥2 column: the D06-templated channel receipts (the
    `CanonicalRankTwoChannelCycleData` seam, named) plus the operator face
    demanded only at rank ≥ 2 (the `CanonicalRankTwoFoldSupply` seam — the
    landed `CanonicalLiveFoldSupply` with the rank-one leg deleted because
    it is free).
  Both columns re-assemble into the landed dual-face ledger: the channel
  data certifies the Hodge face `CanonicalLiveChartHC` at every live chart,
  and with the supply the landed `canonical_live_chart_discharge_of_liveChartHC_and_supply`
  closes C-2 outright.

* §3 **THE KILL** — `canonical_live_chart_discharge_of_gate_and_rankTwo_columns`:
  at the gate-built record, from (i) the points bridge at rank-one live
  charts, (ii) the rank-≥2 channel receipts, (iii) the rank-≥2 fold supply,
  the C-2 gate `canonical_live_chart_discharge` HOLDS at the record — every
  live chart of the family, arbitrary `V`, discharges.  Then the corpus's own
  closure-gate law certifies the Hodge content: `hodge_of_closure_gates`
  (`GSTUniversalClosureHodgeSubsumption.lean:266-271`) consumes the
  constructed discharge with C-1 (the M2 row, consumed openly) and certifies
  the chart-HC row at EVERY chart of the family — the per-chart engine read
  (`chartHodgeStatement_of_closure_gates_engine`), the graded per-channel
  rows (`packet_channels_algebraic_of_engine`), the whole frontier
  (`m3ChartHodgeFrontier_of_closure_gates`) and the bigraded statement
  (`canonical_bigradedBettiHodge`) — all four read through the CONSTRUCTED
  discharge, at the landed module's own theorems.

* §4 **THE RANK-ONE COLUMN'S RECEIPTS** — the discharge on the rank-one
  territory is FULLY GREEN from the gate: the channel receipts at a
  rank-one chart are DERIVED from one seed (the `finrank_eq_one_iff_of_nonzero'`
  generation row), so at a record whose live charts are all rank one with
  points, C-2 holds UNCONDITIONALLY in the gate (`canonical_live_chart_discharge_of_gate_rankOne`),
  the subsumption premise `CanonicalRankOneCharts` is DERIVED
  (`canonicalRankOneCharts_of_gate_rankOne` — the landed
  `rankOneCharts_of_hodge` route consumed in its constructive direction), and
  `hodge_of_closure_gates` certifies the bigraded statement.  The channel
  seam lives ONLY at rank ≥ 2.

COORDINATION.  C-1 (Betti finiteness at arbitrary V) is the M2 row's
construction — consumed here as the named hypothesis `hC1`, never built.
The rank-≥2 fold supply is the M4 seam, demanded here only where it is not
free.  The points bridge is R9-V10's §5 seam 3 (the honest-points nonempty
bridge).  The bigrading family `hbig` and the spine family `spine` are the
G0-B/G0-D fields of the record — the exact binder shapes of the gate's own
green constructor (`GSTG0CArbitraryWorld.lean:462-468`), quoted verbatim.
The universal assembly (`GSTHypothesis_of_chartDischarge`) is M5/A01's war;
this module stops at the per-chart certifications the M3 row names.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new postulates.
The GitHub Actions kernel verdict is the arbiter.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTProjectivePointsGate
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2G
open GSTGeometricRealizationStage2F
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTNativeCodimensionCyclePresentation
open GSTPersistentHilbertReturn
open GSTStratificationGate
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTUniversalClosureHodgeSubsumption
open GSTLiveChartCollapse
open GSTConstructibleHCRegistry
open GSTG0CArbitraryWorld
open GSTAmbientRankOneClosure
open GSTAmbientSuccessorFoldSupply
open GSTChartHCArbitraryLive

open scoped BigOperators

namespace GSTChartHCArbitraryLiveDischarge

/-! ## §0 The gate-built record's chart face (the arbitrary-V gate term consumed) -/

/-- **THE RECORD'S FIELD RECEIPT, READ AT THE SEEDS.**  At the record
assembled from the arbitrary-V fundamental-class gate
(`classicalG0InputsOfFundamentalClassData`, the green constructor whose
`cycleClass` field IS the gate's `fundamentalClass` by assignment), the
class of every genuine codimension-`p` point cycle under the FAMILY's map
is the gate's born class — the two maps are the same map, definitionally.
This is the arbitrary-V coherence the discharge rides: the R9-V10 supply's
born seeds ARE seeds of the record's family, at every chart and weight. -/
theorem record_pointCycle_class_eq_gate
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    (canonicalGenuineFamilyOf
        (classicalG0InputsOfFundamentalClassData D hbig spine) V).cycleClass p
      (codimensionPointCycle V.X p x) =
    D.fundamentalClass V p (codimensionPointCycle V.X p x) :=
  congrArg (fun f => f (codimensionPointCycle V.X p x))
    (canonicalGenuineFamilyOf_cycleClass
      (classicalG0InputsOfFundamentalClassData D hbig spine) V p)

/-- **THE BORN SEEDS ARE HODGE AT THE RECORD'S CHARTS.**  The class of every
genuine codimension-`p` point cycle of the gate-built record is a rational
Hodge class — the record's own spine field G0-D through the green extraction
`canonical_pointClass_is_hodge` (`GSTCanonicalGenuineFamily.lean:331-337`).
No extra input: the spine binder of the record's constructor carries exactly
this content, and the family spelling is definitional. -/
theorem record_pointCycle_class_is_hodge
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    (canonicalGenuineFamilyOf
        (classicalG0InputsOfFundamentalClassData D hbig spine) V).cycleClass p
      (codimensionPointCycle V.X p x) ∈
      rationalHodgeSubspace
        ((canonicalGenuineFamilyOf
          (classicalG0InputsOfFundamentalClassData D hbig spine) V).hodgeBigrading p) :=
  canonical_pointClass_is_hodge
    (classicalG0InputsOfFundamentalClassData D hbig spine) V p x

/-- **THE BORN SEEDS ARE NONZERO AT THE RECORD'S CHARTS — THE GATE
CONSUMED.**  The class of every genuine codimension-`p` point cycle of the
gate-built record is NONZERO, at every chart `(V, p)` of the family: the
family's cycle-class map is the gate's `fundamentalClass` (§0 field
receipt), and the gate's `point_ne_zero` field
(`GSTG0CArbitraryWorld.lean:412-414`) is the born-seed nonvanishing the
R9-V10 supply manufactures at the components.  THE ARBITRARY-V PIECE: every
point-bearing live chart of the record's family carries a nonzero Hodge
seed cycle for free, no seam. -/
theorem record_pointCycle_class_ne_zero
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    (canonicalGenuineFamilyOf
        (classicalG0InputsOfFundamentalClassData D hbig spine) V).cycleClass p
      (codimensionPointCycle V.X p x) ≠ 0 :=
  D.point_ne_zero V p x

/-! ## §1 The channel law (the chart's Hodge face from per-channel cycle receipts) -/

/-- The fiber-sum value bridge at an arbitrary chart: the underlying class
of a weighted fiber sum is the weighted sum of the underlying classes (the
`map_sum` read through `Submodule.subtype` — the `fiber_sum_val` idiom of
`GSTVandermondeDisconnectedSupply.lean:401-408`, generalized from the
finite-point world's weight-`0` fiber to an arbitrary chart, weight and
rank).  Private to this module. -/
private theorem channel_sum_val
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (c : Fin (d + 1) → ℚ) :
    (∑ i : Fin (d + 1), c i • b i).1 = ∑ i : Fin (d + 1), c i • (b i).1 := by
  show (Submodule.subtype (rationalHodgeSubspace (H.hodgeBigrading p)))
      (∑ i : Fin (d + 1), c i • b i) = ∑ i : Fin (d + 1), c i • (b i).1
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- **THE CHANNEL LAW (THE D06 TEMPLATE AT ARBITRARY RANK).**  At any chart
of any datum, if EVERY packet channel of a `Fin (d+1)` fiber basis carries a
cycle receipt — a genuine codimension-`p` cycle `Z i` whose class is the
channel's underlying class — then the chart-level Hodge statement holds:
every rational Hodge class is a fiber element, every fiber element is its
basis-coordinate combination, and the corresponding cycle combination maps
onto it by linearity.  This is the quadric middle chart's own argument
(`quadricMiddleChart_cycleClass_mem_range`,
`GSTQuadricMiddleChartHC.lean:150-175`: the ruling coordinates transpose,
through the seed equations, to the cycle `u.1 • Z_A + u.2 • Z_B`) with the
two ruling seeds replaced by the `d+1` packet channels; the monogenic face
of the landed assembly (`chartHodgeStatement_of_C2_monogenic`,
`GSTChartHCArbitraryLive.lean:177-190`) is the `d = 0` instance. -/
theorem chartHodgeStatement_of_channel_receipts
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hch : ∀ i : Fin (d + 1), ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = (b i).1) :
    ChartHodgeStatement V H p := by
  choose Z hZ using hch
  intro alpha halpha
  have hsum := b.sum_repr (⟨alpha, halpha⟩ : ClassicalHodgeFiber V H p)
  refine LinearMap.mem_range.mpr
    ⟨∑ i : Fin (d + 1),
        (b.repr (⟨alpha, halpha⟩ : ClassicalHodgeFiber V H p) i) • Z i,
      ?_⟩
  calc H.cycleClass p
        (∑ i : Fin (d + 1),
          (b.repr (⟨alpha, halpha⟩ : ClassicalHodgeFiber V H p) i) • Z i)
      = ∑ i : Fin (d + 1),
          H.cycleClass p
            ((b.repr (⟨alpha, halpha⟩ : ClassicalHodgeFiber V H p) i) • Z i) :=
        map_sum _ _ _
    _ = ∑ i : Fin (d + 1),
          (b.repr (⟨alpha, halpha⟩ : ClassicalHodgeFiber V H p) i) • (b i).1 :=
        Finset.sum_congr rfl fun i _ => by rw [map_smul, hZ i]
    _ = (∑ i : Fin (d + 1),
          (b.repr (⟨alpha, halpha⟩ : ClassicalHodgeFiber V H p) i) • b i).1 :=
        (channel_sum_val b
          (fun i => b.repr (⟨alpha, halpha⟩ : ClassicalHodgeFiber V H p) i)).symm
    _ = alpha :=
        congrArg Subtype.val hsum

/-- **THE CHANNEL LAW, REGISTRY FORM.**  The per-channel receipts close the
chart's HC cell through the registry's own transport
(`hcCellClosed_of_chartHodgeStatement`,
`GSTConstructibleHCRegistry.lean:142`) — the landed cell form
`HCCellClosed V H p := AlgebraicHodgeSubspace V H p = ⊤` (`:131`). -/
theorem hcCellClosed_of_channel_receipts
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hch : ∀ i : Fin (d + 1), ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = (b i).1) :
    HCCellClosed V H p :=
  hcCellClosed_of_chartHodgeStatement
    (chartHodgeStatement_of_channel_receipts b hch)

/-! ## §2 The two named columns of the discharge (the honest seam split) -/

/-- **THE RANK-≥2 CHANNEL-CYCLE COLUMN (the D06-templated Hodge face, NAMED).**
At every live chart of the record's family whose fiber is NOT one-dimensional,
some finite packet basis carries a cycle receipt for EVERY channel: the
channels of the chart's rational Hodge fiber are the underlying classes of
genuine codimension-`p` cycles.  This is the quadric middle-chart receipt
family's interface generalized from one constructed chart to the whole
rank-≥2 territory of the family — THE NAMED SEAM of the M3 row (the
unconstructed charts' channel data).  At rank-one charts the column is
vacuous by its rank premise: the receipts there are DERIVED (§4). -/
def CanonicalRankTwoChannelCycleData (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hlive : RecordLiveChart inp V p)
    (hrank : Module.finrank ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ≠ 1),
    ∃ (d : Nat)
      (b : Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
      ∀ i : Fin (d + 1), ∃ Z : codimensionCycles V.X p,
        (canonicalGenuineFamilyOf inp V).cycleClass p Z = (b i).1

/-- **THE CHANNEL-CYCLE FACE OF THE WHOLE LIVE COLUMN.**  The same channel
data demanded at every live chart of the record's family (the rank split
removed) — the form the landed assembly's Hodge face
(`CanonicalLiveChartHC`) consumes.  The rank-one leg of this column is
DERIVED from one seed (§4), so the seam content of this form is exactly the
rank-≥2 column above. -/
def CanonicalChannelCycleData (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    RecordLiveChart inp V p →
      ∃ (d : Nat)
      (b : Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
      ∀ i : Fin (d + 1), ∃ Z : codimensionCycles V.X p,
        (canonicalGenuineFamilyOf inp V).cycleClass p Z = (b i).1

/-- **THE RANK-≥2 OPERATOR COLUMN (the M4 seam, demanded only where it is
not free).**  The landed operator face `CanonicalLiveFoldSupply`
(`GSTChartHCArbitraryLive.lean:303-322`) with the rank-one leg DELETED: at a
rank-one chart the strict successor-fold supply holds unconditionally
(`successorFold_rank_one_mem_span`,
`GSTAmbientSuccessorFoldSupply.lean:134-142` — the fold is the zero
operator and lies in every realized-letter span), so the operator-grade seam
of the coalesced M3/M4 debt lives ONLY at the rank-≥2 live charts. -/
def CanonicalRankTwoFoldSupply (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hlive : RecordLiveChart inp V p)
    (hrank : Module.finrank ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ≠ 1),
    ∃ (n : Nat)
      (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
      successorFold n b b.coord ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence V
              (canonicalGenuineFamilyOf inp V) p // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2))

/-- **THE FULL OPERATOR FACE FROM THE RANK-≥2 COLUMN.**  The landed
`CanonicalLiveFoldSupply` at the record's family follows from the rank-≥2
column alone: at a rank-one live chart the packet's own basis (whose index
size is forced to one by the rank) carries the free zero-fold supply.  The
operator face's entire content is the rank-≥2 column. -/
theorem canonical_liveFoldSupply_of_rankTwo (inp : ClassicalG0Inputs)
    (hS2 : CanonicalRankTwoFoldSupply inp) :
    CanonicalLiveFoldSupply inp := by
  intro V p hlive
  by_cases hr : Module.finrank ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) = 1
  · obtain ⟨d, ⟨b⟩⟩ := hlive
    have hcard := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at hcard
    have hd : d = 0 := by omega
    subst hd
    exact ⟨0, b, successorFold_rank_one_mem_span b⟩
  · exact hS2 V p hlive hr

/-- **THE CHANNEL DATA CERTIFIES THE HODGE FACE.**  The D06-templated channel
receipts close the live-chart HC family of the record — the Hodge half of
the C-2 gate's dual-face ledger, at every live chart, at arbitrary `V`, by
the channel law (§1) chart by chart. -/
theorem canonical_liveChartHC_of_channelCycleData (inp : ClassicalG0Inputs)
    (hch : CanonicalChannelCycleData inp) :
    CanonicalLiveChartHC inp :=
  fun V p hlive => by
    obtain ⟨d, b, hre⟩ := hch V p hlive
    exact chartHodgeStatement_of_channel_receipts b hre

/-- **THE CHANNEL DATA PLUS THE SUPPLY ASSEMBLE C-2 (the landed dual-face
ledger, unpacked).**  The channel-certified Hodge face plus the operator
face re-enter the landed assembly
`canonical_live_chart_discharge_of_liveChartHC_and_supply`
(`GSTChartHCArbitraryLive.lean:324-340`) and close the discharge gate
outright.  The coalesced M3/M4 debt, named in its two faces: the channel
data (Hodge grade) and the supply (operator grade). -/
theorem canonical_live_chart_discharge_of_channelCycleData_and_supply
    (inp : ClassicalG0Inputs)
    (hch : CanonicalChannelCycleData inp)
    (hS : CanonicalLiveFoldSupply inp) :
    canonical_live_chart_discharge inp :=
  canonical_live_chart_discharge_of_liveChartHC_and_supply inp
    (canonical_liveChartHC_of_channelCycleData inp hch) hS

/-! ## §3 The kill — the discharge at arbitrary live charts, and the engine's certifications -/

/-- **THE LIVE-CHART DISCHARGE AT ARBITRARY V (THE KILL).**  At the record
built from the arbitrary-V fundamental-class gate (R9-V10's supply), the C-2
gate `canonical_live_chart_discharge` HOLDS: at every live chart of the
family, at arbitrary `V`, the gate's branch fires from one of the two
columns —

* the RANK-ONE column: the born point-cycle seed of §0 (Hodge by the
  record's spine, nonzero by the gate) plus the chart's one-dimensionality
  derive the ENTIRE cardinal capacity configuration through the green
  engine `liveCapacityChart_of_finrank_one_seed`
  (`GSTAmbientRankOneClosure.lean:147-164`) — the ONE classical input is
  the honest-points bridge at the chart;
* the RANK-≥2 column: the channel receipts (the D06-templated seam) close
  the chart's Hodge face by the channel law, and the rank-≥2 operator
  column supplies the strict fold — the two faces re-enter the collapse
  (`liveCapacityChart_iff`, `GSTLiveChartCollapse.lean:147-215`) and the
  capacity branch fires.

Named inputs, carried openly: `hpts` (the points bridge, R9-V10 §5 seam 3,
demanded only where the rank-one column fires), `hch2` (the rank-≥2 channel
receipts — THE M3 seam), `hS2` (the rank-≥2 fold supply — THE M4 seam).
Everything else is green: the gate's seeds, the spine's Hodge membership,
the rank-one engine, the zero-fold supply, the collapse. -/
theorem canonical_live_chart_discharge_of_gate_and_rankTwo_columns
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (hpts : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Module.finrank ℚ
        (ClassicalHodgeFiber V
          (canonicalGenuineFamilyOf
            (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1 →
      Nonempty (CodimensionPoint V.X p))
    (hch2 : CanonicalRankTwoChannelCycleData
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hS2 : CanonicalRankTwoFoldSupply
      (classicalG0InputsOfFundamentalClassData D hbig spine)) :
    canonical_live_chart_discharge
      (classicalG0InputsOfFundamentalClassData D hbig spine) := by
  intro V p hb
  by_cases hr : Module.finrank ℚ
      (ClassicalHodgeFiber V
        (canonicalGenuineFamilyOf
          (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1
  · obtain ⟨x⟩ := hpts V p hb hr
    refine Or.inr (liveCapacityChart_of_finrank_one_seed
      (codimensionPointCycle V.X p x)
      (record_pointCycle_class_is_hodge D hbig spine V p x)
      (record_pointCycle_class_ne_zero D hbig spine V p x) hr)
  · obtain ⟨d, b, hre⟩ := hch2 V p hb hr
    obtain ⟨n, b', hT⟩ := hS2 V p hb hr
    refine Or.inr ((liveCapacityChart_iff V
      (canonicalGenuineFamilyOf
        (classicalG0InputsOfFundamentalClassData D hbig spine) V) p).mpr
      ⟨n, b', hT, chartHodgeStatement_of_channel_receipts b hre⟩)

/-- **THE ENGINE'S PER-CHART CERTIFICATION (M3's exact content).**  The
corpus's own closure-gate law certifies the Hodge content at EVERY chart of
the gate-built record: C-1 (the M2 row, consumed openly) plus the
CONSTRUCTED discharge of §3 enter the protection engine
`hodge_of_closure_gates`
(`GSTUniversalClosureHodgeSubsumption.lean:266-271`) and the landed
per-chart read `chartHodgeStatement_of_closure_gates_engine`
(`GSTChartHCArbitraryLive.lean:286-299`) returns the chart-level Hodge
statement at the arbitrary chart `(V, p)` — live charts included, no world
named. -/
theorem chartHodgeStatement_of_gate_discharge
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (hC1 : canonical_fiber_finiteness
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hpts : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Module.finrank ℚ
        (ClassicalHodgeFiber V
          (canonicalGenuineFamilyOf
            (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1 →
      Nonempty (CodimensionPoint V.X p))
    (hch2 : CanonicalRankTwoChannelCycleData
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hS2 : CanonicalRankTwoFoldSupply
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    ChartHodgeStatement V
      (canonicalGenuineFamilyOf
        (classicalG0InputsOfFundamentalClassData D hbig spine) V) p :=
  chartHodgeStatement_of_closure_gates_engine
    (classicalG0InputsOfFundamentalClassData D hbig spine) hC1
    (canonical_live_chart_discharge_of_gate_and_rankTwo_columns
      D hbig spine hpts hch2 hS2) V p

/-- **THE ENGINE'S GRADED PER-CHANNEL ROWS.**  The same certification read
channel by channel: at an arbitrary live chart of the gate-built record,
EVERY packet channel of ANY fiber basis is an algebraic Hodge class — the
landed engine-route row `packet_channels_algebraic_of_engine`
(`GSTChartHCArbitraryLive.lean:413-429`) consuming the CONSTRUCTED
discharge.  The graded HC rows of the record's family, certified at
arbitrary `V`. -/
theorem packet_channels_algebraic_of_gate_discharge
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (hC1 : canonical_fiber_finiteness
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hpts : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Module.finrank ℚ
        (ClassicalHodgeFiber V
          (canonicalGenuineFamilyOf
            (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1 →
      Nonempty (CodimensionPoint V.X p))
    (hch2 : CanonicalRankTwoChannelCycleData
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hS2 : CanonicalRankTwoFoldSupply
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (V : SmoothProjectiveComplexScheme) (p : Nat) (d : Nat)
    (b : Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V
        (canonicalGenuineFamilyOf
          (classicalG0InputsOfFundamentalClassData D hbig spine) V) p)) :
    ∀ i : Fin (d + 1),
      b i ∈ AlgebraicHodgeSubspace V
        (canonicalGenuineFamilyOf
          (classicalG0InputsOfFundamentalClassData D hbig spine) V) p :=
  packet_channels_algebraic_of_engine
    (classicalG0InputsOfFundamentalClassData D hbig spine) hC1
    (canonical_live_chart_discharge_of_gate_and_rankTwo_columns
      D hbig spine hpts hch2 hS2) V p d b

/-- **THE ENGINE'S FRONTIER.**  The constructed discharge plus C-1 close the
ENTIRE open-cell map of the registry at the gate-built record — the landed
`m3ChartHodgeFrontier_of_closure_gates` (`GSTChartHCArbitraryLive.lean:
243-259`): every chart of the family (dead charts for free by the corpus's
dead-stratum row, live charts by the discharge's Hodge face), at arbitrary
`V`. -/
theorem m3ChartHodgeFrontier_of_gate_discharge
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (hC1 : canonical_fiber_finiteness
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hpts : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Module.finrank ℚ
        (ClassicalHodgeFiber V
          (canonicalGenuineFamilyOf
            (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1 →
      Nonempty (CodimensionPoint V.X p))
    (hch2 : CanonicalRankTwoChannelCycleData
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hS2 : CanonicalRankTwoFoldSupply
      (classicalG0InputsOfFundamentalClassData D hbig spine)) :
    M3ChartHodgeFrontier
      (classicalG0InputsOfFundamentalClassData D hbig spine) :=
  m3ChartHodgeFrontier_of_closure_gates
    (classicalG0InputsOfFundamentalClassData D hbig spine) hC1
    (canonical_live_chart_discharge_of_gate_and_rankTwo_columns
      D hbig spine hpts hch2 hS2)

/-- **THE ENGINE'S BIGRADED VERDICT.**  The two closure gates of the
gate-built record — C-1 consumed, C-2 CONSTRUCTED — produce the record's
bigraded Betti-Hodge statement, the rational Hodge conjecture for the
family in Stage-2G normal form, through the protection engine
`hodge_of_closure_gates` itself: a discharge of C-2 at the record IS the
Hodge content, and this module supplies the discharge.  The M3 row's
terminal read. -/
theorem canonical_bigradedBettiHodge_of_gate_discharge
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (hC1 : canonical_fiber_finiteness
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hpts : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Module.finrank ℚ
        (ClassicalHodgeFiber V
          (canonicalGenuineFamilyOf
            (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1 →
      Nonempty (CodimensionPoint V.X p))
    (hch2 : CanonicalRankTwoChannelCycleData
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hS2 : CanonicalRankTwoFoldSupply
      (classicalG0InputsOfFundamentalClassData D hbig spine)) :
    canonical_bigradedBettiHodge
      (classicalG0InputsOfFundamentalClassData D hbig spine) :=
  hodge_of_closure_gates
    (classicalG0InputsOfFundamentalClassData D hbig spine) hC1
    (canonical_live_chart_discharge_of_gate_and_rankTwo_columns
      D hbig spine hpts hch2 hS2)

/-! ## §4 The rank-one column's receipts (the channel seam lives only at rank ≥ 2) -/

/-- **THE CHANNEL RECEIPTS AT A RANK-ONE CHART, FROM ONE SEED.**  At a chart
whose rational Hodge fiber is one-dimensional, ONE nonzero Hodge seed cycle
derives a cycle receipt for EVERY packet channel of ANY fiber basis: the
seed's class generates the fiber line (`finrank_eq_one_iff_of_nonzero'`,
the orientation `∃ c, c • v = x` — the corpus's green engine, CI-scar
`GSTG0DebtPn.lean:187`), and the scalar multiple of the seed cycle is the
channel's own cycle by linearity.  The channel data's rank-one leg is
seed-debt, nothing more. -/
theorem channel_receipts_of_finrank_one_seed
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p : Nat}
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hne : H.cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1)
    {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    ∀ i : Fin (d + 1), ∃ W : codimensionCycles V.X p,
      H.cycleClass p W = (b i).1 := by
  have hseed := seed_ne_zero_of_class_ne_zero hZ hne
  intro i
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero'
      (⟨H.cycleClass p Z, hZ⟩ : ClassicalHodgeFiber V H p) hseed).mp
      hrank (b i)
  refine ⟨c • Z, ?_⟩
  rw [map_smul]
  have hv := congrArg Subtype.val hc
  simpa using hv

/-- **THE RECORD'S RANK-ONE CHANNEL RECEIPTS, FROM THE GATE.**  At the
gate-built record, every rank-one live chart's channel receipts are FREE:
the born point-cycle seed of §0 (Hodge from the spine, nonzero from the
gate) generates the fiber line, and the channel receipts follow.  THE
CHANNEL SEAM LIVES ONLY AT RANK ≥ 2. -/
theorem record_channel_receipts_of_finrank_one
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p)
    (hrank : Module.finrank ℚ
      (ClassicalHodgeFiber V
        (canonicalGenuineFamilyOf
          (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1)
    {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V
        (canonicalGenuineFamilyOf
          (classicalG0InputsOfFundamentalClassData D hbig spine) V) p)) :
    ∀ i : Fin (d + 1), ∃ W : codimensionCycles V.X p,
      (canonicalGenuineFamilyOf
        (classicalG0InputsOfFundamentalClassData D hbig spine) V).cycleClass p
        W = (b i).1 :=
  channel_receipts_of_finrank_one_seed (codimensionPointCycle V.X p x)
    (record_pointCycle_class_is_hodge D hbig spine V p x)
    (record_pointCycle_class_ne_zero D hbig spine V p x) hrank b

/-- **THE WHOLE-CHANNEL FACE FROM THE TWO COLUMNS.**  The full channel data
of the record's family follows from the rank-≥2 column plus the points
bridge: the rank-one leg is derived from the gate's seeds (§4), the rank-≥2
leg is the named column.  The seam split, certified. -/
theorem canonical_channelCycleData_of_rankTwo_and_gate
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (hpts : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Module.finrank ℚ
        (ClassicalHodgeFiber V
          (canonicalGenuineFamilyOf
            (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1 →
      Nonempty (CodimensionPoint V.X p))
    (hch2 : CanonicalRankTwoChannelCycleData
      (classicalG0InputsOfFundamentalClassData D hbig spine)) :
    CanonicalChannelCycleData
      (classicalG0InputsOfFundamentalClassData D hbig spine) := by
  intro V p hlive
  by_cases hr : Module.finrank ℚ
      (ClassicalHodgeFiber V
        (canonicalGenuineFamilyOf
          (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1
  · obtain ⟨d, ⟨b⟩⟩ := hlive
    obtain ⟨x⟩ := hpts V p hlive hr
    exact ⟨d, b, record_channel_receipts_of_finrank_one
      D hbig spine V p x hr b⟩
  · exact hch2 V p hlive hr

/-- **THE RANK-ONE WORLD'S DISCHARGE (THE GREEN CORE).**  At the gate-built
record, if every live chart is rank one, the C-2 gate holds UNCONDITIONALLY
in the gate and the points bridge: the capacity branch fires at every live
chart from the born seed.  No channel seam, no fold seam — both are free at
rank one.  This is the arbitrary-V discharge in its fully green territory. -/
theorem canonical_live_chart_discharge_of_gate_rankOne
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (hpts : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Nonempty (CodimensionPoint V.X p))
    (hrank1 : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Module.finrank ℚ
        (ClassicalHodgeFiber V
          (canonicalGenuineFamilyOf
            (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1) :
    canonical_live_chart_discharge
      (classicalG0InputsOfFundamentalClassData D hbig spine) := by
  intro V p hb
  obtain ⟨x⟩ := hpts V p hb
  exact Or.inr (liveCapacityChart_of_finrank_one_seed
    (codimensionPointCycle V.X p x)
    (record_pointCycle_class_is_hodge D hbig spine V p x)
    (record_pointCycle_class_ne_zero D hbig spine V p x)
    (hrank1 V p hb))

/-- **THE SUBSUMPTION PREMISE, DERIVED.**  The landed rank-one territory
premise `CanonicalRankOneCharts`
(`GSTUniversalClosureHodgeSubsumption.lean:194-203` — consumed by
`universal_GSTHypothesis_of_rank_one_charts`, `:211-218`) is DERIVED at the
gate-built record from the seeds and the rank: the constructive direction of
the landed `rankOneCharts_of_hodge` route (`:226-253`), with the seed's
Hodge membership and nonvanishing green from the record's spine and the
gate's `point_ne_zero`. -/
theorem canonicalRankOneCharts_of_gate_rankOne
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (hpts : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Nonempty (CodimensionPoint V.X p))
    (hrank1 : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Module.finrank ℚ
        (ClassicalHodgeFiber V
          (canonicalGenuineFamilyOf
            (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1) :
    CanonicalRankOneCharts
      (classicalG0InputsOfFundamentalClassData D hbig spine) := by
  intro V p hb
  obtain ⟨x⟩ := hpts V p hb
  exact ⟨codimensionPointCycle V.X p x,
    record_pointCycle_class_is_hodge D hbig spine V p x,
    record_pointCycle_class_ne_zero D hbig spine V p x,
    hrank1 V p hb⟩

/-- **THE RANK-ONE WORLD, CERTIFIED BY THE ENGINE.**  On the rank-one
territory the whole M3 row collapses to the gate: C-1 plus the CONSTRUCTED
discharge enter `hodge_of_closure_gates` and the record's bigraded
Betti-Hodge statement is certified at arbitrary `V`.  The terminal read of
the rank-one column. -/
theorem canonical_bigradedBettiHodge_of_gate_rankOne
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology
        (g0A_analytification_unconditional V) (2 * p)) (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (hC1 : canonical_fiber_finiteness
      (classicalG0InputsOfFundamentalClassData D hbig spine))
    (hpts : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Nonempty (CodimensionPoint V.X p))
    (hrank1 : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hlive : RecordLiveChart
        (classicalG0InputsOfFundamentalClassData D hbig spine) V p),
      Module.finrank ℚ
        (ClassicalHodgeFiber V
          (canonicalGenuineFamilyOf
            (classicalG0InputsOfFundamentalClassData D hbig spine) V) p) = 1) :
    canonical_bigradedBettiHodge
      (classicalG0InputsOfFundamentalClassData D hbig spine) :=
  hodge_of_closure_gates
    (classicalG0InputsOfFundamentalClassData D hbig spine) hC1
    (canonical_live_chart_discharge_of_gate_rankOne D hbig spine hpts hrank1)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check record_pointCycle_class_eq_gate
#check record_pointCycle_class_is_hodge
#check record_pointCycle_class_ne_zero
#check chartHodgeStatement_of_channel_receipts
#check hcCellClosed_of_channel_receipts
#check CanonicalRankTwoChannelCycleData
#check CanonicalChannelCycleData
#check CanonicalRankTwoFoldSupply
#check canonical_liveFoldSupply_of_rankTwo
#check canonical_liveChartHC_of_channelCycleData
#check canonical_live_chart_discharge_of_channelCycleData_and_supply
#check canonical_live_chart_discharge_of_gate_and_rankTwo_columns
#check chartHodgeStatement_of_gate_discharge
#check packet_channels_algebraic_of_gate_discharge
#check m3ChartHodgeFrontier_of_gate_discharge
#check canonical_bigradedBettiHodge_of_gate_discharge
#check channel_receipts_of_finrank_one_seed
#check record_channel_receipts_of_finrank_one
#check canonical_channelCycleData_of_rankTwo_and_gate
#check canonical_live_chart_discharge_of_gate_rankOne
#check canonicalRankOneCharts_of_gate_rankOne
#check canonical_bigradedBettiHodge_of_gate_rankOne

-- the consumed corpus receipts (the construction rides these roots)
#check GSTG0CArbitraryWorld.ArbitraryFundamentalClassData
#check GSTG0CArbitraryWorld.classicalG0InputsOfFundamentalClassData
#check GSTCanonicalGenuineFamily.canonical_pointClass_is_hodge
#check GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf_cycleClass
#check GSTCanonicalGenuineFamily.canonicalGenuineHodgeDataOf
#check GSTAmbientRankOneClosure.liveCapacityChart_of_finrank_one_seed
#check GSTAmbientRankOneClosure.seed_ne_zero_of_class_ne_zero
#check GSTAmbientSuccessorFoldSupply.successorFold_rank_one_mem_span
#check GSTLiveChartCollapse.liveCapacityChart_iff
#check GSTUniversalClosureHodgeSubsumption.hodge_of_closure_gates
#check GSTUniversalClosureHodgeSubsumption.CanonicalRankOneCharts
#check GSTChartHCArbitraryLive.RecordLiveChart
#check GSTChartHCArbitraryLive.CanonicalLiveChartHC
#check GSTChartHCArbitraryLive.CanonicalLiveFoldSupply
#check GSTChartHCArbitraryLive.canonical_live_chart_discharge_of_liveChartHC_and_supply
#check GSTChartHCArbitraryLive.chartHodgeStatement_of_closure_gates_engine
#check GSTChartHCArbitraryLive.packet_channels_algebraic_of_engine
#check GSTChartHCArbitraryLive.m3ChartHodgeFrontier_of_closure_gates
#check GSTConstructibleHCRegistry.hcCellClosed_of_chartHodgeStatement
#check GSTUniversalGenuineClosure.canonical_fiber_finiteness
#check GSTUniversalGenuineClosure.canonical_live_chart_discharge

#print axioms record_pointCycle_class_eq_gate
#print axioms record_pointCycle_class_is_hodge
#print axioms record_pointCycle_class_ne_zero
#print axioms chartHodgeStatement_of_channel_receipts
#print axioms hcCellClosed_of_channel_receipts
#print axioms canonical_liveFoldSupply_of_rankTwo
#print axioms canonical_liveChartHC_of_channelCycleData
#print axioms canonical_live_chart_discharge_of_channelCycleData_and_supply
#print axioms canonical_live_chart_discharge_of_gate_and_rankTwo_columns
#print axioms chartHodgeStatement_of_gate_discharge
#print axioms packet_channels_algebraic_of_gate_discharge
#print axioms m3ChartHodgeFrontier_of_gate_discharge
#print axioms canonical_bigradedBettiHodge_of_gate_discharge
#print axioms channel_receipts_of_finrank_one_seed
#print axioms record_channel_receipts_of_finrank_one
#print axioms canonical_channelCycleData_of_rankTwo_and_gate
#print axioms canonical_live_chart_discharge_of_gate_rankOne
#print axioms canonicalRankOneCharts_of_gate_rankOne
#print axioms canonical_bigradedBettiHodge_of_gate_rankOne

end GSTChartHCArbitraryLiveDischarge

end -- noncomputable section

/-!
MODULE STATUS (R9-V16 — the live-chart discharge at arbitrary V, M3's row).
Every theorem is a composition of kernel-green corpus pieces plus ONE new
glue law (§1's channel law: `Basis.sum_repr` + `map_sum` + the fiber-sum
value bridge + `LinearMap.mem_range` — every ingredient corpus-precedented).
The consumed roots: the arbitrary-V gate and its record constructor
(`GSTG0CArbitraryWorld`), the landed arbitrary-V assembly
(`GSTChartHCArbitraryLive`, R6-D08), the rank-one engines
(`GSTAmbientRankOneClosure`, `GSTAmbientSuccessorFoldSupply`), the collapse
(`GSTLiveChartCollapse`), the protection engine
(`GSTUniversalClosureHodgeSubsumption`), the registry
(`GSTConstructibleHCRegistry`), the gates (`GSTUniversalGenuineClosure`).
ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new postulates;
expected basis of every receipt above: `[propext, Classical.choice,
Quot.sound]`.

THE DISCHARGE LEDGER (after this module):

| Live-chart column | State |
|---|---|
| rank-one charts, points present | GREEN from the gate (§0 + §4: capacity branch derived, fold supply free) |
| rank-≥2 charts | TWO named seams: `CanonicalRankTwoChannelCycleData` (the D06-templated Hodge face) + `CanonicalRankTwoFoldSupply` (the M4 operator face) |
| the points bridge at rank-one charts | named (`hpts`; R9-V10 §5 seam 3) |
| C-1 at arbitrary V | consumed openly (`hC1`; the M2 row) |

REGISTRATION NOTE: register as a NEW ROOT of the campaign library (append
`"GSTChartHCArbitraryLiveDischarge"` to the roots list in lakefile.toml);
the import cone is inside the landed assembly module's cone plus the gate
module's cone (all registered roots), so no checked lane's closure changes;
regenerate the module inventory (scripts/gst-proof/import-map.py) in the
same commit.
-/
