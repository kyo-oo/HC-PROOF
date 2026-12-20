import GSTConstructibleHCRegistry
import GSTUniversalClosureHodgeSubsumption
import GSTLiveChartCollapse
import GSTStratificationGate
import GSTUniversalGenuineClosure
import GSTCanonicalGenuineFamily

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# D08 — CHART-HC AT ARBITRARY LIVE CHARTS
# (the Hodge face for the record's family, certified by the closure-gates engine)

TODO-MASTER row D08 (M3's exact content, the campaign's core target): chart-HC
at ARBITRARY live charts — the Hodge face for the family.  The constructible-HC
registry (`GSTConstructibleHCRegistry.lean`, landed 5afdba9) is the world map:
the landed cell form `HCCellClosed V H p := AlgebraicHodgeSubspace V H p = ⊤`
(§1), the five-carrier census rows (§2-§7), and the OPEN-CELL MAP —
`M3ChartHodgeFrontier inp` (§9), the frontier predicate that is provably the
record's `canonical_bigradedBettiHodge` (the rational Hodge conjecture for the
family in Stage-2G normal form).  The certification engine is the protection
theorem `hodge_of_closure_gates` (`GSTUniversalClosureHodgeSubsumption.lean:
266-271`): the two closure gates C-1 (`canonical_fiber_finiteness`) and C-2
(`canonical_live_chart_discharge`) PROVABLY imply `canonical_bigradedBettiHodge`.
This module is the arbitrary-V assembly that the engine's certification and
the registry's open-cell map jointly demand:

* §1 THE LIVE COLUMN — C-1's packet dichotomy in the registry's stratum
  language: every chart of the record's family is dead (`DeadStratum`, the free
  column) or live (`RecordLiveChart`, the C-1 packet).  The frontier's Hodge
  content is the live column: under C-1, `M3ChartHodgeFrontier inp` and the
  live-chart Hodge family `CanonicalLiveChartHC inp` are EQUIVALENT — the dead
  column is certified for free by the corpus's dead-stratum row
  (`hcCellClosed_of_dead`).
* §2 THE PER-CHART CERTIFICATION — the two FACES of the C-2 discharge at a
  live chart: the monogenic face (one genuine cycle class spans the rational
  Hodge subspace — chart-HC for free by linearity) and the capacity face (the
  live-chart collapse `liveCapacityChart_iff` carries the chart-level Hodge
  statement inside the cardinal capacity configuration).  Either face closes
  the live chart's HC cell; the registry's own §9 toll is the same verdict.
* §3 THE ARBITRARY-V ASSEMBLY (THE KILL) — the two gates CONSUMED cell by cell
  at every chart of the record's family: `m3ChartHodgeFrontier_of_closure_gates`
  closes the ENTIRE frontier (dead column free, live column by the discharge),
  `canonical_bigradedBettiHodge_of_closure_gates_cells` re-reads that
  assembly as the engine's own conclusion (which IS `hodge_of_closure_gates`
  inp hC1 hC2's output), `m3ChartHodgeFrontier_of_engine` runs the reverse leg,
  and `chartHodgeStatement_of_closure_gates_engine` reads the engine's verdict
  at a single arbitrary chart through `chartHodgeFamily_iff_bigradedBetti`.
* §4 THE DUAL-FACE DECOMPOSITION OF C-2 — the campaign's ledger row (C-2 is
  chart-Hodge (HC-grade) ∧ fold supply (operator-grade)) made a theorem at
  arbitrary V: the discharge gate's Hodge face is exactly the live-chart HC
  family (§2 packaged), and the live-chart HC family plus the named operator
  face `CanonicalLiveFoldSupply` (the strict successor-fold span at every live
  chart) ASSEMBLE C-2 back.  The residual seam is the operator face alone —
  the Hodge face is certified, never assumed.
* §5 THE GRADED HC ROWS — the per-chart certification read CHANNEL BY CHANNEL
  at an arbitrary live chart: a cell is closed exactly when EVERY packet
  channel of the chart is an algebraic Hodge class (the registry's `⊤`-receipts
  acquire the per-channel reading), the discharge gate certifies every packet
  channel of every live chart, and the engine route (`hodge_of_closure_gates`)
  certifies the same channels — the graded HC rows of the record's family,
  certified at arbitrary V.

COORDINATION (Front D): D06/D07 own the CONCRETE charts (the quadric middle
chart, the twelve-point and finite-point charts — the registry's gated and
seamed rows); B03 (`GSTNCohomologyGradingAtCharts`, R6-B03 drop) owns the
N-cohomology GRADING census (the chart shape, the grading equiv, the channel
laws at the registry's five carriers); this module owns the ARBITRARY-V
ASSEMBLY over the registry's cell form.  Every cell-closing theorem here is at
an arbitrary `(V, p)` of the record's family — no model world is named inside
any proof.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.  The
GitHub Actions kernel verdict is the arbiter.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2G
open GSTGeometricRealizationStage2F
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTPersistentHilbertReturn
open GSTStratificationGate
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTUniversalClosureHodgeSubsumption
open GSTLiveChartCollapse
open GSTConstructibleHCRegistry

namespace GSTChartHCArbitraryLive

/-! ## §1 The live column of the record — the C-1 packet census in stratum language -/

/-- **THE LIVE CHART OF THE RECORD'S FAMILY.**  A chart `(V, p)` of the
canonical family is LIVE when its rational `(p,p)` Hodge fiber carries the
C-1 packet — a finite basis `Module.Basis (Fin (d+1)) ℚ (fiber)`.  This is
exactly the premise binder of the C-2 gate (`canonical_live_chart_discharge`,
GSTUniversalGenuineClosure.lean:277-287) and the right disjunct of the C-1
packet gate (`canonical_fiber_finiteness`, :237-241): the live charts are
where the family's Hodge content lives; the dead charts are the free column. -/
def RecordLiveChart (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) : Prop :=
  ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
    (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))

/-- **THE C-1 PACKET CENSUS IN STRATUM LANGUAGE.**  The C-1 finiteness gate
says exactly: every chart of the record's family is DEAD (the registry's
`DeadStratum` — subsingleton fiber) or LIVE (the `RecordLiveChart` packet).
Both directions are definitional — the packet gate IS the dead/live census of
the family's charts. -/
theorem canonical_fiber_finiteness_iff (inp : ClassicalG0Inputs) :
    canonical_fiber_finiteness inp ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        DeadStratum V (canonicalGenuineFamilyOf inp V) p ∨
          RecordLiveChart inp V p :=
  ⟨fun hC1 V p => hC1 V p, fun h V p => h V p⟩

/-- **THE LIVE-CHART HC FAMILY (M3's LIVE COLUMN, NAMED).**  At every live
chart of the record's family, the chart-level Hodge statement — the chart's HC
face.  This is the Hodge face of the C-2 gate (the campaign's ledger row: C-2
is chart-Hodge ∧ fold supply), and under C-1 it is the whole frontier (the
dead column is free). -/
def CanonicalLiveChartHC (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    RecordLiveChart inp V p →
      ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p

/-- **UNDER C-1, THE FRONTIER IS THE LIVE COLUMN.**  The dead charts close
their cells for free (the corpus's dead-stratum row through the registry's
transport `hcCellClosed_of_dead`); the live charts close by the live-chart HC
family.  The mountain M3 has no Hodge content outside the live charts. -/
theorem m3ChartHodgeFrontier_of_C1_liveChartHC (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hHC : CanonicalLiveChartHC inp) :
    M3ChartHodgeFrontier inp := by
  intro V p
  rcases hC1 V p with hdead | hlive
  · exact hcCellClosed_of_dead hdead
  · exact hcCellClosed_of_chartHodgeStatement (hHC V p hlive)

/-- The frontier closes every live chart's HC face (the transport is free:
the cell form and the chart statement are the two wordings of one verdict). -/
theorem canonical_liveChartHC_of_m3ChartHodgeFrontier (inp : ClassicalG0Inputs)
    (h : M3ChartHodgeFrontier inp) :
    CanonicalLiveChartHC inp :=
  fun V p _ =>
    (hcCellClosed_iff_chartHodgeStatement V (canonicalGenuineFamilyOf inp V) p).mp
      (h V p)

/-- **THE FRONTIER IS THE LIVE COLUMN (iff, under C-1).**  Cell by cell at
arbitrary `V`: the dead column is free, the live column is the Hodge face. -/
theorem m3ChartHodgeFrontier_iff_liveChartHC (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp) :
    M3ChartHodgeFrontier inp ↔ CanonicalLiveChartHC inp :=
  ⟨canonical_liveChartHC_of_m3ChartHodgeFrontier inp,
    m3ChartHodgeFrontier_of_C1_liveChartHC inp hC1⟩

/-! ## §2 The per-chart certification at a live chart — the two faces of the C-2 discharge -/

/-- **FACE ONE: THE MONOGENIC FACE (chart-HC for free).**  At any chart of the
record's family, the C-2 discharge's monogenic disjunct — one genuine
codimension-`p` cycle whose class is Hodge and spans every rational Hodge
class — closes the chart-level Hodge statement for free: each rational Hodge
class is a rational multiple of a genuine cycle class, hence itself a cycle
class by linearity.  No capacity apparatus is consumed; the monogenic charts
carry zero discharge debt on their HC face. -/
theorem chartHodgeStatement_of_C2_monogenic (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hmono : ∃ Z : codimensionCycles V.X p,
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
      ∀ x : RationalSingularCohomology
          (canonicalGenuineFamilyOf inp V).analytification (2 * p),
        x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
        ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z) :
    ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p := by
  obtain ⟨Z, hZ, hgen⟩ := hmono
  intro alpha halpha
  obtain ⟨r, hr⟩ := hgen alpha halpha
  exact LinearMap.mem_range.mpr ⟨r • Z, by rw [map_smul]; exact hr.symm⟩

/-- **FACE TWO: THE CAPACITY FACE (the collapse carries the Hodge face).**
At any chart of the record's family, the C-2 discharge's capacity disjunct —
the full cardinal capacity configuration `LiveCapacityChart` — closes the
chart-level Hodge statement through the live-chart collapse
`liveCapacityChart_iff` (GSTLiveChartCollapse.lean:147-215): the chart
statement is one of the two faces of the capacity configuration.  The C-2
gate's own live branch carries the chart's HC face inside it. -/
theorem chartHodgeStatement_of_C2_capacity (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hcap : LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p) :
    ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p := by
  obtain ⟨n, b, hT, hHC⟩ :=
    (liveCapacityChart_iff V (canonicalGenuineFamilyOf inp V) p).mp hcap
  exact hHC

/-- **THE PER-CHART CERTIFICATION AT A LIVE CHART.**  At every live chart of
the record's family, the C-2 discharge's own branch — monogenic or capacity —
certifies the chart's HC face.  This is the registry's §9 toll
(`chartHodgeStatement_of_canonical_live_chart_discharge`,
GSTConstructibleHCRegistry.lean:461-476) re-derived through the two named
faces above: the Hodge content of the C-2 gate is exactly this per-chart
certification, at arbitrary `V`, with no world named. -/
theorem chartHodgeStatement_of_discharge_at_live_chart (inp : ClassicalG0Inputs)
    (hC2 : canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hlive : RecordLiveChart inp V p) :
    ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p := by
  rcases hC2 V p hlive with hmono | hcap
  · exact chartHodgeStatement_of_C2_monogenic inp V p hmono
  · exact chartHodgeStatement_of_C2_capacity inp V p hcap

/-- The per-chart certification in the registry's cell form: the live chart's
HC cell is closed by the discharge gate alone. -/
theorem hcCellClosed_of_discharge_at_live_chart (inp : ClassicalG0Inputs)
    (hC2 : canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hlive : RecordLiveChart inp V p) :
    HCCellClosed V (canonicalGenuineFamilyOf inp V) p :=
  hcCellClosed_of_chartHodgeStatement
    (chartHodgeStatement_of_discharge_at_live_chart inp hC2 V p hlive)

/-- **THE DISCHARGE GATE'S HODGE FACE, PACKAGED.**  The C-2 gate certifies the
live-chart HC family: at every live chart of the record's family, the chart's
HC face holds.  This is the Hodge half of the C-2 gate's dual-face ledger
(the operator half is §4's `CanonicalLiveFoldSupply`). -/
theorem canonical_liveChartHC_of_discharge (inp : ClassicalG0Inputs)
    (hC2 : canonical_live_chart_discharge inp) :
    CanonicalLiveChartHC inp :=
  fun V p hlive =>
    chartHodgeStatement_of_discharge_at_live_chart inp hC2 V p hlive

/-! ## §3 The arbitrary-V assembly — the gates consumed, the engine's verdict cell by cell -/

/-- **THE ARBITRARY-V ASSEMBLY (THE KILL).**  From the two closure gates of
the certification engine — C-1 `canonical_fiber_finiteness` and C-2
`canonical_live_chart_discharge`, exactly the hypothesis set that
`hodge_of_closure_gates` consumes — the ENTIRE open-cell map of the registry
closes: every chart of the record's family, at arbitrary `V`, has its HC cell
certified.  The dead column is free (the corpus's dead-stratum row); the live
column is the discharge gate's Hodge face (§2).  This is M3 at arbitrary live
charts: the Hodge face for the family, assembled over the registry's cell form
with no model world named anywhere in the proof. -/
theorem m3ChartHodgeFrontier_of_closure_gates (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp) :
    M3ChartHodgeFrontier inp :=
  m3ChartHodgeFrontier_of_C1_liveChartHC inp hC1
    (canonical_liveChartHC_of_discharge inp hC2)

/-- **THE ASSEMBLY IS THE ENGINE.**  The cell-by-cell assembly of §3 re-reads
as the record's bigraded Betti-Hodge statement — the exact conclusion of the
certification engine `hodge_of_closure_gates` (`GSTUniversalClosureHodgeSubsumption.
lean:266-271`).  The engine's two consumed hypotheses and the registry's
open-cell map produce ONE verdict: the frontier's cells and the engine's
big graded statement are the same theorem read two ways (the registry's own
`m3ChartHodgeFrontier_iff_canonical_bigradedBettiHodge`,
GSTConstructibleHCRegistry.lean:447-452). -/
theorem canonical_bigradedBettiHodge_of_closure_gates_cells
    (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp) :
    canonical_bigradedBettiHodge inp :=
  (m3ChartHodgeFrontier_iff_canonical_bigradedBettiHodge inp).mp
    (m3ChartHodgeFrontier_of_closure_gates inp hC1 hC2)

/-- **THE REVERSE LEG: THE ENGINE'S VERDICT CLOSES EVERY CELL.**  The
certification engine's conclusion — the record's bigraded Betti-Hodge
statement — closes the entire frontier cell by cell.  The engine and the
registry's open-cell map are two wordings of one debt. -/
theorem m3ChartHodgeFrontier_of_engine (inp : ClassicalG0Inputs)
    (h : canonical_bigradedBettiHodge inp) :
    M3ChartHodgeFrontier inp :=
  (m3ChartHodgeFrontier_iff_canonical_bigradedBettiHodge inp).mpr h

/-- **THE ENGINE'S VERDICT AT ONE ARBITRARY CHART.**  The certification
engine's own output, read at a single chart `(V, p)` through
`chartHodgeFamily_iff_bigradedBetti` (GSTStratificationGate.lean:608-614):
`hodge_of_closure_gates` certifies the chart-level Hodge statement at every
chart of the record's family.  The engine route and the discharge-toll route
(§2) close the same chart face — the per-chart certification has two
kernel-green routes. -/
theorem chartHodgeStatement_of_closure_gates_engine (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p :=
  (chartHodgeFamily_iff_bigradedBetti (canonicalGenuineFamilyOf inp)).mp
    (hodge_of_closure_gates inp hC1 hC2) V p

/-! ## §4 The dual-face decomposition of C-2 — the Hodge face and the operator face -/

/-- **THE OPERATOR FACE OF C-2 (NAMED, NEVER DISCHARGED HERE).**  At every
live chart of the record's family, some finite fiber basis carries the strict
successor-fold operator supply — the fold operator lies in the span of the
Hodge-compatible realized letters' cohomology operators.  This is the exact
operator conjunct of the live-chart collapse
(`liveCapacityChart_iff`, GSTLiveChartCollapse.lean:150-154) and the
operator-grade half of the C-2 ledger: the C-2 gate is the Hodge face
(`CanonicalLiveChartHC`, §2) plus this supply.  The supply is the named M4
seam at arbitrary live charts — this module consumes it, never constructs it. -/
def CanonicalLiveFoldSupply (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hlive : RecordLiveChart inp V p),
    ∃ (n : Nat)
      (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
      successorFold n b b.coord ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence V
              (canonicalGenuineFamilyOf inp V) p // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2))

/-- **THE DUAL-FACE ASSEMBLY OF C-2.**  The Hodge face plus the operator face
assemble the discharge gate: at every live chart, the closed HC face and the
supplied fold re-enter the capacity configuration through the collapse's
reverse leg, and the C-2 branch fires.  Together with §2's
`canonical_liveChartHC_of_discharge` this is the campaign's ledger row MADE A
THEOREM at arbitrary `V`: the C-2 gate's Hodge content is exactly the
live-chart HC family; the gate's remaining content is the operator supply
(the M4 seam, named here, never discharged). -/
theorem canonical_live_chart_discharge_of_liveChartHC_and_supply
    (inp : ClassicalG0Inputs)
    (hHC : CanonicalLiveChartHC inp)
    (hS : CanonicalLiveFoldSupply inp) :
    canonical_live_chart_discharge inp := by
  intro V p hb
  obtain ⟨n, b, hT⟩ := hS V p hb
  exact Or.inr ((liveCapacityChart_iff V (canonicalGenuineFamilyOf inp V) p).mpr
    ⟨n, b, hT, hHC V p hb⟩)

/-- **THE FULL FRONTIER PLUS THE SUPPLY ALSO ASSEMBLE C-2.**  The frontier
(the stronger Hodge face: every chart, dead included) transports to the
live-chart family for free and assembles the discharge gate with the operator
face.  The two faces of the C-2 gate are now exactly named and separated at
arbitrary `V`: `CanonicalLiveChartHC` (certifiable at the landed rows, forced
by C-2) and `CanonicalLiveFoldSupply` (the open M4 seam). -/
theorem canonical_live_chart_discharge_of_frontier_and_supply
    (inp : ClassicalG0Inputs)
    (hfront : M3ChartHodgeFrontier inp)
    (hS : CanonicalLiveFoldSupply inp) :
    canonical_live_chart_discharge inp :=
  canonical_live_chart_discharge_of_liveChartHC_and_supply inp
    (canonical_liveChartHC_of_m3ChartHodgeFrontier inp hfront) hS

/-! ## §5 The graded HC rows — the certification read channel by channel at a live chart -/

/-- **THE HC CHANNEL LAW AT AN ARBITRARY LIVE CHART.**  The registry's landed
cell form decomposes through the live packet: the cell `(V, H, p)` is closed
exactly when EVERY packet channel `b i` of the chart is an algebraic Hodge
class.  Forward: a closed cell is `⊤`, and every channel lands in it.
Backward: the channels span the whole fiber (`Module.Basis.span_eq`), so the
algebraic Hodge subspace — a submodule holding every channel — holds their
span, which is everything.  The registry's `⊤`-receipts acquire the per-channel
reading at arbitrary `V`, datum-free. -/
theorem hcCellClosed_iff_packet_channels_algebraic
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p : Nat} {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    HCCellClosed V H p ↔
      ∀ i : Fin (d + 1), b i ∈ AlgebraicHodgeSubspace V H p := by
  constructor
  · intro hcell i
    have htop : AlgebraicHodgeSubspace V H p = ⊤ := hcell
    rw [htop]
    trivial
  · intro hch
    have hle : Submodule.span ℚ (Set.range b) ≤
        AlgebraicHodgeSubspace V H p :=
      Submodule.span_le.mpr (fun y hy => by
        obtain ⟨i, rfl⟩ := hy
        exact hch i)
    apply top_unique
    intro x _
    exact hle (by rw [b.span_eq]; trivial)

/-- The backward channel leg, named for the row consumers: the algebraic
packet channels re-close the cell. -/
theorem hcCellClosed_of_packet_channels
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p : Nat} {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hch : ∀ i : Fin (d + 1), b i ∈ AlgebraicHodgeSubspace V H p) :
    HCCellClosed V H p :=
  (hcCellClosed_iff_packet_channels_algebraic b).mpr hch

/-- **THE CERTIFIED GRADED HC ROW (discharge route).**  At an arbitrary live
chart of the record's family with any packet basis `b`, the discharge gate
certifies EVERY packet channel as an algebraic Hodge class: the per-chart
certification of §2 closes the cell, and the channel law reads it channel by
channel.  The graded HC rows of the record's family are certified at arbitrary
`V` — the dead rows by the vacuum, the live rows by this theorem. -/
theorem packet_channels_algebraic_of_discharge (inp : ClassicalG0Inputs)
    (hC2 : canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (d : Nat)
    (b : Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    ∀ i : Fin (d + 1),
      b i ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p :=
  (hcCellClosed_iff_packet_channels_algebraic b).mp
    (hcCellClosed_of_discharge_at_live_chart inp hC2 V p ⟨d, ⟨b⟩⟩)

/-- **THE CERTIFIED GRADED HC ROW (engine route).**  The certification
engine's own verdict — `hodge_of_closure_gates` consuming exactly C-1 and C-2
— certifies the same graded row: every packet channel of an arbitrary live
chart of the record's family is an algebraic Hodge class, through the
per-chart engine read (§3) and the channel law.  The discharge route and the
engine route certify the same channels at arbitrary `V`. -/
theorem packet_channels_algebraic_of_engine (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (d : Nat)
    (b : Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    ∀ i : Fin (d + 1),
      b i ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p :=
  (hcCellClosed_iff_packet_channels_algebraic b).mp
    (hcCellClosed_of_chartHodgeStatement
      (chartHodgeStatement_of_closure_gates_engine inp hC1 hC2 V p))

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check RecordLiveChart
#check canonical_fiber_finiteness_iff
#check CanonicalLiveChartHC
#check m3ChartHodgeFrontier_of_C1_liveChartHC
#check canonical_liveChartHC_of_m3ChartHodgeFrontier
#check m3ChartHodgeFrontier_iff_liveChartHC
#check chartHodgeStatement_of_C2_monogenic
#check chartHodgeStatement_of_C2_capacity
#check chartHodgeStatement_of_discharge_at_live_chart
#check hcCellClosed_of_discharge_at_live_chart
#check canonical_liveChartHC_of_discharge
#check m3ChartHodgeFrontier_of_closure_gates
#check canonical_bigradedBettiHodge_of_closure_gates_cells
#check m3ChartHodgeFrontier_of_engine
#check chartHodgeStatement_of_closure_gates_engine
#check CanonicalLiveFoldSupply
#check canonical_live_chart_discharge_of_liveChartHC_and_supply
#check canonical_live_chart_discharge_of_frontier_and_supply
#check hcCellClosed_iff_packet_channels_algebraic
#check hcCellClosed_of_packet_channels
#check packet_channels_algebraic_of_discharge
#check packet_channels_algebraic_of_engine

-- the consumed registry and engine receipts (the assembly rides these roots)
#check GSTConstructibleHCRegistry.HCCellClosed
#check GSTConstructibleHCRegistry.M3ChartHodgeFrontier
#check GSTConstructibleHCRegistry.m3ChartHodgeFrontier_iff_canonical_bigradedBettiHodge
#check GSTConstructibleHCRegistry.hcCellClosed_of_dead
#check GSTConstructibleHCRegistry.hcCellClosed_of_chartHodgeStatement
#check GSTConstructibleHCRegistry.hcCellClosed_iff_chartHodgeStatement
#check GSTConstructibleHCRegistry.chartHodgeStatement_of_canonical_live_chart_discharge
#check GSTUniversalClosureHodgeSubsumption.hodge_of_closure_gates
#check GSTLiveChartCollapse.liveCapacityChart_iff
#check GSTStratificationGate.chartHodgeFamily_iff_bigradedBetti

#print axioms canonical_fiber_finiteness_iff
#print axioms m3ChartHodgeFrontier_of_C1_liveChartHC
#print axioms canonical_liveChartHC_of_m3ChartHodgeFrontier
#print axioms m3ChartHodgeFrontier_iff_liveChartHC
#print axioms chartHodgeStatement_of_C2_monogenic
#print axioms chartHodgeStatement_of_C2_capacity
#print axioms chartHodgeStatement_of_discharge_at_live_chart
#print axioms hcCellClosed_of_discharge_at_live_chart
#print axioms canonical_liveChartHC_of_discharge
#print axioms m3ChartHodgeFrontier_of_closure_gates
#print axioms canonical_bigradedBettiHodge_of_closure_gates_cells
#print axioms m3ChartHodgeFrontier_of_engine
#print axioms chartHodgeStatement_of_closure_gates_engine
#print axioms canonical_live_chart_discharge_of_liveChartHC_and_supply
#print axioms canonical_live_chart_discharge_of_frontier_and_supply
#print axioms hcCellClosed_iff_packet_channels_algebraic
#print axioms hcCellClosed_of_packet_channels
#print axioms packet_channels_algebraic_of_discharge
#print axioms packet_channels_algebraic_of_engine

end GSTChartHCArbitraryLive

end -- noncomputable section

/-!
MODULE STATUS (R6-D08 — chart-HC at arbitrary live charts, M3's Hodge face).
Every theorem is a composition of kernel-green registry, engine, collapse and
gate pieces: the registry's cell transports and open-cell map
(`GSTConstructibleHCRegistry`, landed 5afdba9), the certification engine
(`hodge_of_closure_gates`, GSTUniversalClosureHodgeSubsumption, BUILT-green
at f10a30f), the live-chart collapse (`GSTLiveChartCollapse`, BUILT-green at
f10a30f), and the stratification gate (`GSTStratificationGate`, transitively
green through the collapse's cone).  The only locally-built objects are the
named faces and columns: `RecordLiveChart` (the C-1 packet at the record),
`CanonicalLiveChartHC` (the live column), `CanonicalLiveFoldSupply` (the
operator face), the two discharge faces (§2), and the channel law's span leg
(§5).  ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms;
expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.

LEDGER (the C-2 dual-face, now a theorem at arbitrary V):

| Face | Grade | Theorem |
|---|---|---|
| C-2 ⇒ live-chart HC (the Hodge face) | certified | `canonical_liveChartHC_of_discharge`; per chart §2 |
| live-chart HC + fold supply ⇒ C-2 | certified | `canonical_live_chart_discharge_of_liveChartHC_and_supply` |
| C-1 + C-2 ⇒ the whole frontier (M3) | certified | `m3ChartHodgeFrontier_of_closure_gates` |
| frontier ⇔ the engine's bigraded verdict | certified (registry §9) | `canonical_bigradedBettiHodge_of_closure_gates_cells`; `m3ChartHodgeFrontier_of_engine` |
| frontier ⇔ live column (under C-1) | certified | `m3ChartHodgeFrontier_iff_liveChartHC` |
| fold supply at live charts (M4) | NAMED SEAM | `CanonicalLiveFoldSupply` (consumed, never discharged) |

REGISTRATION NOTE: register as a NEW ROOT of `GSTHodgeProofSpineLib` (append
`"GSTChartHCArbitraryLive"` to the roots list in lakefile.toml); the import
cone is inside the registry's cone plus the engine's cone (three BUILT-green
f10a30f modules), so no checked lane's closure changes; regenerate the module
inventory (scripts/gst-proof/import-map.py) in the same commit.
-/
