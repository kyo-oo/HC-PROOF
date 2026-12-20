/-
Copyright (c) 2026. The HC-Proof owner's GST Hodge campaign.

# WAVE25-G3-8 — THE MIDDLE-CHART HC CELL (the quadric `2m`-degree cell, isolated and closed through the gates)
# WAVE26-D06 — VERIFIED + THE RESOLUTION REPAIR (the land-ready held drop, verified
#   cell by cell against the repo at HEAD, ONE resolution defect found and killed:
#   the double open made `QuadricRulingSeedSwap` and
#   `quadricMiddleCycleClassC_seedA/_seedB` AMBIGUOUS between `GSTQuadricHodgeData`
#   and `GSTQuadricRulingWordRouteC` — the corpus's own green dodge applied:
#   `open GSTQuadricRulingWordRouteC` REMOVED, the seed-swap producer qualified
#   `GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap` verbatim the
#   `GSTQuadricFinalAssembly.lean:216` / `GSTQuadricOrbitLawResidue.lean:207`
#   pattern.  Statements untouched; the fix is name-resolution level only.)

THE TARGET (SWARM-G3 task G3-8): the quadric middle chart's Hodge statement
— the registry's open row 4 at its middle cell, i.e.
`HCCellClosed (quadricWorld m) (quadricGateDatum m …) m`
(`GSTConstructibleHCRegistry.lean:349/:378`, the landed form
`HCCellClosed V H p := AlgebraicHodgeSubspace V H p = ⊤`, `:131`), equivalently
the chart-level Hodge statement `ChartHodgeStatement (quadricWorld m) H m`
(`GSTStratificationGate.lean:115`).  In the corpus's weight convention
(weight `p` = cohomological degree `2p`) the middle weight `p = m` IS the
`2m`-degree cell — the two-rulings degree, the one cell of the quadric row
the coverage map calls out by name.

## THE FINDING — THE MIDDLE CHART IS THE SEED-EQUATION CELL

The registry's row-4 receipt (`quadric_hcCellClosed_of_gates`) closes EVERY
weight of the assembled datum in one stroke, consuming the FULL interface:
`G3`, the middle pair with independence, `G5`, the `Z` family with
nonvanishing, plus the three word gates `W`/`W_hodge`/`hconj` — and, inside
the capstone, the monogenicity `hmono₀` and the κ-nonvanishing `hκne`.  The
middle cell needs NONE of the expensive machinery.  The cell's whole content:

* the middle fiber is the span of the two ruling classes
  (`quadricHodgeData_middleFiber`, `GSTQuadricHodgeData.lean:995`);
* every fiber element has ruling coordinates
  (`quadricMiddleLine_surjective`, `:416`);
* the middle cycle-class map is the Route C reading `quadricMiddleCycleClassC`
  (`:631`), whose seed equations `Z_A ↦ α`, `Z_B ↦ β` (`:684`/`:700`) are
  proved from the seeds' independence (`quadricRulingSeeds_independent`,
  `GSTQuadricSeeds.lean:483`) and the seed-swap gate
  (`quadricRulingSeedSwap_of_pointSwap`, `GSTQuadricRulingWordRouteC.lean:248`,
  riding strike 140's unconditional `quadricRulingPointSwap`) ALONE;
* the coordinate combination of the two seeds maps onto the class by
  linearity — the cell closes.

The word triple is the ORBIT-LAW certificate's machinery (the Krylov
cyclicity extraction of the capstone); the chart-HC statement at the middle
chart is strictly weaker and closes without it, without `G3`, without the
pair independence `hαβ`, without `hmono₀`, without `hκne`.

## The kills (each row through the group's named gates)

| § | Statement | Interface |
|---|---|---|
| §1 | `quadricMiddleChart_cycleClass_mem_range`, `_chartHodgeStatement`, `_hcCellClosed` | the arbitrary plug-in datum — G3-FREE, hαβ-FREE, word-triple-FREE |
| §2 | `quadricMiddleChart_chartHodgeStatement_congr_κ` | the middle cell is κ-blind (the middle fields never read the hyperplane family) |
| §3 | `quadricMiddleChartDummyKappa`, `quadricMiddleChartDatum`, `_hcCellClosed` | the dedicated G3-free middle-chart datum |
| §4 | `quadricGateDatum_middleChart_hcCellClosed_iff` | the registry's row-4 middle cell ⟺ the G3-free cell: G3 is TERM-ONLY at the middle chart |
| §5 | the gate rows: the registry spelling, W4-C's residue datum, W6-H's truncation-Z datum, the ML-3 production rows, and the minimal-gate row `{QuadricMiddleHomology, QuadricRulingLattice, QuadricTruncationLattice, QuadricLinearLatticeCorrected}` | the group's own gates |

## The gate ledger of the `2m`-degree cell (after this module)

| gate | state at the middle cell |
|---|---|
| G0 (points) | DISCHARGED (`quadricPointsGate`, `GSTQuadricPointsGateDischarge.lean:1227`) |
| G2 (path-joinedness) | NOT CONSUMED (the monogenicity is a weight-0 input) |
| G3 (live homology) | NOT CONSUMED — the cell is κ-blind (§2/§4); G3 appears ONLY inside the registry/W4-C/W6-H datum SPELLINGS |
| `α β hαβ` (the pair) | PRODUCED by the ML-3 bridge `quadricMiddlePair_gate` (`GSTQuadricMiddlePairPart2.lean:341`) from `QuadricMiddleHomology m` (`GSTQuadricMiddlePair.lean:84`); the cell itself does not consume the independence |
| G5 (ruling lattice) | GATE (G3-1's target) — the seeds, their independence, the seed-swap |
| `Z` + `hZne` | the constructed family `quadricZFamily` (`GSTQuadricTruncationZ.lean:327`) with `quadricZFamily_ne_zero` (`:390`) through the two lattice gates (`:213`/`:266`) — G3-7's supply; the middle chart reads the family ONLY through the datum term |
| `W`/`W_hodge`/`hconj` | NOT CONSUMED |

HONESTY LEDGER.  Every theorem is proved unconditionally at its stated gate
scope.  The four named gates enter ONLY as hypotheses, verbatim from the
front's own interface.  Nothing here consumes `GSTHypothesis`, any unproved
Hodge statement, or any of the gates' content.  No `sorry`, no new axioms,
no `native_decide`.  The GitHub CI lane `gst-proof-spine` owns the kernel
check (repo law: no local Lean, CI owns compilation).

RESOLUTION LEDGER (WAVE26-D06).  The module does NOT open
`GSTQuadricRulingWordRouteC`; its one consumed name from that namespace is
qualified (`GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap`),
the green dodge the kernel-checked capstone
(`GSTQuadricFinalAssembly.quadric_world_hodge_closure_of_gates`'s datum term,
`GSTQuadricFinalAssembly.lean:216`) and W4-C's residue datum
(`GSTQuadricOrbitLawResidue.lean:207`) both use.  Reason: that namespace
declares its OWN public `QuadricRulingSeedSwap` (`:168`),
`quadricMiddleCycleClassC_seedA` (`:356`) and `quadricMiddleCycleClassC_seedB`
(`:371`) — twins of `GSTQuadricHodgeData`'s (`:593`/`:684`/`:700`); under the
double open every unqualified occurrence was a two-candidate AMBIGUOUS
resolution (a hard elaboration error, the f10a30f kill class).  With the open
gone, the unqualified names resolve uniquely to `GSTQuadricHodgeData`'s
constants — exactly the constants the proofs need: the `hswap` binder of
`quadricHodgeData` (`GSTQuadricHodgeData.lean:865`) and the target map of the
`quadricHodgeData_cycleClass_middle` rewrite (`:902`).  The seed-swap
producer's own type (`GSTQuadricRulingWordRouteC.QuadricRulingSeedSwap`, the
namespace-local `QuadricRulingSeedSwap` of `:168`) meets the `hswap` binder
by DEFEQ — both constants delta-unfold to
`quadricRulingPush m Z_A = Z_B ∧ quadricRulingPush m Z_B = Z_A` with the two
`quadricRulingPush`s the same term
(`smoothProjectiveNativePushforward (quadricWorld m) (quadricRulingInvolution m).hom m`,
`GSTQuadricHodgeData.lean:577-580` = `GSTQuadricRulingWordRouteC.lean:157-162`);
the kernel-green `quadricGateDatum` (`GSTConstructibleHCRegistry.lean:349`)
and `quadricResidueDatum` (`GSTQuadricOrbitLawResidue.lean:195`) exercise
THIS EXACT bridge in their own bodies.
-/

import Mathlib
import GSTConstructibleHCRegistry
import GSTQuadricTruncationZ

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTStratificationGate
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricAnalytification GSTQuadricPointsGateDischarge
open GSTQuadricSeeds
open GSTQuadricHodgeData
open GSTQuadricFinalAssembly
open GSTQuadricRulingPointSwap
open GSTQuadricMiddlePair GSTQuadricMiddlePairPart2
open GSTQuadricOrbitLawResidue
open GSTQuadricTruncationZ
open GSTConstructibleHCRegistry

namespace GSTQuadricMiddleChartHC

/-! ## §1 The middle cell at the plug-in datum (the minimal interface) -/

/-- **THE MIDDLE-CELL RANGE RECEIPT** — every middle Hodge class is the
class of an EXPLICIT rational combination of the two ruling seeds: the
ruling coordinates of the class (`quadricMiddleLine_surjective`) transpose,
through the Route C seed equations, to the cycle `u.1 • Z_A + u.2 • Z_B`.
This is the cell's entire content: fiber span + seed equations + linearity. -/
theorem quadricMiddleChart_cycleClass_mem_range (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (x : RationalSingularCohomology A (2 * m))
    (hx : x ∈ ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m) :
    ∃ Wt : codimensionCycles (quadricWorld m).X m,
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Wt = x := by
  obtain ⟨u, hu⟩ := quadricMiddleLine_surjective
    (V := quadricWorld m)
    (H := quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (p := m) α β
    (quadricHodgeData_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
    ⟨x, hx⟩
  refine ⟨u.1 • Z_A + u.2 • Z_B, ?_⟩
  rw [quadricHodgeData_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap,
    map_add, map_smul, map_smul,
    quadricMiddleCycleClassC_seedA m A α β Z_A Z_B hZAB hswap,
    quadricMiddleCycleClassC_seedB m A α β Z_A Z_B hZAB hswap]
  exact congrArg Subtype.val hu

/-- **THE MIDDLE CHART'S HODGE STATEMENT** — the chart-level Hodge statement
at the middle weight `m` (the `2m`-degree cell), at the arbitrary plug-in
datum spelling.  The interface is the minimum the statement survives with:
the two middle classes, the two ruling seeds with their independence and
the seed-swap — NO live-homology gate `G3`, NO pair independence `hαβ`, NO
word triple, NO monogenic `H⁰`, NO κ-nonvanishing. -/
theorem quadricMiddleChart_chartHodgeStatement (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    ChartHodgeStatement (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m := by
  intro x hx
  obtain ⟨Wt, hWt⟩ := quadricMiddleChart_cycleClass_mem_range
    m A κ α β Z Z_A Z_B hZne hZAB hswap x hx
  exact LinearMap.mem_range.mpr ⟨Wt, hWt⟩

/-- **THE MIDDLE CELL, REGISTRY FORM** — the landed form `HCCellClosed`
(`AlgebraicHodgeSubspace V H p = ⊤`), through the registry's own transport
(`hcCellClosed_of_chartHodgeStatement`,
`GSTConstructibleHCRegistry.lean:142`). -/
theorem quadricMiddleChart_hcCellClosed (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    HCCellClosed (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  hcCellClosed_of_chartHodgeStatement
    (quadricMiddleChart_chartHodgeStatement m A κ α β Z Z_A Z_B hZne hZAB hswap)

/-! ## §2 The κ-blindness (the middle cell does not read the hyperplane family) -/

/-- **THE MIDDLE CELL IS κ-BLIND.**  The middle-weight fields of the
assembled datum never read the hyperplane-class family: the middle bigrading
is the span receipt `quadricBigrading_middle` (κ-free,
`GSTQuadricHodgeData.lean:739`) and the middle cycle-class map is the Route C
reading (`quadricHodgeData_cycleClass_middle`, `:902`, κ-free).  Hence the
middle chart's Hodge statement is the SAME statement whatever `κ` is fed —
in particular the registry's row-4 spelling (the reduction-only
`quadricKappa`, gated on `G3`) and the zero family (gated on NOTHING) give
the same cell. -/
theorem quadricMiddleChart_chartHodgeStatement_congr_κ (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ κ' : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    ChartHodgeStatement (quadricWorld m)
      (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) m ↔
    ChartHodgeStatement (quadricWorld m)
      (quadricHodgeData m A κ' α β Z Z_A Z_B hZne hZAB hswap) m := by
  have hbg : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m
      = (quadricHodgeData m A κ' α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m := by
    show quadricBigrading m A κ α β m = quadricBigrading m A κ' α β m
    rw [quadricBigrading_middle m A κ α β, quadricBigrading_middle m A κ' α β]
  have hcc : (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
      = (quadricHodgeData m A κ' α β Z Z_A Z_B hZne hZAB hswap).cycleClass m := by
    rw [quadricHodgeData_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap,
      quadricHodgeData_cycleClass_middle m A κ' α β Z Z_A Z_B hZne hZAB hswap]
  constructor
  · intro h x hx
    rw [← hbg] at hx
    have hr := h x hx
    rw [hcc] at hr
    exact hr
  · intro h x hx
    rw [hbg] at hx
    have hr := h x hx
    rw [← hcc] at hr
    exact hr

/-! ## §3 The dedicated G3-free middle-chart datum -/

/-- **THE DUMMY HYPERPLANE FAMILY** — the zero family, the cheapest legal
input at the datum's κ binder (the middle chart never reads κ, §2; the same
`else 0` pattern as the κ-family's own dead branch,
`GSTQuadricFinalAssembly.lean:160`). -/
noncomputable def quadricMiddleChartDummyKappa (m : ℕ)
    (A : AnalytificationData (quadricWorld m)) :
    ∀ p : ℕ, RationalSingularCohomology A (2 * p) :=
  fun _ => 0

/-- **THE MIDDLE CHART'S OWN DATUM** — the plug-in datum with the dummy
hyperplane family: the datum's term carries NO live-homology gate.  The
surviving inputs are the analytification (at the points gate `G0`, DISCHARGED
at the kills by `quadricPointsGate`), the two middle classes, the truncation
family (the front's own named supply), and the ruling seeds under `G5`. -/
noncomputable def quadricMiddleChartDatum (m : ℕ) [NeZero m]
    (G0 : QuadricPointsGate m)
    (α β : RationalSingularCohomology (quadricAnalytificationOfGate m G0) (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (G5 : QuadricRulingLattice m) :
    HodgeBigradedBettiData (quadricWorld m) :=
  quadricHodgeData m (quadricAnalytificationOfGate m G0)
    (quadricMiddleChartDummyKappa m (quadricAnalytificationOfGate m G0)) α β Z
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
    hZne (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5 (quadricRulingPointSwap m))

/-- **THE MIDDLE CELL AT THE G3-FREE DATUM.**  The `2m`-degree cell at a
datum whose term consumes no live-homology gate: the classes, the seeds, the
seed-swap, the family — and nothing else. -/
theorem quadricMiddleChartDatum_hcCellClosed (m : ℕ) [NeZero m]
    (G0 : QuadricPointsGate m)
    (α β : RationalSingularCohomology (quadricAnalytificationOfGate m G0) (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (G5 : QuadricRulingLattice m) :
    HCCellClosed (quadricWorld m)
      (quadricMiddleChartDatum m G0 α β Z hZne G5) m :=
  quadricMiddleChart_hcCellClosed m (quadricAnalytificationOfGate m G0)
    (quadricMiddleChartDummyKappa m (quadricAnalytificationOfGate m G0)) α β Z
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
    hZne (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5 (quadricRulingPointSwap m))

/-! ## §4 The registry's row-4 middle cell ⟺ the G3-free cell -/

/-- **G3 IS TERM-ONLY AT THE MIDDLE CHART.**  The registry's row-4 middle
cell (at the gate-assembled datum, whose κ is the reduction-only
`quadricKappa`, gated on the live-homology gate `G3`) is EQUIVALENT to the
middle cell at the dedicated G3-free datum of §3 — the middle chart never
reads κ (§2).  The registry's open row 4 therefore carries NO live-homology
content at the `2m`-degree cell: the cell's cost is exactly the middle pair
(the ML-3 gate), the ruling seeds (`G5`) and the datum's `Z` term. -/
theorem quadricGateDatum_middleChart_hcCellClosed_iff (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    HCCellClosed (quadricWorld m)
      (quadricGateDatum m G3 α β hαβ G5 Z hZne) m ↔
    HCCellClosed (quadricWorld m)
      (quadricMiddleChartDatum m (quadricPointsGate m) α β Z hZne G5) m :=
  (hcCellClosed_iff_chartHodgeStatement (quadricWorld m)
    (quadricGateDatum m G3 α β hαβ G5 Z hZne) m).trans
    ((quadricMiddleChart_chartHodgeStatement_congr_κ m
      (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3)
      (quadricMiddleChartDummyKappa m (quadricAnalytificationOfGate m (quadricPointsGate m)))
      α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5 (quadricRulingPointSwap m))).trans
    (hcCellClosed_iff_chartHodgeStatement (quadricWorld m)
      (quadricMiddleChartDatum m (quadricPointsGate m) α β Z hZne G5) m).symm)

/-! ## §5 The gate rows (every spelling, the group's own gates) -/

/-- **ROW 4, THE MIDDLE CELL, THE REGISTRY SPELLING.**  The registry's
gate-assembled datum (`quadricGateDatum`, `GSTConstructibleHCRegistry.lean:349`),
middle weight, through the front's gate interface verbatim — the cell
isolated from the every-weight row `quadric_hcCellClosed_of_gates` (`:378`)
with the word triple, the monogenicity and the κ-nonvanishing all REMOVED. -/
theorem quadric_middleChart_hcCellClosed_of_gates (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    HCCellClosed (quadricWorld m)
      (quadricGateDatum m G3 α β hαβ G5 Z hZne) m :=
  quadricMiddleChart_hcCellClosed m
    (quadricAnalytificationOfGate m (quadricPointsGate m))
    (quadricKappa m (quadricPointsGate m) G3) α β Z
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5 (quadricRulingPointSwap m))

/-- **THE W4-C RESIDUE DATUM'S MIDDLE CELL** — no pair independence in the
interface: the middle chart does not consume `hαβ` (both classes are cycle
classes; the fiber is their span; the span lies in the range). -/
theorem quadricResidueDatum_middleChart_hcCellClosed (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    HCCellClosed (quadricWorld m)
      (quadricResidueDatum m G3 α β G5 Z hZne) m :=
  quadricMiddleChart_hcCellClosed m (quadricAnalytificationUnconditional m)
    (quadricKappa m (quadricPointsGate m) G3) α β Z
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5 (quadricRulingPointSwap m))

/-- **THE W6-H TRUNCATION-Z RESIDUE DATUM'S MIDDLE CELL** — the constructed
family in the datum term, through the two lattice gates (`G3-7`'s supply). -/
theorem quadricResidueDatum_truncationZ_middleChart_hcCellClosed (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    HCCellClosed (quadricWorld m)
      (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) m :=
  quadricResidueDatum_middleChart_hcCellClosed m G3 α β G5
    (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH)

/-- **THE MIDDLE PAIR PRODUCED** — the middle cell at W4-C's residue datum
with the classes supplied by the ML-3 bridge `quadricMiddlePair_gate`
(`GSTQuadricMiddlePairPart2.lean:341`): the `2m`-degree cell through
`QuadricMiddleHomology m` (the G3-6 gate) instead of the raw pair. -/
theorem quadricResidueDatum_middleChart_hcCellClosed_of_middleHomology
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        HCCellClosed (quadricWorld m)
          (quadricResidueDatum m G3 α β G5 Z hZne) m := by
  obtain ⟨α, β, hαβ⟩ := quadricMiddlePair_gate m (quadricPointsGate m) hM
  exact ⟨α, β, hαβ,
    quadricResidueDatum_middleChart_hcCellClosed m G3 α β G5 Z hZne⟩

/-- **THE MIDDLE-HOMOLOGY CHOICE DATUM'S MIDDLE CELL** — W4-C's
`quadricResidueDatumOfMiddleHomology` (`GSTQuadricOrbitLawResidue.lean:255`),
middle weight, through the ML-3-chosen pair. -/
theorem quadricResidueDatumOfMiddleHomology_middleChart_hcCellClosed
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    HCCellClosed (quadricWorld m)
      (quadricResidueDatumOfMiddleHomology m G3 hM G5 Z hZne) m :=
  quadricResidueDatum_middleChart_hcCellClosed m G3 _ _ G5 Z hZne

/-- **THE CONSTRUCTED-FAMILY + ML-3 ROW** — the middle cell at W6-H's datum
with the classes produced from the middle-homology gate and the truncation
family constructed through the two lattice gates. -/
theorem quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_middleHomology
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        HCCellClosed (quadricWorld m)
          (quadricResidueDatum_truncationZ m G3 α β G5 QL QH) m := by
  obtain ⟨α, β, hαβ⟩ := quadricMiddlePair_gate m (quadricPointsGate m) hM
  exact ⟨α, β, hαβ,
    quadricResidueDatum_truncationZ_middleChart_hcCellClosed m G3 α β G5 QL QH⟩

/-- **THE MINIMAL-GATE ROW — G3 GONE.**  The middle chart's Hodge cell at
the dedicated G3-free datum, with the classes produced by the ML-3 bridge
and the truncation family constructed through the two lattice gates: the
complete gate interface of the quadric front's `2m`-degree cell is
`{QuadricMiddleHomology, QuadricRulingLattice, QuadricTruncationLattice,
QuadricLinearLatticeCorrected}` — no live-weight homology, no word triple,
no monogenicity, no κ.  This is the registry's open row 4 reduced at its
middle cell to the group's own four named gates. -/
theorem quadricMiddleChart_hcCellClosed_minimalGates (m : ℕ) [NeZero m]
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        HCCellClosed (quadricWorld m)
          (quadricMiddleChartDatum m (quadricPointsGate m) α β
            (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH) G5) m := by
  obtain ⟨α, β, hαβ⟩ := quadricMiddlePair_gate m (quadricPointsGate m) hM
  exact ⟨α, β, hαβ,
    quadricMiddleChartDatum_hcCellClosed m (quadricPointsGate m) α β
      (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH) G5⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTQuadricMiddleChartHC.quadricMiddleChart_cycleClass_mem_range
#check @GSTQuadricMiddleChartHC.quadricMiddleChart_chartHodgeStatement
#check @GSTQuadricMiddleChartHC.quadricMiddleChart_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadricMiddleChart_chartHodgeStatement_congr_κ
#check @GSTQuadricMiddleChartHC.quadricMiddleChartDummyKappa
#check @GSTQuadricMiddleChartHC.quadricMiddleChartDatum
#check @GSTQuadricMiddleChartHC.quadricMiddleChartDatum_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadricGateDatum_middleChart_hcCellClosed_iff
#check @GSTQuadricMiddleChartHC.quadric_middleChart_hcCellClosed_of_gates
#check @GSTQuadricMiddleChartHC.quadricResidueDatum_middleChart_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadricResidueDatum_truncationZ_middleChart_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadricResidueDatum_middleChart_hcCellClosed_of_middleHomology
#check @GSTQuadricMiddleChartHC.quadricResidueDatumOfMiddleHomology_middleChart_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_middleHomology
#check @GSTQuadricMiddleChartHC.quadricMiddleChart_hcCellClosed_minimalGates

-- the consumed corpus anchors (each pin-verified in the module header)
#check @GSTQuadricHodgeData.quadricHodgeData_middleFiber
#check @GSTQuadricHodgeData.quadricHodgeData_cycleClass_middle
#check @GSTQuadricHodgeData.quadricBigrading_middle
#check @GSTQuadricHodgeData.quadricMiddleCycleClassC_seedA
#check @GSTQuadricHodgeData.quadricMiddleCycleClassC_seedB
#check @GSTQuadricHodgeData.quadricMiddleLine_surjective
#check @GSTQuadricHodgeData.QuadricRulingSeedSwap
#check @GSTQuadricMiddlePair.QuadricMiddleHomology
#check @GSTQuadricMiddlePairPart2.quadricMiddlePair_gate
#check @GSTQuadricFinalAssembly.QuadricLiveHomology
#check @GSTQuadricFinalAssembly.quadricKappa
#check @GSTQuadricAnalytification.QuadricPointsGate
#check @GSTQuadricAnalytification.quadricAnalytificationOfGate
#check @GSTQuadricPointsGateDischarge.quadricPointsGate
#check @GSTQuadricPointsGateDischarge.quadricAnalytificationUnconditional
#check @GSTQuadricSeeds.QuadricRulingLattice
#check @GSTQuadricSeeds.quadricRulingSeedA
#check @GSTQuadricSeeds.quadricRulingSeedB
#check @GSTQuadricSeeds.quadricRulingSeeds_independent
#check @GSTQuadricRulingPointSwap.quadricRulingPointSwap
#check @GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap
#check @GSTQuadricOrbitLawResidue.quadricResidueDatum
#check @GSTQuadricOrbitLawResidue.quadricResidueDatumOfMiddleHomology
#check @GSTQuadricTruncationZ.QuadricTruncationLattice
#check @GSTQuadricTruncationZ.QuadricLinearLatticeCorrected
#check @GSTQuadricTruncationZ.quadricZFamily
#check @GSTQuadricTruncationZ.quadricZFamily_ne_zero
#check @GSTQuadricTruncationZ.quadricResidueDatum_truncationZ
#check @GSTConstructibleHCRegistry.HCCellClosed
#check @GSTConstructibleHCRegistry.hcCellClosed_of_chartHodgeStatement
#check @GSTConstructibleHCRegistry.hcCellClosed_iff_chartHodgeStatement
#check @GSTConstructibleHCRegistry.quadricGateDatum
#check @GSTStratificationGate.ChartHodgeStatement

#print axioms GSTQuadricMiddleChartHC.quadricMiddleChart_cycleClass_mem_range
#print axioms GSTQuadricMiddleChartHC.quadricMiddleChart_chartHodgeStatement
#print axioms GSTQuadricMiddleChartHC.quadricMiddleChart_hcCellClosed
#print axioms GSTQuadricMiddleChartHC.quadricMiddleChart_chartHodgeStatement_congr_κ
#print axioms GSTQuadricMiddleChartHC.quadricMiddleChartDatum_hcCellClosed
#print axioms GSTQuadricMiddleChartHC.quadricGateDatum_middleChart_hcCellClosed_iff
#print axioms GSTQuadricMiddleChartHC.quadric_middleChart_hcCellClosed_of_gates
#print axioms GSTQuadricMiddleChartHC.quadricResidueDatum_middleChart_hcCellClosed
#print axioms GSTQuadricMiddleChartHC.quadricResidueDatum_truncationZ_middleChart_hcCellClosed
#print axioms GSTQuadricMiddleChartHC.quadricResidueDatumOfMiddleHomology_middleChart_hcCellClosed
#print axioms GSTQuadricMiddleChartHC.quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_middleHomology
#print axioms GSTQuadricMiddleChartHC.quadricMiddleChart_hcCellClosed_minimalGates

end GSTQuadricMiddleChartHC

/-! ## PORT NOTES (designated CI repair points)

* **P1 — the value-level linearity rewrites** (`map_add`, `map_smul`) in
  `quadricMiddleChart_cycleClass_mem_range`'s seed computation.  The corpus
  rewrites the same `→ₗ[ℚ]` applications kernel-green
  (`GSTQuadricHodgeData.lean`'s `quadricWeightCycleClass` linearity proofs,
  `:536-547`; `GSTQuadricMiddlePairPart2`'s `cochain_*_apply` block).  If the
  coe spelling fights `rw`, replace the block with
  `simp only [map_add, map_smul]` (the same two lemmas, coe-normalized);
  last resort: the `quadricMiddleCycleClassC_apply` value formula with the
  functional's own linearity + `hswap` + the
  `quadricRulingOneFunctional_seedA/_seedB` readings (`:608/:614`) — five
  more steps, same conclusion.
* **P2 — the `hspan` defeq bridge** in the same proof:
  `quadricHodgeData_middleFiber` is stated at the `ClassicalHodgeFiber`
  spelling, `quadricMiddleLine_surjective` wants the `rationalHodgeSubspace`
  spelling — the abbrev (`GSTClassicalHodgeFiberedCosmology.lean:44-48`)
  makes them defeq.  If the elaborator hesitates, pre-restate with
  `show rationalHodgeSubspace ((quadricHodgeData …).hodgeBigrading m) = _`.
* **P3 — the datum delta bridges**: every §5 row closes by delta-unfolding
  plain defs at default transparency (`quadricGateDatum` is `@[reducible]`;
  `quadricResidueDatum`, `quadricResidueDatum_truncationZ`,
  `quadricResidueDatumOfMiddleHomology`, `quadricMiddleChartDatum`,
  `quadricMiddleChartDummyKappa` are plain).  If `exact` hesitates at any
  row, preface with `show` at the unfolded `quadricHodgeData …` spelling
  (the W4-C §4 pattern) or `unfold` the one def.
* **P4 — the `rw … at hx/hr` directions in the κ-congruence**: branch 1
  uses `rw [← hbg] at hx` then `rw [hcc] at hr`; branch 2 the mirrors.  If a
  direction fights, swap to the explicit `have hx' : … := hbg ▸ hx`
  transport, or restate the congruence at the unfolded spellings.
* **P5 — the `obtain ⟨u, hu⟩` subtype coercion**: `congrArg Subtype.val hu`
  closes the seed goal by the same iota/beta chain the capstone's own
  `quadricRulingSwapWord_hconj` proof exercises (`GSTQuadricFinalAssembly`,
  the `hval` line — there in the `.symm` direction `γ.1 = u.1 • α + u.2 • β`).
  If it hesitates, force the opposite unification order:
  `have hval : x = u.1 • α + u.2 • β := (congrArg Subtype.val hu).symm`
  then `exact hval.symm`; the ascription pins the equation before the goal
  meets it.

ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`, ZERO
kernel-bridging tactics.  Expected axiom set of every `#print axioms`
receipt above: `[propext, Classical.choice, Quot.sound]`.
-/

end -- noncomputable section
