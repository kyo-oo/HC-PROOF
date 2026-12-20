import Mathlib
import GSTQuadricTruncationZ
import GSTQuadricKeptVariable
import GSTKeptVariableCorrectedLattice
import GSTQuadricMiddleChartHC

/-
Copyright (c) 2026. The HC-Proof owner's GST Hodge campaign.

# WAVE28-R8-K11 — THE QL+QH ROWS OF THE MINIMAL GATE LEDGER (the 2m-degree
# middle cell's two lattice gates, THEOREM-produced through the kept-variable
# receipts, and GSTQuadricHodgeData's own middle-cell rows extended to the
# receipt-fed ledger intake)

**Agent R8-K11 of WAVE-28 (BOSS's single-round opus swarm, Front K — the C10
quadric keystone).**  The middle cell of the quadric world — the `2m`-degree
cell, the two-rulings degree — closes at the LANDED minimal gate ledger
`quadricMiddleChart_hcCellClosed_minimalGates`
(`GSTQuadricMiddleChartHC.lean:458-472`), whose COMPLETE gate interface is the
four named gates `{hM, G5, QL, QH}`, consumed BY NAME:

* `hM : QuadricMiddleHomology m` (`GSTQuadricMiddlePair.lean:84`, K08's front),
* `G5 : QuadricRulingLattice m` (`GSTQuadricSeeds.lean:441`, K09/K10's front),
* `QL : QuadricTruncationLattice m` (`GSTQuadricTruncationZ.lean:213`),
* `QH : QuadricLinearLatticeCorrected m` (`GSTQuadricTruncationZ.lean:266`).

THIS MODULE executes the two LATTICE rows of that ledger.  Row QL: the
truncation lattice gate — the low-weight half of the datum's load-bearing `Z`
slot.  Row QH: THE CORRECTED LINEAR LATTICE RECEIPT —
`QuadricLinearLatticeCorrected`'s own row, the high-weight half.  Both gates
are THEOREM-PRODUCED here from the front's named seams through the
KEPT-VARIABLE RECEIPTS, consumed BY NAME; then GSTQuadricHodgeData's own
kernel-green middle-cell rows (`quadricHodgeData_middleFiber`,
`quadricHodgeData_cycleClass_middle`, the Route C seed equations, the landed
§1 range/chart/cell rows) are extended to the RECEIPT-FED intake — the
middle cell's surviving interface is `{hM, G5}` + the three named seams and
NOTHING else.

## THE RECEIPTS (both lattice gates, produced; the kept-variable receipts consumed BY NAME)

* **THE QL RECEIPT** — `QuadricTruncationLattice m` from SEAM-C10 (the
  hyperbolic-primality keystone `QuadricTruncationPrimality m`,
  `GSTQuadricTruncationZ.lean:195` — K01-K07's front) plus the low per-weight
  upper transports, through the KEPT-VARIABLE RECEIPT's own packaging row
  `GSTQuadricKeptVariable.quadricTruncationLattice_of_coheight_le`
  (`:493-500`, the WAVE25-G3-3 landing): the kept-variable receipt
  (`quadQuotientMap_X_not_mem_quadSideIdeal_eval`, `:217` — the closed-point
  evaluation, isotropy dropped) supplies the truncation point constructor +
  not-irrelevance (route (i)) and the strict tower chain + coheight lower
  bound (route (ii)); the UPPER bound alone survives as a named seam.
* **THE QH RECEIPT (the corrected linear-lattice receipt)** —
  `QuadricLinearLatticeCorrected m` from the same keystone seam plus the high
  per-rung upper transports, through the KEPT-VARIABLE RECEIPT AT THE COMAP —
  R6-C11's reduction row
  `GSTKeptVariableCorrectedLattice.quadLinearLatticeCorrected_of_coheight_le`
  (`:447-455`): the kept-variable strictness at every linear site (C11 §1-§3)
  is the corrected gate's whole lower half; the upper bound alone survives.
  THE DUAL ROUTE IS NOT IMPORTED: C09's
  `GSTG5UpperTransport.quadricLinearLatticeCorrected_of_upper` rides the
  landed module whose statements still carry the pre-repair `quadricLinearPoint`
  spellings (`GSTG5UpperTransport.lean:115`/`:150`/`:163` — no such constant
  exists repo-wide, C11's own P1 posture), so THIS module's cone stays on the
  C11 route: name-repair-free, C09-free, GSTZFamilyCompletion-free.

The seams, named and openly carried (the surviving inputs of both rows):

1. **SEAM-C10** `QP : QuadricTruncationPrimality m` — the keystone
   (K01-K07's parallel front; when it lands, both rows fire as theorems).
2. **SEAM-LOW** `hupLow` — the low per-weight upper transports in the
   kept-variable module's OWN point form (`Order.coheight (quadTruncTowerPoint
   m QP p hp) ≤ (p : ℕ∞)` at every `p < m`); C14's transparent form
   `QuadricTruncationLatticeUpper` converts at application time through the
   tower point's own `asIdeal` receipt (`GSTQuadricKeptVariable.lean:406`) —
   one line, deliberately outside this cone (P6).
3. **SEAM-HIGH** `hupHigh` — the high per-rung upper transports, verbatim
   C11's `hup` shape, which IS C09's frozen upper gate
   `QuadricLinearLatticeUpper m` (`GSTG5UpperTransport.lean:113-115`).

## The kills (each row a LANDED row re-fired at the receipts' own outputs)

| § | Statement | Interface |
|---|---|---|
| §1 | `quadricTruncationLattice_of_keptVariable`, `quadricLinearLatticeCorrected_of_keptVariable`, `quadricLatticeGates_of_keptVariable` | the two lattice gates + the conjunction, from SEAM-C10 + SEAM-LOW + SEAM-HIGH |
| §2 | `quadricZFamily_eq_low_of_keptVariable`, `_eq_high_…`, `_middle_…`, `_ne_zero_…` | the receipts' products at the datum's `Z` slot (the ledger's own family term `quadricZFamily m QL QH`, every branch receipt-backed) |
| §3 | `quadricHodgeData_middleFiber_of_keptVariable`, `quadricHodgeData_cycleClass_middle_of_keptVariable`, `quadricMiddleChart_cycleClass_mem_range_of_keptVariable`, `quadricMiddleChart_chartHodgeStatement_of_keptVariable`, `quadricMiddleChart_hcCellClosed_of_keptVariable` | GSTQuadricHodgeData's own `2m`-degree rows + the landed §1 range/chart/cell rows, extended to the receipt-fed intake (hM-FREE: the pair stays a free binder) |
| §4 | `quadricMiddleChartDatum_hcCellClosed_of_keptVariable`, `quadricMiddleChart_hcCellClosed_minimalGates_of_keptVariable` (THE KILL), `quadricHodgeData_middleChart_hcCellClosed_of_keptVariable`, `quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_keptVariable`, `…_of_middleHomology_keptVariable` | the ledger intake: the landed minimal-gate row's own conclusion, the lattice gates receipt-fed; `hM`/`G5` stay named (K08's and K09/K10's fronts) |

## The gate ledger of the `2m`-degree cell (after this module)

| gate | state at the middle cell |
|---|---|
| `hM` | NAMED binder (K08's front) — the pair produced inside the landed row by `quadricMiddlePair_gate` (`GSTQuadricMiddlePairPart2.lean:341`) |
| `G5` | NAMED binder (K09/K10's front) — the seeds, their independence, the seed-swap |
| `QL` | **THEOREM ROW (this module, §1)** from SEAM-C10 + SEAM-LOW through the kept-variable receipt |
| `QH` | **THEOREM ROW (this module, §1)** from SEAM-C10 + SEAM-HIGH through the kept-variable receipt at the comap |
| `G3`/word triple/monogenicity/κ | NOT CONSUMED at the middle cell (the landed D06 finding; the κ-blindness row `quadricMiddleChart_chartHodgeStatement_congr_κ`, `:228`, stands) |

HONESTY LEDGER.  Every statement is proved unconditionally at its stated
seam scope.  The three seams (`QP`, `hupLow`, `hupHigh`) enter only as named
hypotheses, verbatim from the kept-variable fronts' own interfaces; `hM` and
`G5` enter as named gates, verbatim from the LANDED ledger spelling.  Nothing
here consumes `GSTHypothesis`, any undischarged Hodge statement, or any gate's
content beyond its named interface.  Zero placeholder tokens, zero assumed
content, zero kernel-bridging tactics.  The GitHub CI lane owns the kernel
check (repo law: no local Lean, CI owns compilation).

RESOLUTION LEDGER (the no-open law).  This module does NOT open
`GSTQuadricKeptVariable`, `GSTKeptVariableCorrectedLattice` or
`GSTQuadricRulingWordRouteC`; every consumed name from those namespaces is
QUALIFIED.  Reason: the kept-variable substrate is TWICE-landed in this
module's import cone — SEVEN names are declared BOTH in the WAVE25-G3-3 module
and in R6-C08's re-forge (`quadTruncPoint_asIdeal`
`GSTQuadricKeptVariable.lean:306`/`GSTG5ComapChain.lean:323`,
`quadTruncIdeal_step_lt` `:337`/`:525`, `quadricScheme_le_iff_ideal`
`:380`/`:573`, `quadTruncTowerPoint` `:400`/`:593`,
`quadTruncTowerPoint_asIdeal` `:406`/`:599`, `quadTruncTowerPoint_lt`
`:417`/`:610`, `quadricTruncationLattice_of_coheight_le` `:493`/`:785`),
`quadTruncIdeal_lt` is declared BOTH in `GSTQuadricKeptVariable` (`:354`) and
in `GSTKeptVariableCorrectedLattice` (`:154`), and
`QuadricRulingSeedSwap`/`quadricMiddleCycleClassC_seedA`/`_seedB` are declared
in both `GSTQuadricHodgeData` (`:593`/`:684`/`:700`) and
`GSTQuadricRulingWordRouteC` (`:168`/`:356`/`:371`) — the double-open ambiguity
is the f10a30f kill class, and the landed middle-chart module's own resolution
ledger (`GSTQuadricMiddleChartHC.lean:82-107`) is the green dodge copied here.
The one `GSTQuadricRulingWordRouteC` name consumed —
`quadricRulingSeedSwap_of_pointSwap` (`:248`) — is qualified, and its output's
type meets the `hswap` binder by DEFEQ (both `QuadricRulingSeedSwap` constants
delta-unfold to the same conjunction at the same `quadricRulingPush` term —
the D06-certified bridge, exercised by the landed module's own applications
`:288`/`:301-305`).
-/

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
open GSTQuadricTruncationTower
open GSTConstructibleHCRegistry
open GSTQuadricMiddleChartHC

-- The order on the quadric scheme's points is the SPECIALIZATION order of
-- its Zariski topology (`x ≤ y ↔ x ∈ closure {y}`), provisioned locally —
-- the corpus discipline (`GSTQuadricSeeds.lean:436`,
-- `GSTQuadricTruncationZ.lean:119`, `GSTQuadricKeptVariable.lean:123`,
-- `GSTKeptVariableCorrectedLattice.lean:122`): every `≤` and every
-- `Order.coheight` below is stated against this order.
attribute [local instance] specializationOrder

namespace GSTQuadricMiddleCellQLQH

/-! ## §1 The two lattice receipts (the minimal ledger's QL and QH, produced
through the kept-variable receipts, consumed BY NAME) -/

/-- **THE QL RECEIPT — the truncation lattice gate, produced.**  The minimal
gate ledger's low-lattice binder `QL : QuadricTruncationLattice m`
(`GSTQuadricMiddleChartHC.lean:461`) is a THEOREM row at SEAM-C10 + SEAM-LOW,
through the KEPT-VARIABLE RECEIPT's own packaging row
`GSTQuadricKeptVariable.quadricTruncationLattice_of_coheight_le` (`:493`):
the kept-variable receipt (the closed-point evaluation, the truncation point
constructor, the strict tower chain, the coheight lower bound) carries the
whole gate; the per-weight upper transports remain as the one named seam.
Statement verbatim the kept-variable row's own — a receipt, not a restated
battle. -/
theorem quadricTruncationLattice_of_keptVariable (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞)) :
    QuadricTruncationLattice m :=
  GSTQuadricKeptVariable.quadricTruncationLattice_of_coheight_le m QP hupLow

/-- **THE QH RECEIPT — THE CORRECTED LINEAR LATTICE RECEIPT, the corrected
gate produced.**  The minimal gate ledger's high-lattice binder
`QH : QuadricLinearLatticeCorrected m` (`GSTQuadricMiddleChartHC.lean:462`)
is a THEOREM row at SEAM-C10 + SEAM-HIGH, through the KEPT-VARIABLE RECEIPT
AT THE COMAP — R6-C11's reduction row
`GSTKeptVariableCorrectedLattice.quadLinearLatticeCorrected_of_coheight_le`
(`:447`): the kept-variable strictness at every linear site (the cut
variable, the strict rungs, the ascent, the tower junction) is the corrected
gate's lower half, so the upper transports alone remain.  The `q = m`
instance of this receipt IS G5's ruling-A coheight
(`quadricLinearLatticeCorrected_rulingA`, `GSTQuadricTruncationZ.lean:312`) —
the corrected gate extends the corpus's own ruling gate, never fights it. -/
theorem quadricLinearLatticeCorrected_of_keptVariable (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    QuadricLinearLatticeCorrected m :=
  GSTKeptVariableCorrectedLattice.quadLinearLatticeCorrected_of_coheight_le m QP hupHigh

/-- **BOTH LATTICE GATES IN ONE ROW** — the minimal ledger's `{QL, QH}` pair
from the three named seams (the C14 packaging shape
(`GSTZFamilyCompletion.lean:265`) with the `G5` conjunct REMOVED: `G5` is
K09/K10's parallel front and stays a named binder in every ledger row below).
With SEAM-C10 discharged by the keystone front, this row makes the minimal
ledger's two lattice binders THEOREMS at the two upper transports. -/
theorem quadricLatticeGates_of_keptVariable (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    QuadricTruncationLattice m ∧ QuadricLinearLatticeCorrected m :=
  ⟨quadricTruncationLattice_of_keptVariable m QP hupLow,
    quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh⟩

/-! ## §2 The receipts' products at the family (the middle cell's datum reads
the `Z` slot through `quadricZFamily`, the ledger's own term; every branch
receipt-backed) -/

/-- **THE LOW BRANCH AT THE RECEIPTS' GATES** — the ledger's family term
`quadricZFamily m QL QH` (`GSTQuadricMiddleChartHC.lean:468`) with both
lattice gates receipt-fed: at a low weight `p < m` it IS the truncation
sub-quadric cycle (`GSTQuadricTruncationZ.quadricZFamily_eq_low`, `:338`,
re-fired). -/
theorem quadricZFamily_eq_low_of_keptVariable (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞))
    {p : ℕ} (hp : p < m) :
    quadricZFamily m
        (quadricTruncationLattice_of_keptVariable m QP hupLow)
        (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh) p =
      quadricZLow m (quadricTruncationLattice_of_keptVariable m QP hupLow) hp :=
  quadricZFamily_eq_low m _ _ hp

/-- **THE HIGH BRANCH AT THE RECEIPTS' GATES** — at a high weight
`m < p ≤ 2m` the receipt-fed family IS the corrected linear cycle (the
corrected-lattice receipt's own product; `quadricZFamily_eq_high`, `:351`,
re-fired). -/
theorem quadricZFamily_eq_high_of_keptVariable (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞))
    {p : ℕ} (hpm : m < p ∧ p ≤ 2 * m) :
    quadricZFamily m
        (quadricTruncationLattice_of_keptVariable m QP hupLow)
        (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh) p =
      quadricZHigh m
        (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh) hpm.2 (by omega) :=
  quadricZFamily_eq_high m _ _ hpm

/-- **THE MIDDLE SLOT IS ZERO** — the receipt-fed family vanishes at the
middle weight `p = m` (the datum reads the ruling seeds `Z_A Z_B` there,
never the family; `quadricZFamily_middle`, `:380`, re-fired). -/
theorem quadricZFamily_middle_of_keptVariable (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    quadricZFamily m
        (quadricTruncationLattice_of_keptVariable m QP hupLow)
        (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh) m = 0 :=
  quadricZFamily_middle m _ _

/-- **THE `hZne` GATE, THEOREM-FED** — the receipt-fed family does not
vanish at any live weight `p ≤ 2m`, `p ≠ m` (`quadricZFamily_ne_zero`,
`:390`, re-fired): this is the exact `hZne` term the middle cell's datum
consumes (`GSTQuadricMiddleChartHC.lean:468-471`). -/
theorem quadricZFamily_ne_zero_of_keptVariable (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    ∀ p : ℕ, p ≤ 2 * m → p ≠ m →
      quadricZFamily m
        (quadricTruncationLattice_of_keptVariable m QP hupLow)
        (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh) p ≠ 0 :=
  quadricZFamily_ne_zero m _ _

/-! ## §3 GSTQuadricHodgeData's own rows at the `2m`-degree cell, extended to
the receipt-fed intake (the kernel-green rows re-fired at the theorem-backed
`Z`/seeds slots; `A`, `κ`, `α`, `β` stay the free plug-in interface — the
rows are hM-FREE, the pair enters as a binder, exactly the landed §1
discipline) -/

/-- **THE MIDDLE FIBER AT THE RECEIPT-FED DATUM** — GSTQuadricHodgeData's own
middle-cell row (`quadricHodgeData_middleFiber`, `:995`) at the receipt-fed
`Z`/seeds slots: the middle-weight rational Hodge fiber of the assembled data
is exactly the rational span of the two middle classes. -/
theorem quadricHodgeData_middleFiber_of_keptVariable (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β
          (quadricZFamily m
            (quadricTruncationLattice_of_keptVariable m QP hupLow)
            (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          (quadricZFamily_ne_zero m
            (quadricTruncationLattice_of_keptVariable m QP hupLow)
            (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (quadricRulingPointSwap m))) m =
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 →
          RationalSingularCohomology A (2 * m))) :=
  quadricHodgeData_middleFiber m A κ α β _
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) _
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
      (quadricRulingPointSwap m))

/-- **THE MIDDLE CYCLE-CLASS READING AT THE RECEIPT-FED DATUM** —
GSTQuadricHodgeData's own Route C row (`quadricHodgeData_cycleClass_middle`,
`:902`) at the receipt-fed slots: the middle cycle-class map of the assembled
data IS the Route C two-ruling reading `quadricMiddleCycleClassC`
(`:631`), whose seed equations `Z_A ↦ α`, `Z_B ↦ β` (`:684`/`:700`) are
proved from the seeds' independence + the seed-swap alone. -/
theorem quadricHodgeData_cycleClass_middle_of_keptVariable (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    (quadricHodgeData m A κ α β
        (quadricZFamily m
          (quadricTruncationLattice_of_keptVariable m QP hupLow)
          (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        (quadricZFamily_ne_zero m
          (quadricTruncationLattice_of_keptVariable m QP hupLow)
          (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (quadricRulingPointSwap m))).cycleClass m =
      quadricMiddleCycleClassC m A α β
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (quadricRulingPointSwap m)) :=
  quadricHodgeData_cycleClass_middle m A κ α β _
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) _
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
      (quadricRulingPointSwap m))

/-- **THE MIDDLE-CELL RANGE RECEIPT AT THE RECEIPT-FED INTAKE** — the landed
§1 row (`quadricMiddleChart_cycleClass_mem_range`,
`GSTQuadricMiddleChartHC.lean:150`) at the receipt-fed slots: every middle
Hodge class of the receipt-fed datum is the class of an EXPLICIT rational
combination of the two ruling seeds.  hM-FREE: the pair stays a binder; the
row reads only the G5 seeds, their independence, the seed-swap and the
receipt-fed family. -/
theorem quadricMiddleChart_cycleClass_mem_range_of_keptVariable (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞))
    (x : RationalSingularCohomology A (2 * m))
    (hx : x ∈ ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m A κ α β
          (quadricZFamily m
            (quadricTruncationLattice_of_keptVariable m QP hupLow)
            (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          (quadricZFamily_ne_zero m
            (quadricTruncationLattice_of_keptVariable m QP hupLow)
            (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (quadricRulingPointSwap m))) m) :
    ∃ Wt : codimensionCycles (quadricWorld m).X m,
      (quadricHodgeData m A κ α β
          (quadricZFamily m
            (quadricTruncationLattice_of_keptVariable m QP hupLow)
            (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
          (quadricZFamily_ne_zero m
            (quadricTruncationLattice_of_keptVariable m QP hupLow)
            (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (quadricRulingPointSwap m))).cycleClass m Wt = x :=
  quadricMiddleChart_cycleClass_mem_range m A κ α β _
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) _
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
      (quadricRulingPointSwap m)) x hx

/-- **THE MIDDLE CHART'S HODGE STATEMENT AT THE RECEIPT-FED INTAKE** — the
landed §1 row (`quadricMiddleChart_chartHodgeStatement`,
`GSTQuadricMiddleChartHC.lean:183`) at the receipt-fed slots: the
chart-level Hodge statement at the `2m`-degree cell, at the minimal interface
(the seeds + the seed-swap + the receipt-fed family; NO `G3`, NO pair
independence, NO word triple, NO monogenicity, NO κ-nonvanishing). -/
theorem quadricMiddleChart_chartHodgeStatement_of_keptVariable (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    ChartHodgeStatement (quadricWorld m)
      (quadricHodgeData m A κ α β
        (quadricZFamily m
          (quadricTruncationLattice_of_keptVariable m QP hupLow)
          (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        (quadricZFamily_ne_zero m
          (quadricTruncationLattice_of_keptVariable m QP hupLow)
          (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (quadricRulingPointSwap m))) m :=
  quadricMiddleChart_chartHodgeStatement m A κ α β _
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) _
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
      (quadricRulingPointSwap m))

/-- **THE MIDDLE CELL, REGISTRY FORM, AT THE RECEIPT-FED INTAKE** — the landed
§1 row (`quadricMiddleChart_hcCellClosed`, `GSTQuadricMiddleChartHC.lean:203`)
at the receipt-fed slots: `HCCellClosed V H p := AlgebraicHodgeSubspace V H p
= ⊤` at the `2m`-degree cell, hM-FREE. -/
theorem quadricMiddleChart_hcCellClosed_of_keptVariable (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    HCCellClosed (quadricWorld m)
      (quadricHodgeData m A κ α β
        (quadricZFamily m
          (quadricTruncationLattice_of_keptVariable m QP hupLow)
          (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
        (quadricZFamily_ne_zero m
          (quadricTruncationLattice_of_keptVariable m QP hupLow)
          (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (quadricRulingPointSwap m))) m :=
  quadricMiddleChart_hcCellClosed m A κ α β _
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) _
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
      (quadricRulingPointSwap m))

/-! ## §4 THE LEDGER INTAKE (the landed rows' own conclusions, the lattice
gates receipt-fed; `hM`/`G5` stay the named gates) -/

/-- **THE DEDICATED G3-FREE DATUM'S MIDDLE CELL, RECEIPT-FED** — the landed
`quadricMiddleChartDatum_hcCellClosed` (`GSTQuadricMiddleChartHC.lean:293`)
with the datum's `Z`/`hZne` slot theorem-backed: the middle cell at the
G3-free datum, the pair a binder, the points gate `G0` a binder (the
discharged row fires at `quadricPointsGate m`,
`GSTQuadricPointsGateDischarge.lean:1270`). -/
theorem quadricMiddleChartDatum_hcCellClosed_of_keptVariable (m : ℕ) [NeZero m]
    (G0 : QuadricPointsGate m)
    (α β : RationalSingularCohomology (quadricAnalytificationOfGate m G0) (2 * m))
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    HCCellClosed (quadricWorld m)
      (quadricMiddleChartDatum m G0 α β
        (quadricZFamily m
          (quadricTruncationLattice_of_keptVariable m QP hupLow)
          (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
        (quadricZFamily_ne_zero m
          (quadricTruncationLattice_of_keptVariable m QP hupLow)
          (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh)) G5) m :=
  quadricMiddleChartDatum_hcCellClosed m G0 α β _
    (quadricZFamily_ne_zero m
      (quadricTruncationLattice_of_keptVariable m QP hupLow)
      (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh)) G5

/-- **THE MINIMAL-GATE LEDGER ROW, THE LATTICE GATES RECEIPT-FED — THE KILL.**
The LANDED minimal-gate row `quadricMiddleChart_hcCellClosed_minimalGates`
(`GSTQuadricMiddleChartHC.lean:458-472`) re-fired with its `QL` and `QH`
binders THEOREM-FED through §1's receipts: the `2m`-degree middle cell's
surviving interface is `{hM, G5}` (K08's and K09/K10's named fronts) + the
three named seams — the four-gate ledger's two lattice rows are THEOREM rows
now.  The conclusion is the landed row's own conclusion, term for term (the
`∃ α β` pair shape, the `quadricMiddleChartDatum … (quadricZFamily …)
(quadricZFamily_ne_zero …) G5` datum spelling), with the lattice gates the
receipts' own outputs. -/
theorem quadricMiddleChart_hcCellClosed_minimalGates_of_keptVariable (m : ℕ) [NeZero m]
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        HCCellClosed (quadricWorld m)
          (quadricMiddleChartDatum m (quadricPointsGate m) α β
            (quadricZFamily m
              (quadricTruncationLattice_of_keptVariable m QP hupLow)
              (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
            (quadricZFamily_ne_zero m
              (quadricTruncationLattice_of_keptVariable m QP hupLow)
              (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh)) G5) m :=
  quadricMiddleChart_hcCellClosed_minimalGates m hM G5
    (quadricTruncationLattice_of_keptVariable m QP hupLow)
    (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh)

/-- **THE SAME CELL AT THE HODGE-DATA SPELLING** —
`quadricMiddleChartDatum`'s body spelled open
(`GSTQuadricMiddleChartHC.lean:277-288`): the assembled `quadricHodgeData`
at the discharged points gate, the dummy hyperplane family (the middle cell
is κ-blind, the landed §2 congruence `:228`), the hM-produced pair, the
receipt-fed family, the G5 seeds.  Closes by the one-delta unfolding of the
plain def (the landed module's own P3 posture). -/
theorem quadricHodgeData_middleChart_hcCellClosed_of_keptVariable (m : ℕ) [NeZero m]
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        HCCellClosed (quadricWorld m)
          (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
            (quadricMiddleChartDummyKappa m
              (quadricAnalytificationOfGate m (quadricPointsGate m))) α β
            (quadricZFamily m
              (quadricTruncationLattice_of_keptVariable m QP hupLow)
              (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
            (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
            (quadricZFamily_ne_zero m
              (quadricTruncationLattice_of_keptVariable m QP hupLow)
              (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh))
            (quadricRulingSeeds_independent m G5)
            (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
              (quadricRulingPointSwap m))) m :=
  quadricMiddleChart_hcCellClosed_minimalGates_of_keptVariable m hM G5 QP hupLow hupHigh

/-- **THE W6-H TRUNCATION-Z RESIDUE DATUM'S MIDDLE CELL, RECEIPT-FED** — the
landed `quadricResidueDatum_truncationZ_middleChart_hcCellClosed`
(`GSTQuadricMiddleChartHC.lean:385-395`) with both lattice gates
theorem-fed: the residue datum's `Z`+`hZne` slot AND its lattice gates are
theorem rows; `G3` and the pair stay the landed named binders. -/
theorem quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_keptVariable
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    HCCellClosed (quadricWorld m)
      (quadricResidueDatum_truncationZ m G3 α β G5
        (quadricTruncationLattice_of_keptVariable m QP hupLow)
        (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh)) m :=
  quadricResidueDatum_truncationZ_middleChart_hcCellClosed m G3 α β G5
    (quadricTruncationLattice_of_keptVariable m QP hupLow)
    (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh)

/-- **THE MIDDLE-HOMOLOGY ∃-FORM, RECEIPT-FED** — the landed
`quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_middleHomology`
(`GSTQuadricMiddleChartHC.lean:434-448`) with both lattice gates
theorem-fed: the classes produced inside the landed row by the ML-3 bridge
`quadricMiddlePair_gate` (`GSTQuadricMiddlePairPart2.lean:341`) from `hM`,
the family produced by the receipts.  With SEAM-C10 discharged by the
keystone front, this row reads: `{hM, G5}` + the two upper transports close
the `2m`-degree cell at the truncation-Z residue datum. -/
theorem quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_middleHomology_keptVariable
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (QP : QuadricTruncationPrimality m)
    (hupLow : ∀ p : ℕ, ∀ hp : p < m,
      Order.coheight (GSTQuadricKeptVariable.quadTruncTowerPoint m QP p hp) ≤ (p : ℕ∞))
    (hupHigh : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        HCCellClosed (quadricWorld m)
          (quadricResidueDatum_truncationZ m G3 α β G5
            (quadricTruncationLattice_of_keptVariable m QP hupLow)
            (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh)) m :=
  quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_middleHomology m G3 hM G5
    (quadricTruncationLattice_of_keptVariable m QP hupLow)
    (quadricLinearLatticeCorrected_of_keptVariable m QP hupHigh)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTQuadricMiddleCellQLQH.quadricTruncationLattice_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricLinearLatticeCorrected_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricLatticeGates_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricZFamily_eq_low_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricZFamily_eq_high_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricZFamily_middle_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricZFamily_ne_zero_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricHodgeData_middleFiber_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricHodgeData_cycleClass_middle_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricMiddleChart_cycleClass_mem_range_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricMiddleChart_chartHodgeStatement_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricMiddleChart_hcCellClosed_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricMiddleChartDatum_hcCellClosed_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricMiddleChart_hcCellClosed_minimalGates_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricHodgeData_middleChart_hcCellClosed_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_keptVariable
#check @GSTQuadricMiddleCellQLQH.quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_middleHomology_keptVariable

-- the consumed corpus anchors (each pin-verified in the module header):
-- the two kept-variable receipts (the rows consumed BY NAME):
#check @GSTQuadricKeptVariable.quadricTruncationLattice_of_coheight_le
#check @GSTQuadricKeptVariable.quadTruncTowerPoint
#check @GSTKeptVariableCorrectedLattice.quadLinearLatticeCorrected_of_coheight_le
-- the middle-cell ledger (the landed rows consumed BY NAME):
#check @GSTQuadricMiddleChartHC.quadricMiddleChart_cycleClass_mem_range
#check @GSTQuadricMiddleChartHC.quadricMiddleChart_chartHodgeStatement
#check @GSTQuadricMiddleChartHC.quadricMiddleChart_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadricMiddleChartDummyKappa
#check @GSTQuadricMiddleChartHC.quadricMiddleChartDatum
#check @GSTQuadricMiddleChartHC.quadricMiddleChartDatum_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadricResidueDatum_truncationZ_middleChart_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_middleHomology
#check @GSTQuadricMiddleChartHC.quadricMiddleChart_hcCellClosed_minimalGates
-- GSTQuadricHodgeData's own middle-cell rows (kernel-green, re-fired):
#check @GSTQuadricHodgeData.quadricHodgeData
#check @GSTQuadricHodgeData.quadricHodgeData_middleFiber
#check @GSTQuadricHodgeData.quadricHodgeData_cycleClass_middle
#check @GSTQuadricHodgeData.quadricMiddleCycleClassC
#check @GSTQuadricHodgeData.quadricMiddleCycleClassC_seedA
#check @GSTQuadricHodgeData.quadricMiddleCycleClassC_seedB
#check @GSTQuadricHodgeData.quadricBigrading_middle
#check @GSTQuadricHodgeData.quadricMiddleLine_surjective
#check @GSTQuadricHodgeData.QuadricRulingSeedSwap
-- the Z front (the gates and the family, the ledger's own terms):
#check @GSTQuadricTruncationZ.QuadricTruncationPrimality
#check @GSTQuadricTruncationZ.QuadricTruncationLattice
#check @GSTQuadricTruncationZ.QuadricLinearLatticeCorrected
#check @GSTQuadricTruncationZ.quadricZLow
#check @GSTQuadricTruncationZ.quadricZHigh
#check @GSTQuadricTruncationZ.quadricZFamily
#check @GSTQuadricTruncationZ.quadricZFamily_eq_low
#check @GSTQuadricTruncationZ.quadricZFamily_eq_high
#check @GSTQuadricTruncationZ.quadricZFamily_middle
#check @GSTQuadricTruncationZ.quadricZFamily_ne_zero
#check @GSTQuadricTruncationZ.quadricResidueDatum_truncationZ
#check @GSTQuadricTruncationZ.quadricLinearLatticeCorrected_rulingA
-- the named gates and the producers (the four-gate ledger's other rows):
#check @GSTQuadricMiddlePair.QuadricMiddleHomology
#check @GSTQuadricMiddlePairPart2.quadricMiddlePair_gate
#check @GSTQuadricSeeds.QuadricRulingLattice
#check @GSTQuadricSeeds.quadricRulingSeedA
#check @GSTQuadricSeeds.quadricRulingSeedB
#check @GSTQuadricSeeds.quadricRulingSeeds_independent
#check @GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap
#check @GSTQuadricRulingPointSwap.quadricRulingPointSwap
#check @GSTQuadricAnalytification.QuadricPointsGate
#check @GSTQuadricAnalytification.quadricAnalytificationOfGate
#check @GSTQuadricPointsGateDischarge.quadricPointsGate
#check @GSTQuadricFinalAssembly.QuadricLiveHomology
#check @GSTConstructibleHCRegistry.HCCellClosed
#check @GSTStratificationGate.ChartHodgeStatement
#check @GSTQuadricTruncationTower.quadLinearPoint

#print axioms GSTQuadricMiddleCellQLQH.quadricTruncationLattice_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricLinearLatticeCorrected_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricLatticeGates_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricZFamily_eq_low_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricZFamily_eq_high_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricZFamily_middle_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricZFamily_ne_zero_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricHodgeData_middleFiber_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricHodgeData_cycleClass_middle_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricMiddleChart_cycleClass_mem_range_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricMiddleChart_chartHodgeStatement_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricMiddleChart_hcCellClosed_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricMiddleChartDatum_hcCellClosed_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricMiddleChart_hcCellClosed_minimalGates_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricHodgeData_middleChart_hcCellClosed_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_keptVariable
#print axioms GSTQuadricMiddleCellQLQH.quadricResidueDatum_truncationZ_middleChart_hcCellClosed_of_middleHomology_keptVariable

end GSTQuadricMiddleCellQLQH

/-! ## PORT NOTES (designated CI repair points)

* **P1 — the receipt-application unifications.**  Every row is a LANDED or
  kept-variable row applied at the receipts' outputs; the only unification
  loads are (i) the `hswap` defeq bridge (RouteC's `QuadricRulingSeedSwap`
  output into `quadricHodgeData`'s `hswap` binder — the D06-certified delta,
  exercised green at `GSTQuadricMiddleChartHC.lean:288`/`:301-305`) and
  (ii) the `Z_A`/`Z_B`/`hZAB` instantiation (`quadricRulingSeeds_independent
  m G5 : LinearIndependent ℚ ![quadricRulingSeedA m G5, quadricRulingSeedB m
  G5]` against the binder's `![Z_A, Z_B]` — the landed module's own §3/§4
  application shape).  If any `exact` hesitates, pre-state the goal at the
  `show`-unfolded spelling or `unfold` the one plain def
  (`quadricMiddleChartDatum`, `quadricMiddleChartDummyKappa`) before the
  application — the landed P3 posture, proof-level only.
* **P2 — the `by omega` in `quadricZFamily_eq_high_of_keptVariable`.**  The
  proof term `quadricZHigh m QHr hpm.2 (by omega)` must close
  `2 * m - p ≤ m` from the binder `hpm : m < p ∧ p ≤ 2 * m` — the exact
  C14:315 shape, green there; fallback the explicit ascription
  `(by omega : 2 * m - p ≤ m)` or the term `Nat.sub_le_iff_le.mpr hpm.2`-style
  arithmetic (never a hypothesis restatement).
* **P3 — the `_` placeholders for the family/hZne slots in §3's proof
  terms.**  The applications pass `_` for `Z`/`hZne` where the goal's own
  spelling determines them; if postponement fights the elaboration order,
  supply the explicit terms (the goal's own `quadricZFamily m QLr QHr` and
  `quadricZFamily_ne_zero m QLr QHr` spellings — C14:303's `_ _` precedent is
  green; both spellings appear in the statement, so `show` is never needed).
* **P4 — the `quadricMiddleChartDatum` delta in
  `quadricHodgeData_middleChart_hcCellClosed_of_keptVariable`.**  The proof is
  the §4 minimal-gates row's own term; the goal's datum is the body spelled
  open.  Plain-def delta at default transparency closes it (the landed
  module's own §5 rows close by the same unfolding, its P3); if it fights,
  preface with `show` at the `quadricMiddleChartDatum …` spelling or
  `unfold quadricMiddleChartDatum` — never a new lemma.
* **P5 — the ℕ∞ coercions in the seam binders.**  `hupLow`'s `(p : ℕ∞)` and
  `hupHigh`'s `((2 * m - q : ℕ) : ℕ∞)` are the kept-variable rows' own
  spellings, copied verbatim; the `binop%` lift lives in those modules, and
  both were kernel-green in their cones (the KV `:493`, C11 `:447`).  If the
  `ℕ∞` elaboration fights, respell as `((p : ℕ) : ℕ∞)` (C08's twin spelling,
  `GSTG5ComapChain.lean:787` — the same term).
* **P6 — THE SEQUENCING + CONE LAWS.**  This module imports
  `GSTQuadricTruncationZ` (W6-H, registered `7dc47c2`),
  `GSTQuadricKeptVariable` (WAVE25-G3-3, registered root, lakefile
  `:2180` region), `GSTKeptVariableCorrectedLattice` (R6-C11, registered
  root) and `GSTQuadricMiddleChartHC` (R6-D06's completion, registered
  root).  It does NOT import `GSTG5UpperTransport` (the landed module still
  carries the pre-repair `quadricLinearPoint` statement spellings — the C11
  P1 repair posture) and does NOT import `GSTZFamilyCompletion` (whose cone
  carries C09).  Legal as a spine-lib ROOT, appended AFTER
  `GSTQuadricMiddleChartHC` (the W6-H P5 sequencing precedent); NEVER add
  this module to an ACTIVE/DIAGNOSTICS lane entry.  T1 law: the module
  imports no `GSTTwelvePoint*` and no legacy suffix.

ZERO placeholder tokens, ZERO assumed-away content, ZERO kernel-bridging
tactics.  Expected axiom set of every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.
-/

end -- noncomputable section
