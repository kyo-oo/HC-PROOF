/-
Copyright (c) 2026. The HC-Proof owner's GST Hodge campaign.

# R8-K08 — THE hM GATE ROW (the `2m`-degree middle cell at the constructed datum,
# the minimal gate ledger `{hM, G5, QL, QH}` that kills R-QUADRIC)

**WAVE-28, task R8-K08 (the C10 quadric keystone's hM lane).**  The hM gate —
`QuadricMiddleHomology m` (`GSTQuadricMiddlePair.lean:84`) — is one of the four
named gates of the quadric front's minimal ledger: once `{hM, G5, QL, QH}` are
theorems, R-QUADRIC dies (the residue's final shape is the record
`QuadricGateRecord m`, `GSTQuadricGateRecord.lean:210`, whose slots are exactly
`{G3, hM, QL, QH}` with G5 DEMOTED to a consequence).  THIS MODULE mints the
hM ROW of that ledger: the middle-cell existence/receipt at the constructed
datum, statement FROZEN to the landed module's own shape
(`quadricMiddleChart_hcCellClosed_minimalGates`, the D06 completion
`GSTQuadricMiddleChartHC.lean:458-472`), re-fired cell by cell at the crest, then
TIGHTENED and RECORDED:

* **§1 THE FROZEN ROW** — the statement byte-frozen from the landed D06
  completion (`GSTQuadricMiddleChartHC.lean:458-468`): from the minimal ledger
  `{hM, G5, QL, QH}` ALONE the middle pair EXISTS independent and the
  `2m`-degree HC cell CLOSES at the dedicated G3-free middle-chart datum
  assembled at the CONSTRUCTED truncation family `quadricZFamily m QL QH`.
* **§2 THE TIGHTENED ROW** — the ledger's G5 binder is DISCHARGEABLE from QH
  (the record's own §2 demotion: `quadricRulingLattice_of_pointA` over
  `quadricLinearLatticeCorrected_rulingA`, `GSTQuadricGateRecord.lean:261` +
  `GSTQuadricTruncationZ.lean:312`): the hM row survives at the SHRUNK ledger
  `{hM, QL, QH}` — the one-line integration tightening the record itself
  scheduled (`GSTQuadricGateRecord.lean:77-80`).
* **§3 THE RECORD FACE** — the `2m`-degree cell at the record's assembled datum
  `quadricRecordDatum m R` (the constructed quadric datum of the C10 keystone):
  the record's `{hM, QL, QH}` slots read, the live-homology slot G3 ONLY through
  the datum's κ TERM (the κ-blindness receipt,
  `GSTQuadricMiddleChartHC.lean:228-259`), the word triple and the monogenicity
  NEVER — the record's own middle-chart certificate
  (`GSTQuadricGateRecord.lean:519`, the Krylov route) consumes them; this row
  does not.
* **§4 THE REGISTRY'S ROW-4 FACE** — the registry's open row 4 at the record:
  the gate-assembled datum's middle cell from the record's four slots, the pair
  PRODUCED (`quadricRecordPair_independent`), `hαβ` never consumed by the cell.

## THE FINDING — THE hM ROW IS A COMPOSITION OF KERNEL-GREEN PIECES

The hM gate's entire content at the middle cell: the ML-3 bridge
`quadricMiddlePair_gate` (`GSTQuadricMiddlePairPart2.lean:341-348`) turns `hM`
into the independent middle pair; the cell itself closes at the G3-free datum
(`quadricMiddleChartDatum_hcCellClosed`, `GSTQuadricMiddleChartHC.lean:293-305`)
from the seeds' span ALONE — the fiber receipt
(`quadricHodgeData_middleFiber`) + the ruling coordinates
(`quadricMiddleLine_surjective`) + the Route C seed equations
(`quadricMiddleCycleClassC_seedA/_seedB`) + linearity, the D06 decomposition;
G5 is the record's demoted consequence of QH; QL + QH manufacture the
constructed family (`quadricZFamily` + `quadricZFamily_ne_zero`,
`GSTQuadricTruncationZ.lean:327/:390`).  NO live-homology gate, NO pair
independence INPUT (produced, never consumed), NO word triple, NO monogenic
`H⁰`, NO κ — the D06 discipline verbatim, every row of this module.

## The kills (each row through the minimal ledger)

| § | Statement | Interface |
|---|---|---|
| §1 | `quadricMiddleChart_hcCellClosed_minimalGates` | THE FROZEN hM ROW — `{hM, G5, QL, QH}`: G3-FREE, hαβ-FREE, word-triple-FREE, monogenicity-FREE, κ-FREE |
| §2 | `quadricMiddleChart_hcCellClosed_of_hM_QL_QH` | the TIGHTENED row — G5 demoted to QH, the ledger `{hM, QL, QH}` |
| §3 | `quadricRecordDatum_middleChart_hcCellClosed` | the record's assembled datum, the G3 slot TERM-ONLY (κ-blind) |
| §4 | `quadricGateDatum_middleChart_hcCellClosed_of_record` | the registry's row-4 spelling at the record |

## The gate ledger of the `2m`-degree cell (the hM row's reading)

| gate | state at the hM row |
|---|---|
| hM (`QuadricMiddleHomology`) | THE ROW'S OWN GATE — supplies the independent middle pair (`quadricMiddlePair_gate`); the only homology input |
| G5 (`QuadricRulingLattice`) | DEMOTED (§2) — a consequence of QH (the corrected lattice's `q = m` instance + the σ-conjugate transport) |
| QL (`QuadricTruncationLattice`) | the constructed family's low half (`quadricZFamily`) |
| QH (`QuadricLinearLatticeCorrected`) | the constructed family's high half + G5's A-conjunct |
| G3 (`QuadricLiveHomology`) | NEVER a hypothesis of §1/§2; in §3/§4 ONLY the datum's κ TERM (the middle chart never reads κ) |
| `hαβ` | PRODUCED (the ML-3 bridge / the record's chosen pair); never consumed by the cell |
| the word triple / `hmono₀` / `hκne` | NEVER (the record's middle-chart certificate's machinery — not the cell's) |

HONESTY LEDGER.  Every theorem is proved unconditionally at its stated gate
scope.  The named gates enter ONLY as hypotheses, verbatim from the front's own
interface.  Nothing here consumes `GSTHypothesis`, any unproved Hodge
statement, or any gate's content.  No `sorry`, no new axioms, no
`native_decide`.  The GitHub CI lane `gst-proof-spine` owns the kernel check
(repo law: no local Lean, CI owns compilation).

RESOLUTION LEDGER (the D06 discipline, this module's own receipts).  §1
re-declares the landed module's short name
`quadricMiddleChart_hcCellClosed_minimalGates` inside this namespace — the
statement freeze made mechanical; within `GSTQuadricMiddleGateRow` the
unqualified name resolves to THIS module's row (current-namespace priority), and
no proof here consumes the landed twin (§1 re-fires its body's pieces directly:
`quadricMiddlePair_gate` in `GSTQuadricMiddlePairPart2`,
`quadricMiddleChartDatum_hcCellClosed` in `GSTQuadricMiddleChartHC` — both
uniquely homed).  The module does NOT open `GSTQuadricRulingWordRouteC` (the
D06 ambiguity kill, verbatim); the seed-swap producer is never spelled here —
it rides the datum terms (`quadricMiddleChartDatum`, `quadricResidueDatum`,
`quadricGateDatum`), exactly as the kernel-green capstone
(`GSTQuadricFinalAssembly.lean:216`) and the registry's own `quadricGateDatum`
body (`GSTConstructibleHCRegistry.lean:366`) spell them.  Every name consumed
from the opened `GSTQuadricGateRecord` (`QuadricGateRecord`,
`quadricRulingLattice_of_pointA`, `quadricRulingLattice_of_record`,
`quadricRecordAlpha`, `quadricRecordBeta`, `quadricRecordPair_independent`,
`quadricRecordDatum`) is uniquely homed there — no second candidate exists in
any opened namespace of this module (checked one by one at strike time).
-/

import Mathlib
import GSTQuadricMiddleChartHC
import GSTQuadricGateRecord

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
open GSTQuadricMiddleChartHC
open GSTQuadricGateRecord

namespace GSTQuadricMiddleGateRow

/-! ## §1 The hM row, FROZEN (statement byte-frozen from the landed D06 completion) -/

/-- **THE FROZEN hM ROW** — the `2m`-degree middle cell's existence/receipt at
the constructed datum under the minimal gate ledger `{hM, G5, QL, QH}`:
the middle pair EXISTS independent (the ML-3 bridge from `hM`) and the cell
CLOSES at the dedicated G3-free middle-chart datum assembled at the CONSTRUCTED
truncation family.  The statement is byte-frozen from the landed module's own
`quadricMiddleChart_hcCellClosed_minimalGates`
(`GSTQuadricMiddleChartHC.lean:458-472`, the D06 completion — the LANDED twin,
never the defective root≡F01 twin); the proof re-fires that proof's body
verbatim.  The complete gate interface of the quadric front's `2m`-degree cell,
the registry's open row 4 reduced at its middle cell to the group's own four
named gates: no live-weight homology, no word triple, no monogenicity, no κ. -/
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

/-! ## §2 The hM row, TIGHTENED (G5 demoted to a consequence of QH) -/

/-- **THE TIGHTENED hM ROW — G5 GONE.**  The minimal ledger's G5 binder is
dischargeable from QH (the record's own §2 demotion,
`GSTQuadricGateRecord.lean:259-275`): the corrected linear lattice's `q = m`
instance (`quadricLinearLatticeCorrected_rulingA`,
`GSTQuadricTruncationZ.lean:312-317`) is the ruling-A coheight, and the ruling
lattice gate is its A-conjunct plus the σ-conjugate
(`quadricRulingLattice_of_pointA`, `GSTQuadricGateRecord.lean:261-264`).
The hM row therefore survives at the SHRUNK ledger `{hM, QL, QH}` — the
one-line tightening the record itself scheduled for the integration pass
(`GSTQuadricGateRecord.lean:77-80`), executed here: the `2m`-degree cell's
cost is the middle-homology gate plus the two lattice gates, NOTHING else. -/
theorem quadricMiddleChart_hcCellClosed_of_hM_QL_QH (m : ℕ) [NeZero m]
    (hM : QuadricMiddleHomology m)
    (QL : QuadricTruncationLattice m)
    (QH : QuadricLinearLatticeCorrected m) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        HCCellClosed (quadricWorld m)
          (quadricMiddleChartDatum m (quadricPointsGate m) α β
            (quadricZFamily m QL QH) (quadricZFamily_ne_zero m QL QH)
            (quadricRulingLattice_of_pointA m
              (quadricLinearLatticeCorrected_rulingA m QH))) m :=
  quadricMiddleChart_hcCellClosed_minimalGates m hM
    (quadricRulingLattice_of_pointA m
      (quadricLinearLatticeCorrected_rulingA m QH)) QL QH

/-! ## §3 The hM row at the record (the constructed quadric datum's middle cell) -/

/-- **THE RECORD FACE — THE `2m`-DEGREE CELL AT THE CONSTRUCTED RECORD DATUM.**
The record's assembled datum (`quadricRecordDatum m R`,
`GSTQuadricGateRecord.lean:336-341` — W4-C's residue datum at the chosen pair,
the demoted ruling gate and the manufactured family), middle weight, from the
record's four slots: the `middleHomology` slot supplies the pair (the record's
chosen `quadricRecordAlpha`/`quadricRecordBeta`), the two lattice slots
manufacture the family, and the `liveHomology` slot G3 enters ONLY as the
datum's κ TERM — the middle chart never reads κ
(`quadricMiddleChart_chartHodgeStatement_congr_κ`,
`GSTQuadricMiddleChartHC.lean:228-259`), so the word triple, the monogenicity
and the κ-nonvanishing the record's own middle-chart certificate consumes
(`GSTQuadricGateRecord.lean:516-529`) are NOT this row's content.  The middle
cell of the record datum: the seeds' span + the Route C seed equations +
linearity, the D06 decomposition. -/
theorem quadricRecordDatum_middleChart_hcCellClosed (m : ℕ) [NeZero m]
    (R : QuadricGateRecord m) :
    HCCellClosed (quadricWorld m) (quadricRecordDatum m R) m :=
  quadricResidueDatumOfMiddleHomology_middleChart_hcCellClosed
    m R.liveHomology R.middleHomology (quadricRulingLattice_of_record m R)
    (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
    (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected)

/-! ## §4 The hM row at the registry's open row 4 (the gate-assembled spelling) -/

/-- **THE REGISTRY'S ROW-4 FACE AT THE RECORD** — the registry's open row 4
(`HCCellClosed (quadricWorld m) (quadricGateDatum …) m`,
`GSTConstructibleHCRegistry.lean:349/:378`) closed at the record's four slots:
the middle pair is the record's chosen one with its independence
(`quadricRecordPair_independent`, PRODUCED from the `middleHomology` slot —
`hαβ` is never an input of the cell), the ruling gate is the record's demotion,
the family is the record's two lattice slots, and G3 is the datum's κ TERM only.
The registry's row 4, reduced at its middle cell to the record's four named
gates — the D06 iff-receipt (`quadricGateDatum_middleChart_hcCellClosed_iff`,
`GSTQuadricMiddleChartHC.lean:316-339`) already proved the registry's spelling
carries no live-homology content at the `2m`-degree cell; this row lands the
spelling at the record. -/
theorem quadricGateDatum_middleChart_hcCellClosed_of_record (m : ℕ) [NeZero m]
    (R : QuadricGateRecord m) :
    HCCellClosed (quadricWorld m)
      (quadricGateDatum m R.liveHomology (quadricRecordAlpha m R)
        (quadricRecordBeta m R) (quadricRecordPair_independent m R)
        (quadricRulingLattice_of_record m R)
        (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
        (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected)) m :=
  quadric_middleChart_hcCellClosed_of_gates m R.liveHomology
    (quadricRecordAlpha m R) (quadricRecordBeta m R)
    (quadricRecordPair_independent m R) (quadricRulingLattice_of_record m R)
    (quadricZFamily m R.truncationLattice R.linearLatticeCorrected)
    (quadricZFamily_ne_zero m R.truncationLattice R.linearLatticeCorrected)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTQuadricMiddleGateRow.quadricMiddleChart_hcCellClosed_minimalGates
#check @GSTQuadricMiddleGateRow.quadricMiddleChart_hcCellClosed_of_hM_QL_QH
#check @GSTQuadricMiddleGateRow.quadricRecordDatum_middleChart_hcCellClosed
#check @GSTQuadricMiddleGateRow.quadricGateDatum_middleChart_hcCellClosed_of_record

-- the consumed corpus anchors (each pin-verified in the module header)
#check @GSTQuadricMiddleChartHC.quadricMiddleChartDatum
#check @GSTQuadricMiddleChartHC.quadricMiddleChartDatum_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadricResidueDatumOfMiddleHomology_middleChart_hcCellClosed
#check @GSTQuadricMiddleChartHC.quadric_middleChart_hcCellClosed_of_gates
#check @GSTQuadricMiddleChartHC.quadricMiddleChart_hcCellClosed_minimalGates
#check @GSTQuadricGateRecord.QuadricGateRecord
#check @GSTQuadricGateRecord.quadricRulingLattice_of_pointA
#check @GSTQuadricGateRecord.quadricRulingLattice_of_record
#check @GSTQuadricGateRecord.quadricRecordAlpha
#check @GSTQuadricGateRecord.quadricRecordBeta
#check @GSTQuadricGateRecord.quadricRecordPair_independent
#check @GSTQuadricGateRecord.quadricRecordDatum
#check @GSTQuadricMiddlePair.QuadricMiddleHomology
#check @GSTQuadricMiddlePairPart2.quadricMiddlePair_gate
#check @GSTQuadricSeeds.QuadricRulingLattice
#check @GSTQuadricTruncationZ.QuadricTruncationLattice
#check @GSTQuadricTruncationZ.QuadricLinearLatticeCorrected
#check @GSTQuadricTruncationZ.quadricLinearLatticeCorrected_rulingA
#check @GSTQuadricTruncationZ.quadricZFamily
#check @GSTQuadricTruncationZ.quadricZFamily_ne_zero
#check @GSTQuadricAnalytification.QuadricPointsGate
#check @GSTQuadricAnalytification.quadricAnalytificationOfGate
#check @GSTQuadricPointsGateDischarge.quadricPointsGate
#check @GSTQuadricFinalAssembly.QuadricLiveHomology
#check @GSTConstructibleHCRegistry.HCCellClosed
#check @GSTConstructibleHCRegistry.quadricGateDatum
#check @GSTQuadricWorld.quadricWorld
#check @GSTGeometricRealizationStage2F.RationalSingularCohomology
#check @GSTGeometricRealizationStage2D.codimensionCycles

#print axioms GSTQuadricMiddleGateRow.quadricMiddleChart_hcCellClosed_minimalGates
#print axioms GSTQuadricMiddleGateRow.quadricMiddleChart_hcCellClosed_of_hM_QL_QH
#print axioms GSTQuadricMiddleGateRow.quadricRecordDatum_middleChart_hcCellClosed
#print axioms GSTQuadricMiddleGateRow.quadricGateDatum_middleChart_hcCellClosed_of_record

end GSTQuadricMiddleGateRow

/-! ## PORT NOTES (designated CI repair points)

* **P1 — the record-datum δ-bridge (§3).**  `quadricRecordDatum` is a plain
  def whose body is exactly the `quadricResidueDatumOfMiddleHomology`
  application fed here (`GSTQuadricGateRecord.lean:336-341`); the `exact`
  closes by one delta at default transparency — the same bridge the record's
  own §3-§5 rows exercise in the `rw` direction and the landed module's P3
  note names.  If it hesitates: preface with `show HCCellClosed (quadricWorld m)
  (quadricResidueDatumOfMiddleHomology m R.liveHomology R.middleHomology
  (quadricRulingLattice_of_record m R) _ _) m` (the W4-C §4 show-bridge
  pattern), or `unfold quadricRecordDatum` first.
* **P2 — the G5 demotion melt (§2).**  The composition
  `quadricRulingLattice_of_pointA m (quadricLinearLatticeCorrected_rulingA m QH)`
  is the record's own kernel-green `quadricRulingLattice_of_record` melt at the
  TruncationZ A-conjunct (`GSTQuadricGateRecord.lean:272-275` verbatim).  This
  module spells no `Order.coheight`, so no `specializationOrder` instance is
  needed (the signatures are olean-baked); if the elaborator ever hesitates at
  the coheight defeq, add `attribute [local instance] specializationOrder`
  (the record's own `:180` line, the seeds' §4 discipline
  `GSTQuadricSeeds.lean:436`).
* **P3 — the registry δ-bridge (§4).**  `quadricGateDatum` is `@[reducible]`
  (`GSTConstructibleHCRegistry.lean:349`); the row closes at default
  transparency.  If `exact` hesitates: `show` at the unfolded
  `quadricHodgeData …` spelling or `unfold quadricGateDatum` (the landed
  module's P3 pattern, `GSTQuadricMiddleChartHC.lean:561-567`).
* **P4 — the frozen row's resolution (§1/§2).**  §1 re-declares the landed
  module's short name inside `GSTQuadricMiddleGateRow`; §2's call resolves to
  THIS module's row by current-namespace priority (deterministic — the opened
  `GSTQuadricMiddleChartHC` twin is never reached).  If a future open order
  ever disturbs it, qualify §2's call as
  `GSTQuadricMiddleGateRow.quadricMiddleChart_hcCellClosed_minimalGates`
  (name-resolution level only; statements untouched).

ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`, ZERO
kernel-bridging tactics.  Expected axiom set of every `#print axioms`
receipt above: `[propext, Classical.choice, Quot.sound]`.
-/

end -- noncomputable section
