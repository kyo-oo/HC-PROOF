/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-C14 — THE Z FAMILY COMPLETION (every branch of `quadricZFamily`, THEOREM-backed)

**Strike R6-C14 of wave-26.**  W6-H landed the Z truncation family
(`GSTQuadricTruncationZ.quadricZFamily`, the `dite` over the weight trichotomy)
with its two LIVE branches gated on the two named lattice gates: the LOW slice
`p < m` on `QuadricTruncationLattice m` (the truncation sub-quadrics' generic
points), the HIGH slice `m < p ≤ 2m` on `QuadricLinearLatticeCorrected m`
(the corrected linear route — the tower's mirrored gate, corrected to the
codimension `2m - q`).  THIS MODULE COMPLETES THE FAMILY: both gates are
packaged from the SISTER DROPS' landed rows — consumed BY NAME — so that every
branch of the family is THEOREM-backed, and W4-C's residue datum fires at the
completed family with its `Z`+`hZne` slot AND its `G5` slot both discharged by
theorem.

## THE SISTER ROWS (consumed BY NAME, cited by drop)

* **R6-C08 (`GSTG5ComapChain.lean`, the low chain)** — the tower points
  `quadTruncTowerPoint` (under the keystone, `:593`), the strict chain, the
  ruling link (`:633`), the coheight lower bound `quadTruncTowerPoint_coheight_ge`
  (`:670`), the descend-to-ℕ antisymmetry helper `quadricScheme_coheight_eq_of_le_of_ge`
  (`:710`), and **THE LOW-SLICE PACKAGING ROW**
  `quadricTruncationLattice_of_coheight_le` (`:785`): the gate
  `QuadricTruncationLattice m` fired from the per-weight upper bounds alone
  (C08 supplies the points, the ideals, and every lower bound; the transports
  are this module's SEAM-LOW).
* **R6-C09 (`GSTG5UpperTransport.lean`, the high slice + the G5 sandwich)** —
  the named gate `QuadricLinearLatticeUpper m` (the frozen §0 def), the lower
  bound at the linear rungs `quadLinearPoint_coheight_ge`, **THE HIGH-SLICE
  PACKAGING** `quadricLinearLatticeCorrected_of_upper` (the whole corrected
  gate from the upper gate + the keystone), **THE G5 SANDWICH**
  `quadricRulingLattice_of_upper` (both conjuncts of the seeds'
  `QuadricRulingLattice m`, side B through the Route-C σ-transport), the
  ruling-A face `quadricRulingLatticeA_coheight_of_upper`, and the high-slice
  receipts `quadricLinearLatticeCorrected_highSlice` +
  `quadricZHigh_ne_zero_highSlice`.
* **R6-C11 (`GSTKeptVariableCorrectedLattice.lean`, the kept-variable receipt
  at the comap + the corrected-lattice reduction)** —
  `quadLinearLatticeCorrected_of_coheight_le` (`:447`): the corrected gate
  REDUCED TO THE UPPER BOUND ALONE — the DUAL route to the high slice
  (the primary route is C09's), consuming the same upper gate.
* **R6-C10 — DID NOT LAND** (the strike-drops tree carries no `R6-C10/`
  directory, verified): the hyperbolic-primality keystone
  `QuadricTruncationPrimality m` (W6-H's own def,
  `GSTQuadricTruncationZ.lean:195`) stays a NAMED SEAM, consumed verbatim at
  every sister row that gates on it (C08's chain, C09's lower bound, both
  high-slice routes) — carried OPENLY as `QP`, never hidden, never weakened.

## THE SEAMS (named, frozen, openly carried — the completion's surviving inputs)

1. **SEAM-C10** `QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m` —
   the keystone.  W6-H's NO-DODGE receipt (`quadricTruncationLattice_primality`,
   `:223`) proves the lattice gate IMPLIES the keystone, so no packaging can
   skip it: the seam is load-bearing BY THEOREM (§2 re-derives it from the
   packaging's own output).
2. **SEAM-C09** `QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m` —
   C09's own named residual gate (the strict-chain transport through the side
   retraction), statement FROZEN in C09's drop §STATEMENT.
3. **SEAM-LOW** `hupLow : QuadricTruncationLatticeUpper m` — the low-slice
   per-weight upper transports in the TRANSPARENT form (§1: no point of the
   `p`-th truncation ideal sits above coheight `p`), the row C08's packaging
   consumes, stated here WITHOUT C08's internal point terms (Law-6-safe: the
   seam's MEANING is fixed, its shape is proof-internal; a C08 binder-list
   mismatch repairs at the proof level only — P1).

## What this module proves

* §1 the transparent low-slice seam `QuadricTruncationLatticeUpper`;
* §2 THE LOW-SLICE PACKAGING: `QuadricTruncationLattice m` from SEAM-C10 +
  SEAM-LOW through C08's row BY NAME (+ the no-dodge receipt: the packaging's
  output re-derives the keystone);
* §3 THE HIGH-SLICE PACKAGING, two routes: C09's
  `quadricLinearLatticeCorrected_of_upper` (primary) and C11's
  `quadLinearLatticeCorrected_of_coheight_le` (dual) — both from SEAM-C10 +
  SEAM-C09;
* §4 THE G5 ROW: the seeds' whole ruling gate from SEAM-C10 + SEAM-C09 through
  C09's sandwich row (the datum's `G5` parameter discharges by theorem), with
  both ruling-A faces (C09's transport face + W6-H's corrected-gate anchor);
* §5 **THE PACKAGING THEOREM (the KILL)**: both Z gates + G5 in one
  conjunction;
* §6 THE COMPLETED FAMILY `quadricZFamilyCompleted`: EVERY branch equation
  (low, high, middle, dead) + the full nonvanishing `hZne` at the packaged
  gates (W6-H's own green rows re-fired);
* §7 the high-slice explicit receipts (C09's rows BY NAME + W6-H's green
  twins — every high-slice row lands twice, once per face);
* §8 THE KILL'S KILL: the residue datum at the completed family — the
  four-gate ledger's `Z`+`hZne` row and `G5` row both THEOREM-discharged —
  with the orbit law, the middle-homology ∃-form, both conjecture forms, and
  the apex ledger row (the surviving inputs: G3, the middle pair, and the
  three named seams — NOTHING else).

Execution ledger: every statement is proved unconditionally at its stated
seam scope; the three seams are the front's named residuals, each consumed
through the sister drops' own interfaces.  No `sorry`, no `admit`, no new
axioms, no `native_decide`.  CI-only law: the kernel is the arbiter.
Designated repair points P1-P6 in the footer.
-/

import Mathlib
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricTruncationTower
import GSTFiniteLinePointAlgebra
import GSTQuadricOrbitLawResidue
import GSTQuadricTruncationZ
import GSTG5ComapChain
import GSTG5UpperTransport
import GSTKeptVariableCorrectedLattice

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld GSTQuadricSeeds
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTGeometricRealizationStage2D
open GSTClassicalHodgePointKernelOperatorLift
open GSTGeometricRealizationStage2G
open GSTQuadricTruncationTower
open GSTQuadricAnalytification GSTQuadricPointsGateDischarge
open GSTQuadricFinalAssembly
open GSTQuadricMiddlePair GSTQuadricMiddlePairPart2
open GSTQuadricOrbitLawResidue
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeExactClayStatement
open GSTSingularCohomologyMaps
open GSTQuadricTruncationZ

-- the specialization order on the quadric scheme's points (the seeds' own
-- §4 discipline, `GSTQuadricSeeds.lean:436`): the coheight statements below
-- ride this instance.
attribute [local instance] specializationOrder

open GSTGeometricRealizationStage2F
namespace GSTZFamilyCompletion

/-! ## §1 The transparent low-slice seam -/

/-- **SEAM-LOW — THE LOW-SLICE UPPER TRANSPORT, TRANSPARENT FORM.**  No point
of the quadric scheme whose homogeneous ideal IS the `p`-th truncation ideal
sits above coheight `p`, at every low weight `p < m`.  This is the row C08's
packaging `quadricTruncationLattice_of_coheight_le` (drop `:785`) consumes —
the per-weight upper bounds — stated here WITHOUT C08's internal point terms:
the tower point's ideal equation is supplied at application time by C08's own
`quadTruncTowerPoint_asIdeal` receipt (`:599`).  The shape is deliberately
`∀ x`-conditional (the bound is intrinsic to the ideal, never to a chosen
witness), so a C08 binder-list mismatch repairs at the proof level only
(P1) — the seam's statement stays frozen. -/
def QuadricTruncationLatticeUpper (m : ℕ) : Prop :=
  ∀ p : ℕ, ∀ (_ : p < m), ∀ x : quadricScheme m,
    x.asHomogeneousIdeal.toIdeal = quadSideIdeal m (quadTruncKept m p) →
      Order.coheight x ≤ ((p : ℕ) : ℕ∞)

/-! ## §2 The low-slice packaging (C08's row, by name) -/

/-- **THE LOW-SLICE GATE, PACKAGED** — `QuadricTruncationLattice m`
(`GSTQuadricTruncationZ.lean:213`, statement verbatim) from SEAM-C10 (the
keystone) + SEAM-LOW, through **R6-C08's packaging row**
`GSTG5ComapChain.quadricTruncationLattice_of_coheight_le` (drop `:785`):
C08's tower points, ideals, and lower bounds + the per-weight transports read
off the transparent seam at C08's own tower points (their `asIdeal` receipt
supplies the ideal equation).  Every input is a sister row consumed BY NAME;
the keystone `QP` is R6-C10's front (the drop did not land — named seam). -/
theorem quadricTruncationLattice_packaged (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    GSTQuadricTruncationZ.QuadricTruncationLattice m :=
  GSTG5ComapChain.quadricTruncationLattice_of_coheight_le m QP
    (fun p hp => hupLow p hp
      (GSTG5ComapChain.quadTruncTowerPoint m QP p hp)
      (GSTG5ComapChain.quadTruncTowerPoint_asIdeal m QP p hp))

/-- **THE NO-DODGE RECEIPT AT THE PACKAGING** — the low-slice packaging's own
output RE-DERIVES the keystone (W6-H's `quadricTruncationLattice_primality`,
`GSTQuadricTruncationZ.lean:223`): a discharger of the low gate consumes the
hyperbolic-primality keystone whether it wants to or not — SEAM-C10 is
load-bearing by theorem, not by fiat. -/
theorem quadricTruncationLattice_packaged_keystone (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    GSTQuadricTruncationZ.QuadricTruncationPrimality m :=
  GSTQuadricTruncationZ.quadricTruncationLattice_primality m
    (quadricTruncationLattice_packaged m QP hupLow)

/-! ## §3 The high-slice packaging (two routes, both by name) -/

/-- **THE HIGH-SLICE GATE, PACKAGED — PRIMARY ROUTE (R6-C09)** —
`QuadricLinearLatticeCorrected m` (`GSTQuadricTruncationZ.lean:266`,
statement verbatim) from SEAM-C10 + SEAM-C09 through **C09's packaging row**
`GSTG5UpperTransport.quadricLinearLatticeCorrected_of_upper` (drop
§STATEMENT, frozen): the whole corrected gate at the whole linear slice, the
upper gate + the keystone + C09's landed lower bound at the linear rungs. -/
theorem quadricLinearLatticeCorrected_packaged (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m) :
    GSTQuadricTruncationZ.QuadricLinearLatticeCorrected m :=
  GSTG5UpperTransport.quadricLinearLatticeCorrected_of_upper m QP QU

/-- **THE HIGH-SLICE GATE, PACKAGED — DUAL ROUTE (R6-C11)** — the same
corrected gate from SEAM-C10 + the upper bound alone through **C11's
reduction row** `GSTKeptVariableCorrectedLattice.quadLinearLatticeCorrected_of_coheight_le`
(drop `:447`): the kept-variable receipt's packaging — the corrected gate
REDUCED TO THE UPPER BOUND ALONE.  The two routes are independent landings of
the same slice; the module's spine consumes the primary (C09) route, this row
stands as the C11 consumption receipt (if C11's binder list fights, the
repair is this proof line only — P2). -/
theorem quadricLinearLatticeCorrected_packaged_of_C11 (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m) :
    GSTQuadricTruncationZ.QuadricLinearLatticeCorrected m :=
  GSTKeptVariableCorrectedLattice.quadLinearLatticeCorrected_of_coheight_le m QP QU

/-! ## §4 The G5 row (C09's sandwich; the datum's `G5` slot discharges) -/

/-- **THE SEEDS' WHOLE RULING GATE, PACKAGED** — `QuadricRulingLattice m`
(`GSTQuadricSeeds.lean:441`, statement verbatim) from SEAM-C10 + SEAM-C09
through **C09's sandwich row** `quadricRulingLattice_of_upper` (drop
§STATEMENT, frozen): BOTH conjuncts — side A through the upper gate + C08's
lower comap chain, side B through the Route-C σ-transport (the point swap +
the coheight transport).  The residue datum's `G5` parameter is hereby a
THEOREM row, not a hypothesis. -/
theorem quadricRulingLattice_packaged (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m) :
    GSTQuadricSeeds.QuadricRulingLattice m :=
  GSTG5UpperTransport.quadricRulingLattice_of_upper m QP QU

/-- **THE RULING-A COHEIGHT, FACE 1 (C09's transport)** — the first conjunct
of the seeds' ruling gate through C09's `quadricRulingLatticeA_coheight_of_upper`
(drop §STATEMENT, frozen). -/
theorem quadricRulingLatticeA_coheight_packaged (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m) :
    Order.coheight (quadricRulingPointA m) = ((m : ℕ) : ℕ∞) :=
  GSTG5UpperTransport.quadricRulingLatticeA_coheight_of_upper m QP QU

/-- **THE RULING-A COHEIGHT, FACE 2 (W6-H's corrected-gate anchor)** — the
same conjunct through Z's own `quadricLinearLatticeCorrected_rulingA`
(`GSTQuadricTruncationZ.lean:312`) fired at the packaged corrected gate: the
`q = m` instance of the corrected gate IS the ruling-A coheight.  The two
faces close the same row from two landings — the sandwich displayed. -/
theorem quadricRulingLatticeA_coheight_of_corrected (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m) :
    Order.coheight (quadricRulingPointA m) = m :=
  GSTQuadricTruncationZ.quadricLinearLatticeCorrected_rulingA m
    (GSTG5UpperTransport.quadricLinearLatticeCorrected_of_upper m QP QU)

/-! ## §5 THE PACKAGING THEOREM (the KILL) -/

/-- **THE PACKAGING THEOREM** — the Z family's two lattice gates AND the
seeds' ruling gate, in one conjunction, from the three named seams:
the LOW slice `QuadricTruncationLattice m` through R6-C08's row, the HIGH
slice `QuadricLinearLatticeCorrected m` through R6-C09's row (C11's dual
route in §3), the `G5` gate through R6-C09's sandwich.  This is the row that
makes every branch of `quadricZFamily` THEOREM-backed: §6 feeds it to the
family, §8 feeds it to the residue datum.  The surviving named seams:
`QP` (R6-C10, the drop that did not land), `QU` (C09's own residual gate),
`hupLow` (the low-slice transports). -/
theorem quadricZGates_packaged (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    GSTQuadricTruncationZ.QuadricTruncationLattice m ∧
      GSTQuadricTruncationZ.QuadricLinearLatticeCorrected m ∧
      GSTQuadricSeeds.QuadricRulingLattice m :=
  ⟨quadricTruncationLattice_packaged m QP hupLow,
   quadricLinearLatticeCorrected_packaged m QP QU,
   quadricRulingLattice_packaged m QP QU⟩

/-! ## §6 The completed family — every branch THEOREM-backed -/

/-- **THE COMPLETED Z FAMILY** — W6-H's `quadricZFamily` at the packaged
gates: the family EXISTS from the three named seams alone (no `QL`/`QH`
hypotheses — both are theorem rows now).  Low weights: the truncation
sub-quadric cycles; high weights: the corrected linear cycles; middle and
dead weights: zero (the datum's cycle-class maps never read those slots). -/
noncomputable def quadricZFamilyCompleted (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m)
    (p : ℕ) : codimensionCycles (quadricWorld m).X p :=
  GSTQuadricTruncationZ.quadricZFamily m
    (quadricZGates_packaged m QP QU hupLow).1
    (quadricZGates_packaged m QP QU hupLow).2.1 p

/-- **THE LOW BRANCH, THEOREM-BACKED** — the completed family at a low weight
IS the truncation sub-quadric cycle (W6-H's `quadricZFamily_eq_low` re-fired
at the packaged gates). -/
theorem quadricZFamilyCompleted_eq_low (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m)
    {p : ℕ} (hp : p < m) :
    quadricZFamilyCompleted m QP QU hupLow p
      = GSTQuadricTruncationZ.quadricZLow m
          (quadricZGates_packaged m QP QU hupLow).1 hp :=
  GSTQuadricTruncationZ.quadricZFamily_eq_low m _ _ hp

/-- **THE HIGH BRANCH, THEOREM-BACKED** — the completed family at a high
weight IS the corrected linear cycle (W6-H's `quadricZFamily_eq_high`
re-fired at the packaged gates). -/
theorem quadricZFamilyCompleted_eq_high (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m)
    {p : ℕ} (hpm : m < p ∧ p ≤ 2 * m) :
    quadricZFamilyCompleted m QP QU hupLow p
      = GSTQuadricTruncationZ.quadricZHigh m
          (quadricZGates_packaged m QP QU hupLow).2.1 hpm.2 (by omega) :=
  GSTQuadricTruncationZ.quadricZFamily_eq_high m _ _ hpm

/-- **THE MIDDLE BRANCH** — the completed family is zero at the middle weight
(the datum reads the ruling seeds `Z_A Z_B` there — W6-H's
`quadricZFamily_middle` re-fired at the packaged gates). -/
theorem quadricZFamilyCompleted_middle (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    quadricZFamilyCompleted m QP QU hupLow m = 0 :=
  GSTQuadricTruncationZ.quadricZFamily_middle m _ _

/-- **THE DEAD BRANCH** — the completed family is zero at the unread slots
(`p > 2m` and the trichotomy's complement — W6-H's `quadricZFamily_eq_dead`
re-fired at the packaged gates). -/
theorem quadricZFamilyCompleted_eq_dead (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m)
    {p : ℕ} (h1 : ¬ p < m) (h2 : ¬ (m < p ∧ p ≤ 2 * m)) :
    quadricZFamilyCompleted m QP QU hupLow p = 0 :=
  GSTQuadricTruncationZ.quadricZFamily_eq_dead m _ _ h1 h2

/-- **THE `hZne` GATE, THEOREM-BACKED** — the completed family does not vanish
at any live weight `p ≤ 2m`, `p ≠ m`: the truncation cycles at the low
weights, the corrected linear cycles at the high weights (W6-H's
`quadricZFamily_ne_zero` re-fired at the packaged gates — the load-bearing
gate of the residue datum, produced from the seams). -/
theorem quadricZFamilyCompleted_ne_zero (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    ∀ p : ℕ, p ≤ 2 * m → p ≠ m → quadricZFamilyCompleted m QP QU hupLow p ≠ 0 :=
  GSTQuadricTruncationZ.quadricZFamily_ne_zero m _ _

/-! ## §7 The high-slice explicit receipts (C09's rows by name + the green twins) -/

/-- **THE WEIGHT-`p` COHEIGHT AT THE HIGH SLICE — C09's ROW, BY NAME** —
C09's `quadricLinearLatticeCorrected_highSlice` (drop §STATEMENT, frozen): at
`m < p ≤ 2m`, the linear point keeping the first `2m+1-p` variables has
coheight `p`. -/
theorem quadricLinearPoint_coheight_highSlice (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    {p : ℕ} (hpm : m < p) (hp2m : p ≤ 2 * m) :
    Order.coheight (quadLinearPoint m (2 * m - p) (by omega)) = ((p : ℕ) : ℕ∞) :=
  GSTG5UpperTransport.quadricLinearLatticeCorrected_highSlice m QP QU hpm hp2m

/-- **THE SAME ROW, W6-H's GREEN TWIN** — Z's own reindex
`quadricLinearPoint_coheight_weight` (`GSTQuadricTruncationZ.lean:274`) at
the packaged corrected gate: zero sister-signature load, the row lands twice
(once per face). -/
theorem quadricLinearPoint_coheight_highSlice_of_Z (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    {p : ℕ} (hp2m : p ≤ 2 * m) (hq : 2 * m - p ≤ m) :
    Order.coheight (quadLinearPoint m (2 * m - p) hq) = p :=
  GSTQuadricTruncationZ.quadLinearPoint_coheight_weight m
    (GSTG5UpperTransport.quadricLinearLatticeCorrected_of_upper m QP QU) hp2m hq

/-- **THE HIGH-SLICE CYCLES DO NOT VANISH — C09's ROW, BY NAME** — C09's
`quadricZHigh_ne_zero_highSlice` (drop §STATEMENT): the corrected linear
cycle at the high slice, nonvanishing, at the C09-packaged gate. -/
theorem quadricZHigh_ne_zero_highSlice_of_C09 (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    {p : ℕ} (hpm : m < p) (hp2m : p ≤ 2 * m) :
    GSTQuadricTruncationZ.quadricZHigh m
      (GSTG5UpperTransport.quadricLinearLatticeCorrected_of_upper m QP QU)
      hp2m (by omega) ≠ 0 :=
  GSTG5UpperTransport.quadricZHigh_ne_zero_highSlice m QP QU hpm hp2m

/-- **THE SAME NONVANISHING, W6-H's GREEN TWIN** — Z's own
`quadricZHigh_ne_zero` (`GSTQuadricTruncationZ.lean:293`) at the packaged
corrected gate: the high-slice nonvanishing lands twice (once per face);
if C09's elided binder list fights at CI, this twin is the one-line repair
(P3). -/
theorem quadricZHigh_ne_zero_highSlice_of_Z (m : ℕ) [NeZero m]
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    {p : ℕ} (hpm : m < p) (hp2m : p ≤ 2 * m) :
    GSTQuadricTruncationZ.quadricZHigh m
      (GSTG5UpperTransport.quadricLinearLatticeCorrected_of_upper m QP QU)
      hp2m (by omega) ≠ 0 :=
  GSTQuadricTruncationZ.quadricZHigh_ne_zero m _ hp2m (by omega)

/-! ## §8 THE KILL'S KILL — the residue datum at the completed family -/

/-- **THE RESIDUE DATUM AT THE COMPLETED FAMILY** — W4-C's `quadricResidueDatum`
slot-bearing assembly with `Z`+`hZne` discharged by the completed family (§6)
and `G5` discharged by C09's sandwich row (§4): the datum's surviving
parameters are G3, the middle pair `α β`, and the three named seams. -/
noncomputable def quadricResidueDatumCompletion (m : ℕ) [NeZero m]
    (G3 : GSTQuadricFinalAssembly.QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    GSTGeometricRealizationStage2G.HodgeBigradedBettiData (quadricWorld m) :=
  GSTQuadricTruncationZ.quadricResidueDatum_truncationZ m G3 α β
    (quadricZGates_packaged m QP QU hupLow).2.2
    (quadricZGates_packaged m QP QU hupLow).1
    (quadricZGates_packaged m QP QU hupLow).2.1

/-- **R-QUADRIC AT THE COMPLETED FAMILY — THE ORBIT LAW.**  W6-H's
`quadricResidueDatum_truncationZ_orbitLaw` re-fired at the packaged gates:
the single-fold orbit law at the completed datum, from G3, the middle pair
with independence, and the three named seams. -/
theorem quadricResidueDatumCompletion_orbitLaw (m : ℕ) [NeZero m]
    (G3 : GSTQuadricFinalAssembly.QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (quadricResidueDatumCompletion m G3 α β QP QU hupLow) :=
  GSTQuadricTruncationZ.quadricResidueDatum_truncationZ_orbitLaw m G3 α β hαβ _ _ _

/-- **THE MIDDLE-HOMOLOGY FORM OF THE COMPLETION** — the four-gate ledger's
`Z`+`hZne` row and `G5` row THEOREM-discharged, the middle pair produced by
the ML-3 gate bridge: W6-H's
`quadricResidueDatum_truncationZ_orbitLaw_of_middleHomology` re-fired at the
packaged gates. -/
theorem quadricResidueDatumCompletion_orbitLaw_of_middleHomology
    (m : ℕ) [NeZero m]
    (G3 : GSTQuadricFinalAssembly.QuadricLiveHomology m)
    (hM : GSTQuadricMiddlePair.QuadricMiddleHomology m)
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        NativeGSTSingleFoldOrbitLaw (quadricWorld m)
          (quadricResidueDatum m G3 α β
            (quadricZGates_packaged m QP QU hupLow).2.2
            (quadricZFamilyCompleted m QP QU hupLow)
            (quadricZFamilyCompleted_ne_zero m QP QU hupLow)) :=
  GSTQuadricTruncationZ.quadricResidueDatum_truncationZ_orbitLaw_of_middleHomology
    m G3 hM _ _ _

/-- **BOTH CONJECTURE FORMS AT THE COMPLETED DATUM** — W6-H's
`quadricResidueDatum_truncationZ_everyHodge` re-fired at the packaged gates. -/
theorem quadricResidueDatumCompletion_everyHodge (m : ℕ) [NeZero m]
    (G3 : GSTQuadricFinalAssembly.QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    EveryHodgeClassIsRationalAlgebraic
        (quadricResidueDatumCompletion m G3 α β QP QU hupLow) ∧
      EveryHodgeClassIsFiniteRationalCombination
        (quadricResidueDatumCompletion m G3 α β QP QU hupLow) :=
  GSTQuadricTruncationZ.quadricResidueDatum_truncationZ_everyHodge m G3 α β hαβ _ _ _

/-- **THE APEX — THE FOUR-GATE LEDGER, CONSUMED.**  From G3, the
middle-homology gate, and the three named seams ALONE, a bigraded Betti datum
of the quadric world exists with the single-fold orbit law and both
conjecture forms at it: the four-gate ledger's `G5` row and `Z`+`hZne` row are
THEOREM rows now (R6-C09's sandwich + this module's packaging); the surviving
gates are G3, the middle pair, and the Z front's three lattice-transport
seams. -/
theorem quadricFront_of_slices (m : ℕ) [NeZero m]
    (G3 : GSTQuadricFinalAssembly.QuadricLiveHomology m)
    (hM : GSTQuadricMiddlePair.QuadricMiddleHomology m)
    (QP : GSTQuadricTruncationZ.QuadricTruncationPrimality m)
    (QU : GSTG5UpperTransport.QuadricLinearLatticeUpper m)
    (hupLow : QuadricTruncationLatticeUpper m) :
    ∃ D : GSTGeometricRealizationStage2G.HodgeBigradedBettiData (quadricWorld m),
      NativeGSTSingleFoldOrbitLaw (quadricWorld m) D ∧
        EveryHodgeClassIsRationalAlgebraic D ∧
          EveryHodgeClassIsFiniteRationalCombination D := by
  obtain ⟨α, β, hαβ, hlaw⟩ :=
    quadricResidueDatumCompletion_orbitLaw_of_middleHomology m G3 hM QP QU hupLow
  exact ⟨_, hlaw,
    exactHodge_of_one_GST_fold_orbit hlaw,
    finiteRationalCombination_of_one_GST_fold_orbit hlaw⟩

/-! ## Receipts

PORT NOTES (the designated repair points, in strike order):
* (P1) **C08's packaging row** (`quadricTruncationLattice_of_coheight_le`,
  drop `:785`) + the tower-point applications: this module is locked to the
  sister NOTES (never their full modules), so the exact binder list is the
  inferred one — `(m) [NeZero m] (QP) (hle : ∀ p < m, coheight (tower point)
  ≤ p)`.  Repair menu, strike order: (i) if `hle`'s binder shape differs
  (implicit `p`/`hp`, a different cast spelling), adjust the lambda in
  `quadricTruncationLattice_packaged`'s proof — the SEAM'S STATEMENT (the
  transparent `∀ x` form, §1) is untouched; (ii) if
  `GSTG5ComapChain.quadTruncTowerPoint`'s binder list differs (e.g. `(m) (QP)
  {p} (hp)`, or a kept-witness index), adjust the two tower-point
  applications in the same lambda; (iii) if the `asIdeal` receipt's name
  differs (C08's NOTES list it as `_asIdeal`, `:599`, `rfl`), swap for
  `quadTruncPoint_asIdeal` or the `asHomogeneousIdeal.toIdeal` projection;
  (iv) LAST-DITCH (all C08 rows by name, no packaging row):
  `intro p hp; refine ⟨quadTruncTowerPoint …, quadTruncTowerPoint_asIdeal …, ?_⟩`
  closed with `quadricScheme_coheight_eq_of_le_of_ge` (drop `:710`) fed the
  seam instance + `quadTruncTowerPoint_coheight_ge` (drop `:670`) — four
  C08 rows, all cited, statement frozen.
* (P2) **C11's reduction row** (`quadLinearLatticeCorrected_of_coheight_le`,
  drop `:447`): the inferred binder list is `(m) [NeZero m] (QP) (hup)`.  The
  dual-route theorem `…_of_C11` carries the whole load; if the binder order
  or the `hup` spelling fights, repair that one proof line (the hup shape is
  C09's `QU` verbatim, so the primary route needs nothing).  If C11's row
  names further hypotheses, drop the row to
  `quadricLinearLatticeCorrected_packaged m QP QU` (the C09 twin).
* (P3) **C09's elided binder row** (`quadricZHigh_ne_zero_highSlice`, drop
  §STATEMENT shows `(…)` for the binders): the inferred list is
  `(m) [NeZero m] (QP) (QU) {p} (hpm) (hp2m)`.  The green twin
  `quadricZHigh_ne_zero_highSlice_of_Z` is the one-line repair (same
  statement, Z's own row).  Same family: `quadricLinearLatticeCorrected_highSlice`'s
  application (frozen, low risk) — its twin is
  `quadricLinearPoint_coheight_highSlice_of_Z`.
* (P4) **the defeq re-fires of §6/§8**: every `exact` crosses the unfold of
  `quadricZFamilyCompleted` / `quadricResidueDatumCompletion` (regular defs,
  default transparency) and the packaging projections.  If an `exact` fights,
  prepend `show` at the unfolded spelling (Z's own dite-`rfl`-`have` idiom,
  `GSTQuadricTruncationZ.lean:341-347`), or supply the three gate arguments
  explicitly at `_, _, _`.
* (P5) **the `(by omega)` proof arguments** (§6's high branch, §7's four
  rows): proof-irrelevance carries any proof-arg mismatch across the two
  spellings; if an elaborator fights the postponement, supply the explicit
  term (`Nat.le_of_lt`-shape) or `(by omega : 2 * m - p ≤ m)`-type ascription.
* (P6) **THE SEQUENCING + SUBSTRATE LAWS**: this module imports
  `GSTQuadricTruncationZ` (W6-H, registered `7dc47c2` — C11's P1 NAME REPAIR
  `quadricLinearPoint` → `quadLinearPoint` at `:268`/`:306`/`:522` fires
  FIRST), R6-C08's `GSTG5ComapChain`, R6-C09's `GSTG5UpperTransport`, and
  R6-C11's `GSTKeptVariableCorrectedLattice` (all landing FLAT at the repo
  root per their recipes).  The CI verdict is downstream of all four cones,
  in their registration order: the Z name repair → C08 → C09 → C11 → THIS
  module.  Legal as a spine-lib ROOT (the W6-H/W4-C posture); NEVER add this
  module to an ACTIVE/DIAGNOSTICS lane entry.  This module is written against
  the POST-REPAIR spellings (`quadLinearPoint`, C11's own posture). -/

#check QuadricTruncationLatticeUpper
#check quadricTruncationLattice_packaged
#check quadricTruncationLattice_packaged_keystone
#check quadricLinearLatticeCorrected_packaged
#check quadricLinearLatticeCorrected_packaged_of_C11
#check quadricRulingLattice_packaged
#check quadricRulingLatticeA_coheight_packaged
#check quadricRulingLatticeA_coheight_of_corrected
#check quadricZGates_packaged
#check quadricZFamilyCompleted
#check quadricZFamilyCompleted_eq_low
#check quadricZFamilyCompleted_eq_high
#check quadricZFamilyCompleted_middle
#check quadricZFamilyCompleted_eq_dead
#check quadricZFamilyCompleted_ne_zero
#check quadricLinearPoint_coheight_highSlice
#check quadricLinearPoint_coheight_highSlice_of_Z
#check quadricZHigh_ne_zero_highSlice_of_C09
#check quadricZHigh_ne_zero_highSlice_of_Z
#check quadricResidueDatumCompletion
#check quadricResidueDatumCompletion_orbitLaw
#check quadricResidueDatumCompletion_orbitLaw_of_middleHomology
#check quadricResidueDatumCompletion_everyHodge
#check quadricFront_of_slices
-- the consumed rows, by name (the citation receipts):
#check GSTQuadricTruncationZ.quadricZFamily
#check GSTQuadricTruncationZ.quadricZFamily_eq_low
#check GSTQuadricTruncationZ.quadricZFamily_eq_high
#check GSTQuadricTruncationZ.quadricZFamily_eq_dead
#check GSTQuadricTruncationZ.quadricZFamily_middle
#check GSTQuadricTruncationZ.quadricZFamily_ne_zero
#check GSTQuadricTruncationZ.quadricZLow
#check GSTQuadricTruncationZ.quadricZHigh
#check GSTQuadricTruncationZ.quadricZHigh_ne_zero
#check GSTQuadricTruncationZ.quadLinearPoint_coheight_weight
#check GSTQuadricTruncationZ.quadricLinearLatticeCorrected_rulingA
#check GSTQuadricTruncationZ.quadricTruncationLattice_primality
#check GSTQuadricTruncationZ.quadricResidueDatum_truncationZ
#check GSTQuadricTruncationZ.quadricResidueDatum_truncationZ_orbitLaw
#check GSTQuadricTruncationZ.quadricResidueDatum_truncationZ_orbitLaw_of_middleHomology
#check GSTQuadricTruncationZ.quadricResidueDatum_truncationZ_everyHodge
#check GSTG5ComapChain.quadricTruncationLattice_of_coheight_le
#check GSTG5ComapChain.quadTruncTowerPoint
#check GSTG5ComapChain.quadTruncTowerPoint_asIdeal
#check GSTG5ComapChain.quadTruncTowerPoint_coheight_ge
#check GSTG5ComapChain.quadricScheme_coheight_eq_of_le_of_ge
#check GSTG5UpperTransport.QuadricLinearLatticeUpper
#check GSTG5UpperTransport.quadricLinearLatticeCorrected_of_upper
#check GSTG5UpperTransport.quadricRulingLattice_of_upper
#check GSTG5UpperTransport.quadricRulingLatticeA_coheight_of_upper
#check GSTG5UpperTransport.quadricLinearLatticeCorrected_highSlice
#check GSTG5UpperTransport.quadricZHigh_ne_zero_highSlice
#check GSTKeptVariableCorrectedLattice.quadLinearLatticeCorrected_of_coheight_le

#print axioms quadricTruncationLattice_packaged
#print axioms quadricTruncationLattice_packaged_keystone
#print axioms quadricLinearLatticeCorrected_packaged
#print axioms quadricLinearLatticeCorrected_packaged_of_C11
#print axioms quadricRulingLattice_packaged
#print axioms quadricZGates_packaged
#print axioms quadricZFamilyCompleted_ne_zero
#print axioms quadricResidueDatumCompletion_orbitLaw
#print axioms quadricResidueDatumCompletion_orbitLaw_of_middleHomology
#print axioms quadricResidueDatumCompletion_everyHodge
#print axioms quadricFront_of_slices

end GSTZFamilyCompletion

end -- noncomputable section
