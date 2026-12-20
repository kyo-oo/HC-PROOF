/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# W27-M8 — THE M5 CAPSTONE: THE FINAL ASSEMBLY AT THE LINE-CHART CERTIFICATE
# ROUTE (DRAFT)

The capstone of WAVE-27 LANE M (M5 ASSEMBLY, Front 8): the module that fires
the packaging chain end-to-end and delivers the **Universal GST Hypothesis**

  `GSTHodgeProofSpine.GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V
  (data V)` (GSTHodgeProofSpine.lean:13-16)

at the line-chart certificate route, for the ASSEMBLED DATUM

  `finalAssemblyFamily inp M ω := GSTWeaponPackaging.linePatchedFamily M ω
  (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)`

— the packaging's CONSTRUCTED patched family (§4, GSTWeaponPackaging.lean:
401-408) fed with a CONSTRUCTED base family: the canonical genuine family of an
input record (`canonicalGenuineFamilyOf`, GSTCanonicalGenuineFamily.lean:
296-299, with its field receipts :303-376).  At the struck line world the
assembled datum IS `lineDatum M ω` BY CONSTRUCTION (`linePatchedFamily_at_
lineWorld`, GSTWeaponPackaging.lean:415-422 — the §6 identification premise,
discharged, restated at :415 of that module); off the line world it IS the
canonical datum verbatim (`linePatchedFamily_off_lineWorld`, :426-431).

## The rows (every proof is `exact`-composition of repo theorems — assembly
only, ZERO new mathematics)

* §1 THE ASSEMBLED DATUM: the reducible name plus its two identification
  theorems (both ONE application of the packaging's green originals).
* §2 THE WEIGHT-`0` PRIME CHART ROW: `lineZero_primeChartRow` — the
  certificate-route row 0 at `(finiteLineWorld M, lineDatum M ω, 0)`, the
  verbatim twin of the CI-green `lineOne_primeChartRow_of_supply` body
  (GSTPerChartCertificate.lean:552-564) with its supply conjunct DISCHARGED by
  the repo's `lineZero_fold_supply` (GSTWeightZeroFoldSupply.lean:675-700).
* §3 THE §6 PACKAGING FIRING (the main row):
  `GSTHypothesis_of_lineChart_rows` (GSTWeaponPackaging.lean:449-476) applied
  with `hdata := finalAssemblyFamily_at_lineWorld`, `hT1 :=` the frozen
  weight-`1` supply row (BATCH-1 PENDING, see below), `hT0 :=
  GSTWeightZeroFoldSupply.lineZero_fold_supply M ω` (DISCHARGED, repo), and
  `hoff :=` the off-world rows of the base family (the named residual
  frontier, transported through the off-line-world theorem).
* §4 THE TGR:393 FIRING: the terminal weapon
  `GSTHypothesis_of_prime_recurrent_capacity`
  (GSTCardinalTernaryGeometryReturn.lean:393-422, kernel-green at f10a30f,
  receipt :422) applied DIRECTLY on the assembled family — its `∀ V p` row map
  assembled in the capstone from the green per-chart rows
  `lineChart_weapon_rows_hT0` (GSTWeightZeroFoldSupply.lean:732-744) and the
  off-line-world transport, mirroring the packaging's own proof body
  (GSTWeaponPackaging.lean:469-476) line for line.
* §5 THE CHART-DISCHARGE COROLLARY: `GSTHypothesis_of_lineChart_discharge`
  (GSTPerChartCertificate.lean:608-626) at the assembled family — the
  corrected W1-F packaging with the off-world rows freed to PER-CHART world
  systems (`ChartDischarge`, :297-302): a WEAKER residual than §3's
  `hoff` (the audit's F3 relaxation), the certificate route the wave-23
  census names as the M5 endgame (`GSTHypothesis_of_chartDischarge`, :343).
* §6 THE `M = 1` ROW: `GSTHypothesis_of_lineChart_at_M_one`
  (GSTWeaponPackaging.lean:544-554) at the assembled family — at the
  one-line world BOTH fold supplies are theorems
  (`lineOne_fold_supply_at_M_one`/`lineZero_fold_supply_at_M_one`, :326-352),
  so the ONLY surviving residual is `hoff`.
* §7 THE MANDATED LANDING: `closeFamily` (GSTHodgeProofSpine.lean:28-30) —
  the Hodge conclusion
  `∀ V, EveryHodgeClassIsRationalAlgebraic (data V) ∧
  EveryHodgeClassIsFiniteRationalCombination (data V)` (:18-20).

## BATCH-1 PENDING SLOTS (the R2 discipline: every residual carried OPENLY as
a named hypothesis, statement frozen to the consumed theorems' exact types)

* **hT1** (§3, §4, §5): the campaign's named missing lemma — the weight-`1`
  successor-fold supply at the line chart, frozen verbatim from
  GSTWeaponPackaging.lean:455-459.  BATCH-1 LANDING SEAM: `GSTLineOneFoldSupplyFinal`
  (R6-B22, strike-drops/R6-B22/ — clean per WAVE26-CENSUS §1 Layer 0): after
  its landing, add `import GSTLineOneFoldSupplyFinal` and replace the `hT1`
  hypothesis line by one of its routes (the B21 diagonal/off-diagonal geometry
  family + the `PairwiseCompositeRealized` seam, or the direct landed twin) —
  the edit is that hypothesis line ONLY; no statement changes.
* **hoff / hoffChart** (every row): the off-world rows of the canonical base
  family — the M2/M3 discharge-map frontier (C-1's dead branch + C-2's live
  branch at the unconstructed charts; the wave-27 debt ledger's RANKS 2-3).
  BATCH-1's `GSTOffWorldWeightZeroRows` (R6-D02) lands the weight-`0` scaffold
  rows for the MODEL-WORLD augmented family — a different family; the
  canonical-family rows remain the named frontier here, and this module claims
  NOTHING at them.
* **inp** (the base family's record): the classical-unimplemented fields
  G0-B/G0-C/G0-D live in `ClassicalG0Inputs`'s own interface
  (GSTCanonicalGenuineFamily.lean:189-284) — the M1 debt (ledger RANK 4),
  carried by the record, never hidden.
* **hω** (the line chart's liveness pin) and the arbitrary prime `q`: named
  premises, frozen from the packaging.

## CI status of the import cone (the kernel verdict is the arbiter)

Imports ONLY existing registered roots: `GSTWeightZeroFoldSupply`
(lakefile.toml:2179) and `GSTPerChartCertificate` (:2174) — whose cones add
`GSTWeaponPackaging` (:2171), `GSTLineOneFoldSupply` (:2170),
`GSTFiniteLineCapacityChart`, `GSTCardinalTernaryGeometryReturn` (:2208),
`GSTCanonicalGenuineFamily` (:2145), `GSTHodgeProofSpine` — no banned module,
no cycle (the W27-M5 circularity audit's DAG, zero SCCs repo-wide).  Cone
health at the f10a30f verdict: the spine, TGR:393, the canonical family, the
chart basis and the collapse are kernel-green (receipts in
strike-drops/CI-f10a30f-VERDICT/); `GSTFiniteLineCapacityChart` carried ONE
error at :341 (the A23 repair is in the working tree, FROZEN-REPAIRED-CLEAN);
the packaging/per-chart/weight-zero modules are in-tree pending the next
verdict run.  ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new
axioms; the expected axiom set of every receipt below is
`[propext, Classical.choice, Quot.sound]`.

REGISTRATION NOTE (CI-only law): copy into the carrier as a NEW ROOT of
`GSTHodgeProofSpineLib` — append `"GSTFinalAssemblyLineChart"` to the roots
list at lakefile.toml (after `"GSTWeightZeroFoldSupply"`) — and regenerate the
module inventory (scripts/gst-proof/import-map.py) in the SAME commit.  The
module lands at the END of the census's kill chain (Batch 1 → 2 → 3 → hT1 →
TGR:393 → `GSTHypothesis_of_chartDischarge` → THIS).
-/

import Mathlib
import GSTWeightZeroFoldSupply
import GSTPerChartCertificate

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTPersistentHilbertReturn
open GSTHilbertFamilyReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalMixedRadixCapacity
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineCapacityChart
open GSTHypothesisBBHSAssembler
open GSTCanonicalGenuineFamily
open GSTFiniteLineShiftSupply
open GSTWeaponPackaging
open GSTPerChartCertificate

namespace GSTFinalAssemblyLineChart

/-! ## §1 The assembled datum — the patched family over the canonical base

The §6 patched-family constructor (GSTWeaponPackaging.lean:401-408) fed with
the CONSTRUCTED base family `canonicalGenuineFamilyOf inp`
(GSTCanonicalGenuineFamily.lean:296-299).  The name is reducible so every
`exact`-application below checks by definitional unfolding; the two
identification theorems are ONE application each of the packaging's green
originals (the identification at the struck world :415-422, the off-world
equation :426-431).  The record `inp` carries the M1 classical fields
(G0-B/C/D) in its own interface — the honest input contract, never hidden. -/

/-- **THE ASSEMBLED DATUM.**  The packaging's line-patched family over the
canonical genuine base: at `finiteLineWorld M` it IS `lineDatum M ω` (§1,
below); at every other world it IS the canonical datum (§1, second row). -/
@[reducible] noncomputable def finalAssemblyFamily
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    GSTHodgeProofSpine.HodgeDataFamily :=
  GSTWeaponPackaging.linePatchedFamily M ω
    (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)

/-- **THE §6 IDENTIFICATION, DISCHARGED BY CONSTRUCTION.**  The assembled
datum's value at the struck line world IS the line datum — the packaging's
`hdata` premise (GSTWeaponPackaging.lean:454), here a theorem: one application
of `linePatchedFamily_at_lineWorld` (GSTWeaponPackaging.lean:415-422), whose
proof is `exact dif_pos rfl` (the cast melts at the reflexive world
equality). -/
theorem finalAssemblyFamily_at_lineWorld
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    finalAssemblyFamily inp M ω (finiteLineWorld M) = lineDatum M ω :=
  GSTWeaponPackaging.linePatchedFamily_at_lineWorld M ω
    (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)

/-- **THE OFF-WORLD EQUATION.**  At every other world the assembled datum IS
the canonical base datum verbatim — one application of
`linePatchedFamily_off_lineWorld` (GSTWeaponPackaging.lean:426-431, `dif_neg`).
This is the transport through which the residual `hoff` rows of the base family
feed the assembled family's rows. -/
theorem finalAssemblyFamily_off_lineWorld
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (V : SmoothProjectiveComplexScheme) (hV : V ≠ finiteLineWorld M) :
    finalAssemblyFamily inp M ω V =
      GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V :=
  GSTWeaponPackaging.linePatchedFamily_off_lineWorld M ω
    (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) V hV

/-! ## §2 The weight-`0` prime chart row (the certificate route's row 0)

The per-chart prime row `PrimeChartRow` (GSTPerChartCertificate.lean:276-279:
the weapon's live row on the chart's OWN existential world system) at the
line world's weight-`0` chart.  The verbatim weight-`0` twin of the green
`lineOne_primeChartRow_of_supply` body (GSTPerChartCertificate.lean:561-564):
the packaging's green weight-`0` descent row (`lineZero_returnLaw`,
GSTWeaponPackaging.lean:215-224) and capacity row
(`lineZero_prime_recurrent_capacity`, :198-207) on the component-class basis
`lineZeroBasis` (GSTFiniteLineChartBasis.lean:513), with the supply conjunct
DISCHARGED by the repo's `lineZero_fold_supply`
(GSTWeightZeroFoldSupply.lean:675-700 — hT0 DEAD). -/

/-- **ROW 0 OF THE CERTIFICATE ROUTE, CONSTRUCTED.**  The weight-`0`
`PrimeChartRow` at `(finiteLineWorld M, lineDatum M ω, 0)` on the single-world
system `(Unit, emptyWorlds Unit)`: no hypothesis survives — every conjunct is
a green repo theorem, the supply conjunct being the constructed weight-`0`
fold supply. -/
theorem lineZero_primeChartRow (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (q : ℕ) [Fact (Nat.Prime q)] :
    GSTPerChartCertificate.PrimeChartRow q (finiteLineWorld M) (lineDatum M ω) 0 :=
  ⟨Unit, emptyWorlds Unit, M - 1, lineZeroBasis M ω,
    fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0)),
    lineZero_returnLaw M ω, lineZero_prime_recurrent_capacity M ω q,
    GSTWeightZeroFoldSupply.lineZero_fold_supply M ω⟩

/-! ## §3 THE §6 PACKAGING FIRING (the main capstone row)

`GSTHypothesis_of_lineChart_rows` (GSTWeaponPackaging.lean:449-476) — the
finite-line chart rows fed into the family weapon — fired on the assembled
datum: `hdata` discharged by §1's construction, `hT0` discharged by the repo's
`lineZero_fold_supply`, `hT1` carried OPENLY (BATCH-1 PENDING:
`GSTLineOneFoldSupplyFinal`), `hoff` carried OPENLY at the base family (the
M2/M3 frontier) and transported through §1's off-world equation. -/

/-- **THE MAIN CAPSTONE ROW.**  Given the weight-`1` fold supply at the line
chart (BATCH-1 PENDING — the frozen `hT1` row of
GSTWeaponPackaging.lean:455-459) and the off-world rows of the CANONICAL base
family in the weapon's own disjunction shape at the single-world system
`(Unit, emptyWorlds Unit)` (the named residual frontier — the packaging's
`hoff` premise, GSTWeaponPackaging.lean:465-467), the assembled datum carries
the Universal GST Hypothesis.  The line world's `∀ p` rows are CONSTRUCTED
(the weight-`0` twin battery + the corpus weight-`1` row + the dead weights);
the off-world rows are transported verbatim from the base family. -/
theorem finalAssembly_GSTHypothesis_of_lineChart_rows
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hoff : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), V ≠ finiteLineWorld M →
      Subsingleton (ClassicalHodgeFiber V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) ∨
      GSTWeaponPackaging.PrimeRecurrentCapacityRow (emptyWorlds Unit) q V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) :
    GSTHodgeProofSpine.GSTHypothesis (finalAssemblyFamily inp M ω) :=
  GSTWeaponPackaging.GSTHypothesis_of_lineChart_rows
    (finalAssemblyFamily inp M ω) q M ω hω
    (finalAssemblyFamily_at_lineWorld inp M ω) hT1
    (GSTWeightZeroFoldSupply.lineZero_fold_supply M ω)
    (fun V p hV => by
      rw [finalAssemblyFamily_off_lineWorld inp M ω V hV]
      exact hoff V p hV)

/-! ## §4 The TGR:393 firing — the terminal weapon on the assembled family

The weapon itself (`GSTHypothesis_of_prime_recurrent_capacity`,
GSTCardinalTernaryGeometryReturn.lean:393-422 — kernel-green at f10a30f,
axiom receipt :422) applied DIRECTLY at the assembled datum: the weapon's
`∀ V p` row map assembled in the capstone — at the struck world the
constructed per-chart rows with `hT0` already discharged
(`lineChart_weapon_rows_hT0`, GSTWeightZeroFoldSupply.lean:732-744), off the
struck world the base family's rows through §1's transport — mirroring the
packaging's own green weapon application (GSTWeaponPackaging.lean:469-476)
line for line.  This row is the weapon-level receipt of §3: same conclusion,
the engine itself on stage. -/

/-- **THE TGR:393 RECEIPT ROW.**  The terminal weapon fired on the assembled
family with the SAME two named residuals as §3 (`hT1` — BATCH-1 PENDING; the
base family's off-world rows `hoff`): the conclusion is the Universal GST
Hypothesis for `finalAssemblyFamily inp M ω`, produced by the weapon's own
conversion from the per-chart rows. -/
theorem finalAssembly_TGR393_weapon_firing
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hoff : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), V ≠ finiteLineWorld M →
      Subsingleton (ClassicalHodgeFiber V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) ∨
      GSTWeaponPackaging.PrimeRecurrentCapacityRow (emptyWorlds Unit) q V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) :
    GSTHodgeProofSpine.GSTHypothesis (finalAssemblyFamily inp M ω) :=
  GSTCardinalTernaryGeometryReturn.GSTHypothesis_of_prime_recurrent_capacity
    (finalAssemblyFamily inp M ω) q (emptyWorlds Unit)
    (fun V p => by
      by_cases hV : V = finiteLineWorld M
      · subst hV
        rw [finalAssemblyFamily_at_lineWorld inp M ω]
        exact GSTWeightZeroFoldSupply.lineChart_weapon_rows_hT0 M ω hω q hT1 p
      · rw [finalAssemblyFamily_off_lineWorld inp M ω V hV]
        exact hoff V p hV)

/-! ## §5 The chart-discharge corollary — the per-chart world-system route

The corrected packaging `GSTHypothesis_of_lineChart_discharge`
(GSTPerChartCertificate.lean:608-626): the off-world rows in the PER-CHART
trichotomy shape `ChartDischarge` (dead / monogenic / live on the chart's OWN
`∃ S J`, :297-302) — strictly WEAKER than §3's single-world-system `hoff`
(the W27-M5 audit's flag F3, repaired structurally by W2-G).  Row 0 is §2's
constructed weight-`0` chart row; row 1 is built inside the consumed theorem
from `hT1`; the identification is §1's construction. -/

/-- **THE CERTIFICATE-ROUTE COROLLARY.**  Given the SAME weight-`1` supply
(`hT1` — BATCH-1 PENDING) and the off-world rows of the base family in the
per-chart discharge-map shape (dead / monogenic / live on each chart's own
world system — the M2/M3 frontier in its weakest honest spelling), the
assembled datum carries the Universal GST Hypothesis through the discharge-map
assembly `GSTHypothesis_of_chartDischarge`
(GSTPerChartCertificate.lean:343-348) via its line-chart patch theorem. -/
theorem finalAssembly_GSTHypothesis_of_lineChart_discharge
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hoffChart : ∀ V : SmoothProjectiveComplexScheme, V ≠ finiteLineWorld M →
      ∀ p : ℕ, GSTPerChartCertificate.ChartDischarge q V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) :
    GSTHodgeProofSpine.GSTHypothesis (finalAssemblyFamily inp M ω) :=
  GSTPerChartCertificate.GSTHypothesis_of_lineChart_discharge
    (finalAssemblyFamily inp M ω) q M ω hω
    (finalAssemblyFamily_at_lineWorld inp M ω) hT1
    (lineZero_primeChartRow M ω q)
    (fun V hV p => by
      rw [finalAssemblyFamily_off_lineWorld inp M ω V hV]
      exact hoffChart V hV p)

/-! ## §6 The `M = 1` row — no supply hypothesis survives

At the one-line world both fold supplies are theorems
(`lineOne_fold_supply_at_M_one` / `lineZero_fold_supply_at_M_one`,
GSTWeaponPackaging.lean:326-352: the fold at index `0` is the zero operator),
so the packaging's `M = 1` corollary (GSTWeaponPackaging.lean:544-554) closes
the assembled datum with ONE residual: the off-world rows. -/

/-- **THE `M = 1` CERTIFIED ROW.**  At the one-line world the Universal GST
Hypothesis for the assembled datum follows from the off-world rows of the base
family ALONE — both fold supplies are green there, the identification is §1's
construction.  The capstone's sharpest unconditional-shape row. -/
theorem finalAssembly_GSTHypothesis_at_M_one
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hoff : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), V ≠ finiteLineWorld 1 →
      Subsingleton (ClassicalHodgeFiber V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) ∨
      GSTWeaponPackaging.PrimeRecurrentCapacityRow (emptyWorlds Unit) q V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) :
    GSTHodgeProofSpine.GSTHypothesis (finalAssemblyFamily inp 1 ω) :=
  GSTWeaponPackaging.GSTHypothesis_of_lineChart_at_M_one
    (finalAssemblyFamily inp 1 ω) q ω hω
    (finalAssemblyFamily_at_lineWorld inp 1 ω)
    (fun V p hV => by
      rw [finalAssemblyFamily_off_lineWorld inp 1 ω V hV]
      exact hoff V p hV)

/-! ## §7 The mandated landing — the Hodge conclusion

One application of `closeFamily` (GSTHodgeProofSpine.lean:28-30): the
assembled datum's GST hypothesis converts to the spine's Hodge conclusion
(`∀ V, EveryHodgeClassIsRationalAlgebraic (data V) ∧
EveryHodgeClassIsFiniteRationalCombination (data V)`, :18-20) — the
certificate route's readout, the twin of the corpus's
`universal_hodgeConclusion_of_prime_discharge`
(GSTPerChartCertificate.lean:472-480). -/

/-- **THE MANDATED LANDING.**  The §3 row converts to the Hodge conclusion of
the assembled datum — one application of `closeFamily`; the same named
residuals as §3, nothing more. -/
theorem finalAssembly_HodgeConclusion_of_lineChart_rows
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hoff : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), V ≠ finiteLineWorld M →
      Subsingleton (ClassicalHodgeFiber V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) ∨
      GSTWeaponPackaging.PrimeRecurrentCapacityRow (emptyWorlds Unit) q V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) :
    GSTHodgeProofSpine.HodgeConclusion (finalAssemblyFamily inp M ω) :=
  GSTHodgeProofSpine.closeFamily (finalAssemblyFamily inp M ω)
    (finalAssembly_GSTHypothesis_of_lineChart_rows inp q M ω hω hT1 hoff)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTFinalAssemblyLineChart.finalAssemblyFamily
#check @GSTFinalAssemblyLineChart.finalAssemblyFamily_at_lineWorld
#check @GSTFinalAssemblyLineChart.finalAssemblyFamily_off_lineWorld
#check @GSTFinalAssemblyLineChart.lineZero_primeChartRow
#check @GSTFinalAssemblyLineChart.finalAssembly_GSTHypothesis_of_lineChart_rows
#check @GSTFinalAssemblyLineChart.finalAssembly_TGR393_weapon_firing
#check @GSTFinalAssemblyLineChart.finalAssembly_GSTHypothesis_of_lineChart_discharge
#check @GSTFinalAssemblyLineChart.finalAssembly_GSTHypothesis_at_M_one
#check @GSTFinalAssemblyLineChart.finalAssembly_HodgeConclusion_of_lineChart_rows

#print axioms GSTFinalAssemblyLineChart.finalAssemblyFamily
#print axioms GSTFinalAssemblyLineChart.finalAssemblyFamily_at_lineWorld
#print axioms GSTFinalAssemblyLineChart.finalAssemblyFamily_off_lineWorld
#print axioms GSTFinalAssemblyLineChart.lineZero_primeChartRow
#print axioms GSTFinalAssemblyLineChart.finalAssembly_GSTHypothesis_of_lineChart_rows
#print axioms GSTFinalAssemblyLineChart.finalAssembly_TGR393_weapon_firing
#print axioms GSTFinalAssemblyLineChart.finalAssembly_GSTHypothesis_of_lineChart_discharge
#print axioms GSTFinalAssemblyLineChart.finalAssembly_GSTHypothesis_at_M_one
#print axioms GSTFinalAssemblyLineChart.finalAssembly_HodgeConclusion_of_lineChart_rows

end GSTFinalAssemblyLineChart

end -- noncomputable section

/-!
MODULE STATUS (W27-M8 — the M5 capstone draft). New content: the assembled
datum (the packaging's patched family over the canonical genuine base) with
its two identification theorems; the constructed weight-`0` prime chart row of
the certificate route; the §6 packaging firing (MAIN — hT0 discharged by the
repo's `lineZero_fold_supply`, hT1 and the base family's off-world rows the
named residuals); the direct TGR:393 weapon firing on the assembled family;
the per-chart world-system chart-discharge corollary; the `M = 1` certified
row (off-world rows the only residual); and the `closeFamily` landing. ZERO
new mathematics — every proof is an application of repo theorems with the
statements frozen to the consumed theorems' exact types; the expected axiom
set of every `#print axioms` receipt above is
`[propext, Classical.choice, Quot.sound]`.

DESIGNATED CI REPAIR POINTS (pre-planned, declared):

* The `rw [finalAssemblyFamily_off_lineWorld …]` glue (four sites): the
  pattern's LHS is the FOLDED reducible name, which kabstract matches at the
  goal's folded occurrences directly; if a site ever stalls, fall back to the
  packaging's own unfolded spelling `rw [GSTWeaponPackaging.linePatchedFamily_
  off_lineWorld M ω (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)
  V hV]` — the green idiom of `GSTHypothesis_of_patchedFamily`'s body
  (GSTWeaponPackaging.lean:537-539).
* `finalAssembly_TGR393_weapon_firing`'s then-branch: the uniform-motive
  rewrite at the struck world (the packaging's own documented repair point,
  GSTWeaponPackaging.lean:635-638 — every occurrence of the datum sits at a
  datum argument position). Fallback: replace the whole body by
  `finalAssembly_GSTHypothesis_of_lineChart_rows inp q M ω hω hT1 hoff` — the
  two rows state the same proposition through the same packaging chain.
* `lineZero_primeChartRow`: the flat anonymous constructor is the verbatim
  twin of the green `lineOne_primeChartRow_of_supply` body
  (GSTPerChartCertificate.lean:561-564). Fallback:
  `⟨Unit, emptyWorlds Unit, GSTWeightZeroFoldSupply.lineZero_primeRecurrentCapacityRow_hT0
  M ω q⟩` — the packaged row crosses `PrimeRecurrentCapacityRow`/
  `PrimeCapacityRow` by definitional unfolding (identical bodies).
* `NeZero 1` at the `M = 1` row: instance synthesis is exercised by the
  consumed theorem's own green corpus row
  (`GSTHypothesis_of_lineChart_at_M_one`, GSTWeaponPackaging.lean:544-554);
  zero new risk.
* Cone health: this module rides `GSTFiniteLineCapacityChart` (the f10a30f
  casualty at :341, ONE error; the A23 repair is in the working tree) through
  both imports — the capstone lands AFTER that repair's verdict.

REGISTRATION NOTE for the push protocol: register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTFinalAssemblyLineChart"` to the roots
list at lakefile.toml) and regenerate the module inventory
(scripts/gst-proof/import-map.py) in the SAME commit. The import cone adds
only existing registered roots (GSTWeightZeroFoldSupply, GSTPerChartCertificate
— and through them GSTWeaponPackaging, GSTLineOneFoldSupply,
GSTCardinalTernaryGeometryReturn, GSTCanonicalGenuineFamily,
GSTHodgeProofSpine) — no banned module, no cycle.
-/
