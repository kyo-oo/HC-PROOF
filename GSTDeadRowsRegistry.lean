/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# G4-5 — THE DEAD-ROWS REGISTRY (the audit, then the reusable index)

TASK G4-5 (SWARM-G4.md): every `p ≥ 2` row at the line worlds, every empty
chart, every dead weight — verify each is a THEOREM (not an assumption); build
the dead-rows registry.  This module is both halves of the order.

## THE AUDIT (sweep executed at HEAD 0b7a8ab, grep + line-by-line receipt check)

VERDICT: **every dead/subsingleton row in the corpus is a THEOREM.  One row is
gate-conditional (ℙⁿ above the cutoff, riding the classical-unimplemented
G0-B vanishing gate); every other row is unconditional, derived from honest
constructions — the apex package's vanishing, the discrete-world cohomology
computations, the stash bigrading, or the empty-space chain machine.  ZERO
dead rows are assumptions.  ZERO banned tokens in every source module
(grep-verified: every `sorry`/`axiom`/`native_decide` hit in the import cone is
prose or a `#print axioms` receipt).**

| # | Dead row | Grade | Receipt (file:line at HEAD) |
|---|---|---|---|
| 0 | every empty chart, every weight, EVERY datum | THEOREM (unconditional) | `GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart` :199-207; the full orbit law `native_GST_single_fold_orbit_law_of_empty_chart` :218-225 |
| 1 | `finiteLineWorld M`, every `p ≥ 2`, every `ω` | THEOREM (unconditional, cohomology-side) | `GSTFiniteLineChartBasis.lineDeadFiber_subsingleton` :725-746, riding the apex package's honest vanishing (`the_unconditional_source_package_unconditional`); axiom receipt :901 |
| 1' | the same row, bigrading-side twin | THEOREM (unconditional, construction-side — NEW glue below, corpus-green idiom) | the datum's own `p + 2` slot IS the ω-free stash (`lineDatum` :163-182, match arm :173); `rationalHodgeSubspace_stash_eq_bot` (`GSTPositiveDimensionalLiveCoreKit` :239-252, "NO vanishing of `H^{2p}` was used"); `subsingleton_hodgeFiber_of_eq_bot` (`GSTUniversalClosure` :281-296); the `rw [show … from rfl]` idiom is corpus-green at `GSTPositiveDimensionalLiveWeightLaw` :283-285 and :437-440 |
| 2 | `finitePointWorld N`, every `p ≥ 1` | THEOREM (unconditional) | `GSTFinitePointHodgeData.deadFiber_subsingleton` :426-431 ← `finitePointCohomology_subsingleton` (`GSTFinitePointCohomology` :607); axiom receipt :505 |
| 3 | `twelvePointWorld`, every `p ≥ 1` | THEOREM (unconditional) | `GSTTwelvePointHodgeData.deadFiber_subsingleton` :411-416 ← `twelvePointCohomology_subsingleton` (`GSTTwelvePointCohomology` :539); axiom receipt :458 |
| 4 | `quadricWorld m`, every `p > 2m`, at the assembled datum | THEOREM (unconditional in the datum's construction — the stash, no cohomology vanishing consumed) | `GSTQuadricHodgeData.quadricHodgeData_deadFiber` :1056-1076 ← `quadricBigrading_dead` :827 + `rationalHodgeSubspace_stash_eq_bot` + `subsingleton_hodgeFiber_of_eq_bot`; axiom receipt :1344 |
| 5 | `projectiveWorld n`, every `p > n` | THEOREM **UNDER THE GATE** — the vanishing is a FIELD of `AmbientProjectiveCohomologyData` (classical-unimplemented), not a corpus proof | `GSTG0DebtPn.ambient_deadWeight_subsingleton` :332-337 (`B.vanishing n p hp`); the chart-HC twin `ambient_deadWeight_chartHodge` :343-352 |
| 6 | any datum, any weight with subsingleton `H^{2p}` | THEOREM (generic engine) | the submodule-of-a-subsingleton idiom (`GSTConstructibleHCRegistry.hcCellClosed_of_cohomology_subsingleton` :157-164); `GSTBettiFinitenessGate.fiber_finiteness_of_finite_cohomology` :120-135 (the `finrank = 0` dead branch :130-131) |
| 7 | the canonical record's dead column, EVERY record, no identification seam | THEOREM (conditional on the record's own cohomology — an M2 instance, never an M1 seam) | `GSTConstructibleHCRegistry.m3Frontier_closed_of_dead_record` :493-502 |

THE ASSUMPTION-SHAPE SWEEP: the only `hdead`-shaped hypotheses in the corpus
are PARAMETRIC PLUG-IN SLOTS at arbitrary worlds —
`GSTRealizationWeld.quadric_pattern_closure` :381-382 and the cubic twin :426-427,
`GSTHigherDimensionalStressTest.native_gst_single_fold_orbit_law_of_dimension_ladder`
:157-158 — and at every CONSTRUCTED world the slot is DISCHARGED BY A THEOREM:
the quadric assembly feeds `hdead := quadricHodgeData_deadFiber`
(`GSTQuadricHodgeData` :1290-1294, verbatim).  No corpus consumer at a
constructed world assumes a dead row.  The audit finds ZERO violations.

THE TWO INDEPENDENT ENGINES (row 1, the audit's sharpening): the line world's
`p ≥ 2` deadness is killed TWICE — by the honest cohomology vanishing
(`lineDeadFiber_subsingleton`, the apex package) AND by the datum's own stash
bigrading (the `p + 2` match arm, `rationalHodgeSubspace_stash_eq_bot`).  The
second engine consumes NO cohomology computation: the deadness is
CONSTRUCTION-side, uniform in `ω`, exactly the corpus's own stash convention
("dead positive weights without vanishing proofs",
`GSTPositiveDimensionalLiveCoreKit` :172-173).  §3 states both.

WHAT A DEAD ROW BUYS (all theorems, all free — §1): chart-HC
(`chartHodgeStatement_of_dead_stratum`, `GSTStratificationGate` :299-303), the
closed HC cell (`GSTConstructibleHCRegistry.hcCellClosed_of_dead` :149-152),
the cyclic Krylov certificate
(`GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber`
:89-98), the full orbit law when every weight is dead, the C-1 gate's left
disjunct, the zero fold supply (`GSTGraphLetterLiaisonModelWorlds`
:576-603), and the NO-CHART receipt: a dead fiber carries NO finite basis
(§1), so the C-2 basis premise is vacuous at every dead weight — the dead
column of M3 costs nothing and the dead column of M2 costs nothing.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms, ZERO
gates, ZERO restated targets.  The kernel verdict is the arbiter.

CI REPAIR POINTS (the only seams where a first compile can bite):
* P1 — `finiteLine_deadRow_of_stash`'s `rw [show … from rfl]`: if the match
  iota at the `p + 2` arm stalls at the `lineDatum` spelling, add the wave-57
  local-instance bridges verbatim (`GSTFiniteLineChartBasis` §0 :120-129) and
  retry; the idiom itself is corpus-green twice
  (`GSTPositiveDimensionalLiveWeightLaw` :283, :437).
* P2 — `deadRow_carries_no_finite_basis`: if `Module.finrank_zero_iff.mpr`
  rejects the `Subsingleton` instance spelling, pass it positionally
  `(Module.finrank_zero_iff.mpr h)`; the `finrank_eq_card_basis` +
  `Fintype.card_fin` rewrite is corpus-green at `GSTLiveTailGates` :342.
* P3 — the `#print axioms` receipts at the tail: expected axiom set =
  `propext, Quot.sound, Classical.choice` on every declaration (the corpus
  standard); any `sorryAx` means a seam above bit — repair per P1/P2.
-/

import GSTEmptyChartLaw
import GSTStratificationGate
import GSTUniversalClosure
import GSTHypothesisBBHSAssembler
import GSTBettiFinitenessGate
import GSTPositiveDimensionalLiveCoreKit
import GSTSphereUnionComponents
import GSTSingularCohomologyMaps
import GSTFinitePointWorldCarrier
import GSTFinitePointHodgeData
import GSTFiniteLineOverBase
import GSTFiniteLineChartBasis
import GSTTwelvePointWorldCarrier
import GSTTwelvePointHodgeData
import GSTQuadricWorld
import GSTQuadricHodgeData
import GSTQuadricSupplyDischarge
import GSTProjectiveHodgeBigrading
import GSTG0DebtPn
import GSTCanonicalGenuineFamily
import GSTUniversalGenuineClosure
import GSTConstructibleHCRegistry
import GSTGraphLetterLiaisonModelWorlds

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTPersistentHilbertReturn
open GSTStratificationGate
open GSTCanonicalGenuineFamily
open GSTSphereUnionComponents
open GSTSingularCohomologyMaps
open GSTFinitePointWorldCarrier
open GSTFinitePointHodgeData
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTProjectiveHodgeBigrading
open GSTPositiveDimensionalLiveCoreKit
open GSTUniversalClosure
open GSTQuadricWorld

-- AMBIGUITY GUARD: both `GSTFinitePointHodgeData` and
-- `GSTTwelvePointHodgeData` export `deadFiber_subsingleton`; the registry
-- uses the fully-qualified name at every such site, so the double open is
-- inert (the wave-23 double-open discipline of `GSTConstructibleHCRegistry`
-- :113/:118, same two namespaces).

open GSTClassicalHodgeRankFreeArsenalIrreducibility
namespace GSTDeadRowsRegistry

/-! ## §0 The row form

The registry's single landed form.  Definitional twin of the corpus's own
`DeadStratum` (`GSTStratificationGate.lean:123-125`) — the dead-branch
configuration of the Wave-3 BBHS assembler's supply hypothesis, stated as a
predicate at one chart.  Every row below is this predicate at a
`(world, datum, weight)` cell, with its provenance receipt. -/

/-- **THE DEAD-ROW PREDICATE.**  A chart's rational Hodge fiber is a
subsingleton: the fiber carries no information, every class is zero.
Reducible (the wave-17 reducible-datum law, the predicate edition): every
generic engine below sees through it at instances transparency, so the
definitional twin `DeadStratum` never stalls a unifier. -/
@[reducible] def DeadRow (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) : Prop :=
  Subsingleton (ClassicalHodgeFiber V H p)

/-- The registry form is the corpus's dead stratum, definitionally. -/
theorem deadRow_iff_deadStratum {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} :
    DeadRow V H p ↔ DeadStratum V H p :=
  Iff.rfl

/-- The registry form is subsingletonity of the fiber, definitionally. -/
theorem deadRow_iff_subsingleton {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} :
    DeadRow V H p ↔ Subsingleton (ClassicalHodgeFiber V H p) :=
  Iff.rfl

/-! ## §1 THE FREE-CONSEQUENCE ENGINES — what a dead row buys (all theorems)

The audit's law A: a dead row is never debt.  Chart-HC is free
(`GSTStratificationGate` :287-303), the HC cell is free
(`GSTConstructibleHCRegistry` :149-152), the cyclic Krylov certificate is free
(`GSTHypothesisBBHSAssembler` :89-98, the kernel-green dead branch of the
triangular discharge), the C-1 left disjunct is the row itself, the fold supply
is zero (`GSTGraphLetterLiaisonModelWorlds` :576-603), and no finite basis can
exist on a subsingleton fiber — the C-2 basis premise is VACUOUS at a dead
weight, so no dead cell of the M3 frontier is ever payable. -/

/-- A dead row discharges the chart-level Hodge statement — the corpus's free
dead-stratum row (`chartHodgeStatement_of_dead_stratum`,
GSTStratificationGate.lean:299-303). -/
theorem chartHodgeStatement_of_deadRow {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (h : DeadRow V H p) :
    ChartHodgeStatement V H p :=
  chartHodgeStatement_of_dead_stratum h

/-- A dead row forces the algebraic Hodge subspace to be everything — every
Hodge class is zero, hence algebraic (`algebraicHodgeSubspace_eq_top_of_dead_stratum`,
GSTStratificationGate.lean:287-294). -/
theorem algebraicHodgeSubspace_eq_top_of_deadRow {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (h : DeadRow V H p) :
    AlgebraicHodgeSubspace V H p = ⊤ :=
  algebraicHodgeSubspace_eq_top_of_dead_stratum h

/-- A dead row closes the constructible-HC registry's cell — the free
transport (`hcCellClosed_of_dead`, GSTConstructibleHCRegistry.lean:149-152). -/
theorem hcCellClosed_of_deadRow {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (h : DeadRow V H p) :
    GSTConstructibleHCRegistry.HCCellClosed V H p :=
  GSTConstructibleHCRegistry.hcCellClosed_of_dead h

/-- A dead row carries a cyclic Krylov certificate for free — the empty-word
zero-seed certificate on a subsingleton fiber
(`exists_cyclic_certificate_of_subsingleton_fiber`,
GSTHypothesisBBHSAssembler.lean:89-98). -/
theorem exists_cyclic_certificate_of_deadRow {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (h : DeadRow V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic :=
  GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber h

/-- **THE ORBIT LAW IS FREE AT AN ALL-DEAD DATUM.**  If every weight of a
datum is a dead row, the full native GST single-fold orbit law holds —
the per-weight free certificates, one line (the term-mode twin of
`GSTEmptyChartLaw.native_GST_single_fold_orbit_law_of_empty_chart` :218-225
and the mirrored-body discipline of `GSTUniversalClosure` §5 — the landing
module itself sits outside the active import cone and is never imported
here). -/
theorem native_orbitLaw_of_dead_weights {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} (h : ∀ q : Nat, DeadRow V H q) :
    NativeGSTSingleFoldOrbitLaw V H :=
  fun q => exists_cyclic_certificate_of_deadRow (h q)

/-- A dead row IS the C-1 gate's left disjunct at its chart — the
`canonical_fiber_finiteness` slot (`GSTUniversalGenuineClosure` :237-241)
discharges for free at every dead weight. -/
theorem c1_disjunct_of_deadRow {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (h : DeadRow V H p) :
    Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p)) :=
  Or.inl h

/-- **THE NO-CHART RECEIPT.**  A dead row carries NO finite fiber basis: a
subsingleton ℚ-module has rank `0` (`Module.finrank_zero_iff.mpr`), a
`Fin (n+1)`-basis forces rank `n+1` (`Module.finrank_eq_card_basis` +
`Fintype.card_fin`), and `0 = n + 1` is absurd.  Consequence: the C-2 gate's
basis premise (`canonical_live_chart_discharge`,
`GSTUniversalGenuineClosure` :277-287, and the fold-supply receivers) is
VACUOUS at every dead weight — no dead cell of the M3 frontier is ever
payable.  The structural note of `GSTGraphLetterLiaisonModelWorlds` :687-693,
proved.  (Pin: `Module.finrank_zero_iff` corpus-green at
`GSTOwnerPrimitiveCollision.lean:134`; `Module.finrank_eq_card_basis` +
`Fintype.card_fin` corpus-green at `GSTLiveTailGates.lean:342`.) -/
theorem deadRow_carries_no_finite_basis {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (h : DeadRow V H p)
    (n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    False := by
  have h0 : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 0 :=
    Module.finrank_zero_iff.mpr h
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at h0
  omega

/-- The successor fold is ZERO at a dead row — every endomorphism of a
subsingleton fiber is zero (`fold_eq_zero_of_fiber_subsingleton`,
GSTGraphLetterLiaisonModelWorlds.lean:576-582). -/
theorem fold_eq_zero_of_deadRow {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)}
    (h : DeadRow V H p) :
    successorFold n b b.coord = 0 :=
  GSTGraphLetterLiaisonModelWorlds.fold_eq_zero_of_fiber_subsingleton h

/-- The fold supply holds at a dead row with NO letters — zero lies in every
span (`fold_mem_supplySpan_of_fiber_subsingleton`,
GSTGraphLetterLiaisonModelWorlds.lean:585-591): the (iii) conjunct can never
be the obstruction at a dead weight. -/
theorem fold_mem_supplySpan_of_deadRow {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)}
    (h : DeadRow V H p) :
    successorFold n b b.coord ∈
      GSTQuadricSupplyDischarge.SupplySpan V H p :=
  GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_fiber_subsingleton h

/-- The supply span is the WHOLE endomorphism algebra at a dead row — the
S-2 spanning face for free (`supplySpan_eq_top_of_fiber_subsingleton`,
GSTGraphLetterLiaisonModelWorlds.lean:595-603). -/
theorem supplySpan_eq_top_of_deadRow {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (h : DeadRow V H p) :
    GSTQuadricSupplyDischarge.SupplySpan V H p = ⊤ :=
  GSTGraphLetterLiaisonModelWorlds.supplySpan_eq_top_of_fiber_subsingleton h

/-! ## §2 ROW 0 — the empty charts (every datum, every weight)

The broadest dead row of the corpus: every chart whose analytification has no
complex point is dead at EVERY weight for EVERY datum — the four-step
empty-space chain machine (`GSTEmptyChartLaw` §0-§4: no points ⇒ no simplices
⇒ zero chains ⇒ subsingleton cochains ⇒ subsingleton cohomology ⇒ dead
fiber), all unconditional, `#print axioms` receipts inline (:61, :77, :114,
:134, :180, :192, :209, :225). -/

/-- **ROW 0.**  Every empty chart is a dead row at every weight, for every
datum (`GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart`
:199-207). -/
theorem emptyChart_deadRow {V : SmoothProjectiveComplexScheme}
    (hV : IsEmpty (ComplexPoint V))
    (H : HodgeBigradedBettiData V) (p : Nat) :
    DeadRow V H p :=
  GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart hV H p

/-- **ROW 0, THE FULL LAW.**  The complete native GST single-fold orbit law
holds on every empty chart for every datum — every weight is a dead row
(`GSTEmptyChartLaw.native_GST_single_fold_orbit_law_of_empty_chart`
:218-225). -/
theorem emptyChart_native_orbitLaw {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} (hV : IsEmpty (ComplexPoint V)) :
    NativeGSTSingleFoldOrbitLaw V H :=
  GSTEmptyChartLaw.native_GST_single_fold_orbit_law_of_empty_chart hV

/-! ## §3 ROW 1 — the finite-line worlds, every weight `p ≥ 2` (TWO engines)

The task's named front.  Engine (a): the corpus's honest cohomology
vanishing — the apex package's `h5` conjunct, uniform in `ω`.
Engine (b): the datum's OWN stash slot — the `p + 2` match arm of `lineDatum`
(`GSTFiniteLineChartBasis.lean:173`) IS the ω-free stash bigrading, and the
stash's rational fiber is `⊥` (`rationalHodgeSubspace_stash_eq_bot`,
`GSTPositiveDimensionalLiveCoreKit.lean:239-252` — NO vanishing of `H^{2p}`
consumed).  Two independent kills of the same row: the audit's sharpening,
stated for the first time. -/

/-- **ROW 1, ENGINE (a) — the honest vanishing.**  Every weight `p ≥ 2`
fiber of the honest line datum is a dead row, for every `M ≥ 1` and every
`ω` (`lineDeadFiber_subsingleton`, GSTFiniteLineChartBasis.lean:725-746;
axioms-receipt :901; consumed by the weapon's packaging :386, the model-world
closure :381, the per-chart certificate :580, and the C-1 finiteness rows
:807/:832). -/
theorem finiteLine_deadRow (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : Nat) (hp : 1 < p) :
    DeadRow (finiteLineWorld M) (lineDatum M ω) p :=
  lineDeadFiber_subsingleton M ω p hp

/-- **ROW 1, ENGINE (b) — the stash twin (NEW GLUE, corpus-green idiom).**
The same row, manufactured through the datum's own construction: the
`p + 2` bigrading slot of `lineDatum` is the stash, the stash's rational
fiber is `⊥`, and a `⊥` fiber is a dead row.  NO cohomology computation is
consumed — the deadness is CONSTRUCTION-side, uniform in `ω`, exactly the
corpus's own stash convention.  The `rw [show … from rfl]` match-arm idiom is
corpus-green at `GSTPositiveDimensionalLiveWeightLaw.lean:283-285` and
:437-440; the eq-bot engine is `GSTUniversalClosure` :281-296. -/
theorem finiteLine_deadRow_of_stash (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (q : Nat) :
    DeadRow (finiteLineWorld M) (lineDatum M ω) (q + 2) := by
  have hbot : rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading (q + 2)) = ⊥ := by
    rw [show (lineDatum M ω).hodgeBigrading (q + 2) =
        stashBigrading _ (2 * (q + 2)) from rfl]
    exact rationalHodgeSubspace_stash_eq_bot (q + 2) (by omega)
  exact subsingleton_hodgeFiber_of_eq_bot hbot

/-! ## §4 ROW 2 — the finite-point worlds, every weight `p ≥ 1`

The honest discrete-world vanishing: the degree-`2p` rational singular
cohomology of the `N`-point analytification is a subsingleton
(`finitePointCohomology_subsingleton`, `GSTFinitePointCohomology.lean:607`),
and the fiber is a submodule.  Unconditional; the C-1 row
`fiber_finiteness_at_finite_point_world` (`GSTBettiFinitenessGate.lean:186-195`)
rides exactly this dead row at every positive weight. -/

/-- **ROW 2.**  Every positive-weight fiber of the finite-point world's
honest datum is a dead row (`GSTFinitePointHodgeData.deadFiber_subsingleton`
:426-431; axiom receipt :505). -/
theorem finitePoint_deadRow (N : ℕ) [NeZero N] (p : Nat) (hp : 0 < p) :
    DeadRow (finitePointWorld N) (finitePointHodgeData N) p :=
  GSTFinitePointHodgeData.deadFiber_subsingleton N p hp

/-! ## §5 ROW 3 — the twelve-point world, every weight `p ≥ 1`

The first genuine world's dead column: the honest vanishing of the
twelve-point analytification (`twelvePointCohomology_subsingleton`,
`GSTTwelvePointCohomology.lean:539`) propagated to the fiber. -/

/-- **ROW 3.**  Every positive-weight fiber of the twelve-point world's
honest datum is a dead row (`GSTTwelvePointHodgeData.deadFiber_subsingleton`
:411-416; axiom receipt :458; the fold-supply twin
`twelvePoint_fold_supply_of_vanishing` at
`GSTGraphLetterLiaisonModelWorlds.lean:721-730`). -/
theorem twelvePoint_deadRow (p : Nat) (hp : 0 < p) :
    DeadRow twelvePointWorld twelvePointHodgeData p :=
  GSTTwelvePointHodgeData.deadFiber_subsingleton p hp

/-! ## §6 ROW 4 — the quadric worlds, every weight `p > 2m`, at the assembled datum

The stash kill again, at the highest-dimensional constructed family: above
`2m` the assembled datum's bigrading is the stash, so every fiber is dead —
UNCONDITIONAL in the datum's construction, with NO cohomology vanishing
consumed.  This is the theorem that discharges the `hdead` plug-in slot of
the pattern closures (`GSTQuadricHodgeData.lean:1290-1294` feeds it verbatim
into `GSTRealizationWeld.quadric_world_pattern_closure` :360, whose `hdead`
slot sits at :381-382) — the audit's receipt that the quadric front's dead
row is a THEOREM, not an assumption. -/

/-- **ROW 4.**  Every weight `p > 2m` fiber of the assembled quadric datum is
a dead row (`GSTQuadricHodgeData.quadricHodgeData_deadFiber` :1056-1076;
axioms-receipt :1344; rides `quadricBigrading_dead` :827 +
`rationalHodgeSubspace_stash_eq_bot` + `subsingleton_hodgeFiber_of_eq_bot`). -/
theorem quadric_deadRow (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B)
    (p : Nat) (hple : 2 * m < p) :
    DeadRow (quadricWorld m)
      (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p :=
  GSTQuadricHodgeData.quadricHodgeData_deadFiber m A κ α β Z Z_A Z_B hZne hZAB hswap p hple

/-! ## §7 ROW 5 — the ambient projective worlds, every weight `p > n` (GATE-CONDITIONAL)

The audit's one non-unconditional row, stamped as such: the vanishing above
the cutoff is a FIELD of the `AmbientProjectiveCohomologyData` gate
(`B.vanishing n p hp`) — a classical-unimplemented input, exactly the W3-G
verdict ("deadness there via the G0-B gate's vanishing").  The ROW is a
theorem; its engine is a gate.  No other dead row in the corpus has this
shape. -/

/-- **ROW 5 (GATE-CONDITIONAL).**  Above the cutoff, the honest ambient
datum's fiber is a dead row UNDER the G0-B computation gate — the vanishing
is the gate's own field, classical-unimplemented
(`GSTG0DebtPn.ambient_deadWeight_subsingleton` :332-337; the chart-HC twin
`ambient_deadWeight_chartHodge` :343-352).  The registry carries the gate in
the binder: this row is a THEOREM about the gate, never an unconditional
claim. -/
theorem projective_deadRow_of_gate (B : GSTG0DebtPn.AmbientProjectiveCohomologyData)
    (n p : Nat) (hp : n < p)
    (D : GSTG0DebtPn.AmbientLinearSubspaceClassData) :
    DeadRow (projectiveWorld n) (GSTG0DebtPn.ambientGenuineDatum n D) p :=
  GSTG0DebtPn.ambient_deadWeight_subsingleton B n p hp D

/-! ## §8 ROW 6 — the generic engines (any datum, any weight)

Three unconditional engines that manufacture dead rows at arbitrary datums.
(a) honest cohomology vanishing; (b) a `⊥` rational Hodge fiber; (c) a stash
bigrading above a cutoff.  Engine (c) is the active-cone mirror of
`GSTHigherDimensionalStressTest.dead_of_stash_above` (:171-184) — that module
is not in the active import cone, so the body is mirrored here over the
importable pieces, exactly the `GSTUniversalClosure` §5 mirrored-body
discipline. -/

/-- **ROW 6 (a) — the vanishing engine.**  If the degree-`2p` rational
singular cohomology of the datum's analytification is a subsingleton, the
chart is a dead row — the fiber is a submodule of the vanished group (the
`hcCellClosed_of_cohomology_subsingleton` inner construction,
`GSTConstructibleHCRegistry.lean:157-164`; the F-1 twin
`GSTBettiFinitenessGate.fiber_finiteness_of_finite_cohomology` :120-135). -/
theorem deadRow_of_cohomology_subsingleton {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    DeadRow V H p :=
  ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hsub a.1 b.1)⟩

/-- **ROW 6 (b) — the eq-bot engine.**  A datum whose weight-`p` rational
Hodge fiber is `⊥` is a dead row at `p`
(`GSTUniversalClosure.subsingleton_hodgeFiber_of_eq_bot` :281-296). -/
theorem deadRow_of_eq_bot {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (hbot : rationalHodgeSubspace (H.hodgeBigrading p) = ⊥) :
    DeadRow V H p :=
  subsingleton_hodgeFiber_of_eq_bot hbot

/-- **ROW 6 (c) — the stash-above-cutoff engine.**  A datum whose bigrading
is the stash at every weight above `d` is a dead row at every weight above
`d` — the corpus's bigrading-level dead-weight convention, mirrored over
active-cone pieces (statement twin of
`GSTHigherDimensionalStressTest.dead_of_stash_above` :171-184; engine
`rationalHodgeSubspace_stash_eq_bot` + the eq-bot row).  The stash needs NO
vanishing proof: `d < q` forces `0 < q`, the stash's `(q,q)`-slot is `⊥`,
the fiber dies. -/
theorem deadRow_of_stash_above {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} (d : Nat)
    (hstash : ∀ q : Nat, d < q → H.hodgeBigrading q =
      stashBigrading (RationalSingularCohomology H.analytification (2 * q)) (2 * q)) :
    ∀ q : Nat, d < q → DeadRow V H q := by
  intro q hq
  have hpos : 0 < q := by omega
  have hbot : rationalHodgeSubspace (H.hodgeBigrading q) = ⊥ := by
    rw [hstash q hq]
    exact rationalHodgeSubspace_stash_eq_bot q hpos
  exact deadRow_of_eq_bot hbot

/-! ## §9 ROW 7 — the record's dead column (every record, no identification seam)

The honest face of "dead weight at an arbitrary world": for EVERY input
record, at every world where the RECORD's own analytification has subsingular
degree-`2p` cohomology, the canonical family's cell is dead — hence
HC-closed, hence C-1-discharged.  The premise is the record's own cohomology
(an M2 instance — Betti, zero Hodge content), never an M1 identification
seam: the analytification field of the assembled datum IS the record's field
by `rfl` (`canonicalGenuineFamilyOf_analytification`). -/

/-- **ROW 7.**  The canonical record's dead row: wherever the record's own
degree-`2p` cohomology vanishes, the canonical chart is dead — for every
record, with no identification premise (the transport of the vanishing
through the datum's definitional analytification field, mirroring
`GSTConstructibleHCRegistry.m3Frontier_closed_of_dead_record` :493-502). -/
theorem canonical_deadRow_of_record_vanishing (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hsub : Subsingleton
      (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    DeadRow V (canonicalGenuineFamilyOf inp V) p := by
  have hsub' : Subsingleton (RationalSingularCohomology
      (canonicalGenuineFamilyOf inp V).analytification (2 * p)) := by
    rw [canonicalGenuineFamilyOf_analytification]
    exact hsub
  exact deadRow_of_cohomology_subsingleton hsub'

/-- **ROW 7's CELL CONSEQUENCE.**  The record's dead rows close the
constructible-HC cells — the registry form of
`m3Frontier_closed_of_dead_record` (GSTConstructibleHCRegistry.lean:493-502):
the dead column of the M3 frontier is FREE for every record. -/
theorem canonical_hcCellClosed_of_record_vanishing (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hsub : Subsingleton
      (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    GSTConstructibleHCRegistry.HCCellClosed V (canonicalGenuineFamilyOf inp V) p :=
  hcCellClosed_of_deadRow (canonical_deadRow_of_record_vanishing inp V p hsub)

/-- **ROW 7's C-1 CONSEQUENCE.**  The record's dead rows discharge the C-1
left disjunct at every vanished `(world, weight)` — the dead column of the
M2 gate is free wherever the record's cohomology vanishes (the F-1 shape,
`GSTBettiFinitenessGate` §5, instantiated at the record's own datum). -/
theorem canonical_c1_deadDisjunct_of_record_vanishing (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hsub : Subsingleton
      (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :=
  c1_disjunct_of_deadRow (canonical_deadRow_of_record_vanishing inp V p hsub)

/-! ## §10 THE PER-ROW C-1 DEAD DISJUNCTS (the M2 face of the registry)

Each row's free contribution to the C-1 gate.  The corpus's own assembled
C-1 rows ride exactly these dead rows: the finite-point row
(`GSTBettiFinitenessGate.fiber_finiteness_at_finite_point_world` :186-195),
the any-datum line row (`anyDatum_chart_finiteness` :770-807, dead branch
:807), the canonical line row (`canonical_finiteLine_chart_finiteness`
:818-833). -/

/-- Row 0's C-1 dead disjunct: every weight of every empty chart. -/
theorem emptyChart_c1_deadDisjunct {V : SmoothProjectiveComplexScheme}
    (hV : IsEmpty (ComplexPoint V))
    (H : HodgeBigradedBettiData V) (p : Nat) :
    Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p)) :=
  c1_disjunct_of_deadRow (emptyChart_deadRow hV H p)

/-- Row 1's C-1 dead disjunct: every weight `p ≥ 2` of every line world. -/
theorem finiteLine_c1_deadDisjunct (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : Nat) (hp : 1 < p) :
    Subsingleton (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) p)) :=
  c1_disjunct_of_deadRow (finiteLine_deadRow M ω p hp)

/-- Row 2's C-1 dead disjunct: every positive weight of every finite-point
world. -/
theorem finitePoint_c1_deadDisjunct (N : ℕ) [NeZero N] (p : Nat) (hp : 0 < p) :
    Subsingleton (ClassicalHodgeFiber (finitePointWorld N)
      (finitePointHodgeData N) p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) p)) :=
  c1_disjunct_of_deadRow (finitePoint_deadRow N p hp)

/-- Row 3's C-1 dead disjunct: every positive weight of the twelve-point
world. -/
theorem twelvePoint_c1_deadDisjunct (p : Nat) (hp : 0 < p) :
    Subsingleton (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData p)) :=
  c1_disjunct_of_deadRow (twelvePoint_deadRow p hp)

/-- Row 4's C-1 dead disjunct: every weight `p > 2m` of every quadric world,
at the assembled datum. -/
theorem quadric_c1_deadDisjunct (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B)
    (p : Nat) (hple : 2 * m < p) :
    Subsingleton (ClassicalHodgeFiber (quadricWorld m)
      (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber (quadricWorld m)
          (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap) p)) :=
  c1_disjunct_of_deadRow
    (quadric_deadRow m A κ α β Z Z_A Z_B hZne hZAB hswap p hple)

/-! ## §11 THE COVERAGE THEOREM — the registry's unconditional index

The four pure-family rows in one term: every empty chart at every datum,
every weight `≥ 2` of every line world (through the construction-side engine
— the strongest available, no vanishing consumed), every positive weight of
every finite-point world, every positive weight of the twelve-point world.
The quadric row (§6) and the gate-conditional ℙⁿ row (§7) carry structure
binders and stand as their own theorems; the record's row (§9) is conditional
on the record's own cohomology and stands as its own theorem.  Nothing is
discharged that is not a theorem; nothing is assumed that is not a binder. -/

/-- **THE DEAD-ROWS COVERAGE.**  Four world families' dead columns, all
unconditional theorems, in one reusable term. -/
theorem dead_rows_coverage :
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
        IsEmpty (ComplexPoint V) → ∀ p : Nat, DeadRow V H p) ∧
    (∀ (M : ℕ) [NeZero M] (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
        (q : Nat), DeadRow (finiteLineWorld M) (lineDatum M ω) (q + 2)) ∧
    (∀ (N : ℕ) [NeZero N] (p : Nat), 0 < p →
        DeadRow (finitePointWorld N) (finitePointHodgeData N) p) ∧
    (∀ (p : Nat), 0 < p →
        DeadRow twelvePointWorld twelvePointHodgeData p) :=
  ⟨fun V H hV p => emptyChart_deadRow hV H p,
    fun M _ ω q => finiteLine_deadRow_of_stash M ω q,
    fun N _ p hp => finitePoint_deadRow N p hp,
    fun p hp => twelvePoint_deadRow p hp⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart
#check GSTEmptyChartLaw.native_GST_single_fold_orbit_law_of_empty_chart
#check lineDeadFiber_subsingleton
#check GSTFinitePointHodgeData.deadFiber_subsingleton
#check GSTTwelvePointHodgeData.deadFiber_subsingleton
#check GSTQuadricHodgeData.quadricHodgeData_deadFiber
#check GSTG0DebtPn.ambient_deadWeight_subsingleton
#check GSTPositiveDimensionalLiveCoreKit.rationalHodgeSubspace_stash_eq_bot
#check GSTUniversalClosure.subsingleton_hodgeFiber_of_eq_bot
#check GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber
#check GSTGraphLetterLiaisonModelWorlds.fold_eq_zero_of_fiber_subsingleton
#check GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_fiber_subsingleton
#check GSTGraphLetterLiaisonModelWorlds.supplySpan_eq_top_of_fiber_subsingleton
#check GSTConstructibleHCRegistry.hcCellClosed_of_dead
#check GSTConstructibleHCRegistry.m3Frontier_closed_of_dead_record
#check GSTBettiFinitenessGate.fiber_finiteness_of_finite_cohomology
#check GSTBettiFinitenessGate.fiber_finiteness_at_finite_point_world
#check chartHodgeStatement_of_dead_stratum
#check algebraicHodgeSubspace_eq_top_of_dead_stratum
#check DeadStratum

#check DeadRow
#check deadRow_iff_deadStratum
#check deadRow_iff_subsingleton
#check chartHodgeStatement_of_deadRow
#check algebraicHodgeSubspace_eq_top_of_deadRow
#check hcCellClosed_of_deadRow
#check exists_cyclic_certificate_of_deadRow
#check native_orbitLaw_of_dead_weights
#check c1_disjunct_of_deadRow
#check deadRow_carries_no_finite_basis
#check fold_eq_zero_of_deadRow
#check fold_mem_supplySpan_of_deadRow
#check supplySpan_eq_top_of_deadRow
#check emptyChart_deadRow
#check emptyChart_native_orbitLaw
#check finiteLine_deadRow
#check finiteLine_deadRow_of_stash
#check finitePoint_deadRow
#check twelvePoint_deadRow
#check quadric_deadRow
#check projective_deadRow_of_gate
#check deadRow_of_cohomology_subsingleton
#check deadRow_of_eq_bot
#check deadRow_of_stash_above
#check canonical_deadRow_of_record_vanishing
#check canonical_hcCellClosed_of_record_vanishing
#check canonical_c1_deadDisjunct_of_record_vanishing
#check emptyChart_c1_deadDisjunct
#check finiteLine_c1_deadDisjunct
#check finitePoint_c1_deadDisjunct
#check twelvePoint_c1_deadDisjunct
#check quadric_c1_deadDisjunct
#check dead_rows_coverage

#print axioms deadRow_iff_deadStratum
#print axioms deadRow_iff_subsingleton
#print axioms chartHodgeStatement_of_deadRow
#print axioms algebraicHodgeSubspace_eq_top_of_deadRow
#print axioms hcCellClosed_of_deadRow
#print axioms exists_cyclic_certificate_of_deadRow
#print axioms native_orbitLaw_of_dead_weights
#print axioms c1_disjunct_of_deadRow
#print axioms deadRow_carries_no_finite_basis
#print axioms fold_eq_zero_of_deadRow
#print axioms fold_mem_supplySpan_of_deadRow
#print axioms supplySpan_eq_top_of_deadRow
#print axioms emptyChart_deadRow
#print axioms emptyChart_native_orbitLaw
#print axioms finiteLine_deadRow
#print axioms finiteLine_deadRow_of_stash
#print axioms finitePoint_deadRow
#print axioms twelvePoint_deadRow
#print axioms quadric_deadRow
#print axioms projective_deadRow_of_gate
#print axioms deadRow_of_cohomology_subsingleton
#print axioms deadRow_of_eq_bot
#print axioms deadRow_of_stash_above
#print axioms canonical_deadRow_of_record_vanishing
#print axioms canonical_hcCellClosed_of_record_vanishing
#print axioms canonical_c1_deadDisjunct_of_record_vanishing
#print axioms emptyChart_c1_deadDisjunct
#print axioms finiteLine_c1_deadDisjunct
#print axioms finitePoint_c1_deadDisjunct
#print axioms twelvePoint_c1_deadDisjunct
#print axioms quadric_c1_deadDisjunct
#print axioms dead_rows_coverage

end GSTDeadRowsRegistry

end -- noncomputable section

/-
STATUS (WAVE-25 DROP, task G4-5).  Staged at strike-drops/.  Every statement
is a re-exposure of a corpus theorem or a definitional/twin-idiom glue over
corpus-green pieces; the three new glue theorems are
`finiteLine_deadRow_of_stash` (the row-1 construction-side twin),
`deadRow_of_stash_above` (the active-cone mirror of the stress-test stash
bridge), and `deadRow_carries_no_finite_basis` (the no-chart receipt) —
all three bodies verbatim mirrors of kernel-adjacent corpus idioms.  Import cone: 23 flat imports, every one a registered root of
`GSTHodgeProofSpineLib` or `GSTSourceConstructionLib` or transitively inside
the active cone (no lane-entry taint: `GSTNativeSingleFoldOrbitLawLanding` and
`GSTHigherDimensionalStressTest` are NOT imported — their dead-row content is
mirrored over active-cone pieces, the `GSTUniversalClosure` §5 discipline).

REGISTRATION (the integration agents' recipe, the double-registration
pattern): append `"GSTDeadRowsRegistry"` to the roots list of
`GSTHodgeProofSpineLib` (lakefile.toml, after `"GSTGraphLetterLiaisonModelWorlds"`)
and of `GSTSourceConstructionLib` (after `"GSTGraphLetterLiaisonModelWorlds"`),
and add `GSTDeadRowsRegistry.lean` to the paths list of
`.github/workflows/gst-source-construction.yml` (before the lakefile.toml
entry); regenerate the inventory AFTER the lakefile edit, git add before
regen, both gates exit 0.

CI REPAIR POINTS: P1-P3 in the module header above.
-/
