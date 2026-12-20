/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-D02 — THE OFF-WORLD WEIGHT-0 ROWS AT THE SCAFFOLD WORLDS
## R-OFF(0)'s reduced residue: the ambient-projective scaffold slice is CONSTRUCTED

**Strike R6-D02 of the GST Hodge campaign** (wave-26, TODO-MASTER row D02:
"The off-world weight-0 augmented rows (hconn at the scaffold worlds)").
The wave-24 strike `GSTOffWorldWeightZero` (landed `8bd54c9`) reduced the
model-world closure's R-OFF(0) residue to `hconn` — connectedness-or-emptiness
of the honest analytification at every off-world
(`modelWorldAugmented_GSTHypothesis`, `GSTOffWorldWeightZero.lean:588-600`) —
and its §8 named the exact order this module executes: *"Per-world `hconn`
discharge: at any off-world with constructed path-connectedness, feed
`GSTQuadricClassScaffold.lean:88` into `modelWorldAugmented_GSTHypothesis`."*

THE EXECUTION:

* **§0 THE GENERIC SCAFFOLD ROWS** — the campaign's own path lemma
  (`GSTQuadricClassScaffold.subsingleton_zerothHomotopy_of_pathJoined`,
  `GSTQuadricClassScaffold.lean:87-92` — the :88 anchor, kernel-green at
  f10a30f) fires at the HONEST unconditional analytification of EVERY world:
  path-joinedness discharges the row (`hconn_of_pathJoined`), the
  `PathConnectedSpace` type-class packaging discharges it
  (`hconn_of_pathConnectedSpace`, the scaffold's own
  `mono₀_of_pathConnectedSpace` conversion shape, `:197-203`), and the EMPTY
  carrier discharges it for free (`hconn_of_isEmpty` — the component quotient
  of an empty space is empty through `ZerothHomotopy.mk_surjective`, the
  kernel-cocycle idiom of `GSTOffWorldWeightZero.lean:448-451`).  Each door
  carries its WEIGHT-`0` ROW corollary: the augmented off-world datum's cyclic
  weight-`0` certificate at that world (`offWorldDatumAugmented_weightZero_
  row_of_pathJoined/_of_pathConnectedSpace/_of_isEmpty` — the empty row is the
  landed `offWorldDatumAugmented_weightZero_cyclic_of_isEmpty`,
  `GSTOffWorldWeightZero.lean:460-467`, itself the
  `fiber_subsingleton_of_isEmpty_space` route, `:443-457`).
* **§1 THE CONSTRUCTED AMBIENT SCAFFOLD ROWS** — the corpus's connectedness
  module (kernel-green at f10a30f) CONSTRUCTS path-joinedness at every
  ambient projective world, all `n` at once, no hypothesis (`ambientJoinPath`,
  `GSTProjectiveAnalyticConnectedness.lean:456-466`).  Through the one-delta
  identification `projectiveWorldAnalytification n =
  g0A_analytification_unconditional (projectiveWorld n)`
  (`GSTProjectiveHodgeBigrading.lean:319-321`) the hconn row at
  `projectiveWorld n` is a THEOREM (`hconn_projectiveWorld`), and it is the
  CONNECTED case, not the empty case: the carrier is nonempty
  (`hconn_projectiveWorld_nonempty` via `ambientComplexPoint_nonempty`,
  `GSTAmbientWeightZeroAugmentation.lean:271-274`, through
  `analytificationOfGate_nonempty`, `GSTG0GateDischargeGAGA.lean:328-333`).
  The ROWS follow outright: the weight-`0` fiber at every ambient scaffold
  world is MONOGENIC (`offWorldDatumAugmented_weightZero_monogenic_
  projectiveWorld` — the landed rank-`1` receipt instantiated at the
  constructed connectedness) and the weight-`0` chart is CYCLIC
  (`offWorldDatumAugmented_weightZero_cyclic_projectiveWorld` — zero
  hypothesis, all `n`), and the wave-24 seam closes as a THEOREM there
  (`offWorld_weightZero_seam_projectiveWorld`: the landed zero-map row is
  REFUTED at the nonempty ambient scaffold while the augmented row is
  CYCLIC — both halves constructed).
* **§2 THE FAMILY-LEVEL RELOCATION** — for the amended model-world family at
  fixed parameters `(M, n, m)`, every world of the form `projectiveWorld n'`
  is one dite-cascade test away from the family's own ambient carrier; at
  every such off-world the hconn demand is DISCHARGED BY CONSTRUCTION.  The
  residue relocates to the non-ambient off-worlds (`hconn_of_nonAmbient`),
  and the empty non-ambient off-worlds drop out internally through §0's
  empty row (`hconn_of_nonAmbient_nonempty` — the demand is now: *every
  NONEMPTY off-world outside the ambient projective family is connected*).
* **§3 THE TERMINAL + BOTH LANDINGS** — the family's weight-`0` row at every
  ambient scaffold off-world (`modelWorldAugmented_weightZeroRow_
  projectiveWorld`), the hoff0-shaped demand from the relocated residue
  (`modelWorldAugmented_hoff0_of_nonAmbientHconn`), the terminal theorem
  (`modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn`) and both mandated
  landings (`modelWorldAugmented_hodgeConclusion_of_nonAmbientHconn`,
  `modelWorldAugmented_stage2G_of_nonAmbientHconn`) — one-application
  re-fires of the landed wave-24 assembly.

THE RESIDUE LEDGER (before/after this strike):

| R-OFF(0) slice | wave-24 | R6-D02 |
|---|---|---|
| ambient-projective off-worlds (`projectiveWorld n'`, `n' ≠ n`) | demanded (`hconn`) | **CONSTRUCTED — theorems, zero hypothesis (§1)** |
| EMPTY non-ambient off-worlds | demanded (`hconn`) | **DISCHARGED INTERNALLY (§0's empty row)** |
| NONEMPTY non-ambient off-worlds | demanded (`hconn`) | demanded (the relocated residue; the forced content) |

THE SEAM, NAMED (what this strike does NOT claim):

* The QUADRIC worlds: the corpus constructs the quadric's own cone-quotient
  path-joinedness (`quadricSpacePathJoined`, `GSTQuadricPathJoined.lean:
  856-862`) at the quadric analytification whose space IS the cone-quotient
  (`quadricAnalytificationUnconditional_space`,
  `GSTQuadricPointsGateDischarge.lean:1243-1245`) — but the hconn demand is
  phrased at the AMBIENT-GATE analytification
  `g0A_analytification_unconditional (quadricWorld m')` (the honest pullback
  topology induced along the closed immersion into `ℙ^{2m'+1}`,
  `GSTG0GateDischargeGAGA.lean:278-289`).  NO identification between the two
  constructions exists in the corpus; the row at quadric off-worlds is NOT
  claimed here.  The route: a topology identification (a `Homeomorph`
  between the ambient pullback and the quadric cone-quotient) — then §0's
  `hconn_of_pathJoined` fires at `quadricWorld m'` exactly as §1 fires at
  `n'` — the extension front's first move.
* The DISCONNECTED off-worlds (`π₀ ≥ 2`, e.g. the parameter-mismatched
  finite-point worlds): the connectedness demand there is the corpus's own
  named NOT-CLAIMED frontier (`GSTWeightZeroUniversalDischarge.lean:28-32`);
  the correct engine is the per-component projector letter supply (row D03,
  the Vandermonde orbit-span), which AMENDS the demand, never satisfies it.

THE UPSTREAM CASUALTIES, RE-VERIFIED AT HEAD `0b7a8ab` (P0 — the in-flight
verdict compiles the wave-23/24/25 chain for the first time; both findings are
one-line repairs, recorded for the integration lane):

* **(P0-a)** `projectiveWorld` is spelled BARE without
  `open GSTProjectiveHodgeBigrading` in `GSTModelWorldClosure.lean`,
  `GSTOffWorldWeightZero.lean`, `GSTCorpusCorrections.lean`,
  `GSTQuadricOrbitLawResidue.lean` — the ONLY declaration lives in that
  namespace (`GSTProjectiveHodgeBigrading.lean:299-301`), every kernel-green
  consumer opens it, `open` does not propagate across imports (the W5-B
  receipt's own verdict on `unitSphereType`).  This module self-defends (the
  open is present below).  Repair upstream: one `open` line per file.
* **(P0-b)** `unitSphereType` is spelled BARE without
  `open GSTSphereUnionComponents` in `GSTOffWorldWeightZero.lean` (its `ω`
  binders, e.g. `:295`) — the exact W5-B casualty family (the abbrev at
  `GSTSphereUnionComponents.lean:161`), a LEAF root outside the W5-B sweep's
  cone.  This module self-defends (the open is present below).

DESIGNATED CI REPAIR POINTS (no local build, by campaign law — the
elaborator's verdict is recorded here for the push protocol):

* (P1) §1's `hconn_projectiveWorldAnalytification` — the instance-boundary
  seam: `ambientJoinPath n` is elaborated at the connectedness module's LOCAL
  carrier topology instance (`ambientCarrierTopology n`,
  `GSTProjectiveAnalyticConnectedness.lean:391-393`), consumed against the
  TopCat-carried instance of `↥((projectiveWorldAnalytification n).space)`.
  The corpus's kernel-green precedent is the `hsub` line of
  `mono_zero_of_pathJoined` (`:507-508`) — identical signature, identical
  terms.  The proof binds `hpath` at the `ComplexPoint` spelling FIRST (the
  safe spelling); fallback: qualify the goal through
  `analytificationSpace_coe` (`GSTG0GateDischargeGAGA.lean:302-305`, `rfl`)
  before the application.
* (P2) §1's `hconn_projectiveWorld` — the one-delta bridge
  `projectiveWorldAnalytification n = g0A_analytification_unconditional
  (projectiveWorld n)` (`GSTProjectiveHodgeBigrading.lean:319-321`,
  definitional).  Fallback: `show` the goal at the
  `projectiveWorldAnalytification` spelling, or respell through
  `hconn_of_pathJoined (projectiveWorld n) (ambientJoinPath n)`.
* (P3) §1's `hconn_projectiveWorld_nonempty` — the two-delta bridge
  `g0A_analytification_unconditional V = g0A_analytification_of_
  projectivePointsGate theProjectivePointsGate V = analytificationOfGate
  theProjectivePointsGate V` (`GSTProjectivePointsGate.lean:1940-1943`,
  `GSTG0GateDischargeGAGA.lean:341-344`).  Fallback: rewrite through
  `g0A_unconditional_eq_gagaProduct` (`GSTProjectivePointsGate.lean:
  1948-1952`) first.
* (P4) §0's `hconn_of_isEmpty` — the `ZerothHomotopy.mk_surjective` /
  `isEmptyElim` idiom (`GSTOffWorldWeightZero.lean:448-451`; corpus pins
  `GSTComponentCohomologyZero.lean:426,465`,
  `GSTClassicalHodgeCodimensionPointTower.lean:209`).  If the anonymous
  `IsEmpty` constructor stalls, spell
  `haveI hz : IsEmpty (ZerothHomotopy …) := ⟨fun z => isEmptyElim z⟩`
  (the empty quotient consumes `isEmptyElim` directly).
* (P5) §2's case split `by_cases hamb : ∃ n' : ℕ, V = projectiveWorld n'` —
  classical decidability (`open scoped Classical`, the landed module's own
  `by_cases hne : Nonempty …` at `:499`).  If the `obtain ⟨n', rfl⟩`
  substitution stalls (V under a binder in `hconn'`'s type), use
  `rcases hamb with ⟨n', rfl⟩` — the same elimination.
* (P6) §2's `fun n' hV => hamb ⟨n', hV⟩` — the `≠`-witness unfolding at the
  anonymous exists.  Fallback: `fun n' hV => by exact hamb ⟨n', hV⟩` (the
  `≠` is `= → False` by definition; no `Ne` lemma consumed).
* (P7) §3's `modelWorldAugmented_weightZeroRow_projectiveWorld` — the dite
  cascade `simp only [modelWorldFamilyAugmented, dif_neg h₁, …, dif_neg h₅]`
  (the landed module's own P1; verbatim at `GSTOffWorldWeightZero.lean:
  577-579`).  If the def does not unfold: precede with
  `unfold modelWorldFamilyAugmented` (or `delta`), keep the `dif_neg` set.
* (P8) §1's `offWorld_weightZero_seam_projectiveWorld` and the monogenic row
  — projection-of-literal defeq at `V := projectiveWorld n` (the landed
  statements instantiated).  Fallback: `have hA :
  (offWorldDatumAugmented (projectiveWorld n)).analytification =
  g0A_analytification_unconditional (projectiveWorld n) := rfl` and rewrite
  through it (the landed module's own P2 recipe).

ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`; the
expected receipt of every `#print axioms` below is the campaign's standard
three-entry set `[propext, Classical.choice, Quot.sound]` (the paths are
`Classical.choose`-backed data — the connectedness module's own receipt
discipline; `by_cases` rides `open scoped Classical`).  REGISTRATION
(CI-only law): land FLAT at the repo root as a `GSTHodgeProofSpineLib` ROOT
(the list carrying `"GSTCanonicalOrbitLaws"`), with the module inventory
regenerated AFTER the lakefile edit (the sequencing law).  This module
imports `GSTOffWorldWeightZero` (whose cone carries the `GSTTwelvePoint*`/
legacy taint through `GSTModelWorldClosure`) and the quadric scaffold cone
(through `GSTQuadricClassScaffold`) — legal ONLY as a spine-lib ROOT; NEVER
add `import GSTOffWorldWeightZeroRows` to an ACTIVE/DIAGNOSTICS lane entry
(REGISTRATION-RECIPE T1: the endgame fires inside its own root).-/

import Mathlib
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import GSTQuadricClassScaffold
import GSTProjectiveAnalyticConnectedness
import GSTOffWorldWeightZero

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped Classical
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTSphereUnionComponents
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryGeometryReturn
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineCapacityChart
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineAnalytification
open GSTFiniteLineHonestHodgeData
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding
open GSTAmbientProjectiveChartLaw
open GSTPositiveDimensionalLiveCoreKit
open GSTProjectivePointsGate
open GSTProjectiveHodgeBigrading
open GSTQuadricWorld
open GSTCanonicalGenuineFamily
open GSTHypothesisBBHSAssembler
open GSTPerChartCertificate
open GSTHodgeProofSpine
open GSTWeightZeroGateDischarge
open GSTWeightZeroUniversalDischarge
open GSTComponentCohomologyZero
open GSTClassicalHodgeStage2GSemanticRigidity
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTG0CArbitraryWorld
open GSTModelWorldClosure
open GSTOffWorldWeightZero

namespace GSTOffWorldWeightZeroRows

/-! ## §0 THE GENERIC SCAFFOLD ROWS (the :88 path lemma at the honest analytification) -/

/-- **THE PATH-JOINEDNESS ROW.**  At ANY world, path-joinedness of the honest
unconditional analytification's space discharges the hconn row: the
path-component quotient of a path-joined space is a subsingleton.  This is
the campaign's own gate-B engine
(`GSTQuadricClassScaffold.subsingleton_zerothHomotopy_of_pathJoined`,
`GSTQuadricClassScaffold.lean:87-92` — the :88 anchor) applied at the honest
analytification `g0A_analytification_unconditional V` — the exact
elaboration shape of the scaffold's kernel-checked `mono_of_pathJoined`
consumption (`:108-114`), at `A := g0A_analytification_unconditional V`.
R-OFF(0)'s reduced residue dies by exactly this row wherever
path-connectedness is constructed. -/
theorem hconn_of_pathJoined (V : SmoothProjectiveComplexScheme)
    (hpath : ∀ x y : ↥(g0A_analytification_unconditional V).space, Path x y) :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) :=
  GSTQuadricClassScaffold.subsingleton_zerothHomotopy_of_pathJoined hpath

/-- **THE TYPE-CLASS ROW.**  The `PathConnectedSpace` packaging of the same
discharge: the class's `somePath` field is the path-joinedness input (the
scaffold's own kernel-checked conversion `mono₀_of_pathConnectedSpace`,
`GSTQuadricClassScaffold.lean:197-203`, with the :88 engine in place of the
monogenicity target). -/
theorem hconn_of_pathConnectedSpace (V : SmoothProjectiveComplexScheme)
    [PathConnectedSpace ↥(g0A_analytification_unconditional V).space] :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) :=
  GSTQuadricClassScaffold.subsingleton_zerothHomotopy_of_pathJoined
    PathConnectedSpace.somePath

/-- **THE EMPTY-CARRIER ROW.**  At an EMPTY honest carrier the component
quotient is empty — every path component carries a point
(`ZerothHomotopy.mk_surjective`) — so the hconn row is free.  The
kernel-cocycle idiom of `GSTOffWorldWeightZero.lean:448-451`; this is the
free half of "connectedness-OR-EMPTINESS". -/
theorem hconn_of_isEmpty (V : SmoothProjectiveComplexScheme)
    [IsEmpty ↥(g0A_analytification_unconditional V).space] :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) := by
  haveI hz : IsEmpty
      (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) :=
    ⟨fun z => by
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective z
      exact isEmptyElim x⟩
  exact ⟨fun a _ => isEmptyElim a⟩

/-- **THE WEIGHT-0 ROW THROUGH THE PATH DOOR.**  At ANY world with a
path-joined honest carrier, the augmented off-world datum's weight-`0` chart
carries a Krylov-cyclic certificate: the connectedness receipt through the
:88 engine feeds the landed leaf `offWorldDatumAugmented_weightZero_cyclic`
(`GSTOffWorldWeightZero.lean:495-506`) directly. -/
theorem offWorldDatumAugmented_weightZero_row_of_pathJoined
    (V : SmoothProjectiveComplexScheme)
    (hpath : ∀ x y : ↥(g0A_analytification_unconditional V).space, Path x y) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatumAugmented V) 0,
      C.IsKrylovCyclic :=
  offWorldDatumAugmented_weightZero_cyclic V (hconn_of_pathJoined V hpath)

/-- **THE WEIGHT-0 ROW THROUGH THE TYPE-CLASS DOOR.** -/
theorem offWorldDatumAugmented_weightZero_row_of_pathConnectedSpace
    (V : SmoothProjectiveComplexScheme)
    [PathConnectedSpace ↥(g0A_analytification_unconditional V).space] :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatumAugmented V) 0,
      C.IsKrylovCyclic :=
  offWorldDatumAugmented_weightZero_cyclic V (hconn_of_pathConnectedSpace V)

/-- **THE WEIGHT-0 ROW AT THE EMPTY CARRIERS IS FREE** — the landed empty row
(`offWorldDatumAugmented_weightZero_cyclic_of_isEmpty`,
`GSTOffWorldWeightZero.lean:460-467`, the
`fiber_subsingleton_of_isEmpty_space` route `:443-457`), restated as the row
ledger's empty half: at every empty honest carrier the augmented weight-`0`
chart is cyclic with NO connectedness input. -/
theorem offWorldDatumAugmented_weightZero_row_of_isEmpty
    (V : SmoothProjectiveComplexScheme)
    [IsEmpty ↥(g0A_analytification_unconditional V).space] :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatumAugmented V) 0,
      C.IsKrylovCyclic :=
  offWorldDatumAugmented_weightZero_cyclic_of_isEmpty V

/-! ## §1 THE CONSTRUCTED AMBIENT SCAFFOLD ROWS
(the corpus's connectedness worlds: path-joinedness CONSTRUCTED, all `n`) -/

/-- **THE AMBIENT ROW AT THE CORPUS SPELLING.**  The component quotient of
the ambient projective world's honest analytification is a subsingleton:
the connectedness module CONSTRUCTS path-joinedness at every ambient world
(`ambientJoinPath n`, `GSTProjectiveAnalyticConnectedness.lean:456-466`),
and the :88 engine turns it into the row.  This is the corpus's own
kernel-green seam — the `hsub` line of `mono_zero_of_pathJoined`
(`GSTProjectiveAnalyticConnectedness.lean:507-508`) — with the scaffold
lemma named (the :88 original).  The path is bound at the `ComplexPoint`
spelling first (the safe side of the instance boundary). -/
theorem hconn_projectiveWorldAnalytification (n : ℕ) :
    Subsingleton (ZerothHomotopy ↥(projectiveWorldAnalytification n).space) := by
  have hpath : ∀ x y : ComplexPoint (projectiveWorld n), Path x y :=
    GSTProjectiveAnalyticConnectedness.ambientJoinPath n
  exact GSTQuadricClassScaffold.subsingleton_zerothHomotopy_of_pathJoined hpath

/-- **THE AMBIENT ROW AT THE HCONN SPELLING — CONSTRUCTED, ALL `n`.**  The
hconn demand at the ambient projective world is a THEOREM, no hypothesis:
`projectiveWorldAnalytification n` IS
`g0A_analytification_unconditional (projectiveWorld n)` (one delta,
`GSTProjectiveHodgeBigrading.lean:319-321`).  For the amended family at fixed
`n`, every `projectiveWorld n'` with `n' ≠ n` is an off-world whose row this
theorem discharges outright. -/
theorem hconn_projectiveWorld (n : ℕ) :
    Subsingleton (ZerothHomotopy
      ↥(g0A_analytification_unconditional (projectiveWorld n)).space) :=
  hconn_projectiveWorldAnalytification n

/-- **THE AMBIENT CARRIER IS NONEMPTY.**  The ambient row is the CONNECTED
case of connectedness-or-emptiness, never the empty case: the honest
analytification of `projectiveWorld n` carries complex points
(`ambientComplexPoint_nonempty`,
`GSTAmbientWeightZeroAugmentation.lean:271-274`), and the assembled
analytification is nonempty exactly then
(`analytificationOfGate_nonempty`, `GSTG0GateDischargeGAGA.lean:328-333`,
reached through the two-delta `g0A_analytification_unconditional =
analytificationOfGate theProjectivePointsGate` bridge). -/
theorem hconn_projectiveWorld_nonempty (n : ℕ) :
    Nonempty ↥(g0A_analytification_unconditional (projectiveWorld n)).space :=
  GSTG0GateDischargeGAGA.analytificationOfGate_nonempty
    theProjectivePointsGate (projectiveWorld n)
    (GSTAmbientWeightZeroAugmentation.ambientComplexPoint_nonempty n)

/-- **THE CONNECTEDNESS RECEIPT AT THE AMBIENT SCAFFOLD WORLDS.**  Both
halves of the honest row in one statement: the ambient analytification is
nonempty AND its component quotient is a subsingleton — the row is genuine
connectedness, all `n` at once, constructed. -/
theorem hconn_projectiveWorld_connected (n : ℕ) :
    Nonempty ↥(g0A_analytification_unconditional (projectiveWorld n)).space ∧
      Subsingleton (ZerothHomotopy
        ↥(g0A_analytification_unconditional (projectiveWorld n)).space) :=
  ⟨hconn_projectiveWorld_nonempty n, hconn_projectiveWorld n⟩

/-- **THE MONOGENIC RECEIPT AT THE AMBIENT SCAFFOLD WORLDS.**  The landed
rank-`1` receipt (`offWorldDatumAugmented_weightZero_monogenic`,
`GSTOffWorldWeightZero.lean:478-486`) instantiated at the CONSTRUCTED
connectedness: at every ambient projective world, every weight-`0` class of
the augmented off-world datum is a rational multiple of the fundamental
seed — zero hypothesis, all `n`. -/
theorem offWorldDatumAugmented_weightZero_monogenic_projectiveWorld (n : ℕ) :
    ∀ x : ClassicalHodgeFiber (projectiveWorld n)
        (offWorldDatumAugmented (projectiveWorld n)) 0, ∃ q : ℚ,
      x = q • (emptyWordSeedCertificate (codimensionZeroFundamentalCycle (projectiveWorld n))
        (fundamentalCycle_hodge_zero (projectiveWorld n)
          (offWorldDatumAugmented (projectiveWorld n)))).seed :=
  offWorldDatumAugmented_weightZero_monogenic (projectiveWorld n)
    (hconn_projectiveWorld n) (hconn_projectiveWorld_nonempty n)

/-- **THE WEIGHT-0 ROW AT THE AMBIENT SCAFFOLD WORLDS — CONSTRUCTED, ALL
`n`.**  The augmented off-world datum's weight-`0` chart at
`projectiveWorld n` carries a Krylov-cyclic certificate, with NO hypothesis:
the connectedness receipt is constructed (§1), and the landed leaf
(`offWorldDatumAugmented_weightZero_cyclic`,
`GSTOffWorldWeightZero.lean:495-506`) consumes it.  For the amended family at
fixed `n`, every `projectiveWorld n'` with `n' ≠ n` is an off-world whose
weight-`0` row this theorem closes outright. -/
theorem offWorldDatumAugmented_weightZero_cyclic_projectiveWorld (n : ℕ) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n)
      (offWorldDatumAugmented (projectiveWorld n)) 0, C.IsKrylovCyclic :=
  offWorldDatumAugmented_weightZero_cyclic (projectiveWorld n)
    (hconn_projectiveWorld n)

/-- **THE WAVE-24 SEAM, CLOSED AS A THEOREM AT THE AMBIENT SCAFFOLDS.**  At
every ambient projective world: the LANDED off-world row (the zero class map)
admits NO cyclic weight-`0` certificate (`offWorldDatum_weightZero_not_cyclic`,
`GSTOffWorldWeightZero.lean:268-274` — the nonemptiness is constructed, §1),
while the AUGMENTED off-world row admits one (§1).  The augmentation is the
right weight-`0` class map at every ambient scaffold world; the zero map is
refuted there.  The mirror of the landed `offWorld_weightZero_seam`
(`GSTOffWorldWeightZero.lean:513-521`), with BOTH inputs now constructed. -/
theorem offWorld_weightZero_seam_projectiveWorld (n : ℕ) :
    (¬ ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n)
        (offWorldDatum (projectiveWorld n)) 0, C.IsKrylovCyclic) ∧
    (∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n)
        (offWorldDatumAugmented (projectiveWorld n)) 0, C.IsKrylovCyclic) :=
  ⟨offWorldDatum_weightZero_not_cyclic (projectiveWorld n)
    (hconn_projectiveWorld_nonempty n),
    offWorldDatumAugmented_weightZero_cyclic_projectiveWorld n⟩

/-! ## §2 THE FAMILY-LEVEL RELOCATION (the ambient scaffold slice of R-OFF(0) is DEAD) -/

/-- **THE HCONN RELOCATION, SUBSINGLETON FORM.**  The full hconn demand of the
amended closure follows from its NON-AMBIENT residue: at every off-world the
row is either CONSTRUCTED (the world is `projectiveWorld n'` for some `n'` —
§1, no hypothesis, no disjointness facts) or carried by the residue (the
world is no ambient projective space).  The off-world connectedness demand
has shrunk from "all off-worlds" to "the non-ambient off-worlds". -/
theorem hconn_of_nonAmbient (M : ℕ) [NeZero M] (n : ℕ) (m : ℕ)
    (hconn' : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      (∀ n' : ℕ, V ≠ projectiveWorld n') →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)) :
    ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) := by
  intro V h₁ h₂ h₃ h₄ h₅
  by_cases hamb : ∃ n' : ℕ, V = projectiveWorld n'
  · obtain ⟨n', rfl⟩ := hamb
    exact hconn_projectiveWorld n'
  · exact hconn' V h₁ h₂ h₃ h₄ h₅ (fun n' hV => hamb ⟨n', hV⟩)

/-- **THE HCONN RELOCATION, NONEMPTY FORM — THE STRONG SEAM.**  The empty
off-worlds drop out INTERNALLY (§0's empty row is a theorem, not a
hypothesis): the surviving demand reads *"every NONEMPTY off-world outside
the ambient projective family is connected"*.  This is strictly stronger
than `hconn_of_nonAmbient` (fewer hypotheses, same conclusion) and is the
statement of R-OFF(0)'s surviving residue after this strike. -/
theorem hconn_of_nonAmbient_nonempty (M : ℕ) [NeZero M] (n : ℕ) (m : ℕ)
    (hconn' : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      (∀ n' : ℕ, V ≠ projectiveWorld n') →
      Nonempty ↥(g0A_analytification_unconditional V).space →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)) :
    ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) := by
  intro V h₁ h₂ h₃ h₄ h₅
  by_cases hamb : ∃ n' : ℕ, V = projectiveWorld n'
  · obtain ⟨n', rfl⟩ := hamb
    exact hconn_projectiveWorld n'
  · by_cases hne : Nonempty ↥(g0A_analytification_unconditional V).space
    · exact hconn' V h₁ h₂ h₃ h₄ h₅ (fun n' hV => hamb ⟨n', hV⟩) hne
    · haveI : IsEmpty ↥(g0A_analytification_unconditional V).space :=
        ⟨fun x => hne ⟨x⟩⟩
      exact hconn_of_isEmpty V

/-! ## §3 THE TERMINAL + BOTH LANDINGS (the ambient scaffold rows, at the family) -/

/-- **THE FAMILY'S WEIGHT-0 ROW AT EVERY AMBIENT SCAFFOLD OFF-WORLD.**  For
the amended model-world family at fixed `(M, n, m)`: at every ambient
projective world `projectiveWorld n'` off the family's five carriers, the
family's weight-`0` chart carries a Krylov-cyclic certificate — the dite
cascade reduces the family's value to the augmented off-world datum (the
landed module's own reduction idiom, `:577-579`) and §1's constructed row
closes it.  No connectedness input: the row is dead at every ambient
scaffold off-world. -/
theorem modelWorldAugmented_weightZeroRow_projectiveWorld (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (n' : ℕ)
    (h₁ : projectiveWorld n' ≠ finitePointWorld (M + 1))
    (h₂ : projectiveWorld n' ≠ finiteLineWorld M)
    (h₃ : projectiveWorld n' ≠ twelvePointWorld)
    (h₄ : projectiveWorld n' ≠ projectiveWorld n)
    (h₅ : projectiveWorld n' ≠ quadricWorld m) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n')
      (modelWorldFamilyAugmented M ω n κ m Q (projectiveWorld n')) 0,
      C.IsKrylovCyclic := by
  have hval : modelWorldFamilyAugmented M ω n κ m Q (projectiveWorld n')
      = offWorldDatumAugmented (projectiveWorld n') := by
    simp only [modelWorldFamilyAugmented, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄,
      dif_neg h₅]
  rw [hval]
  exact offWorldDatumAugmented_weightZero_cyclic_projectiveWorld n'

/-- **THE HOFF0-SHAPED DEMAND, FROM THE RELOCATED RESIDUE.**  The full
weight-`0` certificate demand of the amended family follows from its
NON-AMBIENT NONEMPTY residue: every ambient scaffold off-world is closed by
§1's construction, every empty off-world by the landed empty row (internally,
via `hconn_of_nonAmbient_nonempty` + the landed residue-discharge theorem
`modelWorldAugmented_hoff0_of_connected`, `GSTOffWorldWeightZero.lean:
557-581`).  One application. -/
theorem modelWorldAugmented_hoff0_of_nonAmbientHconn (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hconn' : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      (∀ n' : ℕ, V ≠ projectiveWorld n') →
      Nonempty ↥(g0A_analytification_unconditional V).space →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)) :
    ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamilyAugmented M ω n κ m Q V) 0, C.IsKrylovCyclic :=
  modelWorldAugmented_hoff0_of_connected M ω n κ m Q
    (hconn_of_nonAmbient_nonempty M n m hconn')

/-- **THE TERMINAL THEOREM, AMBIENT SCAFFOLD SLICE DISCHARGED.**  `GSTHypothesis`
at the amended model-world family from R-QUADRIC (`hQ`, exactly as landed) and
the RELOCATED off-world residue: connectedness of every NONEMPTY off-world
outside the ambient projective family.  Every ambient-projective off-world is
closed by §1's construction; every empty off-world by §0's empty row; the
wave-24 `hconn` slot is satisfied by `hconn_of_nonAmbient_nonempty`. -/
theorem modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q)
    (hconn' : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      (∀ n' : ℕ, V ≠ projectiveWorld n') →
      Nonempty ↥(g0A_analytification_unconditional V).space →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)) :
    GSTHypothesis (modelWorldFamilyAugmented M ω n κ m Q) :=
  modelWorldAugmented_GSTHypothesis M ω n κ m Q hQ
    (hconn_of_nonAmbient_nonempty M n m hconn')

/-- **THE FIRST MANDATED LANDING, AMBIENT SCAFFOLD SLICE DISCHARGED** —
`HodgeConclusion` at the amended family: both conjecture forms at every
world, one `closeFamily` application through the relocated residue. -/
theorem modelWorldAugmented_hodgeConclusion_of_nonAmbientHconn (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q)
    (hconn' : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      (∀ n' : ℕ, V ≠ projectiveWorld n') →
      Nonempty ↥(g0A_analytification_unconditional V).space →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)) :
    GSTHodgeProofSpine.HodgeConclusion (modelWorldFamilyAugmented M ω n κ m Q) :=
  GSTHodgeProofSpine.closeFamily _
    (modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn M ω n κ m Q hQ hconn')

/-- **THE SECOND MANDATED LANDING, AMBIENT SCAFFOLD SLICE DISCHARGED** — the
Stage-2G bigraded Betti-Hodge statement at the amended family, one
`stage2G_of_GST` application through the relocated residue. -/
theorem modelWorldAugmented_stage2G_of_nonAmbientHconn (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q)
    (hconn' : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      (∀ n' : ℕ, V ≠ projectiveWorld n') →
      Nonempty ↥(g0A_analytification_unconditional V).space →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V
        (modelWorldFamilyAugmented M ω n κ m Q V) :=
  GSTHodgeProofSpine.stage2G_of_GST _
    (modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn M ω n κ m Q hQ hconn')

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTOffWorldWeightZeroRows.hconn_of_pathJoined
#check @GSTOffWorldWeightZeroRows.hconn_of_pathConnectedSpace
#check @GSTOffWorldWeightZeroRows.hconn_of_isEmpty
#check @GSTOffWorldWeightZeroRows.offWorldDatumAugmented_weightZero_row_of_pathJoined
#check @GSTOffWorldWeightZeroRows.offWorldDatumAugmented_weightZero_row_of_pathConnectedSpace
#check @GSTOffWorldWeightZeroRows.offWorldDatumAugmented_weightZero_row_of_isEmpty
#check @GSTOffWorldWeightZeroRows.hconn_projectiveWorldAnalytification
#check @GSTOffWorldWeightZeroRows.hconn_projectiveWorld
#check @GSTOffWorldWeightZeroRows.hconn_projectiveWorld_nonempty
#check @GSTOffWorldWeightZeroRows.hconn_projectiveWorld_connected
#check @GSTOffWorldWeightZeroRows.offWorldDatumAugmented_weightZero_monogenic_projectiveWorld
#check @GSTOffWorldWeightZeroRows.offWorldDatumAugmented_weightZero_cyclic_projectiveWorld
#check @GSTOffWorldWeightZeroRows.offWorld_weightZero_seam_projectiveWorld
#check @GSTOffWorldWeightZeroRows.hconn_of_nonAmbient
#check @GSTOffWorldWeightZeroRows.hconn_of_nonAmbient_nonempty
#check @GSTOffWorldWeightZeroRows.modelWorldAugmented_weightZeroRow_projectiveWorld
#check @GSTOffWorldWeightZeroRows.modelWorldAugmented_hoff0_of_nonAmbientHconn
#check @GSTOffWorldWeightZeroRows.modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn
#check @GSTOffWorldWeightZeroRows.modelWorldAugmented_hodgeConclusion_of_nonAmbientHconn
#check @GSTOffWorldWeightZeroRows.modelWorldAugmented_stage2G_of_nonAmbientHconn

#print axioms hconn_of_pathJoined
#print axioms hconn_of_pathConnectedSpace
#print axioms hconn_of_isEmpty
#print axioms offWorldDatumAugmented_weightZero_row_of_pathJoined
#print axioms offWorldDatumAugmented_weightZero_row_of_pathConnectedSpace
#print axioms offWorldDatumAugmented_weightZero_row_of_isEmpty
#print axioms hconn_projectiveWorldAnalytification
#print axioms hconn_projectiveWorld
#print axioms hconn_projectiveWorld_nonempty
#print axioms hconn_projectiveWorld_connected
#print axioms offWorldDatumAugmented_weightZero_monogenic_projectiveWorld
#print axioms offWorldDatumAugmented_weightZero_cyclic_projectiveWorld
#print axioms offWorld_weightZero_seam_projectiveWorld
#print axioms hconn_of_nonAmbient
#print axioms hconn_of_nonAmbient_nonempty
#print axioms modelWorldAugmented_weightZeroRow_projectiveWorld
#print axioms modelWorldAugmented_hoff0_of_nonAmbientHconn
#print axioms modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn
#print axioms modelWorldAugmented_hodgeConclusion_of_nonAmbientHconn
#print axioms modelWorldAugmented_stage2G_of_nonAmbientHconn

end GSTOffWorldWeightZeroRows

end -- noncomputable section

/-
MODULE STATUS (Strike R6-D02 — the off-world weight-0 rows at the scaffold
worlds).

DELIVERED:
* §0 THE GENERIC SCAFFOLD ROWS: the :88 path lemma at the honest
  analytification (`hconn_of_pathJoined`), its `PathConnectedSpace` form
  (`hconn_of_pathConnectedSpace`), the free empty-carrier row
  (`hconn_of_isEmpty`), and the three weight-`0` ROW corollaries through the
  doors (`offWorldDatumAugmented_weightZero_row_of_pathJoined`,
  `_of_pathConnectedSpace`, `_of_isEmpty` — the empty row is the landed
  `offWorldDatumAugmented_weightZero_cyclic_of_isEmpty`, the
  `fiber_subsingleton_of_isEmpty_space` route).
* §1 THE CONSTRUCTED AMBIENT SCAFFOLD ROWS: the hconn demand at every
  ambient projective world is a THEOREM (`hconn_projectiveWorld`), all `n`
  at once, no hypothesis — the corpus's own path construction
  (`ambientJoinPath`) through the :88 engine; the nonemptiness and
  connectedness receipts (`hconn_projectiveWorld_nonempty`,
  `hconn_projectiveWorld_connected`); the MONOGENIC weight-`0` receipt
  (`offWorldDatumAugmented_weightZero_monogenic_projectiveWorld`) and the
  CYCLIC weight-`0` row (`offWorldDatumAugmented_weightZero_cyclic_
  projectiveWorld`) at every ambient scaffold; the wave-24 seam closed as a
  theorem (`offWorld_weightZero_seam_projectiveWorld`).
* §2 THE FAMILY-LEVEL RELOCATION: the full hconn slot of the amended closure
  follows from the NON-AMBIENT residue (`hconn_of_nonAmbient`), and the empty
  non-ambient off-worlds drop out internally
  (`hconn_of_nonAmbient_nonempty`).
* §3 THE TERMINAL + LANDINGS: the family's weight-`0` row at every ambient
  scaffold off-world (`modelWorldAugmented_weightZeroRow_projectiveWorld`),
  the hoff0-shaped demand from the relocated residue
  (`modelWorldAugmented_hoff0_of_nonAmbientHconn`), the terminal theorem
  (`modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn`) and both mandated
  landings — one-application re-fires of the wave-24 assembly.

RESIDUAL (named, forced): connectedness of every NONEMPTY off-world OUTSIDE
the ambient projective family — the non-ambient, nonempty slice.  The
quadric worlds' own path-joinedness (`quadricSpacePathJoined`,
`GSTQuadricPathJoined.lean:856-862`) fires at the quadric cone-quotient
analytification, not (yet) at the ambient-gate analytification the hconn row
reads (`quadricAnalytificationUnconditional_space`,
`GSTQuadricPointsGateDischarge.lean:1243-1245` — no identification between
the two topologies exists in the corpus); the multi-point finite-type
off-worlds are the `π₀ ≥ 2` NOT-CLAIMED frontier
(`GSTWeightZeroUniversalDischarge.lean:28-32`) whose correct engine is the
per-component projector supply (row D03), an AMENDMENT of the demand.

UPSTREAM CASUALTIES RE-VERIFIED AT HEAD `0b7a8ab` (P0-a/P0-b in the header):
`projectiveWorld` spelled bare without `open GSTProjectiveHodgeBigrading` in
GSTModelWorldClosure/GSTOffWorldWeightZero/GSTCorpusCorrections/
GSTQuadricOrbitLawResidue; `unitSphereType` spelled bare without
`open GSTSphereUnionComponents` in GSTOffWorldWeightZero.  This module
self-defends with both opens.  Repair order for the integration lane: the
one-line `open` repairs go in FIRST, then this module rides the same
verdict.

ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`; the
expected receipt of every `#print axioms` above is `[propext,
Classical.choice, Quot.sound]`.

DESIGNATED CI REPAIR POINTS: P1-P8 in the module header (the
instance-boundary seam, the one-delta and two-delta bridges, the
empty-quotient idiom, the classical case split, the `≠`-witness spelling, the
dite cascade, the projection-of-literal defeq at the instantiated rows).

REGISTRATION (CI-only law): land FLAT at the repo root as
`GSTOffWorldWeightZeroRows.lean`, append `"GSTOffWorldWeightZeroRows"` to the
roots of `GSTHodgeProofSpineLib` (the list carrying `"GSTCanonicalOrbitLaws"`);
the double-registration pattern adds the source-construction lib only if the
verdict lane demands it; regenerate the module inventory AFTER the lakefile
edit (the sequencing law).  T1: this module's cone carries the
`GSTTwelvePoint*`/legacy taint through `GSTModelWorldClosure` and the quadric
cone through `GSTQuadricClassScaffold` — a spine-lib ROOT, NEVER a lane-entry
import.  Verdict read: `Built GSTOffWorldWeightZeroRows` must appear in
`gst-proof-spine.log` (zero mentions = wrong lib).
-/
