/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# G4-2 — THE HCONN DISCHARGE AT THE SCAFFOLD WORLDS
## R-OFF(0)'s reduced residue: the ambient-projective slice is CONSTRUCTED

**Strike G4-2 of the GST Hodge campaign** (SWARM-G4 task 2, the M2+M3 front).
The wave-24 strike `GSTOffWorldWeightZero` reduced the model-world closure's
R-OFF(0) residue to `hconn` — connectedness-or-emptiness of the honest
analytification at every off-world
(`modelWorldAugmented_GSTHypothesis`, `GSTOffWorldWeightZero.lean:588-600`) —
and its §8 named the exact order this module executes: *"Per-world `hconn`
discharge: at any off-world with constructed path-connectedness, feed
`GSTQuadricClassScaffold.lean:88` into `modelWorldAugmented_GSTHypothesis`."*

THE EXECUTION:

* **§0 THE GENERIC SCAFFOLD ROWS** — the campaign's own path lemma
  (`GSTQuadricClassScaffold.subsingleton_zerothHomotopy_of_pathJoined`,
  `GSTQuadricClassScaffold.lean:87-92` — the :88 anchor) fires at the HONEST
  unconditional analytification of EVERY world: path-joinedness discharges the
  row (`hconn_of_pathJoined`), the `PathConnectedSpace` type-class packaging
  discharges it (`hconn_of_pathConnectedSpace`, the scaffold's own
  `mono₀_of_pathConnectedSpace` conversion shape, `:197-203`), and the EMPTY
  carrier discharges it for free (`hconn_of_isEmpty` — the component quotient
  of an empty space is empty through `ZerothHomotopy.mk_surjective`, the
  kernel-cocycle idiom of `GSTOffWorldWeightZero.lean:448-451`).
* **§1 THE CONSTRUCTED AMBIENT ROWS** — the corpus's connectedness module
  CONSTRUCTS path-joinedness at every ambient projective world, all `n` at
  once, no hypothesis (`ambientJoinPath`, `GSTProjectiveAnalyticConnectedness.
  lean:456-466`).  Through the one-delta identification
  `projectiveWorldAnalytification n = g0A_analytification_unconditional
  (projectiveWorld n)` (`GSTProjectiveHodgeBigrading.lean:319-321`) the hconn
  row at `projectiveWorld n` is a THEOREM (`hconn_projectiveWorld`), and it is
  the CONNECTED case, not the empty case: the carrier is nonempty
  (`hconn_projectiveWorld_nonempty` via `ambientComplexPoint_nonempty`,
  `GSTAmbientWeightZeroAugmentation.lean:271-274`, through
  `analytificationOfGate_nonempty`, `GSTG0GateDischargeGAGA.lean:328-333`).
  The elaboration seam (paths at the module-local honest carrier topology,
  consumed against the TopCat-carried space coercion) is the corpus's own
  kernel-green step — the `hsub` line of `mono_zero_of_pathJoined`
  (`GSTProjectiveAnalyticConnectedness.lean:507-508`), mirrored verbatim.
* **§2 THE FAMILY-LEVEL RELOCATION** — for the amended model-world family at
  fixed parameters `(M, n, m)`, every world of the form `projectiveWorld n'`
  is one dite-cascade test away from the family's own ambient carrier; at
  every such off-world the hconn demand is now DISCHARGED BY CONSTRUCTION.
  The residue relocates to the non-ambient off-worlds
  (`hconn_of_nonAmbient`), and the empty non-ambient off-worlds drop out
  internally through §0's empty row
  (`hconn_of_nonAmbient_nonempty` — the demand is now: *every NONEMPTY
  off-world outside the ambient projective family is connected*).  The
  terminal theorem and both mandated landings ship in the strongest shape
  (`modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn`,
  `modelWorldAugmented_hodgeConclusion_of_nonAmbientHconn`,
  `modelWorldAugmented_stage2G_of_nonAmbientHconn`).

THE SEAM, HONESTLY (what this strike does NOT claim):

* The QUADRIC worlds: the corpus constructs the quadric's own cone-quotient
  path-joinedness (`quadricSpacePathJoined`, `GSTQuadricPathJoined.lean:856-862`)
  at the quadric analytification whose space IS the cone-quotient
  (`quadricAnalytificationUnconditional_space`,
  `GSTQuadricPointsGateDischarge.lean:1243-1245`) — but the hconn demand is
  phrased at the AMBIENT-GATE analytification
  `g0A_analytification_unconditional (quadricWorld m')` (the honest pullback
  topology induced along the closed immersion into `ℙ^{2m'+1}`,
  `GSTG0GateDischargeGAGA.lean:278-289`).  NO identification between the two
  constructions exists in the corpus; the row at quadric off-worlds is NOT
  claimed here.  The route: a topology identification (a `Homeomorph`
  between the ambient pullback and the quadric cone-quotient) — then §0's
  `hconn_of_pathJoined` fires at `quadricWorld m'` — the G4-7 extension front.
* The DISCONNECTED off-worlds (`π₀ ≥ 2`, e.g. the parameter-mismatched
  finite-point worlds): the connectedness demand there is the corpus's own
  named NOT-CLAIMED frontier (`GSTWeightZeroUniversalDischarge.lean:28-32`);
  the correct engine is the per-component projector letter supply (G4-3 /
  G4-8), which will AMEND the demand, not satisfy it.

THE TWO UPSTREAM CASUALTIES THIS STRIKE'S BARE-NAME AUDIT FOUND (P0 — the
in-flight verdict run 50553435224 compiles the wave-23/24/25 chain for the
first time; both findings are one-line repairs, recorded for the integration
lane's casualty list):

* **(P0-a)** The landed `GSTOffWorldWeightZero.lean` (and
  `GSTModelWorldClosure.lean`, `GSTCorpusCorrections.lean`,
  `GSTQuadricOrbitLawResidue.lean`) spell `projectiveWorld` BARE without
  `open GSTProjectiveHodgeBigrading` — the only declaration lives in that
  namespace (`GSTProjectiveHodgeBigrading.lean:299-301`), every kernel-green
  consumer opens it, `open` does not propagate across imports (the W5-B
  receipt's own verdict on `unitSphereType`).  This module self-defends
  (`open GSTProjectiveHodgeBigrading` below).  Repair upstream: one `open`
  line (or full qualification).
* **(P0-b)** The landed `GSTOffWorldWeightZero.lean` spells `unitSphereType`
  BARE (its `ω` binders, e.g. `:295`) without
  `open GSTSphereUnionComponents` — the exact W5-B casualty family
  (`abbrev unitSphereType`, `GSTSphereUnionComponents.lean:161`), missed by
  the W5-B sweep because the module sits OUTSIDE
  `GSTCorpusCorrections`' import cone (it is a leaf root).  This module
  self-defends (`open GSTSphereUnionComponents` below).  Repair upstream: one
  `open` line.

DESIGNATED CI REPAIR POINTS (no local build, by campaign law — the
elaborator's verdict is recorded here for the push protocol):

* (P1) §1's `hconn_projectiveWorldAnalytification` — the instance-boundary
  seam: `ambientJoinPath n` is elaborated at the connectedness module's LOCAL
  carrier topology instance (`ambientCarrierTopology n`,
  `GSTProjectiveAnalyticConnectedness.lean:391-393`), consumed against the
  TopCat-carried instance of `↥((projectiveWorldAnalytification n).space)`.
  The corpus's kernel-green precedent is the `hsub` line of
  `mono_zero_of_pathJoined` (`:507-508`) — identical signature, identical
  terms.  Fallback: bind `hpath : ∀ x y : ComplexPoint (projectiveWorld n),
  Path x y := GSTProjectiveAnalyticConnectedness.ambientJoinPath n` first,
  then apply the scaffold lemma.
* (P2) §1's `hconn_projectiveWorld` — the one-delta bridge
  `projectiveWorldAnalytification n = g0A_analytification_unconditional
  (projectiveWorld n)`.  Fallback: `show` the goal at the
  `projectiveWorldAnalytification` spelling and apply
  `hconn_projectiveWorldAnalytification n`, or respell through
  `hconn_of_pathJoined (projectiveWorld n)
  (GSTProjectiveAnalyticConnectedness.ambientJoinPath n)`.
* (P3) §1's `hconn_projectiveWorld_nonempty` — the two-delta bridge
  `g0A_analytification_unconditional V = g0A_analytification_of_projectivePointsGate
  theProjectivePointsGate V = analytificationOfGate theProjectivePointsGate V`
  (`GSTProjectivePointsGate.lean:1940-1943`,
  `GSTG0GateDischargeGAGA.lean:341-344`).  Fallback: rewrite through
  `g0A_unconditional_eq_gagaProduct` (`GSTProjectivePointsGate.lean:1948-1952`,
  the field receipt) first.
* (P4) §0's `hconn_of_isEmpty` — the `ZerothHomotopy.mk_surjective` /
  `isEmptyElim` idiom (`GSTOffWorldWeightZero.lean:448-451`; corpus pins
  `GSTComponentCohomologyZero.lean:426,465`).  If the anonymous `IsEmpty`
  constructor stalls, spell `haveI hz : IsEmpty (ZerothHomotopy …) :=
  ⟨fun z => isEmptyElim z⟩` (the empty quotient needs no surjectivity
  argument when `isEmptyElim` is applied at the quotient directly).
* (P5) §2's case split `by_cases hamb : ∃ n' : ℕ, V = projectiveWorld n'` —
  classical decidability (the `open scoped Classical` discipline, the landed
  module's own `by_cases hne : Nonempty …` at `:499`).  If the `obtain
  ⟨n', rfl⟩` substitution stalls (V under a binder in `hconn'`'s type), use
  `rcases hamb with ⟨n', rfl⟩` or `cases hamb` — same elimination.
* (P6) §2's `fun n' hV => hamb ⟨n', hV⟩` — the `≠`-unfolding at the
  anonymous exists-witness.  Fallback: `fun n' hV => hamb ⟨n', hV⟩` respelled
  as `fun n' hV => by exact hamb ⟨n', hV⟩` (the `≠` is `= → False` by
  definition; no `Ne` lemma consumed).
* (P7) §0's `hconn_of_pathConnectedSpace` — `PathConnectedSpace.somePath` at
  the coerced space, mirroring the scaffold's kernel-green conversion
  (`GSTQuadricClassScaffold.lean:203`); the instance is synthesized from the
  theorem binder.  If the implicit `TopologicalSpace` argument diverges,
  respell through `hconn_of_pathJoined V PathConnectedSpace.somePath`.

ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`; the
expected receipt of every `#print axioms` below is the campaign's standard
three-entry set `[propext, Classical.choice, Quot.sound]` (the paths are
`Classical.choose`-backed data — the connectedness module's own receipt
discipline).  REGISTRATION (CI-only law): land FLAT at the repo root as a
`GSTHodgeProofSpineLib` ROOT (the double-registration pattern), inventory
regenerated AFTER the lakefile edit.  This module imports
`GSTOffWorldWeightZero` (whose cone carries the `GSTTwelvePoint*`/legacy
taint through `GSTModelWorldClosure`) and the quadric scaffold cone — legal
ONLY as a spine-lib ROOT; NEVER add `import GSTOffWorldHconn` to an
ACTIVE/DIAGNOSTICS lane entry (REGISTRATION-RECIPE T1).
-/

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

namespace GSTOffWorldHconn

/-! ## §0 THE GENERIC SCAFFOLD ROWS (the :88 path lemma at the honest analytification) -/

/-- **THE PATH-JOINEDNESS ROW.**  At ANY world, path-joinedness of the honest
unconditional analytification's space discharges the hconn row: the
path-component quotient of a path-joined space is a subsingleton.  This is
the campaign's own gate-B engine (`subsingleton_zerothHomotopy_of_pathJoined`,
`GSTQuadricClassScaffold.lean:87-92` — the :88 anchor) applied at the honest
analytification `g0A_analytification_unconditional V` — the exact
elaboration shape of the scaffold's kernel-checked `mono_of_pathJoined`
consumption (`:108-114`), at `A := g0A_analytification_unconditional V`.
R-OFF(0)'s reduced residue dies by exactly this row wherever
path-connectedness is constructed (SWARM-G4's named feeding order). -/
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

/-! ## §1 THE CONSTRUCTED AMBIENT PROJECTIVE ROWS
(the corpus's connectedness worlds: path-joinedness CONSTRUCTED, all `n`) -/

/-- **THE AMBIENT ROW AT THE CORPUS SPELLING.**  The component quotient of
the ambient projective world's honest analytification is a subsingleton:
the connectedness module CONSTRUCTS path-joinedness at every ambient world
(`ambientJoinPath n`, `GSTProjectiveAnalyticConnectedness.lean:456-466`),
and the :88 engine turns it into the row.  This is the corpus's own
kernel-green seam — the `hsub` line of `mono_zero_of_pathJoined`
(`GSTProjectiveAnalyticConnectedness.lean:507-508`) — with the scaffold
lemma named (the :88 original, not the local mirror). -/
theorem hconn_projectiveWorldAnalytification (n : ℕ) :
    Subsingleton (ZerothHomotopy ↥(projectiveWorldAnalytification n).space) :=
  GSTQuadricClassScaffold.subsingleton_zerothHomotopy_of_pathJoined
    (GSTProjectiveAnalyticConnectedness.ambientJoinPath n)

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
(`ambientComplexPoint_nonempty`, `GSTAmbientWeightZeroAugmentation.lean:
271-274`), and the assembled analytification is nonempty exactly then
(`analytificationOfGate_nonempty`, `GSTG0GateDischargeGAGA.lean:328-333`,
reached through the two-delta `g0A_analytification_unconditional =
analytificationOfGate theProjectivePointsGate` bridge). -/
theorem hconn_projectiveWorld_nonempty (n : ℕ) :
    Nonempty ↥(g0A_analytification_unconditional (projectiveWorld n)).space :=
  GSTG0GateDischargeGAGA.analytificationOfGate_nonempty
    theProjectivePointsGate (projectiveWorld n)
    (GSTAmbientWeightZeroAugmentation.ambientComplexPoint_nonempty n)

/-- **THE CONNECTEDNESS RECEIPT AT THE AMBIENT WORLDS.**  Both halves of the
honest row in one statement: the ambient analytification is nonempty AND its
component quotient is a subsingleton — the row is genuine connectedness, all
`n` at once, constructed. -/
theorem hconn_projectiveWorld_connected (n : ℕ) :
    Nonempty ↥(g0A_analytification_unconditional (projectiveWorld n)).space ∧
      Subsingleton (ZerothHomotopy
        ↥(g0A_analytification_unconditional (projectiveWorld n)).space) :=
  ⟨hconn_projectiveWorld_nonempty n, hconn_projectiveWorld n⟩

/-! ## §2 THE FAMILY-LEVEL RELOCATION (the ambient slice of R-OFF(0) is DEAD) -/

/-- **THE HCONN RELOCATION, SUBSINGLETON FORM.**  The full hconn demand of the
amended closure follows from its NON-AMBIENT residue: at every off-world the
row is either CONSTRUCTED (the world is `projectiveWorld n'` for some `n'` —
§1, no hypothesis) or carried by the residue (the world is no ambient
projective space).  The off-world connectedness demand has shrunk from "all
off-worlds" to "the non-ambient off-worlds". -/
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
honest statement of R-OFF(0)'s surviving residue after this strike. -/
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

/-- **THE TERMINAL THEOREM, AMBIENT SLICE DISCHARGED.**  `GSTHypothesis` at
the amended model-world family from R-QUADRIC (`hQ`, exactly as landed) and
the RELOCATED off-world residue: connectedness of every NONEMPTY off-world
outside the ambient projective family.  Every ambient-projective off-world
is closed by §1's construction; every empty off-world by §0's empty row; the
wave-24 `hconn` slot is satisfied by
`hconn_of_nonAmbient_nonempty`. -/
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

/-- **THE FIRST MANDATED LANDING, AMBIENT SLICE DISCHARGED** — `HodgeConclusion`
at the amended family: both conjecture forms at every world, one `closeFamily`
application through the relocated residue. -/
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

/-- **THE SECOND MANDATED LANDING, AMBIENT SLICE DISCHARGED** — the Stage-2G
bigraded Betti-Hodge statement at the amended family, one `stage2G_of_GST`
application through the relocated residue. -/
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
      GSTGeometricRealizationStage2G.BigradedBettiHodgeStatement V
        (modelWorldFamilyAugmented M ω n κ m Q V) :=
  GSTHodgeProofSpine.stage2G_of_GST _
    (modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn M ω n κ m Q hQ hconn')

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTOffWorldHconn.hconn_of_pathJoined
#check @GSTOffWorldHconn.hconn_of_pathConnectedSpace
#check @GSTOffWorldHconn.hconn_of_isEmpty
#check @GSTOffWorldHconn.hconn_projectiveWorldAnalytification
#check @GSTOffWorldHconn.hconn_projectiveWorld
#check @GSTOffWorldHconn.hconn_projectiveWorld_nonempty
#check @GSTOffWorldHconn.hconn_projectiveWorld_connected
#check @GSTOffWorldHconn.hconn_of_nonAmbient
#check @GSTOffWorldHconn.hconn_of_nonAmbient_nonempty
#check @GSTOffWorldHconn.modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn
#check @GSTOffWorldHconn.modelWorldAugmented_hodgeConclusion_of_nonAmbientHconn
#check @GSTOffWorldHconn.modelWorldAugmented_stage2G_of_nonAmbientHconn

#print axioms hconn_of_pathJoined
#print axioms hconn_of_pathConnectedSpace
#print axioms hconn_of_isEmpty
#print axioms hconn_projectiveWorldAnalytification
#print axioms hconn_projectiveWorld
#print axioms hconn_projectiveWorld_nonempty
#print axioms hconn_projectiveWorld_connected
#print axioms hconn_of_nonAmbient
#print axioms hconn_of_nonAmbient_nonempty
#print axioms modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn
#print axioms modelWorldAugmented_hodgeConclusion_of_nonAmbientHconn
#print axioms modelWorldAugmented_stage2G_of_nonAmbientHconn

end GSTOffWorldHconn

end -- noncomputable section

/-
MODULE STATUS (Strike G4-2 — the hconn discharge at the scaffold worlds).

DELIVERED:
* §0 the generic scaffold rows: the :88 path lemma AT THE HONEST ANALYTIFICATION
  (`hconn_of_pathJoined`), its `PathConnectedSpace` type-class form
  (`hconn_of_pathConnectedSpace`), and the free empty-carrier row
  (`hconn_of_isEmpty`) — the three doors through which ANY future
  connectedness construction at ANY off-world feeds the amended closure.
* §1 the CONSTRUCTED ambient rows: the hconn demand at every ambient projective
  world is a theorem (`hconn_projectiveWorld`), all `n` at once, no hypothesis —
  the corpus's own path construction (`ambientJoinPath`) through the :88 engine;
  the nonemptiness and connectedness receipts
  (`hconn_projectiveWorld_nonempty`, `hconn_projectiveWorld_connected`).
* §2 the family-level relocation: the full hconn slot of the amended closure is
  derivable from the NON-AMBIENT residue (`hconn_of_nonAmbient`), and the empty
  non-ambient off-worlds drop out internally (`hconn_of_nonAmbient_nonempty`);
  the terminal theorem and both mandated landings ship in the strongest shape
  (`modelWorldAugmented_GSTHypothesis_of_nonAmbientHconn` and its two landings).

RESIDUAL (named, forced, honest): connectedness of every NONEMPTY off-world
OUTSIDE the ambient projective family — the non-ambient, nonempty slice.  The
quadric worlds' own path-joinedness (`GSTQuadricPathJoined.lean:856`) fires at
the quadric cone-quotient analytification, not (yet) at the ambient-gate
analytification the hconn row reads (no identification exists in the corpus);
the multi-point finite-type off-worlds are the `π₀ ≥ 2` NOT-CLAIMED frontier
(`GSTWeightZeroUniversalDischarge.lean:28-32`) whose correct engine is the
per-component projector supply (G4-3/G4-8), an AMENDMENT of the demand, not a
satisfaction of it.

UPSTREAM CASUALTIES FOUND (P0-a/P0-b in the header): the bare-name audit of
this strike found two one-line repair debts in the landed wave-23/24/25 chain
(`projectiveWorld` without `open GSTProjectiveHodgeBigrading` in
GSTOffWorldWeightZero/GSTModelWorldClosure/GSTCorpusCorrections/GSTQuadricOrbitLawResidue;
`unitSphereType` without `open GSTSphereUnionComponents` in
GSTOffWorldWeightZero).  This module self-defends with both opens.

ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`; the expected
axiom set of every `#print axioms` receipt is `[propext, Classical.choice,
Quot.sound]`.

DESIGNATED CI REPAIR POINTS: P1-P7 in the module header (the instance-boundary
seam, the two delta bridges, the empty-quotient idiom, the classical case
split, the `≠`-witness spelling, the `somePath` conversion).

REGISTRATION: land FLAT at the repo root, append `"GSTOffWorldHconn"` to the
roots of `GSTHodgeProofSpineLib` (the list carrying `"GSTCanonicalOrbitLaws"`)
— the double-registration pattern adds the source-construction lib only if the
verdict lane demands it; regenerate the module inventory AFTER the lakefile
edit (the sequencing law).  T1: this module's cone carries the
`GSTTwelvePoint*`/legacy taint through `GSTModelWorldClosure` and the quadric
cone through `GSTQuadricClassScaffold` — a spine-lib ROOT, NEVER a lane entry
import.  Verdict read: `Built GSTOffWorldHconn` must appear in
`gst-proof-spine.log`.
-/
