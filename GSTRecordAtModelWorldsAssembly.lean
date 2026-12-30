import Mathlib
import GSTCanonicalGenuineFamily
import GSTCanonicalOrbitLaws
import GSTG0DArbitraryWorld
import GSTG0GateDischargeGAGA
import GSTG0IdentificationSeam
import GSTG0BFinitePoint
import GSTG0BFiniteLine
import GSTG0BTwelvePoint
import GSTModelWorldClosure
import GSTFinitePointCapacityAssembly
import GSTFinitePointWorldCarrier
import GSTFinitePointHodgeData
import GSTFiniteLineOverBase
import GSTFiniteLineHonestHodgeData
import GSTFiniteLinePointsGateDischarge
import GSTTwelvePointWorldCarrier
import GSTTwelvePointHodgeData
import GSTUniversalGenuineClosure
import GSTHodgeProofSpine

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# R6-C05 — THE G0 RECORD ASSEMBLY AT THE MODEL WORLDS, COMPLETED:
# `toClassicalG0Inputs` AT THE THREE WORLDS, THE CANONICAL FAMILY TERM THERE

**Strike R6-C05 of the wave-26 M1 swarm** (TODO-MASTER, M1 row, task C05).
This module COMPLETES the held substrate `GSTRecordAtModelWorlds` (G2-3, the
five-world record assembly, NOTES-less drop in `strike-drops/`): the substrate
assembled the V-INDEXED record at the five model worlds through its gate
battery; the completion here executes the C05 kill — **the canonical family's
G0 record at the THREE model worlds** (finite-point, finite-line,
twelve-point), `toClassicalG0Inputs` instantiated there, the canonical family
term AT those worlds — **consuming the C02/C03/C04 gate rows** (the G0-B
filtration fields at the three worlds; substrate drops `GSTG0BFinitePoint`,
`GSTG0BFiniteLine`, `GSTG0BTwelvePoint`).

## The design finding — the DISJOINT REFINEMENT of the landed arbitrary record

The substrate's design finding is exact: the A-indexed constructor
`GSTG0DArbitraryWorld.toClassicalG0Inputs` (landed, `GSTG0DArbitraryWorld.
lean:346-350`) assembles at `analytificationOfGate D.gate V` — at the three
model worlds a DIFFERENT TERM than the constructed analytifications
(`finitePointAnalytification`, `finiteLineAnalytificationUnconditional`,
`twelvePointAnalytification`), and the equality is the FL-ANALYT topology seam
the corpus has not built.  This module resolves the seam by REFINEMENT, not
identification: the record below is the V-INDEXED twin of `toClassicalG0Inputs`
(`ClassicalG0Inputs`, `GSTCanonicalGenuineFamily.lean:189-284` — the record type
BOTH constructors feed) whose family is

* AT the three worlds: the CONSTRUCTED datums (`finitePointHodgeData (M+1)`,
  `finiteLineHodgeDataHonest M … ω`, `twelvePointHodgeData`) — the canonical
  family term at those worlds IS the constructed datum, by the dispatch
  (`canonicalFamily_at_point/line/twelve`);
* OFF the three worlds: the LANDED W3-C record's own datum
  `arbitraryDatum D V (analytificationOfGate D.gate V)` — definitionally the
  same term `toClassicalG0Inputs D T1 G L T5` generates at every world, so the
  model-world record and the landed arbitrary record are the SAME FAMILY off
  the three worlds (`canonicalFamily_eq_toClassicalG0Inputs_off`, `rfl` — the
  A-indexed seam KNOTTED at the off-worlds with zero topology input).

The W3-C spine laws 2/3 are consumed FROZEN AS EXACT GATES, twice over: the
off-world spine is the landed `theArbitrarySpine D T1 G L T5` under the four
W3-C law-gates (`ArbitraryAlgebraicIsHodge`, `ArbitraryGysinData`,
`ArbitraryLefschetzData`, `ArbitraryLefschetzHodge`); the three world spines
are the substrate's `ModelWorldsRecordGates` fields (the spine record's own
`pushforward_naturality` / `principalCutPair` — laws 2/3 exact), each
instantiable by the four-law manufacture `spineOfLawGates` (the W3-C
`theArbitrarySpine` / substrate `spineOfLawGates` twin, restated here so this
module stands on the landed corpus alone).

## The C02/C03/C04 consumption ledger (the gate rows, by name)

| World | Row consumed (drop, line) | The record's face |
|---|---|---|
| finite-point | `finitePoint_hbig_unconditional` (`GSTG0BFinitePoint.lean:568-580`) — hbig a THEOREM from `hA` alone | `record_hbig_point` (unconditional; the record's B-field is the honest datum's bigrading Along) + `record_point_bigrading_eq_C02_field` (the record's B-field IS the C02 field term) |
| finite-line | the FL gate rows FL-PURITY / FL-H2 / FL-VANISH, V-indexed composite `finiteLine_hbig_of_gates` (`GSTG0IdentificationSeam.lean:405-419`, the landed carrier of the C03 gates; the C03 field `finiteLineG0BField`, `GSTG0BFiniteLine.lean:136-142`) | `record_hbig_line_of_FLgates` (under the three FL gates) + `record_line_bigrading_eq_C03_field` (the record's B-field IS the C03 field term) + `canonicalFamily_line_orbitLaw_of_FLgates` (the C03 payoff route to the line-world orbit law, through `canonical_finiteLine_orbitLaw_of_gates`, `GSTG0IdentificationSeam.lean:429-443`) |
| twelve-point | `twelvePoint_hbig` (`GSTG0BTwelvePoint.lean:405-413`) — hbig a THEOREM from `hA` alone; `canonical_twelvePoint_orbitLaw_of_g0B` (`:463-475`) — the C04 payoff | `record_hbig_twelve` (unconditional) + `record_twelve_bigrading_eq_C04_field` (the record's B-field IS the C04 field term) + `canonicalFamily_twelve_orbitLaw_of_pins` (the C04 payoff row at the record's own twelve degree pins) |

The twelve degree pins and the FL-C0/FL-C1 `hcl` row ride the corpus's own
instantiation seam: every canonical packaging row in the repo
(`canonical_finitePoint_orbitLaw`, `GSTFinitePointCapacityAssembly.lean:855`;
`canonical_twelvePoint_orbitLaw_at_honestAnalytification`,
`GSTCanonicalOrbitLaws.lean:254-266`) takes the Along-form field
identifications as gates, because the Along cast does not melt at a
non-definitional analytification identification — the same verdict here.  The
UNCONDITIONAL law rows below (§6) take the substrate's `castDatum_orbitLaw`
route instead and close with zero gates.

## The unconditional law rows (§6, the substrate's route at three arms)

The canonical family's single-fold orbit law at each of the three worlds,
UNCONDITIONALLY, through the overlap cascade: the landed world laws
(`finitePoint_orbitLaw_via_capacity`, `modelLine_orbitLaw`, `modelTwelve_
orbitLaw`) transported by `castDatum_orbitLaw` — if two arm worlds ever
coincided, the earlier world's landed law transports along the case equality
and the row still closes (the W3-D design, made explicit per arm).

## HONESTY LEDGER

* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.
* The record's fields at the three worlds are the CONSTRUCTED datums (the
  substrate's `dite` dispatch discipline, kernel-green in
  `GSTModelWorldClosure.lean:448-523`); off the three worlds they are the
  landed W3-C record's own terms, definitionally.
* No surjectivity or algebraicity statement occurs anywhere; the FL gates and
  the twelve pins are named in their exact C03/C04 shapes, never assumed away.
* Expected axiom set of every receipt: `[propext, Classical.choice,
  Quot.sound]`.
-/

set_option maxHeartbeats 2100000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgePrincipalCutSuccessorOperator
open GSTFinitePointWorldCarrier
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTFiniteLineOverBase
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTCanonicalGenuineFamily
open GSTCanonicalOrbitLaws
open GSTHodgeProofSpine
open GSTModelWorldClosure
open GSTG0DArbitraryWorld
open GSTG0GateDischargeGAGA
open GSTG0IdentificationSeam
open GSTG0BFinitePoint
open GSTG0BFiniteLine
open GSTG0BTwelvePoint
open GSTUniversalGenuineClosure

open GSTClassicalHodgePrimitivePushforwardNaturality GSTClassicalHodgeCrossWeightNativePropagation GSTFinitePointAnalytification GSTTwelvePointAnalytification
namespace GSTRecordAtModelWorldsAssembly

/-! ## §0 The spine transport engine and the four-law manufacture
(the substrate `GSTRecordAtModelWorlds` §1-§2 twins, restated so this module
stands on the landed corpus alone) -/

/-- **SPINE TRANSPORT ALONG A WORLD EQUALITY.**  A spine at `B`'s datum becomes
a spine at `A`'s cast datum — the dependent `Eq.rec` cast of the corpus
(`castDatum`/`castDatum_orbitLaw`, `GSTModelWorldClosure.lean:236-254`). -/
noncomputable def castSpine {A B : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData B} (h : A = B)
    (S : GeometricCycleClassSpine B D) :
    GeometricCycleClassSpine A (castDatum h D) :=
  Eq.rec (motive := fun x (h' : B = x) =>
      GeometricCycleClassSpine x
        (Eq.rec (motive := fun y (_ : B = y) => HodgeBigradedBettiData y) D h'))
    S h.symm

/-- Transport along the reflexivity equality is the identity. -/
theorem castSpine_rfl {B : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData B} (S : GeometricCycleClassSpine B D) :
    castSpine rfl S = S :=
  rfl

/-- **SPINE TRANSPORT ALONG A DATUM EQUALITY** — `Eq.rec` with the spine
motive, spelled explicitly (no `▸` motive guessing). -/
noncomputable def castSpineEq {V : SmoothProjectiveComplexScheme}
    {D D' : HodgeBigradedBettiData V} (e : D = D')
    (S : GeometricCycleClassSpine V D) :
    GeometricCycleClassSpine V D' :=
  Eq.rec (motive := fun X (_ : D = X) => GeometricCycleClassSpine V X) S e

/-- **THE SPINE FROM THE FOUR LAW-GATES** (the single-world twin of W3-C's
`theArbitrarySpine`, `GSTG0DArbitraryWorld.lean:303-315`; the substrate's
`spineOfLawGates`): law 1 (the type law), law 2 (the Gysin square, exact gate
data), law 3 (the graded pair, exact gate data) with its native identification
(law 4), and law 5.  Feed the four gates, receive the spine field of the
record at that world. -/
noncomputable def spineOfLawGates {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V}
    (t1 : ∀ (p : Nat) (Z : codimensionCycles V.X p),
      H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (g : ∀ (p : Nat) (f : V.X ⟶ V.X), GeometricPushforwardNaturality V H p f)
    (l : ∀ (p : Nat), GradedCycleClassOperatorPair V H p (p + 1))
    (ln : ∀ (p : Nat), (l p).cycleOperator = successorNativeOperator V p)
    (t5 : ∀ (p : Nat) (alpha : RationalSingularCohomology H.analytification (2 * p)),
      alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
        (l p).cohomologyOperator alpha ∈
          rationalHodgeSubspace (H.hodgeBigrading (p + 1))) :
    GeometricCycleClassSpine V H where
  algebraic_is_hodge := t1
  pushforward_naturality := g
  principalCutPair := l
  principalCutPair_native := ln
  principalCut_hodge := t5

/-! ## §1 The three-world gate battery -/

/-- **THE MODEL-WORLDS RECORD GATES.**  The record's spine field demanded
exactly at the three constructed worlds — the substrate's `ModelWorldRecordGates`
discipline, three arms: the spine laws 2/3 are FROZEN AS EXACT GATES inside
each spine record.  Every gate is instantiable by `spineOfLawGates` (§0) from
the four laws; the off-world spine needs NO gate here — it is the landed W3-C
assembly under the four arbitrary law-gates (§3). -/
structure ModelWorldsRecordGates (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) where
  /-- The spine at the finite-point world's constructed datum. -/
  pointSpine :
    GeometricCycleClassSpine (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1))
  /-- The spine at the finite-line world's honest datum. -/
  lineSpine :
    GeometricCycleClassSpine (finiteLineWorld M)
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
  /-- The spine at the twelve-point world's constructed datum. -/
  twelveSpine : GeometricCycleClassSpine twelvePointWorld twelvePointHodgeData

/-! ## §2 The three-world family — the constructed datums, the landed
arbitrary datum off them -/

/- **THE MODEL-WORLDS G0 FAMILY.**  The three-arm `dite` dispatch (the
substrate's `modelRecordFamily` discipline, `GSTModelWorldClosure.lean:276-295`
kernel-green): arms one through three carry the CONSTRUCTED datums,
transported along the case equalities by `castDatum`; the off-arm carries the
LANDED W3-C datum `arbitraryDatum D V (analytificationOfGate D.gate V)` — the
term `toClassicalG0Inputs D T1 G L T5` generates at every world, so the
refinement is disjoint: constructed at the three worlds, arbitrary-V landed
everywhere else. -/
open scoped Classical in
noncomputable def modelWorldsG0Family (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs) :
    HodgeDataFamily :=
  fun V =>
    if h₁ : V = finitePointWorld (M + 1) then
      castDatum h₁ (finitePointHodgeData (M + 1))
    else if h₂ : V = finiteLineWorld M then
      castDatum h₂ (finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
    else if h₃ : V = twelvePointWorld then
      castDatum h₃ twelvePointHodgeData
    else
      arbitraryDatum D V (analytificationOfGate D.gate V)

/-- The family's first-arm reduction (the W3-D `hval` discipline,
`GSTModelWorldClosure.lean:448-451`). -/
private theorem modelWorldsG0Family_eq_point (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (V : SmoothProjectiveComplexScheme) (h₁ : V = finitePointWorld (M + 1)) :
    castDatum h₁ (finitePointHodgeData (M + 1)) = modelWorldsG0Family M ω D V := by
  simp only [modelWorldsG0Family, dif_pos h₁]

private theorem modelWorldsG0Family_eq_line (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (V : SmoothProjectiveComplexScheme) (h₁ : V ≠ finitePointWorld (M + 1))
    (h₂ : V = finiteLineWorld M) :
    castDatum h₂ (finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      = modelWorldsG0Family M ω D V := by
  simp only [modelWorldsG0Family, dif_neg h₁, dif_pos h₂]

private theorem modelWorldsG0Family_eq_twelve (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V = twelvePointWorld) :
    castDatum h₃ twelvePointHodgeData = modelWorldsG0Family M ω D V := by
  simp only [modelWorldsG0Family, dif_neg h₁, dif_neg h₂, dif_pos h₃]

private theorem modelWorldsG0Family_eq_off (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) :
    arbitraryDatum D V (analytificationOfGate D.gate V)
      = modelWorldsG0Family M ω D V := by
  simp only [modelWorldsG0Family, dif_neg h₁, dif_neg h₂, dif_neg h₃]

/-! ## §3 The spine dispatch — the three gates in, the W3-C spine off -/

/- **THE RECORD'S SPINE FIELD, DISPATCHED.**  At each support world the gate
transports along the case equality (`castSpine`) and then along the family
reduction (`castSpineEq`); at every other world the LANDED W3-C spine
`theArbitrarySpine D T1 G L T5` fires at the GAGA analytification — the
off-world G0-D row is the landed arbitrary-`V` assembly, laws 2/3 frozen as
exact gates, zero new input. -/
open scoped Classical in
noncomputable def modelWorldsG0Spine (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω) :
    ∀ V : SmoothProjectiveComplexScheme,
      GeometricCycleClassSpine V (modelWorldsG0Family M ω D V) :=
  fun V =>
    if h₁ : V = finitePointWorld (M + 1) then
      castSpineEq (modelWorldsG0Family_eq_point M ω D V h₁)
        (castSpine h₁ gates.pointSpine)
    else if h₂ : V = finiteLineWorld M then
      castSpineEq (modelWorldsG0Family_eq_line M ω D V h₁ h₂)
        (castSpine h₂ gates.lineSpine)
    else if h₃ : V = twelvePointWorld then
      castSpineEq (modelWorldsG0Family_eq_twelve M ω D V h₁ h₂ h₃)
        (castSpine h₃ gates.twelveSpine)
    else
      castSpineEq (modelWorldsG0Family_eq_off M ω D V h₁ h₂ h₃)
        (theArbitrarySpine D T1 G L T5 V (analytificationOfGate D.gate V))

/-! ## §4 THE ASSEMBLY — the record, the field receipts, the canonical family
term at the three worlds, the W3-C knots -/

/-- **THE G0 INPUT RECORD AT THE MODEL WORLDS, ASSEMBLED** — `toClassicalG0Inputs`
at the three worlds: a full `ClassicalG0Inputs`
(`GSTCanonicalGenuineFamily.lean:189-284`) whose three V-indexed fields are the
projections of the dispatched family (so the canonical family of this record
IS the family, by structure eta — receipt below) and whose spine field is the
§3 dispatch: CONSTRUCTED at the three model worlds, the LANDED W3-C record's
own terms everywhere else.  Given the W3-C law-gates and the three world
spines, every field is a TERM. -/
noncomputable def toClassicalG0InputsAtModelWorlds (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω) :
    ClassicalG0Inputs where
  analytification := fun V => (modelWorldsG0Family M ω D V).analytification
  hodgeBigrading := fun V p => (modelWorldsG0Family M ω D V).hodgeBigrading p
  cycleClass := fun V p => (modelWorldsG0Family M ω D V).cycleClass p
  spine := modelWorldsG0Spine M ω D T1 G L T5 gates

/-- **THE DEFINITIONAL FAMILY RECEIPT.**  The canonical family of the assembled
record IS the record's own dispatched family at every world — structure eta
plus function eta (the wave-6 receipt discipline,
`GSTCanonicalGenuineFamily.lean:296-313`). -/
theorem toClassicalG0InputsAtModelWorlds_family (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme) :
    canonicalGenuineFamilyOf (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates) V
      = modelWorldsG0Family M ω D V :=
  rfl

/-- Field receipt: the record's analytification field at `V` IS the family's
(definitional). -/
theorem toClassicalG0InputsAtModelWorlds_analytification (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).analytification V
      = (modelWorldsG0Family M ω D V).analytification :=
  rfl

/-- Field receipt: the record's bigrading field at `(V, p)` IS the family's
(definitional). -/
theorem toClassicalG0InputsAtModelWorlds_hodgeBigrading (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).hodgeBigrading V p
      = (modelWorldsG0Family M ω D V).hodgeBigrading p :=
  rfl

/-- Field receipt: the record's cycle-class field at `(V, p)` IS the family's
(definitional; the W3-C `toClassicalG0Inputs_cycleClass` twin,
`GSTG0DArbitraryWorld.lean:366-372`). -/
theorem toClassicalG0InputsAtModelWorlds_cycleClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).cycleClass V p
      = (modelWorldsG0Family M ω D V).cycleClass p :=
  rfl

/-- Field receipt: the record's spine field at `V` IS the §3 dispatch
(definitional). -/
theorem toClassicalG0InputsAtModelWorlds_spine (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).spine V
      = modelWorldsG0Spine M ω D T1 G L T5 gates V :=
  rfl

/-- **THE hA RECEIPT AT THE FINITE-POINT WORLD** — the record's analytification
field at the point world IS the constructed one, unconditionally (first arm,
`dif_pos rfl`; the datum's own `rfl` receipt
`finitePointHodgeData_analytification_eq`, `GSTFinitePointHodgeData.lean:436`).
The `hA` input of the C02 row. -/
theorem record_analytification_point (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).analytification
        (finitePointWorld (M + 1))
      = finitePointAnalytification (M + 1) := by
  rw [toClassicalG0InputsAtModelWorlds_analytification M ω D T1 G L T5 gates
    (finitePointWorld (M + 1))]
  rw [← modelWorldsG0Family_eq_point M ω D (finitePointWorld (M + 1)) rfl,
    castDatum_rfl]
  exact finitePointHodgeData_analytification_eq (M + 1)

/-- **THE hA RECEIPT AT THE FINITE-LINE WORLD** — under the first
disjointness input (the substrate's named seam).  The `hA` input of the C03
gate rows. -/
theorem record_analytification_line (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : finiteLineWorld M ≠ finitePointWorld (M + 1)) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).analytification
        (finiteLineWorld M)
      = finiteLineAnalytificationUnconditional M := by
  rw [toClassicalG0InputsAtModelWorlds_analytification M ω D T1 G L T5 gates
    (finiteLineWorld M)]
  rw [← modelWorldsG0Family_eq_line M ω D (finiteLineWorld M) h₁ rfl,
    castDatum_rfl]
  exact finiteLineHodgeDataHonest_analytification M
    (finiteLineAnalytificationUnconditional M)
    (finiteLineAnalytificationUnconditional_space M) ω

/-- **THE hA RECEIPT AT THE TWELVE-POINT WORLD** — under the first two
disjointness inputs.  The `hA` input of the C04 rows. -/
theorem record_analytification_twelve (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : twelvePointWorld ≠ finitePointWorld (M + 1))
    (h₂ : twelvePointWorld ≠ finiteLineWorld M) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).analytification
        twelvePointWorld
      = twelvePointAnalytification := by
  rw [toClassicalG0InputsAtModelWorlds_analytification M ω D T1 G L T5 gates
    twelvePointWorld]
  rw [← modelWorldsG0Family_eq_twelve M ω D twelvePointWorld h₁ h₂ rfl,
    castDatum_rfl]
  exact twelvePointHodgeData_analytification_eq

/-- **THE hA RECEIPT OFF THE THREE WORLDS** — the record's analytification field
IS the GAGA product (`analytificationOfGate`, the W3-C record's own field),
under the three disjointness inputs. -/
theorem record_analytification_off (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).analytification V
      = analytificationOfGate D.gate V := by
  rw [toClassicalG0InputsAtModelWorlds_analytification M ω D T1 G L T5 gates V]
  rw [← modelWorldsG0Family_eq_off M ω D V h₁ h₂ h₃]


/-- **THE CANONICAL FAMILY AT THE FINITE-POINT WORLD IS THE CONSTRUCTED
DATUM, UNCONDITIONALLY** (the first dispatch arm fires by `dif_pos rfl` — no
disjointness input at the first arm; the transport along the reflexivity
equality is the identity). -/
theorem canonicalFamily_at_point (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω) :
    canonicalGenuineFamilyOf (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
        (finitePointWorld (M + 1))
      = finitePointHodgeData (M + 1) := by
  rw [toClassicalG0InputsAtModelWorlds_family M ω D T1 G L T5 gates
    (finitePointWorld (M + 1))]
  rw [← modelWorldsG0Family_eq_point M ω D (finitePointWorld (M + 1)) rfl]
  exact castDatum_rfl (finitePointHodgeData (M + 1))

/-- **THE CANONICAL FAMILY AT THE FINITE-LINE WORLD IS THE CONSTRUCTED
DATUM** (the second arm) — under the first disjointness input. -/
theorem canonicalFamily_at_line (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : finiteLineWorld M ≠ finitePointWorld (M + 1)) :
    canonicalGenuineFamilyOf (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
        (finiteLineWorld M)
      = finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω := by
  rw [toClassicalG0InputsAtModelWorlds_family M ω D T1 G L T5 gates
    (finiteLineWorld M)]
  rw [← modelWorldsG0Family_eq_line M ω D (finiteLineWorld M) h₁ rfl]
  exact castDatum_rfl _

/-- **THE CANONICAL FAMILY AT THE TWELVE-POINT WORLD IS THE CONSTRUCTED
DATUM** (the third arm) — under the first two disjointness inputs. -/
theorem canonicalFamily_at_twelve (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : twelvePointWorld ≠ finitePointWorld (M + 1))
    (h₂ : twelvePointWorld ≠ finiteLineWorld M) :
    canonicalGenuineFamilyOf (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
        twelvePointWorld
      = twelvePointHodgeData := by
  rw [toClassicalG0InputsAtModelWorlds_family M ω D T1 G L T5 gates
    twelvePointWorld]
  rw [← modelWorldsG0Family_eq_twelve M ω D twelvePointWorld h₁ h₂ rfl]
  exact castDatum_rfl _

/-- **THE CANONICAL FAMILY OFF THE THREE WORLDS IS THE LANDED W3-C DATUM**
(the cascade's `dif_neg` tail). -/
theorem canonicalFamily_at_off (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) :
    canonicalGenuineFamilyOf (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates) V
      = arbitraryDatum D V (analytificationOfGate D.gate V) := by
  rw [toClassicalG0InputsAtModelWorlds_family M ω D T1 G L T5 gates V]
  exact (modelWorldsG0Family_eq_off M ω D V h₁ h₂ h₃).symm

/-- **THE W3-C FAMILY KNOT, OFF THE THREE WORLDS.**  Off the three model
worlds the assembled record's canonical family IS the LANDED arbitrary
record's canonical family — `toClassicalG0Inputs D T1 G L T5` instantiated at
every off-world, definitionally (delta + eta through
`classicalG0InputsOfDischarge`/`canonicalGenuineHodgeDataOf`; both records
generate the same `arbitraryDatum` term).  The substrate's open seam — "the
analytification identification seam to the A-indexed record" — is KNOTTED
off the three worlds with zero topology input: the refinement is disjoint. -/
theorem canonicalFamily_eq_toClassicalG0Inputs_off (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) :
    canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates) V
      = canonicalGenuineFamilyOf (toClassicalG0Inputs D T1 G L T5) V := by
  rw [canonicalFamily_at_off M ω D T1 G L T5 gates V h₁ h₂ h₃]
  rfl

/-- **THE W3-C ANALYTIFICATION KNOT, OFF THE THREE WORLDS** — the two records'
analytification fields coincide, through the GAGA adapter's own receipt
(`classicalG0InputsOfDischarge_analytification`,
`GSTG0GateDischargeGAGA.lean:407-411`) and the off-arm `hA` receipt. -/
theorem record_analytification_eq_toClassicalG0Inputs_off (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).analytification V
      = (toClassicalG0Inputs D T1 G L T5).analytification V := by
  rw [record_analytification_off M ω D T1 G L T5 gates V h₁ h₂ h₃]
  exact (classicalG0InputsOfDischarge_analytification
    (toAfterGAGA D T1 G L T5) V).symm

/-- **THE W3-C SPINE KNOT, OFF THE THREE WORLDS.**  The record's spine field
at an off-world IS the landed W3-C record's spine field, cast along the
off-arm family reduction — the W3-C spine receipt
`toClassicalG0Inputs_spine` (`GSTG0DArbitraryWorld.lean:356-362`) consumed by
name: off the three worlds the G0-D row of this record is the landed
arbitrary-`V` spine, definitionally. -/
theorem record_spine_eq_toClassicalG0Inputs_off (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).spine V
      = castSpineEq (modelWorldsG0Family_eq_off M ω D V h₁ h₂ h₃)
          ((toClassicalG0Inputs D T1 G L T5).spine V) := by
  rw [toClassicalG0InputsAtModelWorlds_spine M ω D T1 G L T5 gates V]
  simp only [modelWorldsG0Spine, dif_neg h₁, dif_neg h₂, dif_neg h₃]
  rw [toClassicalG0Inputs_spine D T1 G L T5 V]

/-! ## §5 The C02/C03/C04 consumption — the record's G0-B faces at the three
worlds, by the gate rows -/

-- The two fields are indexed by propositionally equal analytifications.
-- Transfer the actual datum equality before projecting its grading.
private theorem grading_transport {V : SmoothProjectiveComplexScheme}
    {A B : HodgeBigradedBettiData V} (e : A = B) (p : ℕ) :
    HEq (A.hodgeBigrading p) (B.hodgeBigrading p) := by
  cases e
  rfl

/-- **THE RECORD'S B-FIELD AT THE FINITE-POINT WORLD IS THE C02 FIELD TERM.**
The record's bigrading at the point world IS the C02 A-indexed field
`finitePointG0BField` at the constructed analytification — the C02
honest-chart receipt `finitePointG0BField_honestDatum`
(`GSTG0BFinitePoint.lean:459-462`) consumed at the record's constructed value. -/
theorem record_point_bigrading_eq_C02_field (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω) (p : Nat) :
    HEq ((toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).hodgeBigrading
        (finitePointWorld (M + 1)) p)
      (finitePointG0BField (M + 1) (finitePointAnalytification (M + 1)) p) := by
  rw [finitePointG0BField_honestDatum (M + 1) p]
  exact grading_transport (canonicalFamily_at_point M ω D T1 G L T5 gates) p





/-- **THE RECORD'S B-FIELD AT THE FINITE-LINE WORLD IS THE C03 FIELD TERM**
(the C03 field's delta at the unconditional analytification — a definitional
receipt) — under the first disjointness input. -/
theorem record_line_bigrading_eq_C03_field (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : finiteLineWorld M ≠ finitePointWorld (M + 1)) (p : Nat) :
    HEq ((toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).hodgeBigrading
        (finiteLineWorld M) p)
      (finiteLineG0BField M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω p) := by
  exact grading_transport (canonicalFamily_at_line M ω D T1 G L T5 gates h₁) p





/-- **THE RECORD'S B-FIELD AT THE TWELVE-POINT WORLD IS THE C04 FIELD TERM**
(the C04 bridge receipt `twelvePointG0BField_eq_data`,
`GSTG0BTwelvePoint.lean:185-189`) — under the first two disjointness
inputs. -/
theorem record_twelve_bigrading_eq_C04_field (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : twelvePointWorld ≠ finitePointWorld (M + 1))
    (h₂ : twelvePointWorld ≠ finiteLineWorld M) (p : Nat) :
    HEq ((toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).hodgeBigrading
        twelvePointWorld p)
      (twelvePointG0BField p) := by
  rw [twelvePointG0BField_eq_data p]
  exact grading_transport (canonicalFamily_at_twelve M ω D T1 G L T5 gates h₁ h₂) p





/-- **C02 CONSUMED: THE RECORD'S hbig AT THE FINITE-POINT WORLD, FREE.**  The
C02 packaging row `finitePoint_hbig_unconditional`
(`GSTG0BFinitePoint.lean:568-580`) fired at the assembled record — the `hA`
input is the §4 receipt, and the row closes with ZERO gates (weight `0` by
the one-slot rigidity, positive weights by the computed vanishing): the
record's B-field at the point world is the honest datum's bigrading, Along,
at every weight.  One application. -/
theorem record_hbig_point (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω) (p : Nat) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).hodgeBigrading
        (finitePointWorld (M + 1)) p
      = hodgeBigradingAlong (finitePointHodgeData (M + 1))
          ((record_analytification_point M ω D T1 G L T5 gates).trans
            (finitePointHodgeData_analytification_eq (M + 1)).symm) p :=
  finitePoint_hbig_unconditional (M + 1)
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
    (record_analytification_point M ω D T1 G L T5 gates) p

/-- **C04 CONSUMED: THE RECORD'S hbig AT THE TWELVE-POINT WORLD, FREE.**  The
C04 row `twelvePoint_hbig` (`GSTG0BTwelvePoint.lean:405-413`) fired at the
assembled record — `hA` alone, no FL gates (the twelve-point world carries no
live positive weight).  One application. -/
theorem record_hbig_twelve (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : twelvePointWorld ≠ finitePointWorld (M + 1))
    (h₂ : twelvePointWorld ≠ finiteLineWorld M) (p : Nat) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).hodgeBigrading
        twelvePointWorld p
      = hodgeBigradingAlong twelvePointHodgeData
          ((record_analytification_twelve M ω D T1 G L T5 gates h₁ h₂).trans
            twelvePointHodgeData_analytification_eq.symm) p :=
  twelvePoint_hbig (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
    (record_analytification_twelve M ω D T1 G L T5 gates h₁ h₂) p

/-- **C03 CONSUMED: THE RECORD'S hbig AT THE FINITE-LINE WORLD, UNDER THE
THREE FL GATES.**  The C03 gate rows FL-PURITY (`hpure`), FL-H2 (`hspan`),
FL-VANISH (`hvan`) — in their exact frozen V-indexed shapes — give the
record's B-field at the line world: the landed seam composite
`finiteLine_hbig_of_gates` (`GSTG0IdentificationSeam.lean:405-419`, the
V-indexed carrier of the C03 installation
`finiteLineG0BField_eq_record_of_gates`, `GSTG0BFiniteLine.lean:423-440`)
fired at the assembled record.  One application; weight `0` free, weight `1`
the purity + fiber-top rigidity, dead weights the vanishing. -/
theorem record_hbig_line_of_FLgates (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : finiteLineWorld M ≠ finitePointWorld (M + 1))
    (hpure : ((toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).hodgeBigrading
        (finiteLineWorld M) 1).ppComponent = ⊤)
    (hspan : rationalHodgeSubspace
        (finiteLineHonestBigradingAlong M
          (record_analytification_line M ω D T1 G L T5 gates h₁) ω 1) = ⊤)
    (hvan : ∀ p : ℕ, 2 ≤ p → Subsingleton
        (RationalSingularCohomology
          ((toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).analytification
            (finiteLineWorld M)) (2 * p))) :
    ∀ p : ℕ,
      (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).hodgeBigrading
          (finiteLineWorld M) p
        = finiteLineHonestBigradingAlong M
            (record_analytification_line M ω D T1 G L T5 gates h₁) ω p :=
  finiteLine_hbig_of_gates M
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates) ω
    (record_analytification_line M ω D T1 G L T5 gates h₁) hpure hspan hvan

/-- **C03 PAYOFF CONSUMED: THE LINE-WORLD ORBIT LAW THROUGH THE FL GATES.**
Under FL-PURITY + FL-H2 + FL-VANISH + the cycle-class identification `hcl`
(the FL-C0/FL-C1 residue, named in its exact seam shape), the canonical
family of the assembled record carries the single-fold orbit law at the
finite-line world — the seam's payoff
`canonical_finiteLine_orbitLaw_of_gates`
(`GSTG0IdentificationSeam.lean:429-443`) fired at the record.  One
application.  The unconditional twin of this row is §6's
`canonicalFamily_line_orbitLaw` (zero gates, the substrate's route). -/
theorem canonicalFamily_line_orbitLaw_of_FLgates (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : finiteLineWorld M ≠ finitePointWorld (M + 1))
    (hpure : ((toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).hodgeBigrading
        (finiteLineWorld M) 1).ppComponent = ⊤)
    (hspan : rationalHodgeSubspace
        (finiteLineHonestBigradingAlong M
          (record_analytification_line M ω D T1 G L T5 gates h₁) ω 1) = ⊤)
    (hvan : ∀ p : ℕ, 2 ≤ p → Subsingleton
        (RationalSingularCohomology
          ((toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).analytification
            (finiteLineWorld M)) (2 * p)))
    (hcl : ∀ p : ℕ,
      (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).cycleClass
          (finiteLineWorld M) p
        = finiteLineHonestCycleClassAlong M
            (record_analytification_line M ω D T1 G L T5 gates h₁) ω p) :
    NativeGSTSingleFoldOrbitLaw (finiteLineWorld M)
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
        (finiteLineWorld M)) :=
  canonical_finiteLine_orbitLaw_of_gates M
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates) ω
    (record_analytification_line M ω D T1 G L T5 gates h₁) hpure hspan hvan hcl

/-- **C04 PAYOFF CONSUMED: THE TWELVE-WORLD ORBIT LAW THROUGH THE TWELVE
DEGREE PINS.**  Under the record's analytification receipt and the twelve
per-point degree pins (C04's `hpins`, its exact frozen shape — each pin the
honest degree equation of one point cycle), the canonical family of the
assembled record carries the single-fold orbit law at the twelve-point world
— the C04 payoff `canonical_twelvePoint_orbitLaw_of_g0B`
(`GSTG0BTwelvePoint.lean:463-475`) fired at the record.  One application.
The unconditional twin of this row is §6's
`canonicalFamily_twelve_orbitLaw`. -/
theorem canonicalFamily_twelve_orbitLaw_of_pins (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h₁ : twelvePointWorld ≠ finitePointWorld (M + 1))
    (h₂ : twelvePointWorld ≠ finiteLineWorld M)
    (hpins : ∀ i : Fin 12,
      (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).cycleClass
          twelvePointWorld 0
          (codimensionPointCycle twelvePointWorld.X 0 (twelvePointPt i))
        = cycleClassAlong twelvePointHodgeData
            ((record_analytification_twelve M ω D T1 G L T5 gates h₁ h₂).trans
              twelvePointHodgeData_analytification_eq.symm) 0
            (codimensionPointCycle twelvePointWorld.X 0 (twelvePointPt i))) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
        twelvePointWorld) :=
  canonical_twelvePoint_orbitLaw_of_g0B
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
    (record_analytification_twelve M ω D T1 G L T5 gates h₁ h₂) hpins

/-! ## §6 The unconditional orbit-law rows at the three worlds (the
substrate's `castDatum` route, three-arm cascades) -/

/-- **THE LANDED FINITE-POINT WORLD LAW RIDES THE RECORD'S FAMILY,
UNCONDITIONALLY** (the first arm; the corpus row
`finitePoint_orbitLaw_via_capacity`,
`GSTFinitePointCapacityAssembly.lean:827-830`, through the first-arm melt). -/
theorem canonicalFamily_point_orbitLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω) :
    NativeGSTSingleFoldOrbitLaw (finitePointWorld (M + 1))
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
        (finitePointWorld (M + 1))) := by
  rw [toClassicalG0InputsAtModelWorlds_family M ω D T1 G L T5 gates
    (finitePointWorld (M + 1))]
  rw [← modelWorldsG0Family_eq_point M ω D (finitePointWorld (M + 1)) rfl,
    castDatum_rfl]
  exact finitePoint_orbitLaw_via_capacity M

/-- **THE LANDED FINITE-LINE WORLD LAW RIDES THE RECORD'S FAMILY,
UNCONDITIONALLY** — through the overlap cascade: no disjointness input — if
the line world coincided with the point world, the point world's landed law
transports along the case equality and the row still closes (the W3-D
design, made explicit). -/
theorem canonicalFamily_line_orbitLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω) :
    NativeGSTSingleFoldOrbitLaw (finiteLineWorld M)
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
        (finiteLineWorld M)) := by
  rw [toClassicalG0InputsAtModelWorlds_family M ω D T1 G L T5 gates
    (finiteLineWorld M)]
  by_cases h₁ : finiteLineWorld M = finitePointWorld (M + 1)
  · rw [← modelWorldsG0Family_eq_point M ω D (finiteLineWorld M) h₁]
    exact castDatum_orbitLaw _ h₁ (finitePoint_orbitLaw_via_capacity M)
  · rw [← modelWorldsG0Family_eq_line M ω D (finiteLineWorld M) h₁ rfl,
      castDatum_rfl]
    exact modelLine_orbitLaw M ω

/-- **THE LANDED TWELVE-POINT WORLD LAW RIDES THE RECORD'S FAMILY,
UNCONDITIONALLY** — the two-level overlap cascade (point, line), then the
corpus row `modelTwelve_orbitLaw` (`GSTModelWorldClosure.lean:413-415`). -/
theorem canonicalFamily_twelve_orbitLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)
        twelvePointWorld) := by
  rw [toClassicalG0InputsAtModelWorlds_family M ω D T1 G L T5 gates
    twelvePointWorld]
  by_cases h₁ : twelvePointWorld = finitePointWorld (M + 1)
  · rw [← modelWorldsG0Family_eq_point M ω D twelvePointWorld h₁]
    exact castDatum_orbitLaw _ h₁ (finitePoint_orbitLaw_via_capacity M)
  · by_cases h₂ : twelvePointWorld = finiteLineWorld M
    · rw [← modelWorldsG0Family_eq_line M ω D twelvePointWorld h₁ h₂]
      exact castDatum_orbitLaw _ h₂ (modelLine_orbitLaw M ω)
    · rw [← modelWorldsG0Family_eq_twelve M ω D twelvePointWorld h₁ h₂ rfl,
        castDatum_rfl]
      exact modelTwelve_orbitLaw

/-! ## §7 The closure re-runs at the record (the wave-6 legs, one application
each) -/

/-- **THE UNIVERSAL CLOSURE AT THE ASSEMBLED RECORD.**  C-1
(`canonical_fiber_finiteness`) and C-2 (`canonical_live_chart_discharge`) at
the record imply the owner's Universal GST Hypothesis for the record's
canonical family — the wave-6 leg consumed by its exact names
(`universal_GSTHypothesis_of_inputs`,
`GSTUniversalGenuineClosure.lean:387-399`), the arbitrary-`V` anchor's
`universal_GSTHypothesis_of_arbitraryG0D` re-run at the model-worlds
refinement. -/
theorem modelWorlds_universal_GSTHypothesis (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (hC1 : canonical_fiber_finiteness
      (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates))
    (hC2 : canonical_live_chart_discharge
      (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)) :
    GSTHypothesis
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)) :=
  universal_GSTHypothesis_of_inputs _ hC1 hC2

/-- **THE MANDATED STAGE-2G LANDING AT THE RECORD** — modus ponens with the
proven spine implication, one application. -/
theorem modelWorlds_universal_Stage2G (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h : GSTHypothesis
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates))) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V
        (canonicalGenuineFamilyOf
          (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates) V) :=
  universal_Stage2G_of_inputs _ h

/-- **THE MANDATED closeFamily LANDING AT THE RECORD** — the contract's
exact-wording gate, one application. -/
theorem modelWorlds_universal_hodgeConclusion (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (gates : ModelWorldsRecordGates M ω)
    (h : GSTHypothesis
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates))) :
    HodgeConclusion
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates)) :=
  universal_hodgeConclusion_of_inputs _ h

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTRecordAtModelWorldsAssembly.castSpine
#check @GSTRecordAtModelWorldsAssembly.castSpine_rfl
#check @GSTRecordAtModelWorldsAssembly.castSpineEq
#check @GSTRecordAtModelWorldsAssembly.spineOfLawGates
#check @GSTRecordAtModelWorldsAssembly.ModelWorldsRecordGates
#check @GSTRecordAtModelWorldsAssembly.modelWorldsG0Family
#check @GSTRecordAtModelWorldsAssembly.modelWorldsG0Spine
#check @GSTRecordAtModelWorldsAssembly.toClassicalG0InputsAtModelWorlds
#check @GSTRecordAtModelWorldsAssembly.toClassicalG0InputsAtModelWorlds_family
#check @GSTRecordAtModelWorldsAssembly.toClassicalG0InputsAtModelWorlds_analytification
#check @GSTRecordAtModelWorldsAssembly.toClassicalG0InputsAtModelWorlds_hodgeBigrading
#check @GSTRecordAtModelWorldsAssembly.toClassicalG0InputsAtModelWorlds_cycleClass
#check @GSTRecordAtModelWorldsAssembly.toClassicalG0InputsAtModelWorlds_spine
#check @GSTRecordAtModelWorldsAssembly.record_analytification_point
#check @GSTRecordAtModelWorldsAssembly.record_analytification_line
#check @GSTRecordAtModelWorldsAssembly.record_analytification_twelve
#check @GSTRecordAtModelWorldsAssembly.record_analytification_off
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_at_point
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_at_line
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_at_twelve
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_at_off
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_eq_toClassicalG0Inputs_off
#check @GSTRecordAtModelWorldsAssembly.record_analytification_eq_toClassicalG0Inputs_off
#check @GSTRecordAtModelWorldsAssembly.record_spine_eq_toClassicalG0Inputs_off
#check @GSTRecordAtModelWorldsAssembly.record_point_bigrading_eq_C02_field
#check @GSTRecordAtModelWorldsAssembly.record_line_bigrading_eq_C03_field
#check @GSTRecordAtModelWorldsAssembly.record_twelve_bigrading_eq_C04_field
#check @GSTRecordAtModelWorldsAssembly.record_hbig_point
#check @GSTRecordAtModelWorldsAssembly.record_hbig_twelve
#check @GSTRecordAtModelWorldsAssembly.record_hbig_line_of_FLgates
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_line_orbitLaw_of_FLgates
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_twelve_orbitLaw_of_pins
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_point_orbitLaw
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_line_orbitLaw
#check @GSTRecordAtModelWorldsAssembly.canonicalFamily_twelve_orbitLaw
#check @GSTRecordAtModelWorldsAssembly.modelWorlds_universal_GSTHypothesis
#check @GSTRecordAtModelWorldsAssembly.modelWorlds_universal_Stage2G
#check @GSTRecordAtModelWorldsAssembly.modelWorlds_universal_hodgeConclusion
-- the landed W3-C anchor (the record this module instantiates off the three
-- worlds, side by side):
#check @GSTG0DArbitraryWorld.toClassicalG0Inputs
#check @GSTG0DArbitraryWorld.universal_GSTHypothesis_of_arbitraryG0D

#print axioms castSpine
#print axioms castSpine_rfl
#print axioms castSpineEq
#print axioms spineOfLawGates
#print axioms modelWorldsG0Family
#print axioms modelWorldsG0Spine
#print axioms toClassicalG0InputsAtModelWorlds
#print axioms toClassicalG0InputsAtModelWorlds_family
#print axioms toClassicalG0InputsAtModelWorlds_analytification
#print axioms toClassicalG0InputsAtModelWorlds_hodgeBigrading
#print axioms toClassicalG0InputsAtModelWorlds_cycleClass
#print axioms toClassicalG0InputsAtModelWorlds_spine
#print axioms record_analytification_point
#print axioms record_analytification_line
#print axioms record_analytification_twelve
#print axioms record_analytification_off
#print axioms canonicalFamily_at_point
#print axioms canonicalFamily_at_line
#print axioms canonicalFamily_at_twelve
#print axioms canonicalFamily_at_off
#print axioms canonicalFamily_eq_toClassicalG0Inputs_off
#print axioms record_analytification_eq_toClassicalG0Inputs_off
#print axioms record_spine_eq_toClassicalG0Inputs_off
#print axioms record_point_bigrading_eq_C02_field
#print axioms record_line_bigrading_eq_C03_field
#print axioms record_twelve_bigrading_eq_C04_field
#print axioms record_hbig_point
#print axioms record_hbig_twelve
#print axioms record_hbig_line_of_FLgates
#print axioms canonicalFamily_line_orbitLaw_of_FLgates
#print axioms canonicalFamily_twelve_orbitLaw_of_pins
#print axioms canonicalFamily_point_orbitLaw
#print axioms canonicalFamily_line_orbitLaw
#print axioms canonicalFamily_twelve_orbitLaw
#print axioms modelWorlds_universal_GSTHypothesis
#print axioms modelWorlds_universal_Stage2G
#print axioms modelWorlds_universal_hodgeConclusion

end GSTRecordAtModelWorldsAssembly

end -- noncomputable section

/-
MODULE STATUS (R6-C05 — the G0 record assembly at the model worlds,
completed: `toClassicalG0Inputs` at the three worlds, the canonical family
term there, the C02/C03/C04 gate rows consumed).

CONSTRUCTED (zero placeholder tokens, zero kernel-bridging tactics, zero new
axioms; expected axiom set for every receipt above:
`[propext, Classical.choice, Quot.sound]`):

* §0 the spine transport engine (`castSpine`, `castSpineEq`) and the four-law
  manufacture `spineOfLawGates` (laws 2/3 frozen as exact gates);
* §1 the three-world gate battery `ModelWorldsRecordGates`;
* §2 the three-arm family `modelWorldsG0Family` — the constructed datums at
  the three worlds, the LANDED W3-C datum off them;
* §3 the spine dispatch — the three gates in, the landed `theArbitrarySpine`
  off;
* §4 **THE RECORD** `toClassicalG0InputsAtModelWorlds : ClassicalG0Inputs`
  with the definitional family/field receipts, the per-world `hA` receipts,
  the canonical family term at the three worlds (the constructed datums),
  and the THREE W3-C KNOTS off the worlds (family, analytification, spine —
  the record IS the landed `toClassicalG0Inputs D T1 G L T5` off the three
  worlds, definitionally);
* §5 the C02/C03/C04 consumption: the three field-knot rows (the record's
  B-field at each world IS the C02/C03/C04 field term), the two free hbig
  rows (point, twelve), the FL-gate hbig row (line), and the two payoff rows
  (line through the FL gates + hcl; twelve through the degree pins);
* §6 the three UNCONDITIONAL orbit-law rows (the substrate's `castDatum`
  cascade route);
* §7 the closure re-runs (C-1 + C-2 ⇒ GSTHypothesis, Stage-2G, closeFamily).

OPEN (named, graded, with routes — the NOTES ledger): the three support-world
spine gates (laws 2/3 = C06's kernel-stability manufacture at the honest
datums; laws 1/5 = the per-world purity rows — the substrate's free law-1
rows at the point/twelve worlds and the line-off-live-weight row); the FL
gates FL-PURITY/FL-H2/FL-VANISH (C03's named classical residues); the line
`hcl` (FL-C0/FL-C1) and the twelve degree pins (the corpus's own
instantiation seam — the Along casts do not melt at non-definitional
identifications); C-1/C-2 at the record (M2/M3/M4).

DESIGNATED CI REPAIR POINTS (no local build, by campaign law):

* (P1) the definitional receipts `toClassicalG0InputsAtModelWorlds_family`,
  `_analytification`, `_hodgeBigrading`, `_cycleClass`, `_spine` (structure
  eta + function eta through `canonicalGenuineFamilyOf` /
  `canonicalGenuineHodgeDataOf` — the wave-6 receipt pattern).  If `rfl`
  stalls: `by unfold canonicalGenuineFamilyOf canonicalGenuineHodgeDataOf
  toClassicalG0InputsAtModelWorlds modelWorldsG0Family modelWorldsG0Spine
  <;> rfl`, or convert to `Eq.refl _` at the eta-closed `show` spelling.
* (P2) the `dite` reductions (the four private family equations + the spine
  dispatch arms).  If `simp only [modelWorldsG0Family, dif_pos h₁]` does not
  unfold: precede with `unfold modelWorldsG0Family`, keep the `dif_pos` /
  `dif_neg` rewrites (the kernel-green idiom,
  `GSTModelWorldClosure.lean:448-523`; the substrate's P2 note verbatim).  If
  a `castSpineEq` arm's equality is refused at branch elaboration, spell the
  `e` argument through the corresponding private lemma with `show … from`
  ascription.
* (P3) `record_spine_eq_toClassicalG0Inputs_off`: the spine dispatch's dite
  melt + the W3-C receipt rewrite.  If the `rw [toClassicalG0Inputs_spine …]`
  is refused inside the `castSpineEq` argument, pre-extract
  `have hs := toClassicalG0Inputs_spine D T1 G L T5 V` and `rw [← hs]`, or
  close by `congr 1` on the two `castSpineEq` applications.
* (P4) `record_line_bigrading_eq_C03_field`'s closing `rfl`: the delta of
  `GSTG0BFiniteLine.finiteLineG0BField` (drop) at the unconditional
  analytification.  If it stalls at instances transparency: insert
  `show ((finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
    (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading) p = _`
  first, or `rw [← GSTG0BFiniteLine.finiteLineG0BField_along M ω p]` then
  `exact (castDatum_rfl _).symm`-shaped bridging at the Along spelling.
* (P5) the C02/C04 applications (`record_hbig_point`, `record_hbig_twelve`):
  the consumed rows carry section variables (`N : ℕ) [NeZero N]` in
  `GSTG0BFinitePoint`); if the instance `NeZero (M + 1)` mis-resolves at the
  application, pass `(N := M + 1)` by name.  If the composed Along
  identification in the goal mismatches the consumed row's spelling, re-spell
  `record_analytification_point`/`_twelve` inline (the `.trans` composition
  is syntactic).
* (P6) `canonicalFamily_eq_toClassicalG0Inputs_off`'s closing `rfl` (delta +
  eta through `classicalG0InputsOfDischarge` → `toAfterGAGA` → the field
  projections → `arbitraryDatum`).  If it stalls: `unfold toClassicalG0Inputs
  classicalG0InputsOfDischarge toAfterGAGA canonicalGenuineFamilyOf
  canonicalGenuineHodgeDataOf arbitraryDatum` then `rfl`, or route through
  `classicalG0InputsOfDischarge_cycleClass`-style field receipts.

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTRecordAtModelWorldsAssembly"` after the
three C-substrate roots `"GSTG0BFinitePoint"`, `"GSTG0BFiniteLine"`,
`"GSTG0BTwelvePoint"`) and regenerate the inventory
(scripts/gst-proof/import-map.py) AFTER the lakefile edit (the sequencing
law).  Import cone: Mathlib + the landed anchors (`GSTCanonicalGenuineFamily`,
`GSTCanonicalOrbitLaws` (A11's repair), `GSTG0DArbitraryWorld`,
`GSTG0GateDischargeGAGA`, `GSTG0IdentificationSeam`, `GSTModelWorldClosure`,
`GSTFinitePointCapacityAssembly`, the per-world carrier modules,
`GSTUniversalGenuineClosure`) + the three C-substrate drops
`GSTG0BFinitePoint` / `GSTG0BFiniteLine` / `GSTG0BTwelvePoint` (which carry
`GSTG0BArbitraryWorld` — A01's repair — in their cones).  Spine-lib ROOT
only; NEVER an ACTIVE/DIAGNOSTICS lane entry (the `GSTTwelvePoint*` taint
rides inside roots, the legal zone).  Verdict read: `Built
GSTRecordAtModelWorldsAssembly` must appear in `gst-proof-spine.log`.
-/
