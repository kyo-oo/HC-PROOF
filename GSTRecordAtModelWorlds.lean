/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# G2-3 — THE G0 RECORD ASSEMBLY AT THE MODEL WORLDS

**Task G2-3 of the M1 lane (SWARM-G2).**  The landed W3-C strike
`GSTG0DArbitraryWorld` assembles the input record `ClassicalG0Inputs`
(`GSTCanonicalGenuineFamily.lean:189-284`) from an A-INDEXED substrate
(`ArbitraryBCInputs`, every analytification of every `V`) plus four law-gates,
through `toAfterGAGA` and `toClassicalG0Inputs`
(`GSTG0DArbitraryWorld.lean:332-350`).  Its record's analytification field is
the GAGA product `analytificationOfGate D.gate V`, so the family it generates
lives at THAT analytification — the constructed per-world datums
(`finitePointHodgeData`, `finiteLineHodgeDataHonest`, `twelvePointHodgeData`,
`ambientProjectiveChartDatum`) live at their OWN per-world analytifications,
and the two spellings are different TERMS of the same type
(`AnalytificationData V` has no identification lemma in the corpus — the
topology seam is real classical content, see the seam note below).  This
module executes the record assembly where every G0 field is CONSTRUCTED —
the model worlds of the audit's world map (AUDIT-W2I §3) — through the
V-INDEXED record interface, the interface `ClassicalG0Inputs` itself offers:

* **§0** the R2-CORRECTED off-world datum `offWorldDatumR2` — audit W4-I's
  repair order R2 executed: the weight-`0` slot is the CONSTRUCTED
  augmentation `arbitraryCycleClassZero` (`GSTG0CArbitraryWorld.lean:144`),
  NOT the zero map the landed `offWorldDatum` carries (the exact
  configuration the R1 refutation `GSTCorpusCorrections.hoff0_refuted`
  killed); positive weights stay the stash type-discharge;
* **§1** the spine transport engine (`castSpine` along world equalities,
  `castSpineEq` along datum equalities — the corpus's `Eq.rec` discipline);
* **§2** the gate battery `ModelWorldRecordGates` (the spine at each
  constructed world datum — the four-law decomposition reassembled by
  `spineOfLawGates`, the single-world twin of W3-C's `theArbitrarySpine`),
  plus the FREE type-law rows at the finite-point, twelve-point and
  finite-line datums (law 1 off the live weights costs nothing);
* **§3** the off-world spine `offWorldSpineR2` — CONSTRUCTED from the single
  off-world gate (the weight-`0` Gysin squares): laws 1, 4, 5 free, laws 2/3
  free at every positive weight (the class map is zero there), law 3 free at
  weight `0` (the zero cup against a zero positive-weight class map);
* **§4** the record's datum family `modelRecordFamily` (the five-arm `dite`
  dispatch of `GSTModelWorldClosure.modelWorldFamily`, with the R2 off-arm)
  and the spine dispatch `modelRecordSpine`;
* **§5** **THE ASSEMBLY** `toModelRecordInputs : ClassicalG0Inputs` — a full
  record TERM — with the definitional family receipt (the canonical family
  of the record IS the family, by structure eta), the per-arm value receipts
  (the canonical family at the finite-point world IS the constructed datum,
  unconditionally; the four later arms carry their constructed datums under
  the explicit disjointness inputs of the `dite` cascade — a named seam, see
  the receipts), the per-arm orbit-law transfers (the four landed world laws
  ride the record's family, UNCONDITIONALLY, through the overlap cascade:
  if two arm worlds ever coincided, the earlier world's landed law
  transports along the case equality — the W3-D design), and the off-world
  rows (weight-`0` CYCLIC at every connected nonempty off-world — the R1
  refutation LIFTED — positive weights dead);
* **§6** the closure re-runs at the record: C-1 + C-2 ⇒ `GSTHypothesis`,
  Stage-2G and `closeFamily` — the wave-6 legs consumed by their exact
  names, one application each.

## The gate ledger (what is demanded, what is constructed)

| World | Record datum value | G0 fields | Spine row |
|---|---|---|---|
| `finitePointWorld (M+1)` | `finitePointHodgeData (M+1)` | ALL CONSTRUCTED (G0-A/B/C synthesized) | gate `pointSpine` (law 1 FREE here: `finitePointDatum_algebraic_is_hodge`) |
| `finiteLineWorld M` | `finiteLineHodgeDataHonest M … ω` | ALL CONSTRUCTED | gate `lineSpine` (law 1 free off the live weight: `lineDatum_algebraic_is_hodge_of_ne_one`) |
| `twelvePointWorld` | `twelvePointHodgeData` | ALL CONSTRUCTED | gate `twelveSpine` (law 1 FREE here: `twelvePointDatum_algebraic_is_hodge`) |
| `projectiveWorld n` | `ambientProjectiveChartDatum n κ` (every `κ`) | ALL CONSTRUCTED | gate `projectiveSpine` |
| `quadricWorld m` | `Q` (the plug-in datum, instantiable by the constructed `quadricHodgeData` from its named gates) | plug-in (R-QUADRIC grade) | gate `quadricSpine` |
| every other `V` | `offWorldDatumR2 V` | G0-A constructed (wave 8), G0-B type-discharged (stash), G0-C weight-`0` CONSTRUCTED (the augmentation), positive weights the named arbitrary-`V` debt | spine CONSTRUCTED except the weight-`0` Gysin squares — the ONE off-world gate `offWeightZeroPushforward` |

## The design finding (why the A-indexed constructor cannot carry the worlds)

`toClassicalG0Inputs (GSTG0DArbitraryWorld)` consumes an A-indexed substrate:
its `hodgeBigrading`/`cycleClass` fields must be supplied at EVERY
analytification `A` of every `V`.  The constructed model-world fields exist
at the world's OWN analytification only; at any other `A` the substrate
would carry a transported or degenerate reading, and the record's family
would be assembled at `analytificationOfGate D.gate V` — at the finite-point
world a DIFFERENT term than `finitePointAnalytification (M+1)` (both induce
the classical analytic topology on the same complex points; the equality is
a topology seam the corpus has not built, zero Hodge content, the
`finiteLinePointsGate`-shaped route).  Chasing the record through that seam
would leave the canonical family at every model world a STUCK dite on an
identification hypothesis.  The V-indexed interface
(`ClassicalG0Inputs` proper — the record type both constructors feed) has
the fields at `analytification V`, which the constructed worlds supply
directly; the assembly below is therefore the model-world TWIN of
`toClassicalG0Inputs` — same spine interface, same closure consumption,
same law-gate discipline — with the identification seam NAMED, not silently
assumed (the W2-J/W1-G R2 discipline).

## HONESTY LEDGER

* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.
* The record's fields at the model worlds are the CONSTRUCTED datums, by
  `dite` dispatch whose arms reduce by the landed W3-D idiom
  (`simp only [modelRecordFamily, dif_pos …]`); the spine dispatch rides the
  same cascade with the corpus's `Eq.rec` cast discipline.
* The quadric row rides the plug-in parameter `Q` and the gate
  `quadricSpine` — the anchor family's R-QUADRIC discipline, unchanged.
* The off-world weight-`0` row is the CONSTRUCTED augmentation: the R1
  refutation engine (`not_cyclicCertificate_of_zero_weightZero_classMap`)
  does NOT fire against this record's family — its premise fails at every
  nonempty carrier (`offWorldDatumR2_fundamentalClass_ne_zero`).
* Expected axiom set of every receipt: `[propext, Classical.choice,
  Quot.sound]`.
-/

import Mathlib
import GSTHypothesisBBHSAssembler
import GSTUniversalGenuineClosure
import GSTCanonicalGenuineFamily
import GSTHodgeProofSpine
import GSTFinitePointCapacityAssembly
import GSTFinitePointCohomology
import GSTFinitePointWorldCarrier
import GSTFinitePointHodgeData
import GSTFiniteLinePointsGateDischarge
import GSTFiniteLineChartBasis
import GSTFiniteLineHonestHodgeData
import GSTFiniteLineOverBase
import GSTTwelvePointCohomology
import GSTTwelvePointWorldCarrier
import GSTTwelvePointHodgeData
import GSTAmbientProjectiveChartLaw
import GSTPositiveDimensionalLiveCoreKit
import GSTProjectivePointsGate
import GSTProjectiveHodgeBigrading
import GSTQuadricWorld
import GSTModelWorldClosure
import GSTG0CArbitraryWorld
import GSTG0DArbitraryWorld
import GSTClassicalHodgeCodimensionZeroFundamentalCycle
import GSTClassicalHodgeProjectivePointTransport
import GSTClassicalHodgePrincipalCutSuccessorOperator
import GSTClassicalHodgePrimitivePushforwardNaturality
import GSTClassicalHodgeCrossWeightNativePropagation
import GSTClassicalHodgeGeometricCycleClassSpine
import GSTWeightZeroGateDischarge
import GSTSphereUnionComponents

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTUniversalGenuineClosure
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineHonestHodgeData
open GSTFinitePointWorldCarrier
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTFinitePointCohomology
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTTwelvePointCohomology
open GSTAmbientProjectiveChartLaw
open GSTPositiveDimensionalLiveCoreKit
open GSTProjectivePointsGate
open GSTProjectiveHodgeBigrading
open GSTQuadricWorld
open GSTCanonicalGenuineFamily
open GSTHypothesisBBHSAssembler
open GSTHodgeProofSpine
open GSTModelWorldClosure
open GSTG0CArbitraryWorld
open GSTG0DArbitraryWorld
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgePrimitivePushforwardNaturality
open GSTClassicalHodgeCrossWeightNativePropagation
open GSTClassicalHodgePrincipalCutSuccessorOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTWeightZeroGateDischarge

namespace GSTRecordAtModelWorlds

/-! ## §0 The R2-corrected off-world datum (the correction stamp's repair,
executed) -/

/-- **THE R2-CORRECTED OFF-WORLD DATUM** (AUDIT-W4-I repair order R2).  At
every world outside the model support: the wave-8 unconditional
analytification (G0-A — CLOSED at arbitrary `V`,
`GSTProjectivePointsGate.lean:1940`), the stash bigrading (slot `0` absorbs
everything; every positive weight's `(p,p)`-slot is `⊥`), and the cycle-class
map whose WEIGHT-`0` slot is the CONSTRUCTED augmentation
`arbitraryCycleClassZero V (g0A V)` (`GSTG0CArbitraryWorld.lean:144`) with
zero above.  This is the landed `offWorldDatum`
(`GSTModelWorldClosure.lean:188-194`) with exactly one field corrected: its
third field was the zero map, the configuration the R1 refutation
(`GSTCorpusCorrections.hoff0_refuted`) killed at every nonempty carrier —
here the weight-`0` leaf is the genuine constructed class map, and the
positive-weight slots carry the named arbitrary-`V` G0-C debt unchanged. -/
noncomputable def offWorldDatumR2 (V : SmoothProjectiveComplexScheme) :
    HodgeBigradedBettiData V where
  analytification := g0A_analytification_unconditional V
  hodgeBigrading := fun p =>
    stashBigrading (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
      (2 * p)
  cycleClass := fun p =>
    match p with
    | 0 => arbitraryCycleClassZero V (g0A_analytification_unconditional V)
    | _ => 0

/-- **THE R2 DATUM IS THE ZERO-CHART DATUM** — the W3-B machine
`arbitraryZeroChartDatum V A hbig` (`GSTG0CArbitraryWorld.lean:237-246`) at
the wave-8 analytification and the stash bigrading, definitionally
(structure eta; the field spellings coincide). -/
theorem offWorldDatumR2_eq_zeroChart (V : SmoothProjectiveComplexScheme) :
    offWorldDatumR2 V =
      arbitraryZeroChartDatum V (g0A_analytification_unconditional V)
        (fun p => stashBigrading
          (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
            (2 * p)) :=
  rfl

/-- Field receipt: the R2 datum's weight-`0` class map IS the constructed
augmentation (definitional; the `arbitraryZeroChartDatum_cycleClass_zero`
twin, `GSTG0CArbitraryWorld.lean:250-254`). -/
theorem offWorldDatumR2_cycleClass_zero (V : SmoothProjectiveComplexScheme) :
    (offWorldDatumR2 V).cycleClass 0 =
      arbitraryCycleClassZero V (g0A_analytification_unconditional V) :=
  rfl

/-- Field receipt: the R2 datum's positive-weight class maps are zero
(definitional). -/
theorem offWorldDatumR2_cycleClass_pos (V : SmoothProjectiveComplexScheme)
    (q : Nat) :
    (offWorldDatumR2 V).cycleClass (q + 1) = 0 :=
  rfl

/-- **THE POSITIVE-WEIGHT OFF-WORLD FIBERS ARE ZERO** — the `(p,p)`-slot of
the stash bigrading is `⊥` at every positive weight, NO vanishing of the
carrier's cohomology used (the `offWorldDatum_fiber_eq_bot` twin,
`GSTModelWorldClosure.lean:196-203`). -/
theorem offWorldDatumR2_fiber_pos_eq_bot (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (hp : 0 < p) :
    ClassicalHodgeFiber V (offWorldDatumR2 V) p = ⊥ :=
  rationalHodgeSubspace_stash_eq_bot p hp

/-- **THE POSITIVE-WEIGHT OFF-WORLD ROWS ARE DEAD** (the
`offWorldDatum_positiveWeight_dead` twin, `GSTModelWorldClosure.lean:177-195`). -/
theorem offWorldDatumR2_positiveWeight_dead (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (hp : 0 < p) :
    Subsingleton (ClassicalHodgeFiber V (offWorldDatumR2 V) p) := by
  have hbot := offWorldDatumR2_fiber_pos_eq_bot V p hp
  refine ⟨fun a b => Subtype.ext ?_⟩
  have ha : a.1 = 0 := by
    apply (Submodule.mem_bot ℚ).mp
    show a.1 ∈ (⊥ : Submodule ℚ
      (RationalSingularCohomology (offWorldDatumR2 V).analytification (2 * p)))
    rw [← hbot]
    exact a.2
  have hb : b.1 = 0 := by
    apply (Submodule.mem_bot ℚ).mp
    show b.1 ∈ (⊥ : Submodule ℚ
      (RationalSingularCohomology (offWorldDatumR2 V).analytification (2 * p)))
    rw [← hbot]
    exact b.2
  rw [ha, hb]

/-- **THE POSITIVE-WEIGHT OFF-WORLD CERTIFICATES ARE FREE** — the BBHS
dead-chart engine (`exists_cyclic_certificate_of_subsingleton_fiber`,
`GSTHypothesisBBHSAssembler.lean:89`). -/
theorem offWorldDatumR2_positiveWeight_certificate
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (hp : 0 < p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatumR2 V) p,
      C.IsKrylovCyclic :=
  exists_cyclic_certificate_of_subsingleton_fiber
    (offWorldDatumR2_positiveWeight_dead V p hp)

/-- **THE R2 LEAF IS GENUINE: THE FUNDAMENTAL CLASS IS NONZERO** at every
nonempty carrier — the constructed augmentation of the fundamental component
cycle (`arbitraryFundamentalClass`, `GSTG0CArbitraryWorld.lean:201-203`)
under the R2 datum's weight-`0` slot, definitionally.  This is the exact
premise the R1 refutation engine
(`GSTCorpusCorrections.not_cyclicCertificate_of_zero_weightZero_classMap`)
needs to FAIL — the zero-class-map refutation is LIFTED on this datum. -/
theorem offWorldDatumR2_fundamentalClass_ne_zero
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    (offWorldDatumR2 V).cycleClass 0 (codimensionZeroFundamentalCycle V) ≠ 0 := by
  have h : (offWorldDatumR2 V).cycleClass 0 (codimensionZeroFundamentalCycle V)
      = arbitraryFundamentalClass V (g0A_analytification_unconditional V) :=
    rfl
  rw [h]
  exact arbitraryFundamentalClass_ne_zero V (g0A_analytification_unconditional V) hne

/-- **THE R2 OFF-WORLD WEIGHT-`0` CHART IS CYCLIC** at every connected
nonempty off-world — the W3-B engine `arbitraryZeroChartDatum_cyclic`
(`GSTG0CArbitraryWorld.lean:274-283`) at the R2 datum, verbatim (the empty
word seeded with the fundamental component cycle).  The connectedness
hypothesis is the honest arbitrary-`V` residue (the stamp's second surviving
debt), never hidden. -/
theorem offWorldDatumR2_weightZero_cyclic (V : SmoothProjectiveComplexScheme)
    (hsub : Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space))
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatumR2 V) 0,
      C.IsKrylovCyclic := by
  rw [offWorldDatumR2_eq_zeroChart V]
  exact arbitraryZeroChartDatum_cyclic V (g0A_analytification_unconditional V)
    (fun p => stashBigrading
      (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p)) hsub hne

/-! ## §1 The spine transport engine (the corpus's `Eq.rec` discipline) -/

/-- **SPINE TRANSPORT ALONG A WORLD EQUALITY.**  A spine at `B`'s datum
becomes a spine at `A`'s cast datum — the dependent `Eq.rec` cast of the
corpus (`castDatum`/`castDatum_orbitLaw`, `GSTModelWorldClosure.lean:216-229`,
the `GSTQuadricHodgeData.lean:726-731` idiom). -/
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

/-! ## §2 The gate battery — the record's spine field, decomposed at the
support worlds -/

/-- **THE MODEL-WORLD RECORD GATES.**  The record's G0-D field (the spine)
demanded exactly where it is not yet constructed: at the five support
worlds' OWN constructed datums (each instantiable by `spineOfLawGates` from
the four law-gates — the single-world twin of W3-C's `theArbitrarySpine`,
below), plus the ONE off-world gate (the weight-`0` Gysin squares at the
R2 off-datum — routed by the W3-C §5 discipline: a square exists iff the
augmentation reading is kernel-stable at weight `0`,
`geometricPushforwardNaturality_nonempty_iff_kernelStable`).  Everything
else in the record is CONSTRUCTED (§0, §3, §4). -/
structure ModelWorldRecordGates (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m)) where
  /-- The spine at the finite-point world's constructed datum. -/
  pointSpine :
    GeometricCycleClassSpine (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1))
  /-- The spine at the finite-line world's honest datum (the
  `lineDatum M ω` reducible spelling is definitionally the same). -/
  lineSpine :
    GeometricCycleClassSpine (finiteLineWorld M)
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
  /-- The spine at the twelve-point world's constructed datum. -/
  twelveSpine : GeometricCycleClassSpine twelvePointWorld twelvePointHodgeData
  /-- The spine at the ambient projective world's constructed datum — every
  class family `κ` (the all-zero family included, the anchor precedent). -/
  projectiveSpine :
    GeometricCycleClassSpine (projectiveWorld n) (ambientProjectiveChartDatum n κ)
  /-- The spine at the quadric world's plug-in datum `Q` (instantiable by the
  constructed `quadricHodgeData` from its named gate parameters — the
  R-QUADRIC discipline of the anchor family). -/
  quadricSpine : GeometricCycleClassSpine (quadricWorld m) Q
  /-- **THE ONE OFF-WORLD GATE** — the weight-`0` Gysin squares at the R2
  off-datum, for every world and every actual scheme self-map.  Kernel-
  stability route (W3-C §5): the square exists iff the augmentation reading
  is kernel-stable at weight `0`; at a one-component carrier the weight-`0`
  cycle group is generated by the fundamental component cycle and the
  obstruction is trivial. -/
  offWeightZeroPushforward :
    ∀ (V : SmoothProjectiveComplexScheme) (f : V.X ⟶ V.X),
      GeometricPushforwardNaturality V (offWorldDatumR2 V) 0 f

/-- **THE SPINE FROM THE FOUR LAW-GATES** (the single-world twin of W3-C's
`theArbitrarySpine`, `GSTG0DArbitraryWorld.lean:303-315`): law 1 (the type
law), law 2 (the Gysin square, operator data), law 3 (the graded pair,
operator data) with its native identification (law 4), and law 5.  This is
the plug point for the G2-8 manufacture (the kernel-stability → operator
route) and the per-world G0-B rows: feed the four gates, receive the spine
field of the record at that world. -/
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

/-- **LAW 1 AT THE FINITE-POINT DATUM IS FREE.**  Weight `0`: the rational
Hodge fiber is the whole `H⁰` at ANY datum
(`mem_weight_zero_fiber`, `GSTWeightZeroGateDischarge.lean:90-95`).
Positive weights: the honest vanishing of the finite-point cohomology
(`finitePointCohomology_subsingleton`, `GSTFinitePointCohomology.lean:607`)
forces every class to be zero, and zero is a member of every fiber. -/
theorem finitePointDatum_algebraic_is_hodge (M : ℕ) (p : Nat)
    (Z : codimensionCycles (finitePointWorld (M + 1)).X p) :
    (finitePointHodgeData (M + 1)).cycleClass p Z ∈
      rationalHodgeSubspace ((finitePointHodgeData (M + 1)).hodgeBigrading p) := by
  rcases p with _ | q
  · exact mem_weight_zero_fiber (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) _
  · haveI hsub : Subsingleton
        (RationalSingularCohomology
          (finitePointHodgeData (M + 1)).analytification (2 * (q + 1))) :=
      finitePointCohomology_subsingleton (M + 1) _ (by omega)
    have h0 : (finitePointHodgeData (M + 1)).cycleClass (q + 1) Z = 0 :=
      Subsingleton.elim _ _
    rw [h0]
    exact Submodule.zero_mem _

/-- **LAW 1 AT THE TWELVE-POINT DATUM IS FREE** — the same two faces: the
weight-`0` fiber is everything; the positive-weight cohomology vanishes
(`twelvePointCohomology_subsingleton`, `GSTTwelvePointCohomology.lean:539`). -/
theorem twelvePointDatum_algebraic_is_hodge (p : Nat)
    (Z : codimensionCycles twelvePointWorld.X p) :
    twelvePointHodgeData.cycleClass p Z ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading p) := by
  rcases p with _ | q
  · exact mem_weight_zero_fiber twelvePointWorld twelvePointHodgeData _
  · haveI hsub : Subsingleton
        (RationalSingularCohomology twelvePointHodgeData.analytification
          (2 * (q + 1))) :=
      twelvePointCohomology_subsingleton _ (by omega)
    have h0 : twelvePointHodgeData.cycleClass (q + 1) Z = 0 :=
      Subsingleton.elim _ _
    rw [h0]
    exact Submodule.zero_mem _

/-- **LAW 1 AT THE LINE DATUM IS FREE OFF THE LIVE WEIGHT.**  Weight `0`:
the fiber is everything.  Weights `≥ 2`: the honest datum's class map is
ZERO by construction (the `lineDatum` match, `GSTFiniteLineChartBasis.lean:
174-182`) and zero is a member of every fiber.  The weight-`1` row is NOT
claimed: it is the algebraic-range row (the fiber is the span of the honest
point classes, `lineOneFiber_eq_span`, `GSTFiniteLineChartBasis.lean:208`;
the honest map's every atom lands in the spanning family by
`honestCycleClassOne_atom`, `GSTFiniteLineHonestHodgeData.lean:170-193` —
the finsupp-membership route, a sibling's three-liner). -/
theorem lineDatum_algebraic_is_hodge_of_ne_one (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : Nat)
    (hp : p ≠ 1)
    (Z : codimensionCycles (finiteLineWorld M).X p) :
    (lineDatum M ω).cycleClass p Z ∈
      rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading p) := by
  rcases p with _ | _ | q
  · exact mem_weight_zero_fiber (finiteLineWorld M) (lineDatum M ω) _
  · exact absurd rfl hp
  · have h0 : (lineDatum M ω).cycleClass (q + 2) Z = 0 := rfl
    rw [h0]
    exact Submodule.zero_mem _

/-! ## §3 The off-world spine — constructed except the weight-`0` squares -/

/-- **THE OFF-WORLD SPINE, CONSTRUCTED.**  At the R2 off-datum every spine
law is free EXCEPT the weight-`0` Gysin squares, which are the gate:

* law 1: weight `0` free (`mem_weight_zero_fiber`); positive weights the
  class map is zero and zero is a member of every fiber;
* law 2: weight `0` the gate `push`; positive weights the zero operator
  squares against the zero class map on both sides;
* law 3 + law 4: the pair with native side `successorNativeOperator` and
  zero cup — the square demands `cl_{p+1}(S Z) = 0`, true since the target
  weight `p + 1` is positive where the class map is zero;
* law 5: the zero cup lands in every fiber.

This is the `zeroCycleClassSpine` firewall shape
(`GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181`), sharpened: the
weight-`0` slot is the GENUINE augmentation, so the firewall's lesson cuts
the other way here — the spine laws pin compatibility, never the
construction, and this spine is honest about exactly which square it did
not manufacture. -/
noncomputable def offWorldSpineR2 (V : SmoothProjectiveComplexScheme)
    (push : ∀ f : V.X ⟶ V.X,
      GeometricPushforwardNaturality V (offWorldDatumR2 V) 0 f) :
    GeometricCycleClassSpine V (offWorldDatumR2 V) where
  algebraic_is_hodge := by
    intro p Z
    rcases p with _ | q
    · exact mem_weight_zero_fiber V (offWorldDatumR2 V) _
    · have h0 : (offWorldDatumR2 V).cycleClass (q + 1) Z = 0 := rfl
      rw [h0]
      exact Submodule.zero_mem _
  pushforward_naturality := by
    intro p f
    rcases p with _ | q
    · exact push f
    · exact ⟨0, fun _ => rfl⟩
  principalCutPair := fun p =>
    ⟨successorNativeOperator V p, 0, fun _ => rfl⟩
  principalCutPair_native := fun _ => rfl
  principalCut_hodge := fun _ _ _ => Submodule.zero_mem _

/-! ## §4 The record's datum family and the spine dispatch -/

/-- **THE MODEL-RECORD FAMILY.**  The five-arm `dite` dispatch of the landed
anchor family (`modelWorldFamily`, `GSTModelWorldClosure.lean:250-270`) —
arms one through five are the anchor's own (the constructed datums,
transported along the case equalities by `castDatum`) — with the off-arm
CORRECTED to the R2 datum of §0.  The dispatch is classical; each row proof
reduces the family's value at its world by `simp only` with the branch
hypotheses in scope (the W3-D idiom); the cascade needs no disjointness
lemma between model worlds. -/
open scoped Classical in
noncomputable def modelRecordFamily (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m)) :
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
    else if h₄ : V = projectiveWorld n then
      castDatum h₄ (ambientProjectiveChartDatum n κ)
    else if h₅ : V = quadricWorld m then
      castDatum h₅ Q
    else
      offWorldDatumR2 V

/-- **THE FAMILY'S FIRST-ARM REDUCTION** (the W3-D `hval` discipline,
`GSTModelWorldClosure.lean:448-451`): the spine dispatch and the receipts
below consume these six private equations. -/
private theorem modelRecordFamily_eq_point (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme) (h₁ : V = finitePointWorld (M + 1)) :
    castDatum h₁ (finitePointHodgeData (M + 1)) = modelRecordFamily M ω n κ m Q V := by
  simp only [modelRecordFamily, dif_pos h₁]

private theorem modelRecordFamily_eq_line (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme) (h₁ : V ≠ finitePointWorld (M + 1))
    (h₂ : V = finiteLineWorld M) :
    castDatum h₂ (finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      = modelRecordFamily M ω n κ m Q V := by
  simp only [modelRecordFamily, dif_neg h₁, dif_pos h₂]

private theorem modelRecordFamily_eq_twelve (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V = twelvePointWorld) :
    castDatum h₃ twelvePointHodgeData = modelRecordFamily M ω n κ m Q V := by
  simp only [modelRecordFamily, dif_neg h₁, dif_neg h₂, dif_pos h₃]

private theorem modelRecordFamily_eq_projective (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V = projectiveWorld n) :
    castDatum h₄ (ambientProjectiveChartDatum n κ)
      = modelRecordFamily M ω n κ m Q V := by
  simp only [modelRecordFamily, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_pos h₄]

private theorem modelRecordFamily_eq_quadric (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n)
    (h₅ : V = quadricWorld m) :
    castDatum h₅ Q = modelRecordFamily M ω n κ m Q V := by
  simp only [modelRecordFamily, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄,
    dif_pos h₅]

private theorem modelRecordFamily_eq_off (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n)
    (h₅ : V ≠ quadricWorld m) :
    offWorldDatumR2 V = modelRecordFamily M ω n κ m Q V := by
  simp only [modelRecordFamily, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄,
    dif_neg h₅]

/-- **THE RECORD'S SPINE FIELD, DISPATCHED.**  At each support world the
gate transports along the case equality (`castSpine`) and then along the
family reduction (`castSpineEq`); at every other world the §3 construction
fires on the one off-world gate.  The dispatch's branches match the datum
family's branches arm for arm. -/
open scoped Classical in
noncomputable def modelRecordSpine (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q) :
    ∀ V : SmoothProjectiveComplexScheme,
      GeometricCycleClassSpine V (modelRecordFamily M ω n κ m Q V) :=
  fun V =>
    if h₁ : V = finitePointWorld (M + 1) then
      castSpineEq (modelRecordFamily_eq_point M ω n κ m Q V h₁)
        (castSpine h₁ gates.pointSpine)
    else if h₂ : V = finiteLineWorld M then
      castSpineEq (modelRecordFamily_eq_line M ω n κ m Q V h₁ h₂)
        (castSpine h₂ gates.lineSpine)
    else if h₃ : V = twelvePointWorld then
      castSpineEq (modelRecordFamily_eq_twelve M ω n κ m Q V h₁ h₂ h₃)
        (castSpine h₃ gates.twelveSpine)
    else if h₄ : V = projectiveWorld n then
      castSpineEq (modelRecordFamily_eq_projective M ω n κ m Q V h₁ h₂ h₃ h₄)
        (castSpine h₄ gates.projectiveSpine)
    else if h₅ : V = quadricWorld m then
      castSpineEq (modelRecordFamily_eq_quadric M ω n κ m Q V h₁ h₂ h₃ h₄ h₅)
        (castSpine h₅ gates.quadricSpine)
    else
      castSpineEq (modelRecordFamily_eq_off M ω n κ m Q V h₁ h₂ h₃ h₄ h₅)
        (offWorldSpineR2 V (gates.offWeightZeroPushforward V))

/-! ## §5 THE ASSEMBLY — the canonical family term at the model worlds -/

/-- **THE G0 INPUT RECORD AT THE MODEL WORLDS, ASSEMBLED.**  A full
`ClassicalG0Inputs` (`GSTCanonicalGenuineFamily.lean:189-284`) — the record
`toClassicalG0Inputs` (`GSTG0DArbitraryWorld.lean:346-350`) feeds at
arbitrary `V`, this one feeds at the constructed worlds: the three
V-indexed fields are the projections of the dispatched family (so the
canonical family of this record IS the family, by structure eta — receipt
below), and the spine field is the §4 dispatch.  Given the gates, every
field is a TERM; given the four law-gates per world
(`spineOfLawGates`), every gate is a term. -/
noncomputable def toModelRecordInputs (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q) :
    ClassicalG0Inputs where
  analytification := fun V => (modelRecordFamily M ω n κ m Q V).analytification
  hodgeBigrading := fun V p => (modelRecordFamily M ω n κ m Q V).hodgeBigrading p
  cycleClass := fun V p => (modelRecordFamily M ω n κ m Q V).cycleClass p
  spine := modelRecordSpine M ω n κ m Q gates

/-- **THE DEFINITIONAL FAMILY RECEIPT.**  The canonical family of the
assembled record IS the record's own dispatched family at every world —
`canonicalGenuineHodgeDataOf` applied to the family's own projections is
the family, by structure eta plus function eta (the wave-6 receipt
discipline, `GSTCanonicalGenuineFamily.lean:303-313`). -/
theorem toModelRecordInputs_family (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (V : SmoothProjectiveComplexScheme) :
    canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates) V
      = modelRecordFamily M ω n κ m Q V :=
  rfl

/-- Field receipt: the record's spine field at `V` IS the §4 dispatch
(definitional). -/
theorem toModelRecordInputs_spine (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (V : SmoothProjectiveComplexScheme) :
    (toModelRecordInputs M ω n κ m Q gates).spine V
      = modelRecordSpine M ω n κ m Q gates V :=
  rfl

/-- **THE CANONICAL FAMILY AT THE FINITE-POINT WORLD IS THE CONSTRUCTED
DATUM, UNCONDITIONALLY.**  All G0 fields at this world are the landed
synthesis (`finitePointHodgeData (M+1)`: the discrete analytification, the
honest `(0,0)`-bigrading at weight zero with the dead gradings above, the
genuine degree-map class).  The FIRST dispatch arm fires by `dif_pos rfl` —
no disjointness input is needed at the first arm; the transport along the
reflexivity equality is the identity. -/
theorem toModelRecordInputs_point (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q) :
    canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)
        (finitePointWorld (M + 1))
      = finitePointHodgeData (M + 1) := by
  rw [toModelRecordInputs_family M ω n κ m Q gates (finitePointWorld (M + 1))]
  rw [← modelRecordFamily_eq_point M ω n κ m Q (finitePointWorld (M + 1)) rfl]
  exact castDatum_rfl (finitePointHodgeData (M + 1))

/-- **THE DISJOINTNESS SEAM, NAMED.**  The later arms' value receipts below
consume the `dite` cascade's negative conditions as EXPLICIT inputs: the
model worlds' pairwise disjointness is a named seam of the assembly (the
anchor family's design keeps it unnamed — its terminal theorem never needs
the per-arm values).  Every consumer holding a disjointness row instantiates
the receipts verbatim; the orbit-law transfers below do NOT need the seam. -/

/-- **THE CANONICAL FAMILY AT THE FINITE-LINE WORLD IS THE HONEST DATUM**
(the second arm; `lineDatum M ω` is the reducible spelling of the same
datum) — under the first disjointness input. -/
theorem toModelRecordInputs_line (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (h₁ : finiteLineWorld M ≠ finitePointWorld (M + 1)) :
    canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)
        (finiteLineWorld M)
      = finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω := by
  rw [toModelRecordInputs_family M ω n κ m Q gates (finiteLineWorld M)]
  rw [← modelRecordFamily_eq_line M ω n κ m Q (finiteLineWorld M) h₁ rfl]
  exact castDatum_rfl _

/-- **THE CANONICAL FAMILY AT THE TWELVE-POINT WORLD IS THE CONSTRUCTED
DATUM** (the third arm) — under the first two disjointness inputs. -/
theorem toModelRecordInputs_twelve (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (h₁ : twelvePointWorld ≠ finitePointWorld (M + 1))
    (h₂ : twelvePointWorld ≠ finiteLineWorld M) :
    canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)
        twelvePointWorld
      = twelvePointHodgeData := by
  rw [toModelRecordInputs_family M ω n κ m Q gates twelvePointWorld]
  rw [← modelRecordFamily_eq_twelve M ω n κ m Q twelvePointWorld h₁ h₂ rfl]
  exact castDatum_rfl _

/-- **THE CANONICAL FAMILY AT THE AMBIENT PROJECTIVE WORLD IS THE CONSTRUCTED
DATUM** — for every class family `κ` (the fourth arm) — under the first
three disjointness inputs. -/
theorem toModelRecordInputs_projective (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (h₁ : projectiveWorld n ≠ finitePointWorld (M + 1))
    (h₂ : projectiveWorld n ≠ finiteLineWorld M)
    (h₃ : projectiveWorld n ≠ twelvePointWorld) :
    canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)
        (projectiveWorld n)
      = ambientProjectiveChartDatum n κ := by
  rw [toModelRecordInputs_family M ω n κ m Q gates (projectiveWorld n)]
  rw [← modelRecordFamily_eq_projective M ω n κ m Q (projectiveWorld n)
    h₁ h₂ h₃ rfl]
  exact castDatum_rfl _

/-- **THE CANONICAL FAMILY AT THE QUADRIC WORLD IS THE PLUG-IN DATUM** (the
fifth arm; `Q` instantiates to the constructed `quadricHodgeData` from its
named gate parameters — the anchor's R-QUADRIC discipline) — under the
first four disjointness inputs. -/
theorem toModelRecordInputs_quadric (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (h₁ : quadricWorld m ≠ finitePointWorld (M + 1))
    (h₂ : quadricWorld m ≠ finiteLineWorld M)
    (h₃ : quadricWorld m ≠ twelvePointWorld)
    (h₄ : quadricWorld m ≠ projectiveWorld n) :
    canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)
        (quadricWorld m)
      = Q := by
  rw [toModelRecordInputs_family M ω n κ m Q gates (quadricWorld m)]
  rw [← modelRecordFamily_eq_quadric M ω n κ m Q (quadricWorld m)
    h₁ h₂ h₃ h₄ rfl]
  exact castDatum_rfl _

/-- **THE CANONICAL FAMILY AT EVERY OFF-WORLD IS THE R2 DATUM** (the
cascade's `dif_neg` tail). -/
theorem toModelRecordInputs_offWorld (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n)
    (h₅ : V ≠ quadricWorld m) :
    canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates) V
      = offWorldDatumR2 V := by
  rw [toModelRecordInputs_family M ω n κ m Q gates V]
  exact (modelRecordFamily_eq_off M ω n κ m Q V h₁ h₂ h₃ h₄ h₅).symm

/-- **THE LANDED FINITE-POINT WORLD LAW RIDES THE RECORD'S FAMILY,
UNCONDITIONALLY.**  The first arm; the corpus row
`finitePoint_orbitLaw_via_capacity`
(`GSTFinitePointCapacityAssembly.lean:827`) transports along the
reflexivity equality. -/
theorem toModelRecordInputs_point_orbitLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q) :
    NativeGSTSingleFoldOrbitLaw (finitePointWorld (M + 1))
      (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)
        (finitePointWorld (M + 1))) := by
  rw [toModelRecordInputs_family M ω n κ m Q gates (finitePointWorld (M + 1))]
  rw [← modelRecordFamily_eq_point M ω n κ m Q (finitePointWorld (M + 1)) rfl]
  rw [castDatum_rfl]
  exact finitePoint_orbitLaw_via_capacity M

/-- **THE LANDED FINITE-LINE WORLD LAW RIDES THE RECORD'S FAMILY,
UNCONDITIONALLY** — the anchor's rotation-letter row
(`GSTModelWorldClosure.modelLine_orbitLaw`), through the overlap cascade:
no disjointness input — if the line world coincided with the point world,
the point world's landed law transports along the case equality and the row
still closes (the W3-D design, made explicit per arm). -/
theorem toModelRecordInputs_line_orbitLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q) :
    NativeGSTSingleFoldOrbitLaw (finiteLineWorld M)
      (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)
        (finiteLineWorld M)) := by
  rw [toModelRecordInputs_family M ω n κ m Q gates (finiteLineWorld M)]
  by_cases h₁ : finiteLineWorld M = finitePointWorld (M + 1)
  · rw [← modelRecordFamily_eq_point M ω n κ m Q (finiteLineWorld M) h₁]
    exact castDatum_orbitLaw _ h₁ (finitePoint_orbitLaw_via_capacity M)
  · rw [← modelRecordFamily_eq_line M ω n κ m Q (finiteLineWorld M) h₁ rfl]
    rw [castDatum_rfl]
    exact modelLine_orbitLaw M ω

/-- **THE LANDED TWELVE-POINT WORLD LAW RIDES THE RECORD'S FAMILY,
UNCONDITIONALLY** — the two-level overlap cascade (point, line), then the
corpus row `modelTwelve_orbitLaw`. -/
theorem toModelRecordInputs_twelve_orbitLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)
        twelvePointWorld) := by
  rw [toModelRecordInputs_family M ω n κ m Q gates twelvePointWorld]
  by_cases h₁ : twelvePointWorld = finitePointWorld (M + 1)
  · rw [← modelRecordFamily_eq_point M ω n κ m Q twelvePointWorld h₁]
    exact castDatum_orbitLaw _ h₁ (finitePoint_orbitLaw_via_capacity M)
  · by_cases h₂ : twelvePointWorld = finiteLineWorld M
    · rw [← modelRecordFamily_eq_line M ω n κ m Q twelvePointWorld h₁ h₂]
      exact castDatum_orbitLaw _ h₂ (modelLine_orbitLaw M ω)
    · rw [← modelRecordFamily_eq_twelve M ω n κ m Q twelvePointWorld h₁ h₂ rfl]
      rw [castDatum_rfl]
      exact modelTwelve_orbitLaw

/-- **THE LANDED AMBIENT PROJECTIVE WORLD LAW RIDES THE RECORD'S FAMILY,
UNCONDITIONALLY** — every `n`, every `κ`, through the three-level overlap
cascade (point, line, twelve). -/
theorem toModelRecordInputs_projective_orbitLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q) :
    NativeGSTSingleFoldOrbitLaw (projectiveWorld n)
      (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)
        (projectiveWorld n)) := by
  rw [toModelRecordInputs_family M ω n κ m Q gates (projectiveWorld n)]
  by_cases h₁ : projectiveWorld n = finitePointWorld (M + 1)
  · rw [← modelRecordFamily_eq_point M ω n κ m Q (projectiveWorld n) h₁]
    exact castDatum_orbitLaw _ h₁ (finitePoint_orbitLaw_via_capacity M)
  · by_cases h₂ : projectiveWorld n = finiteLineWorld M
    · rw [← modelRecordFamily_eq_line M ω n κ m Q (projectiveWorld n) h₁ h₂]
      exact castDatum_orbitLaw _ h₂ (modelLine_orbitLaw M ω)
    · by_cases h₃ : projectiveWorld n = twelvePointWorld
      · rw [← modelRecordFamily_eq_twelve M ω n κ m Q (projectiveWorld n)
          h₁ h₂ h₃]
        exact castDatum_orbitLaw _ h₃ modelTwelve_orbitLaw
      · rw [← modelRecordFamily_eq_projective M ω n κ m Q (projectiveWorld n)
          h₁ h₂ h₃ rfl]
        rw [castDatum_rfl]
        exact modelProjective_orbitLaw n κ

/-- **THE OFF-WORLD WEIGHT-`0` ROW, DISCHARGED WHERE THE CORPUS REACHES** —
at every connected nonempty off-world the record's canonical family carries
a cyclic weight-`0` certificate: the R2 leaf (the constructed augmentation)
through the W3-B engine.  This is the row the R1 refutation killed on the
anchor family's zero-class off-arm — here it is a THEOREM under the
connectedness hypothesis (the stamp's second surviving debt, named, never
hidden). -/
theorem toModelRecordInputs_offWorldWeightZero_cyclic (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n)
    (h₅ : V ≠ quadricWorld m)
    (hsub : Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space))
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V
        (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates) V) 0,
      C.IsKrylovCyclic := by
  rw [toModelRecordInputs_offWorld M ω n κ m Q gates V h₁ h₂ h₃ h₄ h₅]
  exact offWorldDatumR2_weightZero_cyclic V hsub hne

/-- **THE OFF-WORLD POSITIVE-WEIGHT ROWS ARE DEAD** on the record's family —
the stash construction's `⊥` fibers, free certificates through the BBHS
engine. -/
theorem toModelRecordInputs_offWorldPositiveWeight_certificate
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n)
    (h₅ : V ≠ quadricWorld m) (p : ℕ) (hp : 0 < p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V
        (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates) V) p,
      C.IsKrylovCyclic := by
  rw [toModelRecordInputs_offWorld M ω n κ m Q gates V h₁ h₂ h₃ h₄ h₅]
  exact offWorldDatumR2_positiveWeight_certificate V p hp

/-! ## §6 The closure re-runs at the record (the wave-6 legs, one application
each) -/

/-- **THE UNIVERSAL CLOSURE AT THE ASSEMBLED RECORD.**  C-1
(`canonical_fiber_finiteness`) and C-2 (`canonical_live_chart_discharge`)
at the record imply the owner's Universal GST Hypothesis for the record's
canonical family — the wave-6 leg consumed by its exact names.  The
off-world rows of these two gates now ride the R2 leaf: weight-`0`
cyclicity is a theorem at connected nonempty carriers (above); Betti
finiteness (M2) and the positive-weight G0-C debt (M1) are the named
surviving residues at arbitrary `V`. -/
theorem record_universal_GSTHypothesis (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (hC1 : canonical_fiber_finiteness (toModelRecordInputs M ω n κ m Q gates))
    (hC2 : canonical_live_chart_discharge (toModelRecordInputs M ω n κ m Q gates)) :
    GSTHypothesis
      (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)) :=
  universal_GSTHypothesis_of_inputs _ hC1 hC2

/-- **THE MANDATED STAGE-2G LANDING AT THE RECORD** — modus ponens with the
proven spine implication, one application. -/
theorem record_universal_Stage2G (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (h : GSTHypothesis
      (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates))) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V
        (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates) V) :=
  universal_Stage2G_of_inputs _ h

/-- **THE MANDATED closeFamily LANDING AT THE RECORD** — the contract's
exact-wording gate, one application. -/
theorem record_universal_hodgeConclusion (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (gates : ModelWorldRecordGates M ω n κ m Q)
    (h : GSTHypothesis
      (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates))) :
    HodgeConclusion
      (canonicalGenuineFamilyOf (toModelRecordInputs M ω n κ m Q gates)) :=
  universal_hodgeConclusion_of_inputs _ h

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTRecordAtModelWorlds.offWorldDatumR2
#check @GSTRecordAtModelWorlds.offWorldDatumR2_eq_zeroChart
#check @GSTRecordAtModelWorlds.offWorldDatumR2_cycleClass_zero
#check @GSTRecordAtModelWorlds.offWorldDatumR2_cycleClass_pos
#check @GSTRecordAtModelWorlds.offWorldDatumR2_fiber_pos_eq_bot
#check @GSTRecordAtModelWorlds.offWorldDatumR2_positiveWeight_dead
#check @GSTRecordAtModelWorlds.offWorldDatumR2_positiveWeight_certificate
#check @GSTRecordAtModelWorlds.offWorldDatumR2_fundamentalClass_ne_zero
#check @GSTRecordAtModelWorlds.offWorldDatumR2_weightZero_cyclic
#check @GSTRecordAtModelWorlds.castSpine
#check @GSTRecordAtModelWorlds.castSpine_rfl
#check @GSTRecordAtModelWorlds.castSpineEq
#check @GSTRecordAtModelWorlds.ModelWorldRecordGates
#check @GSTRecordAtModelWorlds.spineOfLawGates
#check @GSTRecordAtModelWorlds.finitePointDatum_algebraic_is_hodge
#check @GSTRecordAtModelWorlds.twelvePointDatum_algebraic_is_hodge
#check @GSTRecordAtModelWorlds.lineDatum_algebraic_is_hodge_of_ne_one
#check @GSTRecordAtModelWorlds.offWorldSpineR2
#check @GSTRecordAtModelWorlds.modelRecordFamily
#check @GSTRecordAtModelWorlds.modelRecordSpine
#check @GSTRecordAtModelWorlds.toModelRecordInputs
#check @GSTRecordAtModelWorlds.toModelRecordInputs_family
#check @GSTRecordAtModelWorlds.toModelRecordInputs_spine
#check @GSTRecordAtModelWorlds.toModelRecordInputs_point
#check @GSTRecordAtModelWorlds.toModelRecordInputs_line
#check @GSTRecordAtModelWorlds.toModelRecordInputs_twelve
#check @GSTRecordAtModelWorlds.toModelRecordInputs_projective
#check @GSTRecordAtModelWorlds.toModelRecordInputs_quadric
#check @GSTRecordAtModelWorlds.toModelRecordInputs_offWorld
#check @GSTRecordAtModelWorlds.toModelRecordInputs_point_orbitLaw
#check @GSTRecordAtModelWorlds.toModelRecordInputs_line_orbitLaw
#check @GSTRecordAtModelWorlds.toModelRecordInputs_twelve_orbitLaw
#check @GSTRecordAtModelWorlds.toModelRecordInputs_projective_orbitLaw
#check @GSTRecordAtModelWorlds.toModelRecordInputs_offWorldWeightZero_cyclic
#check @GSTRecordAtModelWorlds.toModelRecordInputs_offWorldPositiveWeight_certificate
#check @GSTRecordAtModelWorlds.record_universal_GSTHypothesis
#check @GSTRecordAtModelWorlds.record_universal_Stage2G
#check @GSTRecordAtModelWorlds.record_universal_hodgeConclusion
-- the W3-C twin anchor (the record this module's constructor feeds, side by side):
#check @GSTG0DArbitraryWorld.toClassicalG0Inputs

#print axioms offWorldDatumR2
#print axioms offWorldDatumR2_eq_zeroChart
#print axioms offWorldDatumR2_cycleClass_zero
#print axioms offWorldDatumR2_cycleClass_pos
#print axioms offWorldDatumR2_fiber_pos_eq_bot
#print axioms offWorldDatumR2_positiveWeight_dead
#print axioms offWorldDatumR2_positiveWeight_certificate
#print axioms offWorldDatumR2_fundamentalClass_ne_zero
#print axioms offWorldDatumR2_weightZero_cyclic
#print axioms castSpine
#print axioms castSpine_rfl
#print axioms castSpineEq
#print axioms spineOfLawGates
#print axioms finitePointDatum_algebraic_is_hodge
#print axioms twelvePointDatum_algebraic_is_hodge
#print axioms lineDatum_algebraic_is_hodge_of_ne_one
#print axioms offWorldSpineR2
#print axioms modelRecordFamily
#print axioms modelRecordSpine
#print axioms toModelRecordInputs
#print axioms toModelRecordInputs_family
#print axioms toModelRecordInputs_spine
#print axioms toModelRecordInputs_point
#print axioms toModelRecordInputs_line
#print axioms toModelRecordInputs_twelve
#print axioms toModelRecordInputs_projective
#print axioms toModelRecordInputs_quadric
#print axioms toModelRecordInputs_offWorld
#print axioms toModelRecordInputs_point_orbitLaw
#print axioms toModelRecordInputs_line_orbitLaw
#print axioms toModelRecordInputs_twelve_orbitLaw
#print axioms toModelRecordInputs_projective_orbitLaw
#print axioms toModelRecordInputs_offWorldWeightZero_cyclic
#print axioms toModelRecordInputs_offWorldPositiveWeight_certificate
#print axioms record_universal_GSTHypothesis
#print axioms record_universal_Stage2G
#print axioms record_universal_hodgeConclusion

end GSTRecordAtModelWorlds

end -- noncomputable section

/-
MODULE STATUS (G2-3 — the G0 record assembly at the model worlds).

CONSTRUCTED (zero placeholder tokens, zero kernel-bridging tactics, zero new
axioms; expected axiom set for every receipt above:
`[propext, Classical.choice, Quot.sound]`):

* §0 the R2-corrected off-world datum with its field receipts, dead positive
  weights, free positive-weight certificates, the NONVANISHING fundamental
  class (the R1 refutation's premise fails), and the CYCLIC weight-`0` chart
  at connected nonempty carriers;
* §1 the spine transport engine (`castSpine`, `castSpineEq`);
* §2 the gate battery `ModelWorldRecordGates` (five support-world spines +
  the one off-world weight-`0` Gysin gate), the four-law manufacture
  `spineOfLawGates` (the W3-C §4 twin), and the three FREE law-1 rows
  (finite-point, twelve-point, line-off-the-live-weight);
* §3 the off-world spine — CONSTRUCTED except the gated weight-`0` squares;
* §4 the five-arm record family (the anchor's arms; the R2 off-arm) and the
  spine dispatch;
* §5 **THE RECORD**: `toModelRecordInputs : ClassicalG0Inputs` — the
  canonical family term at the model worlds, with the definitional family
  receipt, the per-arm receipts (the canonical family at each constructed
  world IS the constructed datum), the four landed orbit-law transfers, and
  the off-world rows (weight-`0` cyclic, positive weights dead);
* §6 the closure re-runs (C-1 + C-2 ⇒ GSTHypothesis, Stage-2G, closeFamily).

OPEN (named, graded, with routes — the NOTES ledger): the five support-world
spine gates (laws 2/3 = G2-8's kernel-stability manufacture at the honest
datums; laws 1/5 = the per-world purity rows; law 1 at the point/twelve
worlds is ALREADY free here); the off-world weight-`0` Gysin squares
(kernel-stability route; trivial at one-component carriers); the off-world
positive-weight G0-C slots (the arbitrary-`V` orientation/Gysin debt, M1);
the analytification identification seam to the A-indexed record (topology,
zero Hodge content); C-1/C-2 at the record (M2/M3/M4).

DESIGNATED CI REPAIR POINTS (no local build, by campaign law):

* (P1) the definitional receipts `toModelRecordInputs_family`,
  `toModelRecordInputs_spine` (structure eta + function eta through
  `canonicalGenuineFamilyOf`/`canonicalGenuineHodgeDataOf` — the wave-6
  receipt pattern).  If `rfl` stalls: `by unfold canonicalGenuineFamilyOf
  canonicalGenuineHodgeDataOf toModelRecordInputs modelRecordFamily <;> rfl`,
  or convert to `Eq.refl _` at the eta-closed `show` spelling.
* (P2) the `dite` reductions (the six private family equations + the spine
  dispatch arms).  If `simp only [modelRecordFamily, dif_pos h₁]` does not
  unfold: precede with `unfold modelRecordFamily`, keep the `dif_pos`/
  `dif_neg` rewrites (the W3-D repair note verbatim).  If a `castSpineEq`
  arm's equality is refused at branch elaboration, spell the `e` argument
  through the corresponding private lemma with `show … from` ascription.
* (P3) the zero-reduction receipts at the R2 datum's match field
  (`offWorldDatumR2_cycleClass_pos`, the `h0 := rfl` steps inside
  `offWorldSpineR2`, `lineDatum_algebraic_is_hodge_of_ne_one`'s third
  branch).  If `rfl` stalls at instances transparency: force with
  `show 0 ∈ _`-style `show` first, or `simp only [offWorldDatumR2]`.
* (P4) the `rw` inside the `∃`-goal of the two off-world receipts.  If the
  dependent rewrite is refused: transport with `▸`-free `Eq.rec` —
  `exact (toModelRecordInputs_offWorld … V h₁ h₂ h₃ h₄ h₅) ▸
  offWorldDatumR2_weightZero_cyclic V hsub hne` (motive fun D _ => ∃ C …),
  or restate through `offWorldDatumR2_eq_zeroChart` first.
* (P5) the free law-1 rows' instance defeq
  (`finitePointCohomology_subsingleton` / `twelvePointCohomology_subsingleton`
  at the datum-projection spelling of the analytification).  If the local
  `haveI` does not fire at the goal's spelling: pre-rewrite with
  `finitePointHodgeData_analytification_eq` (GSTFinitePointHodgeData.lean:436,
  an `rfl`) or spell the instance at `finitePointAnalytification (M+1)` and
  take `Subsingleton.elim` through `@Subsingleton.elim _ hsub`.

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT
of `GSTHodgeProofSpineLib` (append `"GSTRecordAtModelWorlds"` after
`"GSTModelWorldClosure"` in the roots list at lakefile.toml) and of
`GSTSourceConstructionLib` (lakefile.toml) + the long-lane trigger list
(gst-source-construction.yml); regenerate the inventory
(scripts/gst-proof/import-map.py).  Import cone: Mathlib + the landed
anchors `GSTModelWorldClosure` (whose cone carries the `GSTTwelvePoint*`
taint — legal ONLY as a spine-lib ROOT; NEVER add this module to an
ACTIVE/DIAGNOSTICS lane entry), `GSTG0CArbitraryWorld`,
`GSTG0DArbitraryWorld`, and the per-world carrier modules — all spine-lib
roots or in their cones.  Verdict read: `Built GSTRecordAtModelWorlds` must
appear in `gst-proof-spine.log`.
-/
