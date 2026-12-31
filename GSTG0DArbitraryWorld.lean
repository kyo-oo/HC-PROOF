/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# W3-C — M1: THE G0-D SPINE LAWS 2 AND 3 AT ARBITRARY V

THE TARGET (`GSTG0DebtPn.lean:53-93`, the gate ledger, verbatim grades): at
the ambient projective worlds `projectiveWorld n`, G0-D laws 1 and 5 are
PROVED (free at the pure-`(p,p)` bigrading) and laws 2 and 3 are the two named
gates `AmbientGysinData` (`CycleClassPushforwardNaturality`,
`GSTG0DebtPn.lean:365-378`) and `AmbientLefschetzData`
(`GradedLefschetzRealization`, `GSTG0DebtPn.lean:398-408`).  At an ARBITRARY
`SmoothProjectiveComplexScheme` the whole G0-D row is the A-indexed field
`ClassicalG0InputsAfterGAGA.spine` (`GSTG0GateDischargeGAGA.lean:380-386`) —
one bundle, four laws, zero constructions.  This module executes the
arbitrary-`V` strike on the gated pair:

* §0 the A-indexed G0-B/C substrate and the assembled datum `arbitraryDatum`;
* §1 law 2 at arbitrary `V` — `ArbitraryGysinData` — plus its derived
  `GeometricPushforwardNaturality` at every `(V, A, p, f)`;
* §2 law 3 at arbitrary `V` — `ArbitraryLefschetzData` — plus its derived
  `GradedCycleClassOperatorPair` and the definitional native identification
  (law 4);
* §3 the two type laws at arbitrary `V` (`ArbitraryAlgebraicIsHodge`,
  `ArbitraryLefschetzHodge`) — NOT free off the pure bigrading — and the two
  purity rows that isolate exactly where the ℙⁿ freeness lives;
* §4 THE ASSEMBLY: `theArbitrarySpine` (the full `GeometricCycleClassSpine`
  at every `(V, A)`), `toAfterGAGA` (a full `ClassicalG0InputsAfterGAGA`
  record from the substrate plus the four law-gates), `toClassicalG0Inputs`,
  the spine field receipt, and the wave-6 closure re-run
  `universal_GSTHypothesis_of_arbitraryG0D` (C-1 + C-2 at the record ⇒ the
  owner's `GSTHypothesis` for the canonical family);
* §5 THE OPERATOR-FREE ROUTES: each functoriality gate is MANUFACTURED from
  the kernel-stability of its native operator (the corpus's
  `ambientOperator` / `gradedAmbientOperator` engines,
  `GSTClassicalHodgeGeometricSpineKernelReduction.lean:152-225`), and each
  gate implies that kernel-stability — the exact obstruction ledger;
* §6 THE ℙⁿ BRIDGE: under the fundamental-class identification seam, the
  arbitrary-`V` gates restrict to the ℙⁿ gates `AmbientGysinData` /
  `AmbientLefschetzData`, and `theAmbientSpine` assembles.

No surjectivity or algebraicity statement occurs anywhere; no field of any
gate says that Hodge classes are algebraic.  ZERO placeholder tokens, ZERO
kernel-bridging tactics, ZERO new axioms.
-/

import Mathlib
import GSTG0DebtPn
import GSTG0GateDischargeGAGA
import GSTClassicalHodgeGeometricSpineKernelReduction

set_option maxHeartbeats 1500000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTProjectiveHodgeBigrading
open GSTG0DebtPn
open GSTG0GateDischargeGAGA
open GSTCanonicalGenuineFamily
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgePrimitivePushforwardNaturality
open GSTClassicalHodgeCrossWeightNativePropagation
open GSTClassicalHodgePrincipalCutSuccessorOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeNativeOperatorCohomologyRealization
open GSTClassicalHodgeGradedNativeCohomologyRealization
open GSTClassicalHodgeGeometricSpineKernelReduction
open GSTUniversalGenuineClosure

namespace GSTG0DArbitraryWorld

/-! ## §0 The A-indexed G0-B/C substrate and the assembled datum -/

/-- **THE A-INDEXED G0-B/C SUBSTRATE.**  The spine-free prefix of
`ClassicalG0InputsAfterGAGA` (`GSTG0GateDischargeGAGA.lean:359-386`): the
ambient projective points gate (G0-A's one named residual) and the two
A-indexed classical fields G0-B (the genuine Hodge bigrading) and G0-C (the
genuine fundamental-class map), each a family over EVERY analytification `A`
of EVERY smooth projective complex scheme.  The spine field of the record is
NOT a field here — it is CONSTRUCTED in §4 from the four law-gates. -/
structure ArbitraryBCInputs where
  /-- The ambient projective points gate (grade: classical-unimplemented;
  the GAGA strike's one named residual). -/
  gate : ProjectivePointsGateData
  /-- **G0-B after GAGA** (grade: classical-unimplemented) — the genuine Hodge
  bigrading of the degree-`2p` rational singular cohomology of every
  analytification of every `V`. -/
  hodgeBigrading :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat),
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p)
  /-- **G0-C after GAGA** (grade: classical-unimplemented) — the genuine
  ℚ-linear fundamental-class map of every analytification of every `V`. -/
  cycleClass :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat),
      codimensionCycles V.X p →ₗ[ℚ]
        RationalSingularCohomology A (2 * p)

/-- **THE ARBITRARY DATUM.**  The `HodgeBigradedBettiData V` assembled from
the substrate at one `(V, A)` — the datum at which every law of this module
is stated.  Reducible so every projection melts at instance transparency (the
`ambientGenuineDatum` cure, `GSTG0DebtPn.lean:194-207`). -/
@[reducible]
noncomputable def arbitraryDatum (D : ArbitraryBCInputs)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) :
    HodgeBigradedBettiData V where
  analytification := A
  hodgeBigrading := fun p => D.hodgeBigrading V A p
  cycleClass := fun p => D.cycleClass V A p

/-- Field receipt: the datum's analytification IS `A` (definitional). -/
theorem arbitraryDatum_analytification (D : ArbitraryBCInputs)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) :
    (arbitraryDatum D V A).analytification = A :=
  rfl

/-- Field receipt: the datum's weight-`p` bigrading IS the substrate's. -/
theorem arbitraryDatum_hodgeBigrading (D : ArbitraryBCInputs)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : Nat) :
    (arbitraryDatum D V A).hodgeBigrading p = D.hodgeBigrading V A p :=
  rfl

/-- Field receipt: the datum's weight-`p` class map IS the substrate's. -/
theorem arbitraryDatum_cycleClass (D : ArbitraryBCInputs)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : Nat) :
    (arbitraryDatum D V A).cycleClass p = D.cycleClass V A p :=
  rfl

/-- The A-indexed datum IS the record's own assembled datum (definitional):
the spine this module builds at `arbitraryDatum D V A` is the spine the
record's `spine` field demands (`GSTG0GateDischargeGAGA.lean:382-386`). -/
theorem arbitraryDatum_eq_record_assembly (D : ArbitraryBCInputs)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) :
    arbitraryDatum D V A =
      ⟨A, fun p => D.hodgeBigrading V A p, fun p => D.cycleClass V A p⟩ :=
  rfl

/-! ## §1 G0-D law 2 at arbitrary V — the Gysin gate -/

/-- **THE GYSIN FUNCTORIALITY GATE AT ARBITRARY V (G0-D law 2,
`CycleClassPushforwardNaturality`).**  For every smooth projective complex
scheme, every analytification, every weight, and every actual scheme
self-map, a cohomological pushforward on the degree-`2p` rational singular
cohomology making the exact Gysin square with the native pushforward cycle
(`smoothProjectiveNativePushforward`, the residue-degree point transport of
`GSTClassicalHodgeProjectivePointTransport.lean:188-194`) commute.  The
arbitrary-`V` lift of `AmbientGysinData` (`GSTG0DebtPn.lean:365-378`).
Grade: classical-unimplemented — the cohomological pushforward (Poincaré
duality / Gysin / trace) and its compatibility with fundamental classes. -/
structure ArbitraryGysinData (D : ArbitraryBCInputs) where
  /-- The cohomological pushforward at each `(V, A, p, f)`. -/
  cohomologyPushforward :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat) (f : V.X ⟶ V.X),
      RationalSingularCohomology A (2 * p) →ₗ[ℚ]
        RationalSingularCohomology A (2 * p)
  /-- The exact Gysin square: the fundamental class of the native pushforward
  cycle equals the cohomological pushforward of the fundamental class. -/
  naturality :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat) (f : V.X ⟶ V.X) (Z : codimensionCycles V.X p),
      D.cycleClass V A p (smoothProjectiveNativePushforward V f p Z) =
        cohomologyPushforward V A p f (D.cycleClass V A p Z)

/-- **G0-D LAW 2 AT ARBITRARY V (`CycleClassPushforwardNaturality`).**  The
gate supplies the primitive functoriality square for the arbitrary datum at
every `(V, A, p, f)`.  (A `def`, not a theorem: the square is a structure
carrying the cohomological operator as DATA — the ℙⁿ CI scar,
`GSTG0DebtPn.lean:382-384`.) -/
noncomputable def arbitrary_pushforward_naturality (D : ArbitraryBCInputs)
    (G : ArbitraryGysinData D) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : Nat) (f : V.X ⟶ V.X) :
    GeometricPushforwardNaturality V (arbitraryDatum D V A) p f :=
  ⟨G.cohomologyPushforward V A p f, G.naturality V A p f⟩

/-- **THE GATE'S COHOMOLOGY OPERATOR IS THE SPINE'S** (definitional): the
spine's pushforward letter operator at `(V, A, p, f)` is the gate's. -/
theorem arbitrary_pushforward_naturality_operator (D : ArbitraryBCInputs)
    (G : ArbitraryGysinData D) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : Nat) (f : V.X ⟶ V.X) :
    (arbitrary_pushforward_naturality D G V A p f).cohomologyPushforward =
      G.cohomologyPushforward V A p f :=
  rfl

/-! ## §2 G0-D law 3 at arbitrary V — the graded Lefschetz gate -/

/-- **THE GRADED LEFSCHETZ GATE AT ARBITRARY V (G0-D law 3,
`GradedLefschetzRealization`).**  For every `(V, A, p)`, a cohomological
operator raising degree by two (classically: cup product with the hyperplane
class), whose square against the geometry-built principal-cut successor
`successorNativeOperator` (`GSTClassicalHodgePrincipalCutSuccessorOperator.lean:177-184`)
is exact on fundamental classes.  The arbitrary-`V` lift of
`AmbientLefschetzData` (`GSTG0DebtPn.lean:398-408`).  Grade:
classical-unimplemented — the hard-Lefschetz/hyperplane realization of the
principal-cut successor. -/
structure ArbitraryLefschetzData (D : ArbitraryBCInputs) where
  /-- The cup-with-hyperplane operator at each `(V, A, p)`. -/
  cup :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat),
      RationalSingularCohomology A (2 * p) →ₗ[ℚ]
        RationalSingularCohomology A (2 * (p + 1))
  /-- The exact realization square: the fundamental class of the principal-cut
  successor cycle is the cup of the fundamental class. -/
  lefschetz :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat) (Z : codimensionCycles V.X p),
      D.cycleClass V A (p + 1) (successorNativeOperator V p Z) =
        cup V A p (D.cycleClass V A p Z)

/-- **G0-D LAW 3 AT ARBITRARY V (`GradedLefschetzRealization`).**  The gate's
cup operator and the geometry-built principal-cut successor form an exact
graded cycle-class operator pair at every `(V, A, p)`.  (A `def`: the pair
carries operators as data — the ℙⁿ CI scar.) -/
noncomputable def arbitrary_principalCutPair (D : ArbitraryBCInputs)
    (L : ArbitraryLefschetzData D) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : Nat) :
    GradedCycleClassOperatorPair V (arbitraryDatum D V A) p (p + 1) :=
  ⟨successorNativeOperator V p, L.cup V A p, L.lefschetz V A p⟩

/-- **G0-D LAW 4 AT ARBITRARY V (the native identification), PROVED.**  The
pair's native side IS the geometry-built principal-cut successor operator —
definitional (the `ambient_principalCutPair_native` twin,
`GSTG0DebtPn.lean:423-428`). -/
theorem arbitrary_principalCutPair_native (D : ArbitraryBCInputs)
    (L : ArbitraryLefschetzData D) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : Nat) :
    (arbitrary_principalCutPair D L V A p).cycleOperator =
      successorNativeOperator V p :=
  rfl

/-- **THE GATE'S CUP OPERATOR IS THE PAIR'S** (definitional). -/
theorem arbitrary_principalCutPair_cohomologyOperator (D : ArbitraryBCInputs)
    (L : ArbitraryLefschetzData D) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : Nat) :
    (arbitrary_principalCutPair D L V A p).cohomologyOperator = L.cup V A p :=
  rfl

/-! ## §3 The two type laws at arbitrary V — gated off the pure bigrading -/

/-- **G0-D LAW 1 AT ARBITRARY V (`AlgebraicCyclesHaveHodgeTypePP`).**  Every
fundamental class of every native codimension-`p` cycle lies in the rational
Hodge fiber.  At ℙⁿ this is FREE (`ambientGenuineDatum_cycleClass_is_hodge`,
the fiber is everything by purity); at arbitrary `V` it is the classical
`(p,p)`-type of algebraic cycles — a NAMED GATE here, grade:
classical-unimplemented. -/
def ArbitraryAlgebraicIsHodge (D : ArbitraryBCInputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (p : Nat) (Z : codimensionCycles V.X p),
    D.cycleClass V A p Z ∈ rationalHodgeSubspace (D.hodgeBigrading V A p)

/-- **G0-D LAW 5 AT ARBITRARY V (`LefschetzPreservesHodgeSectors`).**  The
gate's cup operator preserves the rational Hodge sectors.  At ℙⁿ FREE (the
target sector is everything, `ambient_principalCut_hodge`); at arbitrary `V`
a NAMED GATE, grade: classical-unimplemented (cup with a `(1,1)`-class
preserves bidegrees). -/
def ArbitraryLefschetzHodge (D : ArbitraryBCInputs)
    (L : ArbitraryLefschetzData D) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (p : Nat) (alpha : RationalSingularCohomology A (2 * p)),
    alpha ∈ rationalHodgeSubspace (D.hodgeBigrading V A p) →
      L.cup V A p alpha ∈ rationalHodgeSubspace (D.hodgeBigrading V A (p + 1))

/-- **THE PURITY ROW FOR LAW 1.**  Wherever the rational Hodge fiber of the
substrate bigrading is the whole cohomology group, law 1 is FREE — the exact
ℙⁿ mechanism (`ambientGenuineDatum_cycleClass_is_hodge`), isolated: law 1
costs nothing precisely at fiber-top and is a genuine gate off it. -/
theorem arbitrary_algebraic_is_hodge_of_fiber_top (D : ArbitraryBCInputs)
    (htop : ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat), rationalHodgeSubspace (D.hodgeBigrading V A p) = ⊤) :
    ArbitraryAlgebraicIsHodge D := by
  intro V A p Z
  rw [htop V A p]
  trivial

/-- **THE PURITY ROW FOR LAW 5.**  Wherever every TARGET fiber is the whole
group, law 5 is FREE — the ℙⁿ mechanism (`ambient_principalCut_hodge`). -/
theorem arbitrary_lefschetz_hodge_of_target_fiber_top (D : ArbitraryBCInputs)
    (L : ArbitraryLefschetzData D)
    (htop : ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat), rationalHodgeSubspace (D.hodgeBigrading V A (p + 1)) = ⊤) :
    ArbitraryLefschetzHodge D L := by
  intro V A p alpha halpha
  rw [htop V A p]
  trivial

/-! ## §4 The assembly: the arbitrary spine, the record, the closure payoff -/

/-- **THE G0-D SPINE AT ARBITRARY V (assembled).**  The full
`GeometricCycleClassSpine` of the arbitrary datum at every `(V, A)` under
the four law-gates: the two type laws are the §3 gates, the two
functoriality laws are the §1/§2 gates, and the native identification is
definitional (the `theAmbientSpine` assembly,
`GSTG0DebtPn.lean:451-462`, at arbitrary `V`).  None of the fields says that
all Hodge classes are algebraic. -/
noncomputable def theArbitrarySpine (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) :
    GeometricCycleClassSpine V (arbitraryDatum D V A) where
  algebraic_is_hodge := fun p Z => T1 V A p Z
  pushforward_naturality := fun p f =>
    arbitrary_pushforward_naturality D G V A p f
  principalCutPair := fun p => arbitrary_principalCutPair D L V A p
  principalCutPair_native := by
    intro p
    rfl
  principalCut_hodge := fun p alpha halpha => T5 V A p alpha halpha

/-- The spine family over every `(V, A)`. -/
noncomputable def theArbitrarySpineFamily (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L) :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V),
      GeometricCycleClassSpine V (arbitraryDatum D V A) :=
  fun V A => theArbitrarySpine D T1 G L T5 V A

/-- **THE AFTER-GAGA RECORD, CONSTRUCTED.**  A full
`ClassicalG0InputsAfterGAGA` (`GSTG0GateDischargeGAGA.lean:359-386`) from the
substrate and the four law-gates: the three A-indexed fields are the
substrate's, and the spine field — the G0-D debt at arbitrary `V` — is the
§4 assembly.  Instantiating the substrate's three fields with the classical
constructions and the four gates with the classical laws eliminates the
record debt entirely. -/
noncomputable def toAfterGAGA (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L) :
    ClassicalG0InputsAfterGAGA where
  gate := D.gate
  hodgeBigrading := D.hodgeBigrading
  cycleClass := D.cycleClass
  spine := theArbitrarySpineFamily D T1 G L T5

/-- **THE G0 INPUT RECORD, CONSTRUCTED.**  A full `ClassicalG0Inputs`
(`GSTCanonicalGenuineFamily.lean:124-213`) — the GAGA adapter
`classicalG0InputsOfDischarge` applied to the §4 record.  Reducible so the
closure re-run below sees the record's fields. -/
@[reducible]
noncomputable def toClassicalG0Inputs (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L) :
    ClassicalG0Inputs :=
  classicalG0InputsOfDischarge (toAfterGAGA D T1 G L T5)

/-- **THE SPINE FIELD RECEIPT.**  The canonical family's spine field at `V` —
the field every graph letter `canonicalGraphLetter` rides
(`GSTCanonicalGenuineFamily.lean:275-280`) — IS this module's arbitrary spine
at the GAGA analytification (definitional). -/
theorem toClassicalG0Inputs_spine (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (V : SmoothProjectiveComplexScheme) :
    (toClassicalG0Inputs D T1 G L T5).spine V =
      theArbitrarySpine D T1 G L T5 V (analytificationOfGate D.gate V) :=
  rfl

/-- Field receipt: the record's cycle-class field is the substrate's at the
GAGA analytification (definitional). -/
theorem toClassicalG0Inputs_cycleClass (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (toClassicalG0Inputs D T1 G L T5).cycleClass V p =
      D.cycleClass V (analytificationOfGate D.gate V) p :=
  rfl

/-- **THE CLOSURE PAYOFF AT THE ARBITRARY LEDGER.**  Given the substrate and
the four law-gates, the two closure gates C-1 (`canonical_fiber_finiteness`)
and C-2 (`canonical_live_chart_discharge`) at the constructed record imply
the owner's Universal GST Hypothesis for the canonical family of that record —
one application of `universal_GSTHypothesis_of_gaga`
(`GSTG0GateDischargeGAGA.lean:433-440`).  The record debt (M1) and the
closure gates (M2–M4) are consumed under their exact names. -/
theorem universal_GSTHypothesis_of_arbitraryG0D (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (hC1 : canonical_fiber_finiteness (toClassicalG0Inputs D T1 G L T5))
    (hC2 : canonical_live_chart_discharge (toClassicalG0Inputs D T1 G L T5)) :
    GSTHodgeProofSpine.GSTHypothesis
      (canonicalGenuineFamilyOf (toClassicalG0Inputs D T1 G L T5)) :=
  universal_GSTHypothesis_of_gaga (toAfterGAGA D T1 G L T5) hC1 hC2

/-- **THE MANDATED STAGE-2G LANDING AT THE ARBITRARY LEDGER.** -/
theorem universal_Stage2G_of_arbitraryG0D (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
    (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
    (h : GSTHodgeProofSpine.GSTHypothesis
      (canonicalGenuineFamilyOf (toClassicalG0Inputs D T1 G L T5))) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V
        (canonicalGenuineFamilyOf (toClassicalG0Inputs D T1 G L T5) V) :=
  universal_Stage2G_of_gaga (toAfterGAGA D T1 G L T5) h

/-! ## §5 The operator-free routes: kernel stability manufactures each gate -/

/-- **LAW 2'S OPERATOR-FREE OBSTRUCTION AT ARBITRARY V.**  For every
`(V, A, p, f)`, the native pushforward preserves the kernel of the
fundamental-class map.  By the corpus's exact descent law
(`geometricPushforwardNaturality_nonempty_iff_kernelStable`,
`GSTClassicalHodgeGeometricSpineKernelReduction.lean:152-168`) this is
EQUIVALENT to the existence of a functoriality square — and the square is
MANUFACTURED below with the canonical ambient operator. -/
def ArbitraryPushforwardKernelStable (D : ArbitraryBCInputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (p : Nat) (f : V.X ⟶ V.X),
    KernelStable (H := arbitraryDatum D V A) (smoothProjectiveNativePushforward V f p)

/-- **THE GYSIN GATE, MANUFACTURED FROM KERNEL STABILITY.**  The canonical
ambient operator of the kernel-stable native pushforward
(`ambientOperator`, `GSTClassicalHodgeNativeOperatorCohomologyRealization.lean:158-191`)
satisfies the exact Gysin square.  The classical content of the gate is
thereby split: kernel stability (the obstruction) plus the identification of
the manufactured operator with the classical Gysin pushforward (which the
spine interface does not see). -/
noncomputable def ArbitraryGysinData.ofKernelStable (D : ArbitraryBCInputs)
    (K : ArbitraryPushforwardKernelStable D) : ArbitraryGysinData D where
  cohomologyPushforward := fun V A p f =>
    ambientOperator (H := arbitraryDatum D V A) (smoothProjectiveNativePushforward V f p) (K V A p f)
  naturality := fun V A p f Z =>
    (cycleClass_ambientOperator (H := arbitraryDatum D V A) (smoothProjectiveNativePushforward V f p)
      (K V A p f) Z).symm

/-- **THE GATE IMPLIES THE OBSTRUCTION.**  Every functoriality square forces
kernel stability of its native operator (`GeometricPushforwardNaturality.kernelStable`). -/
theorem ArbitraryGysinData.kernelStable (D : ArbitraryBCInputs)
    (G : ArbitraryGysinData D) : ArbitraryPushforwardKernelStable D :=
  fun V A p f => (arbitrary_pushforward_naturality D G V A p f).kernelStable

/-- **THE EXISTENCE FORM OF LAW 2 AT ONE `(V, A, p, f)`.**  A functoriality
square exists iff the native pushforward is kernel-stable iff the finite
relations among genuine point classes are preserved — the geometry-first
criterion, with no ambient cohomology map supplied. -/
theorem arbitrary_pushforwardNaturality_nonempty_iff_kernelStable
    (D : ArbitraryBCInputs) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : Nat) (f : V.X ⟶ V.X) :
    Nonempty (GeometricPushforwardNaturality V (arbitraryDatum D V A) p f) ↔
      KernelStable (H := arbitraryDatum D V A) (smoothProjectiveNativePushforward V f p) :=
  geometricPushforwardNaturality_nonempty_iff_kernelStable (H := arbitraryDatum D V A) p f

/-- The finite-point-relation form of the same criterion. -/
theorem arbitrary_pushforwardNaturality_nonempty_iff_finitePointRelations
    (D : ArbitraryBCInputs) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : Nat) (f : V.X ⟶ V.X) :
    Nonempty (GeometricPushforwardNaturality V (arbitraryDatum D V A) p f) ↔
      FinitePointClassRelationsPreserved (H := arbitraryDatum D V A) p f :=
  geometricPushforwardNaturality_nonempty_iff_finitePointRelations
    (H := arbitraryDatum D V A) p f

/-- **LAW 3'S OPERATOR-FREE OBSTRUCTION AT ARBITRARY V.**  For every
`(V, A, p)`, the geometry-built principal-cut successor preserves the graded
kernel of the fundamental-class map. -/
def ArbitraryPrincipalCutKernelStable (D : ArbitraryBCInputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : Nat),
    GradedKernelStable (H := arbitraryDatum D V A) (successorNativeOperator V p)

/-- **THE LEFSCHETZ GATE, MANUFACTURED FROM GRADED KERNEL STABILITY.**  The
canonical graded ambient operator of the kernel-stable successor
(`gradedAmbientOperator`,
`GSTClassicalHodgeGradedNativeCohomologyRealization.lean:109-143`) satisfies
the exact realization square against the geometry-built successor.  The
classical content of the gate: graded kernel stability (the obstruction) plus
the identification of the manufactured operator with cup-the-hyperplane. -/
noncomputable def ArbitraryLefschetzData.ofKernelStable (D : ArbitraryBCInputs)
    (K : ArbitraryPrincipalCutKernelStable D) : ArbitraryLefschetzData D where
  cup := fun V A p =>
    gradedAmbientOperator (H := arbitraryDatum D V A) (successorNativeOperator V p) (K V A p)
  lefschetz := fun V A p Z =>
    (cycleClass_gradedAmbientOperator (H := arbitraryDatum D V A) (successorNativeOperator V p)
      (K V A p) Z).symm

/-- **THE GATE IMPLIES THE OBSTRUCTION.**  Every graded pair with the native
side forces graded kernel stability of the successor
(`principalCut_kernelStable_of_pair`). -/
theorem ArbitraryLefschetzData.kernelStable (D : ArbitraryBCInputs)
    (L : ArbitraryLefschetzData D) : ArbitraryPrincipalCutKernelStable D :=
  fun V A p => principalCut_kernelStable_of_pair (H := arbitraryDatum D V A) p
    (arbitrary_principalCutPair D L V A p) (arbitrary_principalCutPair_native D L V A p)

/-- **THE EXISTENCE FORM OF LAW 3 AT ONE `(V, A, p)`.**  A graded pair with
the native side exists iff the successor is graded-kernel-stable. -/
theorem arbitrary_principalCutPair_nonempty_iff_kernelStable
    (D : ArbitraryBCInputs) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : Nat) :
    (∃ T : GradedCycleClassOperatorPair V (arbitraryDatum D V A) p (p + 1),
      T.cycleOperator = successorNativeOperator V p) ↔
      GradedKernelStable (H := arbitraryDatum D V A) (successorNativeOperator V p) :=
  principalCutPair_nonempty_iff_kernelStable (H := arbitraryDatum D V A) p

/-- **THE SPINE FROM THE KERNEL-LEVEL LEDGER.**  The full arbitrary spine
from law 1, the two kernel-stability families, and law 5 at the manufactured
Lefschetz gate — the kernel-reduced record's ambient-world twin
(`KernelReducedGeometricCycleClassSpine`, `GSTClassicalHodgeGeometricSpineKernelReduction.lean:273-307`). -/
noncomputable def theArbitrarySpineOfKernelStable (D : ArbitraryBCInputs)
    (T1 : ArbitraryAlgebraicIsHodge D) (K2 : ArbitraryPushforwardKernelStable D)
    (K3 : ArbitraryPrincipalCutKernelStable D)
    (T5 : ArbitraryLefschetzHodge D (ArbitraryLefschetzData.ofKernelStable D K3))
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) :
    GeometricCycleClassSpine V (arbitraryDatum D V A) :=
  theArbitrarySpine D T1 (ArbitraryGysinData.ofKernelStable D K2)
    (ArbitraryLefschetzData.ofKernelStable D K3) T5 V A

/-! ## §6 The ℙⁿ bridge: the ambient gates are the restrictions of the arbitrary gates -/

/-- **THE FUNDAMENTAL-CLASS IDENTIFICATION SEAM (the W2-S5 packaging seam at
the ambient worlds).**  The ℙⁿ gate's fundamental class
(`AmbientLinearSubspaceClassData.fundamentalClass`) IS the substrate's
cycle-class field at the ambient world and its wave-8 analytification.  A
pure identification premise between two "the fundamental class" maps — zero
Hodge content; the seam every canonical-family row at a model world rides
(AUDIT-W1G R2 / AUDIT-W2I R6). -/
def AmbientFundamentalClassSeam (D : ArbitraryBCInputs)
    (D' : AmbientLinearSubspaceClassData) : Prop :=
  ∀ (n p : Nat), D'.fundamentalClass n p =
    D.cycleClass (projectiveWorld n) (projectiveWorldAnalytification n) p

/-- **THE ℙⁿ GYSIN GATE IS THE AMBIENT RESTRICTION.**  Under the seam, the
arbitrary gate's pushforward at the ambient world IS an `AmbientGysinData`:
the two gates are the same square, read at `V := projectiveWorld n`. -/
noncomputable def ArbitraryGysinData.toAmbient (D : ArbitraryBCInputs)
    (G : ArbitraryGysinData D) (D' : AmbientLinearSubspaceClassData)
    (hcl : AmbientFundamentalClassSeam D D') : AmbientGysinData D' where
  cohomologyPushforward := fun n p f =>
    G.cohomologyPushforward (projectiveWorld n) (projectiveWorldAnalytification n) p f
  naturality := by
    intro n p f Z
    rw [hcl n p]
    exact G.naturality (projectiveWorld n) (projectiveWorldAnalytification n) p f Z

/-- **THE ℙⁿ LEFSCHETZ GATE IS THE AMBIENT RESTRICTION.**  Under the seam,
the arbitrary gate's cup operator at the ambient world IS an
`AmbientLefschetzData`. -/
noncomputable def ArbitraryLefschetzData.toAmbient (D : ArbitraryBCInputs)
    (L : ArbitraryLefschetzData D) (D' : AmbientLinearSubspaceClassData)
    (hcl : AmbientFundamentalClassSeam D D') : AmbientLefschetzData D' where
  cup := fun n p => L.cup (projectiveWorld n) (projectiveWorldAnalytification n) p
  lefschetz := by
    intro n p Z
    rw [hcl n (p + 1), hcl n p]
    exact L.lefschetz (projectiveWorld n) (projectiveWorldAnalytification n) p Z

/-- **THE AMBIENT SPINE FROM THE ARBITRARY GATES.**  Under the seam, the
ℙⁿ spine assembly `theAmbientSpine` fires on the two restrictions — the
ℙⁿ layer's two functoriality gates are supplied by the arbitrary ledger
(the ℙⁿ type laws stay the proved purity rows). -/
noncomputable def ambientSpineOfArbitrary (D : ArbitraryBCInputs)
    (G : ArbitraryGysinData D) (L : ArbitraryLefschetzData D)
    (D' : AmbientLinearSubspaceClassData) (hcl : AmbientFundamentalClassSeam D D')
    (n : Nat) : GeometricCycleClassSpine (projectiveWorld n) (ambientGenuineDatum n D') :=
  theAmbientSpine n D' (ArbitraryGysinData.toAmbient D G D' hcl)
    (ArbitraryLefschetzData.toAmbient D L D' hcl)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check ArbitraryBCInputs
#check arbitraryDatum
#check arbitraryDatum_analytification
#check arbitraryDatum_hodgeBigrading
#check arbitraryDatum_cycleClass
#check arbitraryDatum_eq_record_assembly
#check ArbitraryGysinData
#check arbitrary_pushforward_naturality
#check arbitrary_pushforward_naturality_operator
#check ArbitraryLefschetzData
#check arbitrary_principalCutPair
#check arbitrary_principalCutPair_native
#check arbitrary_principalCutPair_cohomologyOperator
#check ArbitraryAlgebraicIsHodge
#check ArbitraryLefschetzHodge
#check arbitrary_algebraic_is_hodge_of_fiber_top
#check arbitrary_lefschetz_hodge_of_target_fiber_top
#check theArbitrarySpine
#check theArbitrarySpineFamily
#check toAfterGAGA
#check toClassicalG0Inputs
#check toClassicalG0Inputs_spine
#check toClassicalG0Inputs_cycleClass
#check universal_GSTHypothesis_of_arbitraryG0D
#check universal_Stage2G_of_arbitraryG0D
#check ArbitraryPushforwardKernelStable
#check ArbitraryGysinData.ofKernelStable
#check ArbitraryGysinData.kernelStable
#check arbitrary_pushforwardNaturality_nonempty_iff_kernelStable
#check arbitrary_pushforwardNaturality_nonempty_iff_finitePointRelations
#check ArbitraryPrincipalCutKernelStable
#check ArbitraryLefschetzData.ofKernelStable
#check ArbitraryLefschetzData.kernelStable
#check arbitrary_principalCutPair_nonempty_iff_kernelStable
#check theArbitrarySpineOfKernelStable
#check AmbientFundamentalClassSeam
#check ArbitraryGysinData.toAmbient
#check ArbitraryLefschetzData.toAmbient
#check ambientSpineOfArbitrary

#print axioms arbitraryDatum_analytification
#print axioms arbitraryDatum_hodgeBigrading
#print axioms arbitraryDatum_cycleClass
#print axioms arbitraryDatum_eq_record_assembly
#print axioms arbitrary_pushforward_naturality
#print axioms arbitrary_pushforward_naturality_operator
#print axioms arbitrary_principalCutPair
#print axioms arbitrary_principalCutPair_native
#print axioms arbitrary_principalCutPair_cohomologyOperator
#print axioms arbitrary_algebraic_is_hodge_of_fiber_top
#print axioms arbitrary_lefschetz_hodge_of_target_fiber_top
#print axioms theArbitrarySpine
#print axioms theArbitrarySpineFamily
#print axioms toAfterGAGA
#print axioms toClassicalG0Inputs
#print axioms toClassicalG0Inputs_spine
#print axioms toClassicalG0Inputs_cycleClass
#print axioms universal_GSTHypothesis_of_arbitraryG0D
#print axioms universal_Stage2G_of_arbitraryG0D
#print axioms ArbitraryGysinData.ofKernelStable
#print axioms ArbitraryGysinData.kernelStable
#print axioms arbitrary_pushforwardNaturality_nonempty_iff_kernelStable
#print axioms arbitrary_pushforwardNaturality_nonempty_iff_finitePointRelations
#print axioms ArbitraryLefschetzData.ofKernelStable
#print axioms ArbitraryLefschetzData.kernelStable
#print axioms arbitrary_principalCutPair_nonempty_iff_kernelStable
#print axioms theArbitrarySpineOfKernelStable
#print axioms ArbitraryGysinData.toAmbient
#print axioms ArbitraryLefschetzData.toAmbient
#print axioms ambientSpineOfArbitrary

end GSTG0DArbitraryWorld

end -- noncomputable section

/-!
MODULE STATUS (W3-C — M1: G0-D laws 2 and 3 at arbitrary V, delivered in
gate form with the assembly and both operator-free routes).

CONSTRUCTED (zero placeholder tokens, zero kernel-bridging tactics, zero new
axioms; expected axiom set for every receipt above:
`[propext, Classical.choice, Quot.sound]`):

* the A-indexed G0-B/C substrate `ArbitraryBCInputs` and the assembled datum
  `arbitraryDatum` (§0, reducible, definitional receipts);
* `ArbitraryGysinData` — law 2 at arbitrary V — and its derived
  `GeometricPushforwardNaturality` (§1);
* `ArbitraryLefschetzData` — law 3 at arbitrary V — its derived
  `GradedCycleClassOperatorPair`, and law 4 definitional (§2);
* the two type laws as named gates plus the two purity rows isolating the
  ℙⁿ freeness (§3);
* `theArbitrarySpine`, `toAfterGAGA`, `toClassicalG0Inputs`, the spine field
  receipt, and the closure payoff `universal_GSTHypothesis_of_arbitraryG0D`
  (§4);
* the kernel-stability obstruction ledger: `ArbitraryGysinData.ofKernelStable`
  / `ArbitraryLefschetzData.ofKernelStable` (the gates MANUFACTURED from
  kernel stability), the converse implications, and the two existence iff
  theorems (§5);
* the ℙⁿ bridge under the fundamental-class seam: `ArbitraryGysinData.toAmbient`,
  `ArbitraryLefschetzData.toAmbient`, `ambientSpineOfArbitrary` (§6).

OPEN (named, graded, with routes — the NOTES ledger): the classical
instantiation of the four gates at arbitrary V (G0-B/C substrate + laws
1, 2, 3, 5); the identification of the manufactured operators with the
classical Gysin pushforward / hyperplane cup; the seam
`AmbientFundamentalClassSeam`.

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTG0DArbitraryWorld"` after
`"GSTQuadricRulingLetterSupply"` at lakefile.toml:2169) and of
`GSTSourceConstructionLib` (lakefile.toml:2230) + the long-lane trigger list
(gst-source-construction.yml:33); regenerate the inventory
(scripts/gst-proof/import-map.py).  Import cone: Mathlib + `GSTG0DebtPn` +
`GSTG0GateDischargeGAGA` + `GSTClassicalHodgeGeometricSpineKernelReduction`
(all spine-lib roots or in their cones) — no `GSTTwelvePoint*`, no
`GSTHypothesisSpanning*`, no `GSTDegenerateFamilyRefutation`.
-/
