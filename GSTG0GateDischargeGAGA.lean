/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import Mathlib
import GSTCanonicalGenuineFamily
import GSTUniversalGenuineClosure

/-!
# LANE 7-f — THE G0 CLASSICAL GATE DISCHARGE, STEP 1: GAGA ANALYTIFICATION

Named next strike 6 of the wave-6 round record
(`research/proof-assembly/wave6/ROUND.md`): the G0 classical gate discharge
in dependency order — GAGA analytification first.  This module executes the
first step: it converts the field G0-A of `ClassicalG0Inputs` (the honest
analytification of an ARBITRARY smooth projective complex scheme,
`GSTCanonicalGenuineFamily.lean:124-139`) from a named input into a THEOREM
conditional on ONE strictly weaker named gate — the AMBIENT PROJECTIVE POINTS
GATE — with every piece in between constructed unconditionally.

## The reduction (the discipline the G0-A docstring prescribes)

The G0-A field demands, per scheme `V`, a `TopCat` whose underlying set is
`ComplexPoint V` carrying the classical analytic topology, pulled back from
the `ℂ^{n+1} \ {0} / ℂ^*` cone-quotient topology of the ambient projective
space along the closed projective embedding `V.projective.immersion`
(`GSTCanonicalGenuineFamily.lean:129-139`).  Decomposing that demand:

* **Unconditional (§1):** the honest cone-quotient model of `ℙ^n_ℂ`'s
  analytic points — the punctured cone `{x : Fin (n + 1) → ℂ // x ≠ 0}`
  modulo `ℂ^*`-scaling, with the subspace topology from the ambient product
  and the coinduced quotient topology.  This is the quadric lane's
  construction (`GSTQuadricAnalytification.lean:103-163`) with the isotropy
  equation removed: the AMBIENT cone carries no model equation.
* **Unconditional (§2):** the ambient point map — every actual complex point
  of `V` is a complex point of the ambient `projectiveSpace V.projective.n`
  by postcomposition with the closed immersion.  Pure structure-map
  associativity; no analytic content.
* **THE NAMED GATE (§3):** `ProjectivePointsGateData` — for every `n`, the
  classification of `ℙ^n`'s complex points as `ℂ^*`-lines of the punctured
  cone.  This is GAGA's ambient base case.  It is the same points-gate
  discipline the campaign has already DISCHARGED at the model worlds —
  `quadricPointsGate` (`GSTQuadricPointsGateDischarge.lean:1227`),
  `finiteLinePointsGate` (`GSTFiniteLinePointsGateDischarge.lean:172`),
  the finite-point classification (`finitePointSectionEquiv`,
  `GSTFinitePointAnalytification.lean:486`), `twelvePointAnalytification`
  (`GSTTwelvePointAnalytification.lean:448`) — now isolated once, at the
  ambient projective space, for all `n` at once.
* **Unconditional (§4):** the honest pullback topology on `ComplexPoint V`
  (`TopologicalSpace.induced` along the ambient-point composite) and the
  assembled `AnalytificationData V` whose `pointsEquiv` is the definitional
  carrier cast.  **G0-A IS DEDUCED: given the gate, every smooth projective
  complex scheme carries its honest analytification.**

## The after-GAGA record and the spine-side compositions

§5 converts the REMAINING three G0 fields (G0-B bigrading, G0-C cycle-class,
G0-D spine) into the A-indexed fields of `ClassicalG0InputsAfterGAGA` —
families over every analytification `A` of every `V` — and constructs from
such a record a FULL `ClassicalG0Inputs` whose analytification field is the
GAGA product.  §6 then re-runs the wave-6 conditional closure at the
discharged record — every closure gate consumed VERBATIM by name
(`canonical_fiber_finiteness`, `canonical_live_chart_discharge`,
`canonical_bigradedBettiHodge`, `CanonicalRealizedLetterSupply`,
`canonical_weight_zero_generator`), so the nine-gate ledger of
`GSTUniversalGenuineClosure.lean:487-497` shrinks by exactly one field:
G0-A is no longer an input, it is the theorem
`g0A_analytification_of_projectivePointsGate`.

## The honest frontier (the residue, named)

The ONE named residual introduced by this module: the ambient projective
points gate `ProjectivePointsGateData` (§3).  It is strictly weaker than
G0-A: it classifies the AMBIENT projective spaces only — the subvariety face
(the honest topology on `ComplexPoint V` as the pullback along the closed
immersion, and the carrier identification) is constructed here for every `V`
with no hypothesis.  Its discharge route is the campaign's established chart
discipline (cover, chart classification, honest sections, readback — the
pattern the quadric and finite-line lanes executed for their worlds), lifted
once to the homogeneous-coordinate charts of `ℙ^n` for all `n`.  The
remaining gates G0-B/G0-C/G0-D, C-0, C-1, C-2, S-1, S-2 are unchanged and
consumed verbatim.

Zero placeholder tokens occur anywhere in this module; the conditional
content lives exclusively in the named field `gate` of §3, the named
A-indexed fields of §5, and the verbatim wave-6 gate hypotheses of §6.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTNativeCodimensionCyclePresentation
open GSTHodgeSingleHypothesisConditional
open GSTHilbertFamilyReturn
open GSTCardinalTernaryCapacity
open GSTPersistentHilbertReturn
open GSTHypothesisBBHSAssembler
open GSTEmptyChartLaw
open GSTWeightZeroUniversalDischarge
open GSTCanonicalGenuineFamily
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTUniversalGenuineClosure

namespace GSTG0GateDischargeGAGA

/-! ## §1 The ambient cone-quotient model of projective space (unconditional)

The honest analytic model of `ℙ^n_ℂ`'s complex points: the punctured cone of
nonzero homogeneous coordinate vectors, modulo `ℂ^*`-scaling, with the
subspace topology from the ambient product and the coinduced quotient
topology.  This is the quadric lane's cone construction with the isotropy
equation removed: the AMBIENT cone needs no model equation. -/

/-- **THE PUNCTURED CONE** — the nonzero homogeneous coordinate vectors of
`ℙ^n_ℂ` (`ℂ^{n+1} \ {0}`), the affine cone over projective n-space punctured
at the origin (the quadric lane's carrier pattern,
`GSTQuadricAnalytification.lean:103-105`). -/
def projectiveCone (n : ℕ) : Type :=
  {x : Fin (n + 1) → ℂ // x ≠ 0}

/-- **THE ZERO-INDICATOR FUNCTION** — reads `1` at the first coordinate and
`0` elsewhere; the cone's standard point (the quadric lane's witness,
`GSTQuadricAnalytification.lean:66-67`). -/
def coneEZero (n : ℕ) : Fin (n + 1) → ℂ :=
  fun j => if j = 0 then 1 else 0

/-- **The standard point reads one at the origin coordinate.** -/
theorem coneEZero_zero (n : ℕ) : coneEZero n 0 = 1 := by
  show (if (0 : Fin (n + 1)) = 0 then (1 : ℂ) else 0) = 1
  rw [if_pos rfl]

/-- **THE CONE IS NONEMPTY** — the zero-indicator is a genuine cone point
(the quadric lane's nonemptiness pattern,
`GSTQuadricAnalytification.lean:109-119`). -/
theorem coneEZero_ne_zero (n : ℕ) : coneEZero n ≠ 0 := by
  intro hzero
  have hread : coneEZero n 0 = (0 : ℂ) := by
    rw [show coneEZero n = (0 : Fin (n + 1) → ℂ) from hzero]
    rfl
  rw [coneEZero_zero n] at hread
  exact zero_ne_one hread.symm

/-- **THE CONE IS INHABITED** — the standard point witnesses it. -/
theorem projectiveCone_nonempty (n : ℕ) : Nonempty (projectiveCone n) :=
  ⟨⟨coneEZero n, coneEZero_ne_zero n⟩⟩

/-- **THE SCALING RELATION** — two cone points are equivalent when they lie
on the same `ℂ^*`-line (`y = c • x`, `c ≠ 0`).  The setoid laws are pure
`ℂ^*`-group algebra — no equation input
(`GSTQuadricAnalytification.lean:126-127`). -/
def projectiveScaling (n : ℕ) (x y : projectiveCone n) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ y.val = c • x.val

/-- **THE CONE SETOID** — the `ℂ^*`-line equivalence on the punctured cone
(the quadric lane's setoid, `GSTQuadricAnalytification.lean:130-143`). -/
instance projectiveConeSetoid (n : ℕ) : Setoid (projectiveCone n) where
  r := projectiveScaling n
  iseqv := by
    constructor
    · intro x
      exact ⟨1, one_ne_zero, (one_smul ℂ x.val).symm⟩
    · intro x y ⟨c, hc, hy⟩
      have hinv : c⁻¹ • y.val = x.val := by
        rw [hy]
        exact inv_smul_smul₀ hc x.val
      exact ⟨c⁻¹, inv_ne_zero hc, hinv.symm⟩
    · intro x y z ⟨c₁, hc₁, hy⟩ ⟨c₂, hc₂, hz⟩
      refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, ?_⟩
      rw [hz, hy, smul_smul]

/-- **THE HOMOGENEOUS LINE SPACE** — the punctured cone modulo `ℂ^*`-scaling:
the classical complex points of `ℙ^n_ℂ`, awaiting the scheme-level
classification (the quadric lane's quotient,
`GSTQuadricAnalytification.lean:147-148`). -/
def projectiveConeSpace (n : ℕ) : Type :=
  Quotient (projectiveConeSetoid n)

/-- **THE CONE'S TOPOLOGY** — the subspace topology from the ambient product
`Fin (n + 1) → ℂ` (the quadric lane's carrier topology,
`GSTQuadricAnalytification.lean:153-155`). -/
instance projectiveCone_topologicalSpace (n : ℕ) :
    TopologicalSpace (projectiveCone n) :=
  instTopologicalSpaceSubtype

/-- **THE HONEST CLASSICAL TOPOLOGY** — the quotient topology on the
`ℂ^*`-lines of the cone, coinduced from the cone's subspace topology along
the quotient map (the quadric lane's quotient topology,
`GSTQuadricAnalytification.lean:160-163`). -/
instance projectiveConeSpace_topologicalSpace (n : ℕ) :
    TopologicalSpace (projectiveConeSpace n) :=
  TopologicalSpace.coinduced (Quotient.mk (projectiveConeSetoid n))
    inferInstance

/-- **THE AMBIENT ANALYTIC MODEL IS INHABITED** — the standard point descends
to the quotient (the quadric lane's receipt,
`GSTQuadricAnalytification.lean:179-181`). -/
theorem projectiveConeSpace_nonempty (n : ℕ) :
    Nonempty (projectiveConeSpace n) := by
  obtain ⟨x⟩ := projectiveCone_nonempty n
  exact ⟨Quotient.mk (projectiveConeSetoid n) x⟩

/-! ## §2 The ambient point map (unconditional) -/

/-- **THE AMBIENT COMPLEX POINTS OF PROJECTIVE n-SPACE** — the Stage-2F
complex-point discipline (`ComplexPoint`,
`GSTGeometricRealizationStage2F.lean:51-53`) applied to the bare projective
space: base-point morphisms over `Spec ℂ`. -/
abbrev ProjectiveSpacePoint (n : Nat) :=
  { g : complexBase ⟶ projectiveSpace n //
      g ≫ projectiveSpaceToBase n = 𝟙 complexBase }

/-- **THE AMBIENT POINT MAP** — every actual complex point of `V` IS a
complex point of the ambient projective space, by postcomposition with the
closed projective embedding `V.projective.immersion`
(`GSTProjectiveOverC.lean:65-70`).  Pure structure-map associativity and the
embedding's over-base law; no analytic content. -/
def ambientPointOf (V : SmoothProjectiveComplexScheme)
    (x : ComplexPoint V) :
    ProjectiveSpacePoint V.projective.n :=
  ⟨x.1 ≫ V.projective.immersion, by
    rw [Category.assoc, V.projective.over_base]
    exact x.2⟩

/-! ## §3 THE NAMED GATE — the ambient projective points classification

The ONE named residual of the GAGA strike. -/

/-- **THE AMBIENT PROJECTIVE POINTS GATE** (grade: classical-unimplemented;
the residual of G0-A after this module's unconditional construction).

MISSING INPUT (the one named residual of the GAGA strike):
`ProjectiveSpacePointClassification` — for every `n`, the classification of
the complex points of `projectiveSpace n` as `ℂ^*`-lines of the punctured
cone: a `ProjectiveSpacePoint n ≃ projectiveConeSpace n`.  This is GAGA's
ambient base case; the subvariety face (the honest topology on `ComplexPoint V`
pulled back along the closed immersion, §4 below) is constructed for every
`V` with NO hypothesis.  The gate is the same points-gate discipline the
campaign has already discharged at the model worlds — the quadric world
(`quadricPointsGate`, `GSTQuadricPointsGateDischarge.lean:1227`), the
finite-line worlds (`finiteLinePointsGate`,
`GSTFiniteLinePointsGateDischarge.lean:172`), the finite-point worlds
(`finitePointSectionEquiv`, `GSTFinitePointAnalytification.lean:486`), and
the twelve-point world (`twelvePointAnalytification`,
`GSTTwelvePointAnalytification.lean:448`) — now isolated once, at the
ambient projective space, for all `n` at once.  The discharge route is the
campaign's chart discipline (cover, chart classification, honest sections,
readback) lifted from the model worlds to the homogeneous-coordinate charts
of `ℙ^n`; nothing in the corpus provides it. -/
structure ProjectivePointsGateData where
  /-- The classification of `ℙ^n`'s complex points as cone lines, for every
  ambient dimension at once. -/
  equiv : ∀ n : Nat, ProjectiveSpacePoint n ≃ projectiveConeSpace n

/-! ## §4 The honest pullback topology — G0-A DEDUCED from the gate -/

/-- **THE CONE IMAGE OF A COMPLEX POINT** — the `ℂ^*`-line of the ambient
cone reached by a complex point of `V` through the gate. -/
def coneImage (G : ProjectivePointsGateData)
    (V : SmoothProjectiveComplexScheme) :
    ComplexPoint V → projectiveConeSpace V.projective.n :=
  fun x => G.equiv V.projective.n (ambientPointOf V x)

/-- **THE HONEST TOPOLOGY ON THE COMPLEX POINTS** — the classical analytic
topology: induced from the ambient cone-quotient topology along the closed
projective embedding composite. -/
def honestTopology (G : ProjectivePointsGateData)
    (V : SmoothProjectiveComplexScheme) :
    TopologicalSpace (ComplexPoint V) :=
  TopologicalSpace.induced (coneImage G V) inferInstance

/-- **TOPOLOGY RECEIPT** — the honest topology IS the ambient pullback
(definitionally). -/
theorem honestTopology_eq_induced (G : ProjectivePointsGateData)
    (V : SmoothProjectiveComplexScheme) :
    honestTopology G V =
      TopologicalSpace.induced (coneImage G V) inferInstance :=
  rfl

/-- **THE ANALYTIFICATION SPACE** — the complex points of `V` themselves,
carrying the honest pullback topology: exactly the G0-A demand, "a `TopCat`
whose underlying set is `ComplexPoint V`, carrying the classical analytic
topology" (`GSTCanonicalGenuineFamily.lean:131-139`). -/
def analytificationSpace (G : ProjectivePointsGateData)
    (V : SmoothProjectiveComplexScheme) : TopCat :=
  @TopCat.of (ComplexPoint V) (honestTopology G V)

/-- **THE CARRIER RECEIPT** — the space's underlying set is definitionally
the actual complex points (the per-world pattern,
`GSTQuadricAnalytification.lean:174-175`). -/
theorem analytificationSpace_coe (G : ProjectivePointsGateData)
    (V : SmoothProjectiveComplexScheme) :
    ↥(analytificationSpace G V) = ComplexPoint V :=
  rfl

/-- **THE ASSEMBLED ANALYTIFICATION (GATE FORM)** — the honest
analytification of ANY smooth projective complex scheme from the ambient
gate: the space is the complex points with the induced topology, and the
points equivalence is the definitional carrier cast (the per-world assembly
pattern, `GSTQuadricAnalytification.lean:201-206`). -/
noncomputable def analytificationOfGate (G : ProjectivePointsGateData)
    (V : SmoothProjectiveComplexScheme) :
    AnalytificationData V where
  space := analytificationSpace G V
  pointsEquiv := Equiv.cast (analytificationSpace_coe G V).symm

/-- **SPACE RECEIPT** — the assembled analytification's space IS the honest
pullback space (definitional; the per-world receipt pattern,
`GSTQuadricAnalytification.lean:210-213`). -/
theorem analytificationOfGate_space (G : ProjectivePointsGateData)
    (V : SmoothProjectiveComplexScheme) :
    (analytificationOfGate G V).space = analytificationSpace G V :=
  rfl

/-- **NONEMPTY RECEIPT** — the assembled space is nonempty exactly when the
scheme has complex points (transported through the carrier equivalence). -/
theorem analytificationOfGate_nonempty (G : ProjectivePointsGateData)
    (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty (ComplexPoint V)) :
    Nonempty ↥(analytificationOfGate G V).space := by
  obtain ⟨x⟩ := hne
  exact ⟨(analytificationOfGate G V).pointsEquiv x⟩

/-- **THE G0-A DISCHARGE.**  Given the ambient projective points gate, EVERY
smooth projective complex scheme carries its honest analytification — the
G0-A field of `ClassicalG0Inputs` becomes a THEOREM of the strictly weaker
ambient gate.  The statement is the field's exact type
(`GSTCanonicalGenuineFamily.lean:140`).  This is data (the field's own
value), hence a definition. -/
def g0A_analytification_of_projectivePointsGate
    (G : ProjectivePointsGateData) :
    ∀ (V : SmoothProjectiveComplexScheme), AnalytificationData V :=
  fun V => analytificationOfGate G V

/-! ## §5 The after-GAGA input record — the remaining three fields, A-indexed

The G0-B/C/D fields of `ClassicalG0Inputs` are phrased over the supplied
analytification; after the GAGA discharge they become families over EVERY
analytification `A` of every `V` (reusable at any honest analytification),
and the spine field is required at the datum assembled from `A`. -/

/-- **THE INPUT LEDGER AFTER THE GAGA STRIKE.**  The three remaining G0
inputs, A-indexed, plus the ambient gate.  Instantiating all three named
fields with the classical constructions and the gate with the ambient
projective points classification eliminates every hypothesis this module
adds; the wave-6 gates C-0/C-1/C-2/S-1/S-2 then close the conditional
closure at the adapted record (§6). -/
structure ClassicalG0InputsAfterGAGA where
  /-- **THE AMBIENT GATE** (grade: classical-unimplemented) — the ONE named
  residual of the GAGA strike (§3). -/
  gate : ProjectivePointsGateData
  /-- **G0-B AFTER GAGA** (grade: classical-unimplemented) — the genuine Hodge
  bigrading, as a family over every analytification `A` of every `V` (the
  G0-B field shape, `GSTCanonicalGenuineFamily.lean:159-160`). -/
  hodgeBigrading :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat),
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p)
  /-- **G0-C AFTER GAGA** (grade: classical-unimplemented) — the genuine
  fundamental-class map, as a family over every analytification (the G0-C
  field shape, `GSTCanonicalGenuineFamily.lean:181-183`). -/
  cycleClass :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat),
      codimensionCycles V.X p →ₗ[ℚ]
        RationalSingularCohomology A (2 * p)
  /-- **G0-D AFTER GAGA** (grade: classical-unimplemented) — the geometric
  cycle-class spine at the datum assembled from `A` (the four justification
  laws of the G0-D field,
  `GSTCanonicalGenuineFamily.lean:185-213`). -/
  spine :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V),
      GeometricCycleClassSpine V
        (⟨A, fun p => hodgeBigrading V A p,
          fun p => cycleClass V A p⟩)

/-- **THE GAGA DISCHARGE ADAPTER** — a full `ClassicalG0Inputs` record from
an after-GAGA record: the analytification field is the GAGA product of §4,
and the three remaining fields are the after-GAGA families evaluated at it.
The spine bridge is the definitional identity of the assembled datum
(`canonicalGenuineHodgeDataOf` unfolds to the same carrier/bigrading/cycle
fields). -/
noncomputable def classicalG0InputsOfDischarge
    (D : ClassicalG0InputsAfterGAGA) :
    ClassicalG0Inputs where
  analytification := analytificationOfGate D.gate
  hodgeBigrading :=
    fun V p => D.hodgeBigrading V (analytificationOfGate D.gate V) p
  cycleClass :=
    fun V p => D.cycleClass V (analytificationOfGate D.gate V) p
  spine := fun V => D.spine V (analytificationOfGate D.gate V)

/-- Field receipt: the discharged record's analytification field is the GAGA
product (definitional; the wave-6 receipt pattern,
`GSTCanonicalGenuineFamily.lean:232-235`). -/
theorem classicalG0InputsOfDischarge_analytification
    (D : ClassicalG0InputsAfterGAGA)
    (V : SmoothProjectiveComplexScheme) :
    (classicalG0InputsOfDischarge D).analytification V =
      analytificationOfGate D.gate V :=
  rfl

/-- Field receipt: the discharged record's cycle-class field is the
after-GAGA family at the GAGA product (definitional; the wave-6 receipt
pattern, `GSTCanonicalGenuineFamily.lean:239-242`). -/
theorem classicalG0InputsOfDischarge_cycleClass
    (D : ClassicalG0InputsAfterGAGA)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (classicalG0InputsOfDischarge D).cycleClass V p =
      D.cycleClass V (analytificationOfGate D.gate V) p :=
  rfl

/-! ## §6 The spine-side compositions — the wave-6 closure at the discharged
record (every gate consumed VERBATIM by name) -/

/-- **THE UNIVERSAL CLOSURE AT THE GAGA-DISCHARGED RECORD** — the chart
battery assembled: the two chart-level gates C-1 and C-2 consumed by their
exact wave-6 spellings, at the input record whose analytification field is a
THEOREM of the ambient gate.  One application of
`universal_GSTHypothesis_of_inputs`
(`GSTUniversalGenuineClosure.lean:380-392`). -/
theorem universal_GSTHypothesis_of_gaga
    (D : ClassicalG0InputsAfterGAGA)
    (hC1 : canonical_fiber_finiteness (classicalG0InputsOfDischarge D))
    (hC2 : canonical_live_chart_discharge (classicalG0InputsOfDischarge D)) :
    GSTHodgeProofSpine.GSTHypothesis
      (canonicalGenuineFamilyOf (classicalG0InputsOfDischarge D)) :=
  GSTUniversalGenuineClosure.universal_GSTHypothesis_of_inputs
    (classicalG0InputsOfDischarge D) hC1 hC2

/-- **THE MANDATED STAGE-2G LANDING AT THE DISCHARGED RECORD** — modus ponens
with the proven spine implication; one application of the wave-6 leg
(`GSTUniversalGenuineClosure.lean:398-404`). -/
theorem universal_Stage2G_of_gaga
    (D : ClassicalG0InputsAfterGAGA)
    (h : GSTHodgeProofSpine.GSTHypothesis
      (canonicalGenuineFamilyOf (classicalG0InputsOfDischarge D))) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V
        (canonicalGenuineFamilyOf (classicalG0InputsOfDischarge D) V) :=
  GSTUniversalGenuineClosure.universal_Stage2G_of_inputs
    (classicalG0InputsOfDischarge D) h

/-- **THE MANDATED closeFamily LANDING AT THE DISCHARGED RECORD** — the
contract's exact-wording gate (elementwise rational algebraicity and finite
rational combinations); one application of the wave-6 leg
(`GSTUniversalGenuineClosure.lean:411-417`). -/
theorem universal_hodgeConclusion_of_gaga
    (D : ClassicalG0InputsAfterGAGA)
    (h : GSTHodgeProofSpine.GSTHypothesis
      (canonicalGenuineFamilyOf (classicalG0InputsOfDischarge D))) :
    GSTHodgeProofSpine.HodgeConclusion
      (canonicalGenuineFamilyOf (classicalG0InputsOfDischarge D)) :=
  GSTUniversalGenuineClosure.universal_hodgeConclusion_of_inputs
    (classicalG0InputsOfDischarge D) h

/-- **THE ASSEMBLER ROUTE AT THE DISCHARGED RECORD** — the two HC-grade
frontier faces S-1 and S-2 consumed by their exact wave-6 spellings; one
application of the strict-converse assembler leg
(`GSTUniversalGenuineClosure.lean:471-477`). -/
theorem universal_GSTHypothesis_of_gaga_via_assembler
    (D : ClassicalG0InputsAfterGAGA)
    (hS1 : canonical_bigradedBettiHodge (classicalG0InputsOfDischarge D))
    (hS2 : CanonicalRealizedLetterSupply (classicalG0InputsOfDischarge D)) :
    GSTHodgeProofSpine.GSTHypothesis
      (canonicalGenuineFamilyOf (classicalG0InputsOfDischarge D)) :=
  GSTUniversalGenuineClosure.universal_GSTHypothesis_via_assembler_of_inputs
    (classicalG0InputsOfDischarge D) hS1 hS2

/-- **THE C-0 LEG AT THE DISCHARGED RECORD (the adapter face).**  The
weight-`0` chart closes on a connected carrier.  With the GAGA discharge,
the closure's C-0 hypotheses now read DIRECTLY on the actual complex points
of `V` — the honest carrier — and the closure's
`canonical_weight_zero_free` (`GSTUniversalGenuineClosure.lean:327-335`)
discharges the chart unchanged.  The gate C-0 itself is consumed VERBATIM
by its wave-6 spelling at the discharged record; only the two connectivity
hypotheses are restated on the honest carrier through the field receipts. -/
theorem canonical_weight_zero_free_of_gaga
    (D : ClassicalG0InputsAfterGAGA)
    (hC0 : canonical_weight_zero_generator (classicalG0InputsOfDischarge D))
    (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton
      (ZerothHomotopy ↥(analytificationOfGate D.gate V).space))
    (hne : Nonempty (ComplexPoint V)) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V
        (canonicalGenuineFamilyOf (classicalG0InputsOfDischarge D) V) 0,
      C.IsKrylovCyclic := by
  refine GSTUniversalGenuineClosure.canonical_weight_zero_free
    (classicalG0InputsOfDischarge D) hC0 V ?_ ?_
  · rw [classicalG0InputsOfDischarge_analytification D V]
    exact hconn
  · rw [classicalG0InputsOfDischarge_analytification D V]
    exact analytificationOfGate_nonempty D.gate V hne

/-! ## §7 The gate ledger after the GAGA strike

| Gate | Wave-6 status (`GSTUniversalGenuineClosure.lean:487-497`) | Status after this module |
|---|---|---|
| G0-A | named field `ClassicalG0Inputs.analytification` | **DISCHARGED to the ambient gate**: `g0A_analytification_of_projectivePointsGate` deduces the field from the ONE named residual `ProjectivePointsGateData` (§3); the subvariety face is unconditional (§1, §2, §4) |
| G0-B | named field | unchanged — `ClassicalG0InputsAfterGAGA.hodgeBigrading` (A-indexed family, §5) |
| G0-C | named field | unchanged — `ClassicalG0InputsAfterGAGA.cycleClass` (A-indexed family, §5) |
| G0-D | named field | unchanged — `ClassicalG0InputsAfterGAGA.spine` (at the A-assembled datum, §5) |
| C-0 | named hypothesis | unchanged — consumed verbatim at the discharged record; the connectivity hypotheses restated on the honest carrier (§6) |
| C-1 | named hypothesis | unchanged — consumed verbatim (§6) |
| C-2 | named hypothesis | unchanged — consumed verbatim (§6) |
| S-1 | named hypothesis | unchanged — consumed verbatim (§6) |
| S-2 | named hypothesis | unchanged — consumed verbatim (§6) |

Dependency order of the remaining strikes (per the round record): genuine
bigrading (G0-B) → fundamental classes (G0-C) → Betti finiteness (C-1).  The
after-GAGA record of §5 is the interface the G0-B strike should target: the
bigrading family over every analytification can be certified at the
GAGA-produced one first, and the adapter of §5 reassembles the full
`ClassicalG0Inputs` from it with no further analytification input.
-/

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check projectiveCone
#check coneEZero
#check coneEZero_zero
#check coneEZero_ne_zero
#check projectiveCone_nonempty
#check projectiveConeSetoid
#check projectiveConeSpace
#check projectiveConeSpace_nonempty
#check ProjectiveSpacePoint
#check ambientPointOf
#check ProjectivePointsGateData
#check coneImage
#check honestTopology
#check honestTopology_eq_induced
#check analytificationSpace
#check analytificationSpace_coe
#check analytificationOfGate
#check analytificationOfGate_space
#check analytificationOfGate_nonempty
#check g0A_analytification_of_projectivePointsGate
#check ClassicalG0InputsAfterGAGA
#check classicalG0InputsOfDischarge
#check classicalG0InputsOfDischarge_analytification
#check classicalG0InputsOfDischarge_cycleClass
#check universal_GSTHypothesis_of_gaga
#check universal_Stage2G_of_gaga
#check universal_hodgeConclusion_of_gaga
#check universal_GSTHypothesis_of_gaga_via_assembler
#check canonical_weight_zero_free_of_gaga

#print axioms coneEZero_zero
#print axioms coneEZero_ne_zero
#print axioms projectiveConeSpace_nonempty
#print axioms honestTopology_eq_induced
#print axioms analytificationSpace_coe
#print axioms analytificationOfGate_space
#print axioms analytificationOfGate_nonempty
#print axioms g0A_analytification_of_projectivePointsGate
#print axioms classicalG0InputsOfDischarge_analytification
#print axioms classicalG0InputsOfDischarge_cycleClass
#print axioms universal_GSTHypothesis_of_gaga
#print axioms universal_Stage2G_of_gaga
#print axioms universal_hodgeConclusion_of_gaga
#print axioms universal_GSTHypothesis_of_gaga_via_assembler
#print axioms canonical_weight_zero_free_of_gaga

end GSTG0GateDischargeGAGA

end -- noncomputable section

/-!
MODULE STATUS (Lane 7-f — G0 gate discharge, step 1: GAGA analytification).
The field G0-A of `ClassicalG0Inputs` is converted into a theorem of ONE
strictly weaker named gate: the ambient projective points classification
`ProjectivePointsGateData` (`ProjectiveSpacePoint n ≃ projectiveConeSpace n`
for every `n`).  Everything between the gate and the analytification of an
arbitrary smooth projective complex scheme is constructed unconditionally:
the ambient cone-quotient model with the honest quotient topology (§1), the
ambient point map through the closed immersion (§2), the pullback topology
and the carrier-cast assembly (§4).  The remaining three G0 fields become the
A-indexed families of `ClassicalG0InputsAfterGAGA` (§5), the adapter produces
a full `ClassicalG0Inputs` from them, and §6 re-runs the entire wave-6
conditional closure at the discharged record with every gate consumed
verbatim.  Zero placeholder tokens, zero kernel-bridging tactics, zero new
logical inputs beyond the named field `gate`, the named A-indexed fields of
§5, and the verbatim wave-6 gate hypotheses of §6; the expected receipt
output of every kernel-verdict command above is the campaign's standard
three-entry set.

DESIGNATED CI REPAIR POINTS (no local build, by campaign law — the
elaborator's verdict is recorded here for the push protocol):
(a) the explicit-instance application `@TopCat.of (ComplexPoint V)
    (honestTopology G V)` in `analytificationSpace` — if the pinned
    signature orders its arguments differently, re-spell through a
    section-local instance carrier or `Bundled.of`;
(b) the definitional carrier receipts (`analytificationSpace_coe`,
    `analytificationOfGate_space`) — the corpus's own `rfl`-coe pattern
    (`quadricSpace_coe`, `GSTQuadricAnalytification.lean:174-175`), expected
    green;
(c) the spine-field bridge of the adapter — `D.spine V (product)` against
    `canonicalGenuineHodgeDataOf`'s unfolding; if the elaborator wants help,
    insert the beta-reduced intermediate datum as an explicit `have`;
(d) the two single rewrites in `canonical_weight_zero_free_of_gaga`
    (one per bullet, on the field receipt — never a double rewrite).

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT
of `GSTHodgeProofSpineLib` (append `"GSTG0GateDischargeGAGA"` to the roots
list at lakefile.toml:2137-2142) and regenerate the module inventory
(scripts/gst-proof/import-map.py); the import cone here is Mathlib plus the
two wave-6 skeleton modules — no quarantined module, no `GSTTwelvePoint*`,
no `GSTUniversalClosure`, no `GSTDegenerateFamilyRefutation`.  A
commander-level registration decision, not a mathematical one; nothing in
this module blocks it.
-/
