/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTHodgeProofSpine
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-!
# G0 — THE CANONICAL GENUINE HODGE-DATA FAMILY (Wave 6, task 6-e: hypothesis form)

The acceptance contract (`research/proof-assembly/target-contract.md`, G0 row)
demands an INDEPENDENTLY JUSTIFIED canonical `HodgeBigradedBettiData V` family:
for every smooth projective complex scheme `V`, the datum built from V's ACTUAL
rational singular cohomology and V's ACTUAL algebraic-cycle class map — no
twelve-cell seed, no surrogate carrier, no new geometric axioms.

The Stage-2G structure (`GSTGeometricRealizationStage2G.lean:126-137`) leaves
exactly three genuine geometric inputs visible:

* `analytification : AnalytificationData V` — Stage 2F's honest analytic
  topology on the actual complex points (the only genuinely new analytic datum,
  `GSTGeometricRealizationStage2F.lean:60-63`);
* `hodgeBigrading : ∀ p, HodgeBigrading … (2 * p)` — the genuine Hodge
  decomposition in even degrees, from which the rational `(p,p)` subspace is
  DERIVED (never supplied);
* `cycleClass : ∀ p, codimensionCycles V.X p →ₗ[ℚ] … (2 * p)` — the genuine
  algebraic-cycle class map into actual rational singular cohomology;

plus the independent-justification spine G0-D, the interface
`GeometricCycleClassSpine` (`GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92`).

**HYPOTHESIS FORM (converted from the Wave D gated draft by task 6-e).**
This module contains ZERO placeholder gaps.  Each of the four missing
mathematical inputs is converted into an EXPLICIT NAMED HYPOTHESIS: a field of
the parameter structure `ClassicalG0Inputs`, labeled with its exact grade
(classical-unimplemented).  Every theorem below is CONDITIONAL — it holds for
every `inp : ClassicalG0Inputs`, pending classical instantiation of the named
fields.  No new geometric axiom is introduced anywhere; the module is honest
assembly certified under explicit named hypothesis gates.

Status ledger for the four inputs in the current branch (verified at HEAD
`06bc960`; unchanged since the draft was written at `0135c834`):

* G0-A (analytification), grade classical-unimplemented: CONSTRUCTED only for
  the fixed model worlds — `quadricAnalytificationUnconditional`
  (`GSTQuadricPointsGateDischarge.lean:1237`), `finiteLineAnalytification`
  (`GSTFiniteLineAnalytification.lean:414`), `finitePointAnalytification`
  (`GSTFinitePointAnalytification.lean:497`), `twelvePointAnalytification`
  (`GSTTwelvePointAnalytification.lean:449`) — each manufactured through an
  explicit per-world points gate.  No construction for an arbitrary
  `SmoothProjectiveComplexScheme` exists anywhere in the campaign
  (`research/proof-assembly/wave4/CLOSURE.md`: "No total honest family (G0) is
  constructed anywhere in the campaign").
* G0-B (Hodge bigrading), grade classical-unimplemented: the per-world
  assemblies (e.g. `quadricHodgeData`, `GSTQuadricHodgeData.lean:865-887`)
  synthesize the bigrading from SUPPLIED seed functionals and ruling classes;
  the genuine Hodge decomposition of a general smooth projective carrier is not
  in the corpus.
* G0-C (cycle-class map), grade classical-unimplemented: the corpus has the
  geometry LAWS as an interface (`GeometricCycleClassSpine`,
  `GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92`) and the proof that
  the zero map is NOT acceptable (`GSTDegenerateFamilyRefutation`, quarantined
  wrong-target module — its zero-cycle-class countermodel is the reason G0-C
  needs the genuine construction); the actual fundamental-class construction is
  not in the corpus.
* G0-D (spine), grade classical-unimplemented: the four justification laws are
  standard classical formalism, not yet constructed for the canonical datum.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

namespace GSTCanonicalGenuineFamily

/-! ## §1 The green assembly from three named parameter functions

The pure assembly that builds one `HodgeBigradedBettiData V` from the three
classical input functions.  It is defined BEFORE `ClassicalG0Inputs` so that
the structure's `spine` field can reference the assembled datum of its own
first three fields (the type-dependency is one-directional: fields → datum →
spine; no cyclic reference occurs). -/

/-- The canonical genuine Hodge datum of one smooth projective complex scheme,
assembled from three explicitly supplied classical input functions: the honest
analytification, the genuine Hodge bigrading, the genuine cycle-class map.
Pure assembly — no additional content, no synthetic convenience, no
placeholder gap. -/
noncomputable def canonicalGenuineHodgeDataOf
    (analytification : ∀ (V : SmoothProjectiveComplexScheme), AnalytificationData V)
    (hodgeBigrading : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology (analytification V) (2 * p)) (2 * p))
    (cycleClass : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      codimensionCycles V.X p →ₗ[ℚ]
        RationalSingularCohomology (analytification V) (2 * p))
    (V : SmoothProjectiveComplexScheme) :
    HodgeBigradedBettiData V where
  analytification := analytification V
  hodgeBigrading := hodgeBigrading V
  cycleClass := cycleClass V

/-! ## §2 The named classical input parameters (the G0 hypothesis gates) -/

/-- **THE G0 INPUT LEDGER.**  The four explicit named classical input
parameters of the canonical genuine family — the entire classical debt of the
G0 row of the acceptance contract, packaged as structure fields so that every
downstream theorem is CONDITIONAL on an explicit `inp : ClassicalG0Inputs`.
Instantiating all four fields with the classical constructions eliminates every
hypothesis gate of this module and of `GSTUniversalGenuineClosure` at once;
until then, each field is a named, grade-labeled hypothesis.

The field order matters: `hodgeBigrading` and `cycleClass` depend on
`analytification` (their target cohomology is that of the supplied
analytification), and `spine` depends on all three through
`canonicalGenuineHodgeDataOf` (§1) — the assembled datum, not any re-assembly. -/
structure ClassicalG0Inputs where
  /-- **G0-A. THE HONEST ANALYTIFICATION** (grade: classical-unimplemented).
  The complex-analytic space of the actual complex points of `V`, with the
  classical analytic topology.

  MISSING INPUT (HYPOTHESIS G0-A, classical-unimplemented):
  `AnalytificationOfSmoothProjectiveComplexScheme` — Serre's GAGA construction
  of the analytification `V^an` for an ARBITRARY smooth projective complex
  scheme: a `TopCat` whose underlying set is `ComplexPoint V`, carrying the
  classical analytic topology (e.g. pulled back from the
  `ℂ^{n+1} \ {0} / ℂ^*` cone-quotient topology of the ambient projective space
  along the closed projective embedding `V.projective.immersion`, the
  discipline that `GSTQuadricAnalytification.lean:196-206` executes for the
  quadric model worlds).  Generalizing the per-world points-gate discipline
  (`QuadricPointsGate m := ComplexPoint (quadricWorld m) ≃ QuadricSpace m`)
  from the fixed model worlds to arbitrary `V` is the missing bridge piece. -/
  analytification : ∀ (V : SmoothProjectiveComplexScheme), AnalytificationData V

  /-- **G0-B. THE GENUINE HODGE BIGRADING** (grade: classical-unimplemented).
  For every codimension weight `p`, the actual Hodge decomposition of the
  degree-`2p` rational singular cohomology of the honest analytification:
  complex submodules `H^(a, 2p-a)`, `0 ≤ a ≤ 2p`, independent and spanning
  the complexification.

  MISSING INPUT (HYPOTHESIS G0-B, classical-unimplemented):
  `HodgeDecompositionOfSmoothProjectiveComplexScheme` — the Hodge decomposition
  theorem for smooth projective complex varieties: singular ↔ de Rham comparison
  (GAGA + the de Rham theorem), the hypercohomology of the holomorphic de Rham
  complex with its Hodge filtration, and the `E_1`-degeneration for smooth
  projective carriers; packaged as a `HodgeBigrading` over the ACTUAL rational
  singular cohomology groups, so that `ppComponent p` IS the true `H^(p,p)` and
  `rationalHodgeSubspace` IS the true space of rational `(p,p)` classes.  Stage
  2G deliberately leaves this as visible classical input
  (`GSTGeometricRealizationStage2G.lean:30-36`); conjugation symmetry
  `H^(a,b) bar = H^(b,a)` is deliberately NOT required by the structure. -/
  hodgeBigrading : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    HodgeBigrading (RationalSingularCohomology (analytification V) (2 * p)) (2 * p)

  /-- **G0-C. THE GENUINE ALGEBRAIC-CYCLE CLASS MAP** (grade:
  classical-unimplemented).  For every codimension weight `p`, the ℚ-linear
  fundamental-class map from the native codimension-`p` algebraic cycles of
  `V.X` into the actual degree-`2p` rational singular cohomology of the honest
  analytification.

  MISSING INPUT (HYPOTHESIS G0-C, classical-unimplemented):
  `FundamentalClassOfCodimensionPCycle` — the fundamental class
  `cl(W) ∈ H^{2p}(V^an, ℚ)` of each integral codimension-`p` subvariety
  `W ⊆ V.X` (construction route: smooth `W` ⇒ the orientation class of the
  analytic manifold `W^an`; general `W` ⇒ Chow's lemma + Gysin pushforward, or
  `c_1` of the line bundle `𝒪(W)` for Cartier `W` plus the projective splitting
  formula), extended ℚ-linearly to `codimensionCycles V.X p` (additivity of
  fundamental classes).  This is the map whose surjectivity onto the rational
  `(p,p)` classes is the Hodge conjecture; the map itself is classical and must
  NOT be assumed surjective here.  The zero map is refuted as a G0 candidate by
  `GSTDegenerateFamilyRefutation.noOrbitLawForZeroCycleClass` (quarantined
  module — wrong target, untouched; the countermodel is the reason G0-C must
  be the genuine construction). -/
  cycleClass : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology (analytification V) (2 * p)

  /-- **G0-D. THE GEOMETRIC CYCLE-CLASS SPINE OF THE CANONICAL FAMILY** (grade:
  classical-unimplemented).  The standard functorial/type laws that distinguish
  the genuine classical cycle-class construction from an arbitrary placeholder
  — the interface `GeometricCycleClassSpine`
  (`GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92`) — asserted for the
  datum assembled from the first three fields.  This is the
  "independently justified" content of G0: the laws are standard properties of
  the classical formalism, and none of them says that all Hodge classes are
  algebraic.

  MISSING INPUTS (HYPOTHESIS G0-D, classical-unimplemented), one per spine
  artery:
  * `algebraic_is_hodge` ← `AlgebraicCyclesHaveHodgeTypePP`: the fundamental
    class of an algebraic codimension-`p` cycle has Hodge type `(p,p)`
    (classical: Chern roots of the normal bundle are `(1,1)`-type classes;
    Kähler identities).  This is the seed-side enabler of the whole campaign:
    it certifies every genuine cycle class as an admissible certificate seed.
  * `pushforward_naturality` ← `CycleClassPushforwardNaturality`: the genuine
    functoriality square of `cl` under proper self-maps (Gysin compatibility).
  * `principalCutPair` + `principalCutPair_native` ←
    `GradedLefschetzRealization`: cup product with the hyperplane class
    realizes the graded principal-cut successor on the native side (the exact
    commuting square consumed by
    `GSTClassicalHodgePrincipalCutSuccessorOperator`).
  * `principalCut_hodge` ← `LefschetzPreservesHodgeSectors`: cup product with
    the `(1,1)` hyperplane class preserves the Hodge sectors. -/
  spine : ∀ (V : SmoothProjectiveComplexScheme),
    GeometricCycleClassSpine V
      (canonicalGenuineHodgeDataOf analytification hodgeBigrading cycleClass V)

/-! ## §3 THE CANONICAL FAMILY (GREEN assembly of the input fields) -/

/-- **THE G0 FAMILY.**  The canonical genuine `HodgeDataFamily` of the
acceptance contract, from an explicit input record: for every smooth projective
complex scheme, the datum built from the actual rational singular cohomology
of the supplied honest analytification and the actual supplied algebraic
cycle-class map.  This is the family over which the universal closure
(`GSTUniversalGenuineClosure.lean`) quantifies — never `∀ data` (that literal
form is refuted by `not_forall_data_GSTHypothesis` for the DEGENERATE family,
which is not this one). -/
def canonicalGenuineFamilyOf (inp : ClassicalG0Inputs) :
    GSTHodgeProofSpine.HodgeDataFamily :=
  fun V => canonicalGenuineHodgeDataOf inp.analytification inp.hodgeBigrading
    inp.cycleClass V

/-- Field receipt: the analytification of the canonical datum is the honest
analytification field G0-A of the input record (definitional). -/
theorem canonicalGenuineFamilyOf_analytification (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) :
    (canonicalGenuineFamilyOf inp V).analytification = inp.analytification V :=
  rfl

/-- Field receipt: the cycle-class map of the canonical datum is the genuine
fundamental-class map field G0-C of the input record (definitional). -/
theorem canonicalGenuineFamilyOf_cycleClass (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (canonicalGenuineFamilyOf inp V).cycleClass p = inp.cycleClass V p :=
  rfl

/-! ## §4 What the spine field immediately certifies (GREEN given the inputs) -/

/-- Every genuine algebraic codimension-`p` cycle of `V.X` has a Hodge-type
cycle class in the canonical family — the seed-side enabler, straight from the
justification spine field G0-D (`GeometricCycleClassSpine.algebraic_is_hodge`).
Conditional on the named spine hypothesis; no placeholder gap. -/
theorem canonical_algebraic_is_hodge (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (Z : codimensionCycles V.X p) :
    (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) :=
  (inp.spine V).algebraic_is_hodge p Z

/-- Every genuine point-cycle class of the canonical family is Hodge
(the `pointClass_is_hodge` extraction of the spine field G0-D).  Conditional on
the named spine hypothesis; no placeholder gap. -/
theorem canonical_pointClass_is_hodge (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p) :
    (canonicalGenuineFamilyOf inp V).cycleClass p
      (codimensionPointCycle V.X p x) ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) :=
  (inp.spine V).pointClass_is_hodge p x

/-- **THE GRAPH-LETTER ADAPTER (GREEN given the spine field).**  Every actual
scheme endomorphism of `V` over `Spec ℂ` yields a genuine realized closed
correspondence of the canonical family at every weight — the letters from
which the operator supply of the closure skeleton is to be assembled
(`graphRealized`, `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:162-173`).
Hodge-compatibility of the letter is NOT claimed here: it is part of the
live-chart supply frontier (`GSTUniversalGenuineClosure`, HYPOTHESIS S-2). -/
noncomputable def canonicalGraphLetter (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme)
    (f : GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V)
    (p : Nat) :
    RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p :=
  RealizedFiniteClosedCorrespondence.graphRealized (inp.spine V) f

/-! ## §5 The family-side hypothesis ledger

| Input | Grade | Gate | Consumed by |
|---|---|---|---|
| G0-A `AnalytificationOfSmoothProjectiveComplexScheme` | classical-unimplemented | `ClassicalG0Inputs.analytification` | every assembly below (`canonicalGenuineHodgeDataOf`, `canonicalGenuineFamilyOf`) |
| G0-B `HodgeDecompositionOfSmoothProjectiveComplexScheme` | classical-unimplemented | `ClassicalG0Inputs.hodgeBigrading` | every assembly below |
| G0-C `FundamentalClassOfCodimensionPCycle` | classical-unimplemented | `ClassicalG0Inputs.cycleClass` | every assembly below |
| G0-D `AlgebraicCyclesHaveHodgeTypePP` + the three functoriality/Lefschetz laws | classical-unimplemented | `ClassicalG0Inputs.spine` | `canonical_algebraic_is_hodge`, `canonical_pointClass_is_hodge`, `canonicalGraphLetter` |

The five closure-side gates (C-0, C-1, C-2, S-1, S-2) are ledgered in
`GSTUniversalGenuineClosure.lean`. -/

/-! ## Receipts (hypothesis form: no placeholder gap anywhere in this module) -/

#check canonicalGenuineHodgeDataOf
#check ClassicalG0Inputs
#check canonicalGenuineFamilyOf
#check canonicalGraphLetter
#print axioms canonicalGenuineFamilyOf_analytification
#print axioms canonicalGenuineFamilyOf_cycleClass
#print axioms canonical_algebraic_is_hodge
#print axioms canonical_pointClass_is_hodge

end GSTCanonicalGenuineFamily

end -- noncomputable section

/-!
MODULE STATUS (Wave 6, task 6-e — G0 canonical family, HYPOTHESIS FORM).
Converted from the Wave D gated draft: the four formerly placeholder-guarded
declarations (G0-A `canonicalAnalytification`, G0-B `canonicalHodgeBigrading`,
G0-C `canonicalCycleClass`, G0-D `canonicalSpine`) are now the four named
fields of `ClassicalG0Inputs`; everything else is definitional assembly or
one-application extraction.  ZERO placeholder tokens, ZERO kernel-bridging
tactics, ZERO new axioms; expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.  REGISTRATION NOTE for the push
protocol (WAVE2 §P): register as a NEW ROOT of `GSTHodgeProofSpineLib` (append
`"GSTCanonicalGenuineFamily"` to the roots list at lakefile.toml:2137-2142)
and regenerate the module inventory (scripts/gst-proof/import-map.py); the
import cone here is Mathlib + the spine cone (`GSTHodgeProofSpine`) + the
closed-correspondence algebra — no `GSTTwelvePoint*`, no
`GSTHypothesisSpanning*`, no `GSTDegenerateFamilyRefutation`, no
`GSTUniversalClosure`.  A commander-level registration decision, not a
mathematical one; nothing in this module blocks it.
-/
