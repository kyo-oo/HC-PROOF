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

Status ledger for the four inputs (CORRECTED at HEAD `56a171b` (over `e3dcaca`) per
AUDIT-W2I orders R5/R1 — the wave-6 draft's G0-A row below was STALE, dead
since wave 8; the true dependency-ordered last mile is the M1-M5 map at the
end of this ledger):

* G0-A (analytification): **DISCHARGED AT ARBITRARY `V`** (wave 8; the
  ledger debt is DEAD — do not re-strike this front).
  `GSTProjectivePointsGate.g0A_analytification_unconditional (V) :
  AnalytificationData V` (`GSTProjectivePointsGate.lean:1940`), the
  unconditional constructor through the ambient projective points gate
  (`g0A_analytification_of_projectivePointsGate`,
  `GSTG0GateDischargeGAGA.lean:341-344`); re-certified in the subsumption
  ledger (`GSTUniversalClosureHodgeSubsumption.lean:57-59, :349`).  The
  per-world constructions remain as the historical route (each manufactured
  through an explicit per-world points gate):
  `quadricAnalytificationUnconditional`
  (`GSTQuadricPointsGateDischarge.lean:1237`), `finiteLineAnalytification`
  (`GSTFiniteLineAnalytification.lean:414`), `finitePointAnalytification`
  (`GSTFinitePointAnalytification.lean:497`), `twelvePointAnalytification`
  (`GSTTwelvePointAnalytification.lean:449`).  The structure field below
  STAYS a field (it is the record interface every downstream theorem
  consumes); its debt grade flips to DISCHARGED — the total honest family
  is still not a term, but only because of G0-B/C/D, never again because of
  G0-A.
* G0-B (Hodge bigrading), grade classical-unimplemented: OPEN at arbitrary
  `V` (route: singular↔de Rham + `E_1`-degeneration, packaged as
  `HodgeBigrading` over the ACTUAL rational singular cohomology; the
  A-indexed form is `ClassicalG0InputsAfterGAGA.hodgeBigrading`,
  `GSTG0GateDischargeGAGA.lean:366-370`).  CLOSED AT ℙⁿ UNDER THE NAMED
  GATE `AmbientProjectiveCohomologyData` (`GSTG0DebtPn.lean:141-149`:
  finrank 1 for `p ≤ n`, vanishing above — classical-unimplemented).  At
  the model worlds the per-world assemblies (e.g. `quadricHodgeData`,
  `GSTQuadricHodgeData.lean:865-887`) synthesize the bigrading from
  SUPPLIED seed functionals and ruling classes — not the true decomposition.
* G0-C (cycle-class map), grade classical-unimplemented: OPEN at arbitrary
  `V` (route: orientation class of the smooth analytic manifold / Chow's
  lemma + Gysin in general, ℚ-linearly extended; the A-indexed form is
  `ClassicalG0InputsAfterGAGA.cycleClass`,
  `GSTG0GateDischargeGAGA.lean:372-378`).  CLOSED AT ℙⁿ UNDER THE NAMED
  GATE `AmbientLinearSubspaceClassData` (`GSTG0DebtPn.lean` §2), its
  weight-0 slot pinned to the PROVED wave-11 augmentation; further proved
  fragments: the weight-0 augmentation row at the ambient worlds
  (`GSTAmbientWeightZeroAugmentation`, consumed by
  `GSTWeightZeroGateDischarge`) and the finite-point `zeroCycleClass`
  (`GSTAssemblyIntegration.lean:157-158`).  The zero map is refuted as a
  G0-C candidate (`GSTDegenerateFamilyRefutation`, quarantined
  wrong-target module — its zero-cycle-class countermodel is the reason
  G0-C needs the genuine construction).
* G0-D (spine), grade classical-unimplemented: OPEN at arbitrary `V` (the
  A-indexed field `ClassicalG0InputsAfterGAGA.spine`,
  `GSTG0GateDischargeGAGA.lean:380-387`).  AT ℙⁿ: laws 1 and 5 are PROVED
  (free at the pure `(p,p)` bigrading — `ambientGenuineDatum_cycleClass_is_hodge`
  and `ambient_principalCut_hodge`, `GSTG0DebtPn.lean` §3); laws 2 and 3
  are the named gates `AmbientGysinData` / `AmbientLefschetzData`
  (`GSTG0DebtPn.lean:53-93`).

**THE LAST MILE — the debt's true name and order (AUDIT-W2I §6, order R1):
"G0-B/C/D (the record) + C-1 + C-2", M1 first.**  The universal assembly
consumes six named hypotheses; a "C-1 + C-2" last-mile ledger is FALSE —
it omits the record entirely and grades the target as a gate.

* M1 — THE RECORD: G0-B, G0-C, G0-D at arbitrary `V` (the three open rows
  above).  The canonical family does not exist as a term until they are
  built; everything downstream is relative to this row.
* M2 — C-1 at arbitrary `V`: per-world degree-`2p` rational cohomology
  finite-dimensionality (classical; GAGA + coherence/cell decomposition).
  The F-1 reduction `canonical_fiber_finiteness_of_per_world_finiteness`
  is green (`GSTBettiFinitenessGate.lean` §5); the residual is exactly
  `FiniteBettiNumbersOfSmoothProjectiveCarrier`.  Zero Hodge content.
* M3 — C-2's HODGE FACE at every live chart (HC-grade — the campaign's core
  target): the chart-level Hodge statement (or the monogenic disjunct) at
  every finitely-based chart of the record's family.  CERTIFIED to be the
  rational Hodge conjecture for this family by `hodge_of_closure_gates`
  (`GSTUniversalClosureHodgeSubsumption.lean:266-271`); the collapse
  `liveCapacityChart_iff` (`GSTLiveChartCollapse.lean:147-215`) strips the
  worldtrace dress; the W2-E toll (`GSTArbitraryWorldReturnLaw.lean`)
  proves the gate's live branch FORCES chart-HC.  No non-HC route exists.
* M4 — C-2's SUPPLY FACE at every rank ≥ 2 live chart (operator-grade,
  S-2's fold twin): Hodge-compatible realized letters whose operator span
  contains `successorFold` at some basis.  The arbitrary-world gates are
  GL-1 `CanonicalGraphLetterHodgeLiaison` + GL-2
  `CanonicalShiftLetterSupply` (`GSTCanonicalGraphLetterSupply.lean` §3);
  the instrument is LANDED at the finite-line weight-1 chart (the wave-23
  letter/operator/fold chain).
* M5 — THE ASSEMBLY AND BOTH LANDINGS: GREEN, zero debt
  (`universal_GSTHypothesis_of_inputs`, `universal_Stage2G_of_inputs`,
  `universal_hodgeConclusion_of_inputs` in `GSTUniversalGenuineClosure`;
  the per-chart constructor + universal assembly shape in
  `GSTPerChartCertificate`).

Dependency: M1 → {M2, M3, M4} → M5.  M3 is the target; M4 is independent
in content, jointly consumed.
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
  /-- **G0-A. THE HONEST ANALYTIFICATION** (grade: DISCHARGED at arbitrary
  `V`, wave 8 — see the status ledger above; the field itself remains the
  record interface every downstream theorem consumes).
  The complex-analytic space of the actual complex points of `V`, with the
  classical analytic topology.

  DISCHARGE RECEIPT (was "MISSING INPUT (HYPOTHESIS G0-A,
  classical-unimplemented)" before wave 8):
  `AnalytificationOfSmoothProjectiveComplexScheme` — Serre's GAGA construction
  of the analytification `V^an` for an ARBITRARY smooth projective complex
  scheme: a `TopCat` whose underlying set is `ComplexPoint V`, carrying the
  classical analytic topology — is now CONSTRUCTED by
  `GSTProjectivePointsGate.g0A_analytification_unconditional (V)`
  (`GSTProjectivePointsGate.lean:1940`) through the ambient projective
  points gate (`g0A_analytification_of_projectivePointsGate`,
  `GSTG0GateDischargeGAGA.lean:341-344`); re-certified at
  `GSTUniversalClosureHodgeSubsumption.lean:57-59, :349`.  The
  per-world points-gate discipline (`QuadricPointsGate m :=
  ComplexPoint (quadricWorld m) ≃ QuadricSpace m`) that this docstring once
  called "the missing bridge piece" was generalized to arbitrary `V` by the
  ambient gate — the bridge is BUILT. -/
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
| G0-A `AnalytificationOfSmoothProjectiveComplexScheme` | **DISCHARGED** (wave 8): `g0A_analytification_unconditional`, `GSTProjectivePointsGate.lean:1940` | `ClassicalG0Inputs.analytification` (instantiable; the interface field stays) | every assembly below (`canonicalGenuineHodgeDataOf`, `canonicalGenuineFamilyOf`) |
| G0-B `HodgeDecompositionOfSmoothProjectiveComplexScheme` | classical-unimplemented | `ClassicalG0Inputs.hodgeBigrading` | every assembly below |
| G0-C `FundamentalClassOfCodimensionPCycle` | classical-unimplemented | `ClassicalG0Inputs.cycleClass` | every assembly below |
| G0-D `AlgebraicCyclesHaveHodgeTypePP` + the three functoriality/Lefschetz laws | classical-unimplemented | `ClassicalG0Inputs.spine` | `canonical_algebraic_is_hodge`, `canonical_pointClass_is_hodge`, `canonicalGraphLetter` |

The five closure-side gates (C-0, C-1, C-2, S-1, S-2) are ledgered in
`GSTUniversalGenuineClosure.lean`.  THE LAST MILE'S TRUE NAME (AUDIT-W2I R1):
"G0-B/C/D (the record) + C-1 + C-2", dependency-ordered M1-M5 — see the
status ledger at the top of this module.  C-2 itself is chart-Hodge (HC,
certified by `hodge_of_closure_gates`) ∧ fold supply (operator) — never a
mere technical gate. -/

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

POST-WAVE UPDATE (AUDIT-W2I order R5, applied at HEAD `56a171b`): the G0-A
row of this module's status ledger was STALE — wave 8's
`GSTProjectivePointsGate.g0A_analytification_unconditional`
(`GSTProjectivePointsGate.lean:1940`) constructs the analytification at
ARBITRARY `V`; the row is corrected above and the field docstring carries
the discharge receipt.  The outstanding record debt is G0-B/G0-C/G0-D (the
M1 row of the dependency-ordered last mile).  Zero mathematical content of
this module changed: every edit is inside docstrings/ledgers.
-/
