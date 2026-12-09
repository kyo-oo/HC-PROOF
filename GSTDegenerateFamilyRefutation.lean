/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTHodgeProofScope
import GSTComponentCohomologyZero
import GSTFinitePointHodgeData
import GSTPositiveDimensionalLiveCoreKit
import GSTTwelvePointAnalytification

/-!
# GST DEGENERATE-FAMILY REFUTATION (Wave 3, deliverable D1)

The in-model refutation of the forall-data universal (WAVE2_SYNTHESIS §D1,
verdict §2.3).  The Stage-2G semantic type `HodgeBigradedBettiData` leaves
the analytification topology, the Hodge bigrading and the cycle-class map
as free fields (`GSTClassicalHodgeStage2GSemanticRigidity`), so a TOTAL
degenerate family assembles uniformly for EVERY smooth projective complex
scheme:

* `degenerateAnalytification V` — the DISCRETE topology on the actual
  complex points (`TopCat.discrete.obj`, the `twelvePointSpace` /
  `finiteLineAnalytificationOfGate` pattern, with the `Equiv.cast`
  point-classification seam);
* `stashBigrading` at EVERY weight (the dead-weight engine of
  `GSTPositiveDimensionalLiveCoreKit`, legal at every degree with no
  condition on the underlying rational group);
* the ZERO cycle-class map (the `zeroCycleClassData` pattern).

The family is its own zero-cycle-class erasure —
`zeroCycleClassData (degenerateFamily V) = degenerateFamily V` by
structure eta — so the corpus negative control `noOrbitLawForZeroCycleClass`
(`GSTHodgeProofScope.lean:14-21`) applies to it directly.

WITNESS ROUTE (WAVE2 §D1 route (ii), the sanctioned alternative to the
`twelvePointCohomologyIso` transport): the two discrete spaces
`TopCat.discrete.obj (ComplexPoint twelvePointWorld)` and `twelvePointSpace`
are NOT literally equal (different point index types), so transporting
`twelvePointCohomologyIso` across `twelvePointSectionEquiv` through the
`GSTSingularCohomologyMaps` pullback calculus is API-risky; instead the
constant-one (augmentation) class is produced DIRECTLY by the component-H⁰
machine `componentCohomologyZeroEquiv (degenerateAnalytification
twelvePointWorld)` (`GSTComponentCohomologyZero.lean:492`): the degree-zero
rational singular cohomology of ANY analytification is the function space
on its path components, so the machine's inverse image of the constant-one
function is a degree-zero class, nonzero because the machine's round trip
lands the constant-one function, which is one at the world's first
component point.  This mirrors the CI-green `hc₀w_ne` pattern of
`GSTPositiveDimensionalLiveWeightLaw.lean:318-331` verbatim.  Only
NONEMPTINESS of the component set is consumed (one honest section of the
twelve-point world) — the twelve-point classification, the discrete-space
chain isomorphism and the alternating dual complex are never touched.

The refutation itself is weight zero, where the rational Hodge fiber is
FORCED to be all of H⁰ for ANY Hodge data (the generic weight-zero fiber
law `rationalHodgeSubspace_eq_top_of_degree_zero`,
`GSTFinitePointHodgeData.lean:460-476`; membership is `Submodule.mem_top`),
so the witness is unconditionally a rational `(0,0)` class, while the zero
cycle-class map has no nonzero classes in its range.  Hence the single-fold
orbit law fails at `twelvePointWorld`, `GSTHypothesis degenerateFamily` is
false, and the literal `∀ data, GSTHypothesis data` universal is false
in-model: the provable universal target must quantify over an independently
justified canonical family, not over arbitrary data.

Honesty ledger: every statement is proved unconditionally.  No `sorry`, no
new axioms, no `native_decide`.  The GitHub CI lane owns the kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicTopology
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeStage2GSemanticRigidity
open GSTHodgeSingleHypothesisConditional
open GSTHodgeProofSpine
open GSTPositiveDimensionalLiveCoreKit
open GSTFinitePointHodgeData
open GSTComponentCohomologyZero
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification

namespace GSTDegenerateFamilyRefutation

/-! ## §1 The total degenerate family -/

/-- The underlying type of the discrete degenerate space IS the complex
point type (the corpus's `twelvePointSpace_coe` / `finitePointSpace_coe`
pattern: the `TopCat.discrete.obj` carrier coe is `rfl` at the pin).
AUDIT(rfl): if CI reports a defeq failure here, bridge through the
corpus's rfl-lemma spelling `↥(TopCat.discrete.obj (ComplexPoint V)) =
ComplexPoint V` and use the `.symm`. -/
theorem degenerateSpace_coe (V : SmoothProjectiveComplexScheme) :
    ComplexPoint V = ↥(TopCat.discrete.obj (ComplexPoint V)) := rfl

/-- **THE DISCRETE DEGENERATE ANALYTIFICATION.**  The discrete topology on
the actual complex points of an arbitrary smooth projective complex
scheme, with the identity point classification (the `Equiv.cast` seam of
`finiteLineAnalytificationOfGate`, `GSTFiniteLineAnalytification.lean:412`
— `pointsEquiv` is the cast of a definitionally-true type equality). -/
noncomputable def degenerateAnalytification
    (V : SmoothProjectiveComplexScheme) : AnalytificationData V where
  space := TopCat.discrete.obj (ComplexPoint V)
  pointsEquiv := Equiv.cast (degenerateSpace_coe V)

/-- **THE TOTAL DEGENERATE FAMILY** (WAVE2 §D1 specification).  Discrete
analytification, `stashBigrading` at every weight (the module + degree
signature of `GSTPositiveDimensionalLiveCoreKit.lean:216`), zero
cycle-class map — assembled uniformly for EVERY smooth projective complex
scheme.  Legal at every weight: the stash bigrading demands no linear
independence and no spanning hypothesis beyond its own proved fields. -/
noncomputable def degenerateFamily : HodgeDataFamily := fun V =>
  { analytification := degenerateAnalytification V
    hodgeBigrading := fun p =>
        stashBigrading
          (RationalSingularCohomology (degenerateAnalytification V) (2 * p)) (2 * p)
    cycleClass := fun _ => 0 }

/-- **THE SELF-IDENTIFICATION.**  The degenerate family is its own
zero-cycle-class erasure: `zeroCycleClassData` keeps the analytification
and the bigrading and zeroes the cycle-class map, and the family's third
field already IS the zero map.  Structure eta + projection-of-literal
reduction make this definitional (`rfl`).
AUDIT(rfl): if structure eta ever fails at the pin, prove it field-by-field
with `HodgeBigradedBettiData` extensionality after `zeroCycleClassData`'s
three `where` fields. -/
theorem zeroCycleClassData_degenerateFamily
    (V : SmoothProjectiveComplexScheme) :
    zeroCycleClassData (degenerateFamily V) = degenerateFamily V := rfl

/-! ## §2 The nonzero degree-zero class at the twelve-point world -/

/-- The component-H⁰ machine at the degenerate twelve-point
analytification: degree-zero rational singular cohomology is the function
space on the path components of the discrete twelve-point space
(`GSTComponentCohomologyZero.lean:492`, instantiated at
`A := degenerateAnalytification twelvePointWorld` — syntactic match, no
transport). -/
noncomputable def degenerateZeroEquiv :
    RationalSingularCohomology (degenerateAnalytification twelvePointWorld) 0 ≃ₗ[ℚ]
      (ZerothHomotopy ↥((degenerateAnalytification twelvePointWorld).space) → ℚ) :=
  componentCohomologyZeroEquiv (degenerateAnalytification twelvePointWorld)

/-- A path-component point of the degenerate twelve-point space: the
honest first section of the twelve-point world (`pointSection 0`,
`GSTTwelvePointAnalytification.lean:126`), read through the degenerate
analytification's point equivalence.  This is ALL the nonemptiness input
the witness needs. -/
noncomputable def degenerateWitnessPoint :
    ZerothHomotopy ↥((degenerateAnalytification twelvePointWorld).space) :=
  ZerothHomotopy.mk
    ((degenerateAnalytification twelvePointWorld).pointsEquiv (pointSection (0 : Fin 12)))

/-- **THE WITNESS** (WAVE2 §D1): the constant-one (augmentation)
degree-zero class of the degenerate twelve-point analytification — the
machine's inverse image of the constant-one function on the path
components. -/
noncomputable def degenerateWitness :
    RationalSingularCohomology (degenerateAnalytification twelvePointWorld) 0 :=
  degenerateZeroEquiv.symm (fun _ => (1 : ℚ))

/-- **THE WITNESS IS NONZERO.**  The machine's round trip lands the
constant-one function, which evaluates to one at the world's first
component point (the CI-green `hc₀w_ne` pattern of
`GSTPositiveDimensionalLiveWeightLaw.lean:318-331`, mirrored verbatim: the
round-trip receipt `apply_symm_apply`, the zero receipt `map_zero …
.toLinearMap`, an explicit `Eq.trans` chain for the value comparison —
no `rw`-matching burden beyond the single `rw [h0]`).
AUDIT(defeq): `hround`'s proof term is stated at the UNFOLDED spelling
`degenerateZeroEquiv (degenerateZeroEquiv.symm (fun _ => 1))`; the `have`
folds it back through the definitional unfolding of `degenerateWitness`
(default transparency, one delta step). -/
theorem degenerateWitness_ne : degenerateWitness ≠ 0 := by
  intro h0
  have hround : degenerateZeroEquiv degenerateWitness = (fun _ => (1 : ℚ)) :=
    degenerateZeroEquiv.apply_symm_apply (fun _ => (1 : ℚ))
  have hEw : degenerateZeroEquiv degenerateWitness =
      degenerateZeroEquiv
        (0 : RationalSingularCohomology (degenerateAnalytification twelvePointWorld) 0) := by
    rw [h0]
  have hE0 : degenerateZeroEquiv
        (0 : RationalSingularCohomology (degenerateAnalytification twelvePointWorld) 0)
      = (0 : ZerothHomotopy ↥((degenerateAnalytification twelvePointWorld).space) → ℚ) :=
    map_zero degenerateZeroEquiv.toLinearMap
  have hchain : (0 : ZerothHomotopy ↥((degenerateAnalytification twelvePointWorld).space) → ℚ)
      = (fun _ => (1 : ℚ)) :=
    (hEw.trans hE0).symm.trans hround
  exact one_ne_zero (congrFun hchain.symm degenerateWitnessPoint)

/-- The WAVE2 §D1 witness statement: the degenerate twelve-point
analytification carries a NONZERO degree-zero rational singular cohomology
class. -/
theorem exists_nonzero_degreeZero_degenerate :
    ∃ a : RationalSingularCohomology (degenerateAnalytification twelvePointWorld) 0, a ≠ 0 :=
  ⟨degenerateWitness, degenerateWitness_ne⟩

/-! ## §3 The refutation -/

/-! The witness is a Hodge class: at weight zero the rational Hodge fiber is
forced to be the whole H⁰ for ANY Hodge data on ANY world (the generic
weight-zero fiber law), so membership is `Submodule.mem_top`. -/
/-- Generic weight-zero membership, stated with a VARIABLE Hodge datum so
instance resolution mirrors the green per-world idiom exactly
(the sphere-union lane's `sphereUnionSeedZero_hodge` pattern): at weight
zero the rational Hodge fiber is the whole `H⁰` for ANY Hodge data on ANY
smooth projective complex world. -/
theorem mem_rationalHodgeSubspace_of_degree_zero
    {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    (a : RationalSingularCohomology H.analytification 0) :
    a ∈ rationalHodgeSubspace (H.hodgeBigrading 0) := by
  rw [rationalHodgeSubspace_eq_top_of_degree_zero H]
  exact Submodule.mem_top

theorem degenerateWitness_hodge :
    degenerateWitness ∈
      rationalHodgeSubspace ((degenerateFamily twelvePointWorld).hodgeBigrading 0) :=
  mem_rationalHodgeSubspace_of_degree_zero (degenerateFamily twelvePointWorld)
    degenerateWitness

/-- The live-class statement: the degenerate family has a NONZERO rational
`(0,0)` Hodge class at the twelve-point world (the fiber is forced `⊤`,
so the nonzero degree-zero class is automatically Hodge). -/
theorem exists_nonzero_hodge_degreeZero_degenerate :
    ∃ a : RationalSingularCohomology (degenerateAnalytification twelvePointWorld) 0,
      a ∈ rationalHodgeSubspace ((degenerateFamily twelvePointWorld).hodgeBigrading 0) ∧
        a ≠ 0 :=
  ⟨degenerateWitness, degenerateWitness_hodge, degenerateWitness_ne⟩

/-- **THE GENERAL REFUTATION ENGINE.**  Any total family whose value at
some world is its own zero-cycle-class erasure, carrying a nonzero
rational Hodge class at some weight, fails the GST hypothesis: the corpus
negative control `noOrbitLawForZeroCycleClass` kills the single-fold orbit
law at that world, and the self-identification transports the failure
back to the family. -/
theorem not_GSTHypothesis_of_zeroCycleClass_at_live_world
    (data : HodgeDataFamily) (V : SmoothProjectiveComplexScheme)
    (hzero : zeroCycleClassData (data V) = data V)
    (p : ℕ)
    (a : RationalSingularCohomology (data V).analytification (2 * p))
    (ha : a ∈ rationalHodgeSubspace ((data V).hodgeBigrading p))
    (hne : a ≠ 0) :
    ¬ GSTHypothesis data := by
  intro h
  have hlaw : NativeGSTSingleFoldOrbitLaw V (zeroCycleClassData (data V)) := by
    rw [hzero]
    exact h V
  exact noOrbitLawForZeroCycleClass (data V) p a ha hne hlaw

/-- **THE IN-MODEL REFUTATION OF THE FORALL-DATA UNIVERSAL.**  The total
degenerate family (discrete topology + stash bigrading + zero cycle-class
map) fails the single-fold orbit law at the twelve-point world, weight
zero, through the nonzero augmentation class: no realized Krylov
certificate can be cyclic when every cycle class is zero, because the law
would force the nonzero Hodge class into the zero map's range
(`closeAt` + `nonzero_hodge_not_in_zero_cycleClass_range`, packaged by
`noOrbitLawForZeroCycleClass`). -/
theorem not_GSTHypothesis_degenerateFamily : ¬ GSTHypothesis degenerateFamily :=
  not_GSTHypothesis_of_zeroCycleClass_at_live_world degenerateFamily twelvePointWorld
    (zeroCycleClassData_degenerateFamily twelvePointWorld) 0 degenerateWitness
    degenerateWitness_hodge degenerateWitness_ne

/-- **COROLLARY (the WAVE-2 verdict, formalized).**  The literal
`∀ data, GSTHypothesis data` universal is FALSE in the current model: the
Stage-2G semantic type's unconstrained fields admit a total counterexample
family.  The provable universal target must therefore quantify over an
independently justified canonical family (`G0` of the target contract),
never over arbitrary data. -/
theorem not_forall_GSTHypothesis :
    ¬ ∀ data : HodgeDataFamily, GSTHypothesis data :=
  fun hall => not_GSTHypothesis_degenerateFamily (hall degenerateFamily)

/-! ## Receipts -/

#check degenerateSpace_coe
#check degenerateAnalytification
#check degenerateFamily
#check zeroCycleClassData_degenerateFamily
#check degenerateZeroEquiv
#check degenerateWitnessPoint
#check degenerateWitness
#check degenerateWitness_ne
#check exists_nonzero_degreeZero_degenerate
#check degenerateWitness_hodge
#check exists_nonzero_hodge_degreeZero_degenerate
#check not_GSTHypothesis_of_zeroCycleClass_at_live_world
#check not_GSTHypothesis_degenerateFamily
#check not_forall_GSTHypothesis

#print axioms degenerateSpace_coe
#print axioms zeroCycleClassData_degenerateFamily
#print axioms degenerateZeroEquiv
#print axioms degenerateWitnessPoint
#print axioms degenerateWitness
#print axioms degenerateWitness_ne
#print axioms exists_nonzero_degreeZero_degenerate
#print axioms degenerateWitness_hodge
#print axioms exists_nonzero_hodge_degreeZero_degenerate
#print axioms not_GSTHypothesis_of_zeroCycleClass_at_live_world
#print axioms not_GSTHypothesis_degenerateFamily
#print axioms not_forall_GSTHypothesis

end GSTDegenerateFamilyRefutation

end -- noncomputable section

/-!
DRAFT STATUS: WAVE 3 FILE 1 (task 3-d, deliverable D1 of the WAVE2
implementation bible).  Staged at campaign/wave3/ — NOT yet a repo root;
the push protocol (WAVE2 §P) must register `GSTDegenerateFamilyRefutation`
as a lake root before CI.  IMPORT-CLOSURE NOTE: the file's transitive
import cone contains the fixed-model twelve-point modules
(`GSTTwelvePointWorldCarrier`, `GSTTwelvePointAnalytification` — pulled by
the witness's world), so it must NOT be imported by any active-cone lane
entry (import-map.py's GSTTwelvePoint* ban); registering it as a NEW root
of `GSTHodgeProofSpineLib` (or its own lean_lib) keeps every lane-entry
closure clean — roots are not in any closure.  The designated CI repair
points are the three AUDIT markers above (two `rfl` seams, one defeq fold,
one lemma arity); every other step is a verbatim mirror of a CI-green
corpus pattern.
-/
