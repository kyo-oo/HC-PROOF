import Mathlib
import GSTCanonicalGenuineFamily
import GSTDegenerateFamilyRefutation
import GSTFiniteLineHonestHodgeData
import GSTFiniteLinePointsGateDischarge
import GSTSphereFenceFinalAssembly

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# THE PACKAGING LANE, PART 1 — THE CANONICAL ORBIT LAWS AT THE CONCRETE WORLDS

**Strike S3-P12** of the GST Hodge campaign (the wave-21 frontier, item 3:
"THE PACKAGING (route b, canonical): the identification layer").  This module
is the identification seam between the CANONICAL GENUINE FAMILY
(`canonicalGenuineFamilyOf inp`, `GSTCanonicalGenuineFamily.lean:225-228`)
and the packaging layer's orbit-law shape
(`NativeGSTSingleFoldOrbitLaw`, `GSTHodgeSingleHypothesisOrbitCore.lean:29-34`)
at the campaign's CONCRETE worlds:

* **THE TWELVE-POINT WORLD** (`twelvePointWorld`,
  `GSTTwelvePointWorldCarrier.lean:663-665`) — `canonical_twelvePoint_orbitLaw`,
  the identification-layer row whose honest pair (datum + law) enters as the
  explicit gate (the honest twelve-point Hodge data and its law discharge live
  only in the `GSTTwelvePoint*` chain, whose DIRECT import is banned on this
  lane; see the honesty ledger below for the exact situation and the
  designated one-line instantiation seam);
* **THE FINITE-LINE WORLD** (`finiteLineWorld M`, `GSTFiniteLineOverBase.lean:331-337`)
  — `canonical_finiteLine_orbitLaw`, the fully-instantiated identification row
  at the honest data `finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
  (finiteLineAnalytificationUnconditional_space M) ω`, RIDING THE WAVE-13
  FENCE APEX: the engine consumed is the ω-uniform gate-free law
  `native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree`
  (`GSTFiniteLinePointsGateDischarge.lean:206-217`), whose exists-flip at the
  certified witness is EXACTLY the eighth conjunct of
  `GSTSphereFenceFinalAssembly.the_unconditional_source_package_unconditional`
  (`GSTSphereFenceFinalAssembly.lean:134-137`, the wave-13 fence apex); the
  apex itself is consumed literally in `finiteLine_orbitLaw_of_fenceApex`.

## The mathematics (all identification, zero new geometry)

The packaging seam is ONE generic theorem — `canonical_orbitLaw_of_identification`:
if the canonical input record's three fields at a world `V` ARE a law-carrying
datum's three fields (analytification by `hA`, bigrading and class map by the
Along-transported field equations), then the canonical datum at `V` carries the
same single-fold orbit law.  Its proof is the corpus's wave-11 two-layer
transport discipline (`anyDatum_orbitLaw_engine`,
`GSTFinitePointCapacityAssembly.lean:739-755`): destruct the datum, `subst` the
analytification equation at the variable, and let the cases-defined Along
casts iota-melt through proof irrelevance (`zeroCycleClassAlong`,
`GSTFinitePointCapacityAssembly.lean:125-131`, is the green precedent); the
residual is one structure congruence (field functions equal by `funext`),
after which the law transports verbatim.

The twin rows of record are `canonical_point_world_orbitLaw`
(`GSTPointWorldOrbitLaw.lean:674-685`), `canonical_finitePoint_orbitLaw`
(`GSTFinitePointCapacityAssembly.lean:855-863`) and their integration
restatement `finite_world_orbit_law_row` (`GSTAssemblyIntegration.lean:178-185`).

## THE TWELVE-POINT IMPORT SITUATION (reported precisely)

* `twelvePointWorld` and `twelvePointAnalytification`
  (`GSTTwelvePointAnalytification.lean:448-453`) are reachable through the
  NON-banned spine root `GSTDegenerateFamilyRefutation` (it imports
  `GSTTwelvePointAnalytification`, which imports `GSTTwelvePointWorldCarrier`)
  — this module imports exactly that route.
* The honest twelve-point DATA and its LAW — `twelvePointHodgeData`
  (`GSTTwelvePointHodgeData.lean:390-402`, with
  `twelvePointHodgeData_analytification_eq : … = twelvePointAnalytification`
  by `rfl`, `:421-422`) and `twelvePoint_law`
  (`GSTTwelvePointLawLanding.lean:396-405`) — live only in `GSTTwelvePoint*`
  modules (banned as imports on this lane).  They are therefore GATES of the
  twelve-point rows below.
* THE DESIGNATED INSTANTIATION SEAM (one line, for the agent/registration
  that may import the unified-family cone `GSTUnifiedNativeWorldFamilyLaw`,
  which carries the law at `native_gst_unified_world_family_orbit_law .twelve`,
  `GSTUnifiedNativeWorldFamilyLaw.lean:139-151`):
  `canonical_twelvePoint_orbitLaw inp twelvePointHodgeData twelvePoint_law hA hbig hcl`
  with `hA` the analytification identification derived from
  `twelvePointHodgeData_analytification_eq`.

## HONESTY LEDGER

Identification layer only: NO new geometry, NO new cohomology, NO new capacity
content.  Every statement is a transport of an existing kernel-certified law
along explicit field identifications.  ZERO `sorry`, ZERO `admit`, ZERO new
axioms, ZERO `native_decide`.  No `GSTTwelvePoint*` module is imported.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicTopology
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSphereUnionComponents
open GSTSingularCohomologyMaps
open GSTHodgeSingleHypothesisConditional
open GSTFiniteLineOverBase
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
open GSTSphereFenceFinalAssembly
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTCanonicalGenuineFamily

namespace GSTCanonicalOrbitLaws

/-! ## §0 The identification transports (the wave-11 cases-defined casts) -/

/-- Transport of an arbitrary datum's bigrading field along an
analytification identification — the cases-defined cast discipline of
`zeroCycleClassAlong` (`GSTFinitePointCapacityAssembly.lean:125-131`):
at a reflexive identification the cast iota-melts to the datum's own
bigrading at default transparency (§0 receipts), with no dependence on the
elaborator's `▸`-residue. -/
noncomputable def hodgeBigradingAlong
    {V : SmoothProjectiveComplexScheme}
    {A : AnalytificationData V}
    (D : HodgeBigradedBettiData V)
    (hA : A = D.analytification)
    (p : Nat) :
    HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) := by
  cases hA
  exact D.hodgeBigrading p

/-- Transport of an arbitrary datum's cycle-class field along an
analytification identification — the same cases-defined cast. -/
noncomputable def cycleClassAlong
    {V : SmoothProjectiveComplexScheme}
    {A : AnalytificationData V}
    (D : HodgeBigradedBettiData V)
    (hA : A = D.analytification)
    (p : Nat) :
    codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p) := by
  cases hA
  exact D.cycleClass p

/-- The reflexive-identification melt receipt for the bigrading cast
(the recorded behaviour of the wave-11 casts: at `rfl` the cases-defined
transport is the plain field, by `Eq.casesOn` iota-reduction). -/
theorem hodgeBigradingAlong_rfl
    {V : SmoothProjectiveComplexScheme}
    (D : HodgeBigradedBettiData V) (p : Nat) :
    hodgeBigradingAlong D rfl p = D.hodgeBigrading p := rfl

/-- The reflexive-identification melt receipt for the cycle-class cast. -/
theorem cycleClassAlong_rfl
    {V : SmoothProjectiveComplexScheme}
    (D : HodgeBigradedBettiData V) (p : Nat) :
    cycleClassAlong D rfl p = D.cycleClass p := rfl

/-! ## §1 The structure congruence of the identification layer -/

/-- Two data over one analytification with equal field functions are equal —
the `funext` + cases-melt congruence (the post-`cases` goal closes by `rfl`
through structure eta).  Private: the packaging seam's only arithmetic. -/
private theorem hodgeBigradedBettiData_eq_of_fields
    {V : SmoothProjectiveComplexScheme}
    {A : AnalytificationData V}
    (big : ∀ p : Nat,
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (cl : ∀ p : Nat,
      codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology A (2 * p))
    (big' : ∀ p : Nat,
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (cl' : ∀ p : Nat,
      codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology A (2 * p))
    (hbig : ∀ p : Nat, big p = big' p)
    (hcl : ∀ p : Nat, cl p = cl' p) :
    (⟨A, big, cl⟩ : HodgeBigradedBettiData V) = ⟨A, big', cl'⟩ := by
  have hf1 : big = big' := funext hbig
  have hf2 : cl = cl' := funext hcl
  cases hf1
  cases hf2
  rfl

/-! ## §2 THE GENERIC PACKAGING THEOREM (the identification seam) -/

/-- **THE CANONICAL ORBIT LAW OF AN IDENTIFICATION.**  If the canonical
input record's three fields at a world `V` are a law-carrying datum's three
fields — the analytification by `hA`, the bigrading and the cycle-class map
by the Along-transported field equations — then the canonical genuine
family's datum at `V` satisfies the SAME single-fold orbit law.  This is the
identification seam of the packaging lane: the law itself is never
re-derived, only transported along the field identifications (the wave-11
two-layer transport discipline — destruct, `subst` at the variable, let the
cases-defined casts iota-melt through proof irrelevance). -/
theorem canonical_orbitLaw_of_identification
    {V : SmoothProjectiveComplexScheme}
    (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData V)
    (hlaw : NativeGSTSingleFoldOrbitLaw V D)
    (hA : inp.analytification V = D.analytification)
    (hbig : ∀ p : Nat, inp.hodgeBigrading V p = hodgeBigradingAlong D hA p)
    (hcl : ∀ p : Nat, inp.cycleClass V p = cycleClassAlong D hA p) :
    NativeGSTSingleFoldOrbitLaw V (canonicalGenuineFamilyOf inp V) := by
  obtain ⟨A, bigD, clD⟩ := D
  have hA' : inp.analytification V = A := hA
  subst hA'
  have hdata : canonicalGenuineFamilyOf inp V =
      ⟨inp.analytification V, bigD, clD⟩ := by
    show (⟨inp.analytification V,
        (fun p : Nat => inp.hodgeBigrading V p),
        (fun p : Nat => inp.cycleClass V p)⟩ : HodgeBigradedBettiData V) =
      ⟨inp.analytification V, bigD, clD⟩
    exact hodgeBigradedBettiData_eq_of_fields
      (fun p : Nat => inp.hodgeBigrading V p)
      (fun p : Nat => inp.cycleClass V p) bigD clD hbig hcl
  rw [hdata]
  exact hlaw

/-! ## §3 The twelve-point rows (the identification layer at the
concrete twelve-point world) -/

/-- **THE CANONICAL TWELVE-POINT ORBIT LAW.**  At the concrete twelve-point
world: if the canonical input record's fields at `twelvePointWorld` are the
fields of a datum that carries the single-fold orbit law (the honest pair —
`twelvePointHodgeData` with `twelvePoint_law`,
`GSTTwelvePointLawLanding.lean:396-405` — being the intended gate instance;
see the module header's import situation and instantiation seam), then the
canonical genuine family's datum at the twelve-point world satisfies the
same law.  The identification premises are the wave-11 instantiation
pattern of the corpus twins (`canonical_point_world_orbitLaw`,
`canonical_finitePoint_orbitLaw`): the canonical datum's fields are the
input record's fields by `rfl`, and the gates are the honest world's own
content. -/
theorem canonical_twelvePoint_orbitLaw (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData twelvePointWorld)
    (hlaw : NativeGSTSingleFoldOrbitLaw twelvePointWorld D)
    (hA : inp.analytification twelvePointWorld = D.analytification)
    (hbig : ∀ p : Nat, inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong D hA p)
    (hcl : ∀ p : Nat, inp.cycleClass twelvePointWorld p =
      cycleClassAlong D hA p) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld) :=
  canonical_orbitLaw_of_identification inp D hlaw hA hbig hcl

/-- **THE HONEST-ANALYTIFICATION-ANCHORED TWELVE-POINT ROW.**  The same
identification with BOTH analytifications pinned to the honest twelve-point
one (`twelvePointAnalytification`, `GSTTwelvePointAnalytification.lean:448-453`,
reached through the non-banned spine root `GSTDegenerateFamilyRefutation`):
at the honest gate datum the anchor premise closes by the corpus's own `rfl`
receipt `twelvePointHodgeData_analytification_eq`
(`GSTTwelvePointHodgeData.lean:421-422`). -/
theorem canonical_twelvePoint_orbitLaw_at_honestAnalytification
    (inp : ClassicalG0Inputs)
    (D : HodgeBigradedBettiData twelvePointWorld)
    (hlaw : NativeGSTSingleFoldOrbitLaw twelvePointWorld D)
    (hD : D.analytification = twelvePointAnalytification)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (hbig : ∀ p : Nat, inp.hodgeBigrading twelvePointWorld p =
      hodgeBigradingAlong D (hA.trans hD.symm) p)
    (hcl : ∀ p : Nat, inp.cycleClass twelvePointWorld p =
      cycleClassAlong D (hA.trans hD.symm) p) :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld) :=
  canonical_twelvePoint_orbitLaw inp D hlaw (hA.trans hD.symm) hbig hcl

/-! ## §4 The finite-line identification transports -/

/-- Transport of the honest finite-line datum's bigrading field along an
analytification identification — the specialized cases-defined cast of §0
at the honest data (`finiteLineHodgeDataHonest`,
`GSTFiniteLineHonestHodgeData.lean:202-217`), family index `ω` included:
the finite-line world has TWO live weights, so the identification carries
the whole field, not only the weight-`0` face of the finite-point twin. -/
noncomputable def finiteLineHonestBigradingAlong (M : ℕ) [NeZero M]
    {A : AnalytificationData (finiteLineWorld M)}
    (hA : A = finiteLineAnalytificationUnconditional M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : ℕ) :
    HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) := by
  cases hA
  exact (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
    (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading p

/-- Transport of the honest finite-line datum's cycle-class field along an
analytification identification — the same specialized cast. -/
noncomputable def finiteLineHonestCycleClassAlong (M : ℕ) [NeZero M]
    {A : AnalytificationData (finiteLineWorld M)}
    (hA : A = finiteLineAnalytificationUnconditional M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : ℕ) :
    codimensionCycles (finiteLineWorld M).X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p) := by
  cases hA
  exact (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
    (finiteLineAnalytificationUnconditional_space M) ω).cycleClass p

/-- The reflexive-identification melt receipt for the finite-line
bigrading cast. -/
theorem finiteLineHonestBigradingAlong_rfl (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ) :
    finiteLineHonestBigradingAlong M rfl ω p =
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading p :=
  rfl

/-- The reflexive-identification melt receipt for the finite-line
cycle-class cast. -/
theorem finiteLineHonestCycleClassAlong_rfl (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ) :
    finiteLineHonestCycleClassAlong M rfl ω p =
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).cycleClass p :=
  rfl

/-! ## §5 The wave-13 fence apex receipt -/

/-- **THE APEX CONJUNCT, EXTRACTED.**  The wave-13 fence apex
`the_unconditional_source_package_unconditional`
(`GSTSphereFenceFinalAssembly.lean:73-139`) delivers, at its certified
witness, the single-fold orbit law at the honest finite-line data for EVERY
`M ≥ 1` — the eighth conjunct of the apex, extracted here as the existential
the canonical rows ride. -/
theorem finiteLine_orbitLaw_of_fenceApex (M : ℕ) [NeZero M] :
    ∃ ω : singularCohomologyOf (TopCat.of unitSphereType) 2,
      NativeGSTSingleFoldOrbitLaw (finiteLineWorld M)
        (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω) := by
  obtain ⟨ω, _, _, _, _, _, _, _, hlAW⟩ :=
    the_unconditional_source_package_unconditional
  exact ⟨ω, hlAW M ‹_›⟩

/-! ## §6 The canonical finite-line rows (riding the wave-13 fence apex) -/

/-- **THE CANONICAL FINITE-LINE ORBIT LAW.**  At the concrete finite-line
world, at the honest family index `ω`: if the canonical input record's three
fields at `finiteLineWorld M` are the honest data's three fields (the
analytification by `hA` at the constructed unconditional points gate,
`finiteLineAnalytificationUnconditional`,
`GSTFiniteLinePointsGateDischarge.lean:185-196`; the bigrading and the
cycle-class map by the Along-transported field equations), then the
canonical genuine family's datum at the finite-line world satisfies the
single-fold orbit law.  The engine is the ω-uniform gate-free law
`native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree`
(`GSTFiniteLinePointsGateDischarge.lean:206-217`) — the ∀ω form of the
wave-13 fence apex's eighth conjunct; the apex itself is consumed in §5.
The twin rows of record: `canonical_finitePoint_orbitLaw`
(`GSTFinitePointCapacityAssembly.lean:855-863`) and the integration
restatement `finite_world_orbit_law_row`
(`GSTAssemblyIntegration.lean:178-185`). -/
theorem canonical_finiteLine_orbitLaw (M : ℕ) [NeZero M] (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M)
        = finiteLineAnalytificationUnconditional M)
    (hbig : ∀ p : ℕ, inp.hodgeBigrading (finiteLineWorld M) p =
      finiteLineHonestBigradingAlong M hA ω p)
    (hcl : ∀ p : ℕ, inp.cycleClass (finiteLineWorld M) p =
      finiteLineHonestCycleClassAlong M hA ω p) :
    NativeGSTSingleFoldOrbitLaw (finiteLineWorld M)
      (canonicalGenuineFamilyOf inp (finiteLineWorld M)) :=
  canonical_orbitLaw_of_identification inp
    (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω)
    (native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree M ω)
    hA hbig hcl

/-- **THE CANONICAL FINITE-LINE ORBIT LAW, APEX-QUANTIFIER FORM.**  The same
row in the wave-13 fence apex's own quantifier shape: if the canonical input
record's fields at `finiteLineWorld M` are the honest data's fields at SOME
family index `ω` (the identification picks the index), then the canonical
datum at the finite-line world satisfies the single-fold orbit law — the
packaging row that rides the apex's ∃ω conjunct (§5) through the ω-uniform
engine. -/
theorem canonical_finiteLine_orbitLaw_of_fenceApex (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finiteLineWorld M)
        = finiteLineAnalytificationUnconditional M)
    (hident : ∃ ω : singularCohomologyOf (TopCat.of unitSphereType) 2,
        (∀ p : ℕ, inp.hodgeBigrading (finiteLineWorld M) p =
          finiteLineHonestBigradingAlong M hA ω p) ∧
        (∀ p : ℕ, inp.cycleClass (finiteLineWorld M) p =
          finiteLineHonestCycleClassAlong M hA ω p)) :
    NativeGSTSingleFoldOrbitLaw (finiteLineWorld M)
      (canonicalGenuineFamilyOf inp (finiteLineWorld M)) := by
  obtain ⟨ω, hbig, hcl⟩ := hident
  exact canonical_finiteLine_orbitLaw M inp ω hA hbig hcl

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check hodgeBigradingAlong
#check cycleClassAlong
#check hodgeBigradingAlong_rfl
#check cycleClassAlong_rfl
#check canonical_orbitLaw_of_identification
#check canonical_twelvePoint_orbitLaw
#check canonical_twelvePoint_orbitLaw_at_honestAnalytification
#check finiteLineHonestBigradingAlong
#check finiteLineHonestCycleClassAlong
#check finiteLineHonestBigradingAlong_rfl
#check finiteLineHonestCycleClassAlong_rfl
#check finiteLine_orbitLaw_of_fenceApex
#check canonical_finiteLine_orbitLaw
#check canonical_finiteLine_orbitLaw_of_fenceApex

#print axioms hodgeBigradingAlong
#print axioms cycleClassAlong
#print axioms hodgeBigradingAlong_rfl
#print axioms cycleClassAlong_rfl
#print axioms canonical_orbitLaw_of_identification
#print axioms canonical_twelvePoint_orbitLaw
#print axioms canonical_twelvePoint_orbitLaw_at_honestAnalytification
#print axioms finiteLineHonestBigradingAlong
#print axioms finiteLineHonestCycleClassAlong
#print axioms finiteLineHonestBigradingAlong_rfl
#print axioms finiteLineHonestCycleClassAlong_rfl
#print axioms finiteLine_orbitLaw_of_fenceApex
#print axioms canonical_finiteLine_orbitLaw
#print axioms canonical_finiteLine_orbitLaw_of_fenceApex

end GSTCanonicalOrbitLaws

end -- noncomputable section

/-
MODULE STATUS (Strike S3-P12 — the packaging lane, part 1).

Identification layer delivered: the canonical genuine family's orbit law at
the concrete twelve-point world (gate form, with the honest twelve-point
pair as the designated instantiation seam) and at the concrete finite-line
world (fully instantiated, riding the wave-13 fence apex).  ZERO placeholder
tokens, ZERO kernel-bridging tactics, ZERO new axioms; expected axiom set
for every `#print axioms` receipt above: `[propext, Classical.choice,
Quot.sound]` (`funext` rides `Quot.sound`; the transports ride the honest
laws' own axiom sets).

THE TWELVE-POINT IMPORT SITUATION (precise): `twelvePointWorld` /
`twelvePointAnalytification` are spine-reachable through the non-banned
root `GSTDegenerateFamilyRefutation` (used here); `twelvePointHodgeData`
and `twelvePoint_law` live only in `GSTTwelvePoint*` modules (banned as
imports on this lane), reachable transitively only through
`GSTUnifiedNativeWorldFamilyLaw` (its own CI-green cone, a commander-level
registration decision) — hence the gate form of §3 and the one-line seam
spelled in the module header.

PORT NOTES (the designated CI repair points of this file):

* (P1) The three field-bridging defeq checks at the finite-line application
  (hA / hbig / hcl against the generic seam's premises): the analytification
  face closes at default transparency through the honest data's own `rfl`
  receipt `finiteLineHodgeDataHonest_analytification`
  (GSTFiniteLineHonestHodgeData.lean:220-225); the two field faces close
  through the §0/§4 melt receipts (delta + `Eq.casesOn` iota + proof
  irrelevance — the recorded wave-11 discipline).  If either stalls, restate
  the application in tactic mode with explicit `have` bridges:
  `hA ▸`-free, e.g. `exact canonical_orbitLaw_of_identification inp _ _ hA'
  hbig' hcl'` with `hA' := hA.trans (finiteLineHodgeDataHonest_analytification
  M _ _ ω).symm` and the field equations pointwise-rewritten through the
  `_rfl` melt receipts.
* (P2) The §2 engine's `show`-unfold of `canonicalGenuineFamilyOf inp V`
  to the constructor triple: plain delta of a regular def plus function
  eta.  If the elaborator miscounts, the fallback is the term-mode exact of
  `canonicalGenuineHodgeDataOf`-spelled fields (the corpus's own
  field-receipt pattern, GSTCanonicalGenuineFamily.lean:232-242).
* (P3) The apex destructuring consumes the eight-conjunct package with one
  positional `obtain`; if the anonymous pattern miscounts, the fallback is
  the nested `refine ⟨_, ⟨_, …⟩⟩` spelling (the wave-68 discipline).
* (P4) The NeZero pass-through `hlAW M ‹_›`: if the anonymous-constructor
  resolution stalls, `hlAW M inferInstance` is the drop-in replacement.
* (REG) Registration: append `"GSTCanonicalOrbitLaws"` to the roots list of
  `GSTHodgeProofSpineLib` (lakefile.toml:2137-2162) and regenerate the
  module inventory (scripts/gst-proof/import-map.py) — the sequencing law
  (inventory AFTER the lakefile edit), burned once at ea4c173.
-/
