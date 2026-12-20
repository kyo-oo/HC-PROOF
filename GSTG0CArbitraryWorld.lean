import Mathlib
import GSTAmbientWeightZeroAugmentation
import GSTWeightZeroGateDischarge
import GSTG0DebtPn
import GSTClassicalHodgeCompactPresentationRoundtrip

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# W3-B — G0-C AT ARBITRARY V: THE CYCLE-CLASS FIELD, WEIGHT BY WEIGHT

Strike W3-B of the GST Hodge campaign (audit `AUDIT-W2I.md`, M1 row G0-C).
Target: the field `ClassicalG0Inputs.cycleClass`
(`GSTCanonicalGenuineFamily.lean:252-254`) — the ℚ-linear fundamental-class map
`cl : Z^p(V) → H^{2p}(V^an, ℚ)` of an ARBITRARY smooth projective complex scheme
`V`, into the honest rational singular cohomology of `V^an`, at EVERY weight `p`.

## The ledger this module turns (what is constructed, what is gated)

| Weight | Status before | Status after this module |
|---|---|---|
| `p = 0` | constructed ONLY at the ambient worlds (`ambientCycleClassZero`, `GSTAmbientWeightZeroAugmentation.lean:127-132`) | **CONSTRUCTED AT EVERY `V`, EVERY `A`** — `arbitraryCycleClassZero V A` (§1), the augmentation through the unconditional H⁰ machine; reading, nonvanishing, Hodge type, cyclic chart all derived |
| `p ≥ 1` | named open (`ClassicalG0Inputs.cycleClass`, the A-indexed twin `GSTG0GateDischargeGAGA.lean:372-378`); at ℙⁿ gated (`AmbientLinearSubspaceClassData`, `GSTG0DebtPn.lean:201`) | **NAMED GATE at arbitrary `V`** — `ArbitraryFundamentalClassData` (§3), whose weight-`0` content is the §1 construction (the connected pin) and whose higher-weight content is the orientation/Gysin debt with its routes (NOTES §4) |

The two derivations that make the gate honest rather than a restatement:

* **THE POINT-CYCLE DETERMINATION THEOREM (§2).**  On a smooth projective
  carrier every codimension-`p` cycle is the realization of its finite
  presentation (`realize_presentationOfNativeCycle`,
  `GSTClassicalHodgeCompactPresentationRoundtrip.lean:43-48`), so ANY ℚ-linear
  class map is fixed by its values on the unit point cycles
  `codimensionPointCycle V.X p x`.  The construction debt at weight `p` is
  therefore exactly the classes of the irreducible codimension-`p` subvarieties
  (the closures of the coheight-`p` points) — nothing else is chosen.
* **C-0 DISCHARGED FROM THE GATE (§4).**  The named closure gate C-0
  (`GSTUniversalGenuineClosure.canonical_weight_zero_generator`, `:312-320`)
  is a THEOREM of the gate's connected-carrier pin: at every connected nonempty
  carrier the fundamental component cycle's class is the constructed
  augmentation class, which is nonzero (`arbitraryFundamentalClass_ne_zero`),
  and the corpus's nonvanishing engine closes the weight-`0` chart
  (`GSTWeightZeroGateDischarge.weight_zero_generator_discharged_of_nonvanishing`).
  The record built from the gate (§4) therefore carries C-0 with no G0-B and no
  spine content consumed.

And the honesty receipts that keep the weight-`0` construction in its place:

* the augmentation reads every unit point cycle as the constant-`1` function
  and therefore COLLAPSES distinct component classes (§1) — it is the genuine
  weight-`0` class map exactly at connected carriers (the pin), NOT at
  disconnected ones (the finite-line honest datum's component-indicator map
  `honestCycleClassZero_atom`, `GSTFiniteLineHonestHodgeData.lean:118-140`, is
  the constructed witness of the distinction);
* the gate's unit-reading field forces the classical arithmetic fact "a
  nonempty connected analytification has one irreducible component"
  (`connected_fundamental_mass_eq_one`, §3) — the gate fields are mutually
  consistent with the geometry and not vacuous;
* the gate restricted to `ℙⁿ` IS the ℙⁿ gate `AmbientLinearSubspaceClassData`
  (§4) — the arbitrary-`V` debt is at least the ℙⁿ debt, as the ledger says.

## Why the gate is V-indexed at the honest analytification, not A-indexed

G0-A is CLOSED (`g0A_analytification_unconditional`,
`GSTProjectivePointsGate.lean:1940-1943`), so the genuine class map can be
stated where it lives: on the HONEST analytification of each `V`.  The
A-indexed shape (`∀ V A`, `GSTG0GateDischargeGAGA.lean:372-378`) quantifies
also over dishonest topologies on the complex points, where the point-class
nonvanishing field below is false (an indiscrete carrier has no positive-degree
cohomology); the V-indexed form is the exact classical statement.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.  Every
still-classical input is an EXPLICIT NAMED FIELD of §3's structure, graded and
routed.  No surjectivity, no algebraicity of Hodge classes, is asserted anywhere.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTProjectivePointsGate
open GSTProjectiveHodgeBigrading
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTComponentCohomologyZero
open GSTAmbientWeightZeroAugmentation
open GSTProjectiveAnalyticConnectedness
open GSTClassicalHodgeNativeCycleCosmicShadow
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTNativeCodimensionCyclePresentation
open GSTCompactNativeCyclePresentation
open GSTClassicalHodgeCompactPresentationRoundtrip
open GSTClassicalHodgePointKernelOperatorLift
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTWeightZeroUniversalDischarge
open GSTWeightZeroGateDischarge
open GSTCanonicalGenuineFamily
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTUniversalGenuineClosure
open GSTG0DebtPn
open GSTAmbientSubspaceSource
open GSTStratificationGate

namespace GSTG0CArbitraryWorld

/-! ## §0 The nonemptiness bridge: honest carrier points are scheme points -/

/-- The base point of the one-point base `complexBase = Spec ℂ` — the zero
prime of the field (the wave-8/9 and wave-11 modules' private
`complexBasePoint`/`ambientComplexBasePoint` mirror,
`GSTProjectivePointsGate.lean:1254`, `GSTAmbientWeightZeroAugmentation.lean:
279-280`). -/
noncomputable def arbitraryComplexBasePoint : complexBase :=
  (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum (CommRingCat.of ℂ))

/-- **NONEMPTYNESS BRIDGE.**  A nonempty analytification carrier gives a
nonempty underlying scheme: the carrier is the actual complex points through
`pointsEquiv`, and a complex point is a base-point section `Spec ℂ → V.X`,
which evaluated at the base prime is a scheme point (the ambient-world
`ambient_scheme_nonempty` pattern, `GSTAmbientWeightZeroAugmentation.lean:
283-285`, at arbitrary `V` and arbitrary `A`). -/
theorem scheme_nonempty_of_analytification_nonempty
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (hne : Nonempty ↥A.space) : Nonempty V.X := by
  obtain ⟨pt⟩ := hne
  obtain ⟨x⟩ : Nonempty (ComplexPoint V) := ⟨A.pointsEquiv.symm pt⟩
  exact ⟨x.1 arbitraryComplexBasePoint⟩

/-! ## §1 THE WEIGHT-ZERO AUGMENTATION AT ARBITRARY V (constructed) -/

/-- **THE GENUINE WEIGHT-ZERO CLASS MAP OF ANY SMOOTH PROJECTIVE CARRIER.**
The total-coefficient augmentation of codimension-`0` cycles, read through
the degree-`0` component machine `componentCohomologyZeroEquiv`
(unconditional for ANY analytification, `GSTComponentCohomologyZero.lean:
492-494`): the class of a codimension-`0` cycle is the constant function of
its total coefficient.  This is the wave-11 ambient construction
`ambientCycleClassZero` (`GSTAmbientWeightZeroAugmentation.lean:127-132`) with
the ambient index `n` replaced by an arbitrary scheme `V` and the ambient
analytification by an arbitrary `A : AnalytificationData V` — nothing else
changes. -/
noncomputable def arbitraryCycleClassZero (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) :
    codimensionCycles V.X 0 →ₗ[ℚ] RationalSingularCohomology A 0 :=
  (componentCohomologyZeroEquiv A).symm.toLinearMap.comp
    ((componentConstantMap A).comp (nativeCycleMass V 0))

/-- **THE AUGMENTATION EQUATION** at arbitrary `V`: the machine reads the
class of any codimension-`0` cycle as the constant function of its total
coefficient (the `ambientCycleClassZero_read` twin,
`GSTAmbientWeightZeroAugmentation.lean:137-141`). -/
theorem arbitraryCycleClassZero_read (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (Z : codimensionCycles V.X 0) :
    componentCohomologyZeroEquiv A (arbitraryCycleClassZero V A Z) =
      fun _ => nativeCycleMass V 0 Z :=
  LinearEquiv.apply_symm_apply _ _

/-- **DEFINITIONAL CONSISTENCY WITH THE AMBIENT LEAF.**  At the ambient
projective world — whose honest analytification IS the unconditional G0-A
product (`projectiveWorldAnalytification`,
`GSTProjectiveHodgeBigrading.lean:319-321`) — the arbitrary-world augmentation
is the wave-11 ambient augmentation, definitionally.  No transport, no cast:
the generalization is literal. -/
theorem arbitraryCycleClassZero_ambient (n : ℕ) :
    arbitraryCycleClassZero (projectiveWorld n) (projectiveWorldAnalytification n) =
      ambientCycleClassZero n :=
  rfl

/-- The mass of the fundamental component cycle at an arbitrary smooth
projective carrier is the number of its irreducible components (the
`ambientFundamentalMass_eq_card` twin, `GSTAmbientWeightZeroAugmentation.lean:
250-259`; every piece is general in `V`). -/
theorem arbitraryFundamentalMass_eq_card (V : SmoothProjectiveComplexScheme) :
    nativeCycleMass V 0 (codimensionZeroFundamentalCycle V) =
      ((codimensionZeroPointFinset V).card : ℚ) := by
  have h1 : nativeCycleMass V 0 (codimensionZeroFundamentalCycle V) =
      presentationMass (codimensionZeroPresentation V) :=
    nativeCycleMass_realize V 0 _
  rw [h1]
  simp [codimensionZeroPresentation, presentationMass]

/-- **THE MASS NONVANISHING AT ARBITRARY V.**  On a nonempty carrier the
fundamental component cycle has nonzero total coefficient: the apex
construction (`apexCodimensionZeroPoint`, general in `V`) puts a genuine
coheight-zero point in the component finset, so its card is positive (the
`ambientFundamentalMass_ne_zero` twin,
`GSTAmbientWeightZeroAugmentation.lean:323-331`). -/
theorem arbitraryFundamentalMass_ne_zero (V : SmoothProjectiveComplexScheme)
    [Nonempty V.X] :
    nativeCycleMass V 0 (codimensionZeroFundamentalCycle V) ≠ 0 := by
  have hapex := apex_mem_codimensionZeroPointFinset V
  have hcard : 0 < (codimensionZeroPointFinset V).card :=
    Finset.card_pos.mpr ⟨apexCodimensionZeroPoint V, hapex⟩
  rw [arbitraryFundamentalMass_eq_card]
  exact_mod_cast ne_of_gt hcard

/-- The fundamental component class of an arbitrary carrier at an arbitrary
analytification. -/
noncomputable def arbitraryFundamentalClass (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) : RationalSingularCohomology A 0 :=
  arbitraryCycleClassZero V A (codimensionZeroFundamentalCycle V)

/-- The reading of the fundamental component class through the machine: the
constant function of the fundamental cycle's mass. -/
theorem arbitraryFundamentalClass_read (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) :
    componentCohomologyZeroEquiv A (arbitraryFundamentalClass V A) =
      fun _ => nativeCycleMass V 0 (codimensionZeroFundamentalCycle V) :=
  arbitraryCycleClassZero_read V A _

/-- **THE CLASS NONVANISHING AT ARBITRARY V.**  On a carrier with a nonempty
honest analytification, the fundamental component class is nonzero: the
machine is injective and the constant function of a nonzero mass is nonzero
at the component point (the `ambientFundamentalClass_ne_zero` twin,
`GSTAmbientWeightZeroAugmentation.lean:354-367`).  This is the weight-`0`
nonvanishing leaf that `GSTWeightZeroGateDischarge` consumes. -/
theorem arbitraryFundamentalClass_ne_zero (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (hne : Nonempty ↥A.space) :
    arbitraryFundamentalClass V A ≠ 0 := by
  haveI : Nonempty V.X := scheme_nonempty_of_analytification_nonempty V A hne
  intro h0
  have hz : componentCohomologyZeroEquiv A (arbitraryFundamentalClass V A) = 0 := by
    rw [h0, map_zero]
  rw [arbitraryFundamentalClass_read] at hz
  obtain ⟨pt⟩ := hne
  have hval : nativeCycleMass V 0 (codimensionZeroFundamentalCycle V) = 0 := by
    have hfun := congrFun hz (ZerothHomotopy.mk pt)
    simpa using hfun
  exact arbitraryFundamentalMass_ne_zero V hval

/-- **THE ZERO-CHART DATUM OF AN ARBITRARY WORLD.**  Any analytification, any
bigrading family, the constructed weight-`0` class map, zero above (the
`ambientZeroChartDatum` twin, `GSTAmbientWeightZeroAugmentation.lean:527-534`).
The higher-weight slots are the named debt of §3; nothing here claims them. -/
noncomputable def arbitraryZeroChartDatum (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V)
    (hbig : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p)) :
    HodgeBigradedBettiData V where
  analytification := A
  hodgeBigrading := hbig
  cycleClass := fun p =>
    match p with
    | 0 => arbitraryCycleClassZero V A
    | _ => 0

/-- Field receipt: the zero-chart datum's weight-`0` class map is the
constructed augmentation (definitional). -/
theorem arbitraryZeroChartDatum_cycleClass_zero (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V)
    (hbig : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p)) :
    (arbitraryZeroChartDatum V A hbig).cycleClass 0 = arbitraryCycleClassZero V A :=
  rfl

/-- **G0-D LAW 1 AT WEIGHT `0`, ARBITRARY V, FREE.**  Every weight-`0` class of
the constructed map has Hodge type `(0,0)` under ANY bigrading: the weight-`0`
rational Hodge fiber is all of `H⁰` (`mem_weight_zero_fiber`,
`GSTWeightZeroGateDischarge.lean:90-95`, through
`rationalHodgeSubspace_eq_top_of_degree_zero`). -/
theorem arbitraryCycleClassZero_is_hodge (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V)
    (hbig : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (Z : codimensionCycles V.X 0) :
    arbitraryCycleClassZero V A Z ∈ rationalHodgeSubspace (hbig 0) :=
  mem_weight_zero_fiber V (arbitraryZeroChartDatum V A hbig) (arbitraryCycleClassZero V A Z)

/-- **THE WEIGHT-ZERO CHART OF THE CONSTRUCTED DATUM IS CYCLIC.**  At every
scheme, every analytification with subsingleton component quotient and
nonempty carrier, every bigrading: the empty word seeded with the fundamental
component cycle is a Krylov-cyclic certificate (the
`ambientZeroChartDatum_cyclic` twin at arbitrary `V`, through the corpus's
nonvanishing engine — no path-joinedness of `ℙⁿ` needed). -/
theorem arbitraryZeroChartDatum_cyclic (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V)
    (hbig : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (hsub : Subsingleton (ZerothHomotopy ↥A.space))
    (hne : Nonempty ↥A.space) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (arbitraryZeroChartDatum V A hbig) 0,
      C.IsKrylovCyclic :=
  weight_zero_cyclic_of_fundamental_generator
    (fundamental_generator_of_nonvanishing (arbitraryZeroChartDatum V A hbig) hsub hne
      (arbitraryFundamentalClass_ne_zero V A hne))

/-- **UNIQUENESS OF THE CONSTANT READING.**  A ℚ-linear weight-`0` class map
whose machine reading is the constant function of the mass at every cycle IS
the constructed augmentation: the machine is injective.  Hence the constant-
reading law pins the weight-`0` slot with no residual freedom. -/
theorem cycleClassZero_eq_of_constant_reading (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V)
    (cl : codimensionCycles V.X 0 →ₗ[ℚ] RationalSingularCohomology A 0)
    (hcl : ∀ Z : codimensionCycles V.X 0,
      componentCohomologyZeroEquiv A (cl Z) = fun _ => nativeCycleMass V 0 Z) :
    cl = arbitraryCycleClassZero V A := by
  ext Z
  apply (componentCohomologyZeroEquiv A).injective
  rw [hcl Z, arbitraryCycleClassZero_read]

/-- **DISTINCT GENERIC POINTS GIVE DISTINCT POINT CYCLES.**  The unit cycle
at a codimension-`p` point is a different cycle from the unit cycle at any
other codimension-`p` point (the twin of
`GSTClassicalHodgeFiberedNativeDescentSeparation.codimensionPointCycle_ne_zero`,
`:73-81`, through the compact presentation bridge). -/
theorem codimensionPointCycle_ne (V : SmoothProjectiveComplexScheme) (p : Nat)
    {x y : CodimensionPoint V.X p} (hxy : x ≠ y) :
    codimensionPointCycle V.X p x ≠ codimensionPointCycle V.X p y := by
  letI : CompactSpace V.X := smoothProjectiveCompactSpace V
  intro h
  apply hxy
  have hP : presentationOfNativeCycleLinear V.X p (codimensionPointCycle V.X p x) =
      presentationOfNativeCycleLinear V.X p (codimensionPointCycle V.X p y) :=
    congrArg (presentationOfNativeCycleLinear V.X p) h
  rw [presentationOfNativeCycleLinear_apply, presentationOfNativeCycle_point,
    presentationOfNativeCycleLinear_apply, presentationOfNativeCycle_point] at hP
  have hx := congrArg (fun φ : FiniteCodimensionPresentation V.X p => φ x) hP
  classical
  rw [Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg (Ne.symm hxy)] at hx
  exact absurd hx one_ne_zero

/-- **THE DISCONNECTED-CARRIER RECEIPT.**  The constructed augmentation assigns
ONE class to every unit component cycle — the constant-`1` function — hence
identifies the classes of distinct irreducible components.  The genuine
weight-`0` class map separates them (the component-indicator construction of
the finite-line honest datum, `honestCycleClassZero_atom`,
`GSTFiniteLineHonestHodgeData.lean:118-140`), so the augmentation is the
genuine weight-`0` class map EXACTLY at connected carriers — which is why §3's
pin is a connected-carrier statement and not a blanket equality. -/
theorem augmentation_collapses_component_classes (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (x y : CodimensionPoint V.X 0) :
    arbitraryCycleClassZero V A (codimensionPointCycle V.X 0 x) =
      arbitraryCycleClassZero V A (codimensionPointCycle V.X 0 y) := by
  apply (componentCohomologyZeroEquiv A).injective
  simp only [arbitraryCycleClassZero_read, nativeCycleMass_point]

/-! ## §2 THE POINT-CYCLE DETERMINATION THEOREM (the construction debt, pinned) -/

/-- **A CLASS MAP IS ITS VALUES ON POINT CYCLES.**  On a smooth projective
carrier, two ℚ-linear maps out of `codimensionCycles V.X p` that agree on
every unit point cycle are equal: every cycle is the realization of its finite
coefficient presentation (the compact presentation roundtrip), and the
realization is the finite combination of its point cycles
(`linearMap_realizeFiniteCodimensionPresentation`).  The G0-C construction at
weight `p` is therefore EXACTLY the assignment of a class to each irreducible
codimension-`p` subvariety (the closure of each coheight-`p` point), ℚ-extended
— the drop's `NOTES.md` §4 ledger names the classical constructions of those
classes and their Mathlib-pin grade. -/
theorem cycleClass_eq_of_pointCycle_agree (V : SmoothProjectiveComplexScheme)
    {Coh : Type*} [AddCommGroup Coh] [Module ℚ Coh] (p : Nat)
    (cl cl' : codimensionCycles V.X p →ₗ[ℚ] Coh)
    (h : ∀ x : CodimensionPoint V.X p,
      cl (codimensionPointCycle V.X p x) = cl' (codimensionPointCycle V.X p x)) :
    cl = cl' := by
  letI : CompactSpace V.X := smoothProjectiveCompactSpace V
  ext Z
  calc cl Z = cl (realizeFiniteCodimensionPresentation V.X p
        (presentationOfNativeCycle V.X p Z)) := by rw [realize_presentationOfNativeCycle V p Z]
    _ = (presentationOfNativeCycle V.X p Z).sum
        (fun x q => q • cl (codimensionPointCycle V.X p x)) :=
        linearMap_realizeFiniteCodimensionPresentation V.X p cl _
    _ = (presentationOfNativeCycle V.X p Z).sum
        (fun x q => q • cl' (codimensionPointCycle V.X p x)) := by
        simp only [Finsupp.sum, h]
    _ = cl' (realizeFiniteCodimensionPresentation V.X p
        (presentationOfNativeCycle V.X p Z)) :=
        (linearMap_realizeFiniteCodimensionPresentation V.X p cl' _).symm
    _ = cl' Z := by rw [realize_presentationOfNativeCycle V p Z]

/-! ## §3 THE GATE: the fundamental-class map at arbitrary V, weight by weight -/

/-- **THE ARBITRARY-WORLD FUNDAMENTAL-CLASS GATE (G0-C at arbitrary `V`).**
The ℚ-linear fundamental-class map of EVERY smooth projective complex scheme
at EVERY codimension weight, on the HONEST analytification (G0-A closed), with
its weight-`0` content pinned to the §1 construction and its seed-side
nonvanishing made explicit.  Grade: classical-unimplemented — the
orientation/Gysin construction of the classes of irreducible subvarieties
(routes: the drop's `NOTES.md` §4 ledger).  No field says that any Hodge
class is algebraic.

MISSING INPUTS (HYPOTHESIS G0-C at arbitrary `V`), one per field:
* `fundamentalClass` — `FundamentalClassOfCodimensionPCycle` at arbitrary `V`
  (`GSTCanonicalGenuineFamily.lean:239-251`): `cl(W) ∈ H^{2p}(V^an, ℚ)` for
  every integral codimension-`p` `W ⊆ V.X`, extended ℚ-linearly (by §2, the
  extension is forced).
* `connected_augmentation` — the weight-`0` identity: on a connected carrier
  the fundamental class of a component combination is the constant function of
  its total coefficient (classical: `H⁰ = ℚ`, every component class is `1`).
  Constructed here as the map; the gate asserts the genuine map equals it.
* `fundamental_reads_unit` — the fundamental component cycle reads as the
  constant-`1` function on every carrier (the C-0 leaf of
  `GSTWeightZeroGateDischarge.canonical_weight_zero_generator_of_augmentation`;
  classical: each irreducible component contributes exactly one path component
  to the honest analytification of a smooth carrier).
* `point_ne_zero` — the class of every irreducible codimension-`p` subvariety
  is nonzero (classical: Poincaré duality against a generic complementary
  section, or the local fundamental class at a smooth point). -/
structure ArbitraryFundamentalClassData where
  /-- The fundamental-class map `cl : Z^p(V) → H^{2p}(V^an, ℚ)` at every
  scheme and weight, on the honest analytification. -/
  fundamentalClass : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p)
  /-- On a connected honest carrier the weight-`0` slot IS the constructed
  augmentation of §1. -/
  connected_augmentation : ∀ (V : SmoothProjectiveComplexScheme)
    (hsub : Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)),
      fundamentalClass V 0 = arbitraryCycleClassZero V (g0A_analytification_unconditional V)
  /-- The fundamental component cycle reads as the unit on every carrier. -/
  fundamental_reads_unit : ∀ (V : SmoothProjectiveComplexScheme),
    componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
      (fundamentalClass V 0 (codimensionZeroFundamentalCycle V)) = fun _ => 1
  /-- Nonvanishing on every irreducible-subvariety point cycle. -/
  point_ne_zero : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (x : CodimensionPoint V.X p),
      fundamentalClass V p (codimensionPointCycle V.X p x) ≠ 0

/-- **CONNECTED NONVANISHING ON NONZERO-MASS CYCLES.**  Under the gate, at
every connected nonempty carrier the weight-`0` class of any codimension-`0`
cycle of nonzero total coefficient is nonzero (the pin, the reading, and the
injectivity of the machine). -/
theorem fundamental_ne_zero_of_mass (D : ArbitraryFundamentalClassData)
    (V : SmoothProjectiveComplexScheme) (Z : codimensionCycles V.X 0)
    (hsub : Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space))
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space)
    (hZ : nativeCycleMass V 0 Z ≠ 0) :
    D.fundamentalClass V 0 Z ≠ 0 := by
  rw [D.connected_augmentation V hsub]
  intro h0
  have hz : componentCohomologyZeroEquiv (g0A_analytification_unconditional V)
      (arbitraryCycleClassZero V (g0A_analytification_unconditional V) Z) = 0 := by
    rw [h0, map_zero]
  rw [arbitraryCycleClassZero_read] at hz
  obtain ⟨pt⟩ := hne
  exact hZ (by simpa using congrFun hz (ZerothHomotopy.mk pt))

/-- **THE GATE'S ARITHMETIC CONSEQUENCE.**  The connected pin together with
the unit reading forces the classical fact that a nonempty connected honest
carrier has ONE irreducible component: the fundamental cycle's mass — the
component count (`arbitraryFundamentalMass_eq_card`) — is `1`.  So the gate's
weight-`0` fields carry genuine arithmetic content (they are NOT a tautology),
and that content is classically TRUE — the fields are mutually consistent
with the geometry. -/
theorem connected_fundamental_mass_eq_one (D : ArbitraryFundamentalClassData)
    (V : SmoothProjectiveComplexScheme)
    (hsub : Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space))
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    nativeCycleMass V 0 (codimensionZeroFundamentalCycle V) = 1 := by
  have hunit := D.fundamental_reads_unit V
  rw [D.connected_augmentation V hsub] at hunit
  rw [arbitraryCycleClassZero_read] at hunit
  obtain ⟨pt⟩ := hne
  simpa using congrFun hunit (ZerothHomotopy.mk pt)

/-! ## §4 THE DISCHARGES: the record, C-0, the weight-zero chart, the ℙⁿ gate -/

/-- **THE M1 RECORD FROM THE GATE.**  G0-A is the unconditional theorem; G0-C
is the gate; G0-B and G0-D enter as the remaining two named families, stated
on the honest analytification.  Together: a full `ClassicalG0Inputs` record —
the family over which the universal closure quantifies exists as a term as
soon as §3's gate, a bigrading family, and a spine family are supplied. -/
noncomputable def classicalG0InputsOfFundamentalClassData
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V)) :
    ClassicalG0Inputs where
  analytification := g0A_analytification_unconditional
  hodgeBigrading := hbig
  cycleClass := D.fundamentalClass
  spine := spine

/-- **C-0 IS A THEOREM OF THE GATE.**  The named closure gate C-0
(`canonical_weight_zero_generator`) holds for the record of §4 from the gate's
connected pin alone — G0-B and G0-D are never touched.  At every connected
nonempty carrier the fundamental component cycle's class is the constructed
augmentation class (the pin), which is nonzero (§1), and the corpus's
nonvanishing engine generates the whole weight-`0` fiber. -/
theorem canonical_weight_zero_generator_of_fundamental_class_data
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V)) :
    canonical_weight_zero_generator
      (classicalG0InputsOfFundamentalClassData D hbig spine) := by
  intro V hconn hne
  haveI : Nonempty V.X :=
    scheme_nonempty_of_analytification_nonempty V (g0A_analytification_unconditional V) hne
  exact GSTWeightZeroGateDischarge.weight_zero_generator_discharged_of_nonvanishing
    (classicalG0InputsOfFundamentalClassData D hbig spine) V hconn hne
    (fundamental_ne_zero_of_mass D V (codimensionZeroFundamentalCycle V) hconn hne
      (arbitraryFundamentalMass_ne_zero V))

/-- **THE WEIGHT-ZERO CHART OF THE RECORD CLOSES.**  Through the green
consumer `canonical_weight_zero_free`: at every connected nonempty carrier the
canonical family of the gate-built record carries a Krylov-cyclic weight-`0`
certificate — unconditionally in the connectivity hypotheses. -/
theorem canonical_weight_zero_chart_of_fundamental_class_data
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (spine : ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V
        (canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
          D.fundamentalClass V))
    (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space))
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V
      (canonicalGenuineFamilyOf (classicalG0InputsOfFundamentalClassData D hbig spine) V) 0,
      C.IsKrylovCyclic :=
  canonical_weight_zero_free _
    (canonical_weight_zero_generator_of_fundamental_class_data D hbig spine) V hconn hne

/-- **C-0 FROM THE CONNECTED PIN AT ANY RECORD** (the gate-free form).  Any
classical input record whose weight-`0` class map is the constructed
augmentation at every connected carrier satisfies C-0 outright.  The pin is an
EQUATION between the record's map and a constructed map — it names no Hodge
content, no surjectivity, no basis; at a connected carrier it is the classical
weight-`0` identity (the augmentation reading), and §1 proves it is false at
disconnected carriers — hence the connectivity hypothesis on the pin, matching
the connectivity hypothesis inside the C-0 body itself. -/
theorem canonical_weight_zero_generator_of_connected_augmentation_pin
    (inp : ClassicalG0Inputs)
    (hpin : ∀ (V : SmoothProjectiveComplexScheme),
      Subsingleton (ZerothHomotopy ↥(inp.analytification V).space) →
        inp.cycleClass V 0 = arbitraryCycleClassZero V (inp.analytification V)) :
    canonical_weight_zero_generator inp := by
  intro V hconn hne
  haveI : Nonempty V.X :=
    scheme_nonempty_of_analytification_nonempty V (inp.analytification V) hne
  apply GSTWeightZeroGateDischarge.weight_zero_generator_discharged_of_nonvanishing inp V hconn hne
  show inp.cycleClass V 0 (codimensionZeroFundamentalCycle V) ≠ 0
  rw [hpin V hconn]
  exact arbitraryFundamentalClass_ne_zero V (inp.analytification V) hne

/-- **THE ℙⁿ GATE IS A RESTRICTION OF THE ARBITRARY GATE.**  From the
arbitrary-world gate one constructs `AmbientLinearSubspaceClassData`
(`GSTG0DebtPn.lean:201`): the class maps at the ambient worlds are the
gate's maps at `projectiveWorld n` (its honest analytification IS the
unconditional G0-A product), the linear-subspace nonvanishing is the gate's
point nonvanishing at the subspace generic point (the subspace cycle is that
point cycle, `GSTAmbientSubspaceSource.lean:496-505`), and the weight-`0`
augmentation pin is the gate's connected pin at the path-connected ambient
carrier (`ambientJoinPath`, through the component collapse).  Hence the
arbitrary-`V` G0-C debt is AT LEAST the ℙⁿ G0-C debt, and every ℙⁿ closure
row of `GSTG0DebtPn` §4 fires under the arbitrary gate. -/
noncomputable def ambientLinearSubspaceClassDataOfFundamentalClassData
    (D : ArbitraryFundamentalClassData) : AmbientLinearSubspaceClassData where
  fundamentalClass n p := D.fundamentalClass (projectiveWorld n) p
  subspace_ne_zero n p hp :=
    D.point_ne_zero (projectiveWorld n) p (ambientSubspaceCodimensionPoint n p hp)
  augmentation n :=
    (D.connected_augmentation (projectiveWorld n)
      (subsingleton_zerothHomotopy_of_pathJoined (ambientJoinPath n))).trans
      (arbitraryCycleClassZero_ambient n)

/-- The ambient closure rows fire under the arbitrary gate: the chart-level
Hodge statement at every live ambient chart (one of the three rank-one rows
of `GSTG0DebtPn` §4), stated here as the restriction receipt. -/
theorem ambient_chartHodgeStatement_of_fundamental_class_data
    (D : ArbitraryFundamentalClassData) (B : AmbientProjectiveCohomologyData)
    (n p : Nat) (hp : p ≤ n) :
    ChartHodgeStatement (projectiveWorld n)
      (ambientGenuineDatum n (ambientLinearSubspaceClassDataOfFundamentalClassData D)) p :=
  ambient_chartHodgeStatement_of_gates B
    (ambientLinearSubspaceClassDataOfFundamentalClassData D) n p hp

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check arbitraryComplexBasePoint
#check scheme_nonempty_of_analytification_nonempty
#check arbitraryCycleClassZero
#check arbitraryCycleClassZero_read
#check arbitraryCycleClassZero_ambient
#check arbitraryFundamentalMass_eq_card
#check arbitraryFundamentalMass_ne_zero
#check arbitraryFundamentalClass
#check arbitraryFundamentalClass_read
#check arbitraryFundamentalClass_ne_zero
#check arbitraryZeroChartDatum
#check arbitraryZeroChartDatum_cycleClass_zero
#check arbitraryCycleClassZero_is_hodge
#check arbitraryZeroChartDatum_cyclic
#check cycleClassZero_eq_of_constant_reading
#check codimensionPointCycle_ne
#check augmentation_collapses_component_classes
#check cycleClass_eq_of_pointCycle_agree
#check ArbitraryFundamentalClassData
#check fundamental_ne_zero_of_mass
#check connected_fundamental_mass_eq_one
#check classicalG0InputsOfFundamentalClassData
#check canonical_weight_zero_generator_of_fundamental_class_data
#check canonical_weight_zero_chart_of_fundamental_class_data
#check canonical_weight_zero_generator_of_connected_augmentation_pin
#check ambientLinearSubspaceClassDataOfFundamentalClassData
#check ambient_chartHodgeStatement_of_fundamental_class_data

#print axioms scheme_nonempty_of_analytification_nonempty
#print axioms arbitraryCycleClassZero
#print axioms arbitraryCycleClassZero_read
#print axioms arbitraryCycleClassZero_ambient
#print axioms arbitraryFundamentalMass_eq_card
#print axioms arbitraryFundamentalMass_ne_zero
#print axioms arbitraryFundamentalClass
#print axioms arbitraryFundamentalClass_read
#print axioms arbitraryFundamentalClass_ne_zero
#print axioms arbitraryZeroChartDatum
#print axioms arbitraryZeroChartDatum_cycleClass_zero
#print axioms arbitraryCycleClassZero_is_hodge
#print axioms arbitraryZeroChartDatum_cyclic
#print axioms cycleClassZero_eq_of_constant_reading
#print axioms codimensionPointCycle_ne
#print axioms augmentation_collapses_component_classes
#print axioms cycleClass_eq_of_pointCycle_agree
#print axioms fundamental_ne_zero_of_mass
#print axioms connected_fundamental_mass_eq_one
#print axioms classicalG0InputsOfFundamentalClassData
#print axioms canonical_weight_zero_generator_of_fundamental_class_data
#print axioms canonical_weight_zero_chart_of_fundamental_class_data
#print axioms canonical_weight_zero_generator_of_connected_augmentation_pin
#print axioms ambientLinearSubspaceClassDataOfFundamentalClassData
#print axioms ambient_chartHodgeStatement_of_fundamental_class_data

end GSTG0CArbitraryWorld

end -- noncomputable section

/-!
MODULE STATUS (W3-B — G0-C at arbitrary `V`).

CONSTRUCTED (unconditional, every `V`): the weight-`0` augmentation class map
`arbitraryCycleClassZero V A` on every analytification (§1), its reading, the
fundamental mass rows, the class nonvanishing, the Hodge type at weight `0`,
the cyclic weight-`0` chart of the constructed datum at connected nonempty
carriers, the uniqueness of the constant reading, the point-cycle
distinctness and the disconnected-carrier collapse receipt; the point-cycle
determination theorem (§2).

GATED (named, graded, routed): the fundamental classes at weights `p ≥ 1`
and the point-class nonvanishing — the fields of
`ArbitraryFundamentalClassData` (§3), whose weight-`0` content is the §1
construction.

DERIVED FROM THE GATE: the M1 record (§4), C-0 for that record (§4), the
weight-`0` chart closure (§4), the ℙⁿ gate `AmbientLinearSubspaceClassData`
and the ambient chart-Hodge row (§4).  C-0 from the connected pin at any
record (§4, gate-free).

NOT CLAIMED: any instantiation of the gate; any surjectivity; any Hodge
statement at any new chart; any weight-`p ≥ 1` class at any new world.
Expected axiom set of every receipt above: `[propext, Classical.choice,
Quot.sound]`.
-/
