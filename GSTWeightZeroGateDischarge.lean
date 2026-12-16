/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTUniversalGenuineClosure
import GSTComponentCohomologyZero
import GSTClassicalHodgeGeometricCycleClassSpine

/-!
# F-2 — THE C-0 WEIGHT-ZERO GATE DISCHARGE: THE MONOGENIC GENERATOR

`GSTUniversalGenuineClosure.canonical_weight_zero_generator` (the named
hypothesis C-0, consumed by `canonical_weight_zero_free`) says: on a connected
carrier, the class of the canonical codimension-`0` fundamental cycle
generates the whole weight-`0` rational Hodge fiber of the canonical genuine
family.  Its documented content (`GSTUniversalGenuineClosure.lean:289-320`)
splits into two layers:

* GREEN (already in the cone): the weight-`0` rational Hodge subspace is
  FORCED to `⊤` (`rationalHodgeSubspace_eq_top_of_degree_zero`), the seed
  Hodge membership is FREE (`GSTWeightZeroUniversalDischarge.
  fundamentalCycle_hodge_zero`), and the H⁰ machine
  `componentCohomologyZeroEquiv` (`GSTComponentCohomologyZero.lean:492-494`,
  `H⁰(A, ℚ) ≃ₗ (ZerothHomotopy ↥A.space → ℚ)`, unconditional for ANY
  analytification) is available;
* THE MISSING LEAF: the AUGMENTATION EQUATION — the fundamental cycle's class
  reads as the constant-`1` function under the H⁰ machine.

This module DISCHARGES the gate from that leaf, stated as an explicit local
hypothesis, and isolates the leaf as the exact residual:

* §1 — the weight-`0` fiber is all of `H⁰` (every degree-`0` class is of
  type `(0,0)`);
* §2 — the subsingleton-component monogenicity engine: on an analytification
  with subsingleton path-component quotient, the augmentation equation (or
  merely the nonvanishing of the class) makes its class generate all of `H⁰`
  — the transposition of the kernel-checked ambient reduction
  `mono_zero_of_pathJoined` (`GSTProjectiveAnalyticConnectedness.lean:501`)
  from the path-joined ambient carrier to an arbitrary analytification;
* §3 — the fiber-level fundamental generator (the seed of the empty-word
  certificate);
* §4 — THE PACKAGE: `weight_zero_generator_discharged`, the EXACT body of
  `canonical_weight_zero_generator inp` at every `V`, from the augmentation
  equation at `V` (and the strictly weaker nonvanishing form), plus the
  wholesale discharge of the named hypothesis and the weight-`0` chart
  closure through `canonical_weight_zero_free`;
* §5 — the residual isolation: the zero-cycle-class datum satisfies EVERY
  G0-D spine law (`GSTClassicalHodgeGeometricCycleClassSpine.
  zeroCycleClassSpine`) yet FAILS the weight-`0` generator property on every
  nonempty carrier — so the augmentation/nonvanishing leaf is genuinely
  independent of the spine laws.  It is exactly the weight-`0` row of the
  G0-C cycle-class construction, constructed in the corpus only at the
  ambient projective worlds (`GSTAmbientWeightZeroAugmentation.lean:
  ambientCycleClassZero_read`, `ambientFundamentalClass_ne_zero`).

Honesty ledger: no `sorry`, no new axiom, no `native_decide`.  The leaf is
never faked: every discharge theorem consumes it as an explicit named
hypothesis, and §5 proves it cannot be dropped.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTFinitePointHodgeData
open GSTWeightZeroUniversalDischarge
open GSTComponentCohomologyZero
open GSTCanonicalGenuineFamily
open GSTClassicalHodgeStage2GSemanticRigidity
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

namespace GSTWeightZeroGateDischarge

/-! ## §1 The weight-zero fiber is all of H⁰ -/

/-- **THE WEIGHT-ZERO FIBER IS ALL OF H⁰.**  For ANY Hodge datum on ANY smooth
projective complex scheme, EVERY degree-`0` rational singular cohomology class
lies in the weight-`0` rational Hodge fiber: the weight-`2·0` bigrading has
the single `(0,0)` slot, forced to span by the `spans` field
(`rationalHodgeSubspace_eq_top_of_degree_zero`).  This is the identification
of the fiber `ClassicalHodgeFiber V H 0` with the full `H⁰` consumed by the
monogenicity engine below. -/
theorem mem_weight_zero_fiber (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V)
    (alpha : RationalSingularCohomology H.analytification 0) :
    alpha ∈ rationalHodgeSubspace (H.hodgeBigrading 0) := by
  rw [rationalHodgeSubspace_eq_top_of_degree_zero H]
  exact Submodule.mem_top

/-! ## §2 The subsingleton-component H⁰ monogenicity engine

On an analytification `A` whose path-component quotient is a subsingleton and
whose carrier is nonempty, the degree-`0` cohomology is a line: through the
H⁰ machine `componentCohomologyZeroEquiv A`, every class is the scalar
multiple of any FIXED nonzero class.  The engine is stated twice — from the
augmentation equation (the transported scalar is explicit: the machine's
value on the class at the component point) and from mere nonvanishing (the
transposition of the kernel-checked `mono_zero_of_pathJoined`). -/

/-- **H⁰ NONVANISHING FROM THE AUGMENTATION EQUATION.**  If the machine reads
the class `κ` as the constant-`1` function and the carrier is nonempty, then
`κ ≠ 0`: the machine is injective and `1 ≠ 0` at the component point. -/
theorem h0_nonvanishing_of_augmentation
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V)
    (hne : Nonempty ↥A.space)
    (κ : RationalSingularCohomology A 0)
    (haug : componentCohomologyZeroEquiv A κ = fun _ => 1) :
    κ ≠ 0 := by
  intro h0
  have hz0 : ZerothHomotopy ↥A.space :=
    ZerothHomotopy.mk (Classical.choice hne)
  have h1 : componentCohomologyZeroEquiv A κ hz0 = 1 := by
    have h := congrFun haug hz0
    simpa using h
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- **H⁰ MONOGENICITY FROM THE AUGMENTATION EQUATION.**  On an analytification
with subsingleton path-component quotient and nonempty carrier, a class `κ`
whose machine-reading is the constant-`1` function generates ALL of `H⁰` as a
ℚ-module: every class `x` reads as the constant function of its value `q` at
the component point, and constant functions are the scalar multiples of the
constant-`1` function — the reading of `κ`.  The transported scalar is
explicit: `q = componentCohomologyZeroEquiv A x z₀`. -/
theorem h0_monogenic_of_augmentation
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V)
    (hsub : Subsingleton (ZerothHomotopy ↥A.space))
    (hne : Nonempty ↥A.space)
    (κ : RationalSingularCohomology A 0)
    (haug : componentCohomologyZeroEquiv A κ = fun _ => 1) :
    ∀ x : RationalSingularCohomology A 0, ∃ q : ℚ, x = q • κ := by
  have hz0 : ZerothHomotopy ↥A.space :=
    ZerothHomotopy.mk (Classical.choice hne)
  have hκz : ∀ z : ZerothHomotopy ↥A.space,
      componentCohomologyZeroEquiv A κ z = 1 := by
    intro z
    have h := congrFun haug z
    simpa using h
  intro x
  refine ⟨componentCohomologyZeroEquiv A x hz0, ?_⟩
  apply (componentCohomologyZeroEquiv A).injective
  funext z
  have hx : componentCohomologyZeroEquiv A x z =
      componentCohomologyZeroEquiv A x hz0 :=
    congrArg (componentCohomologyZeroEquiv A x)
      (@Subsingleton.elim (ZerothHomotopy ↥A.space) hsub z hz0)
  calc componentCohomologyZeroEquiv A x z
      = componentCohomologyZeroEquiv A x hz0 := hx
    _ = (componentCohomologyZeroEquiv A x hz0) •
        (componentCohomologyZeroEquiv A κ z) := by
      rw [hκz z, smul_eq_mul, mul_one]
    _ = ((componentCohomologyZeroEquiv A x hz0) •
        componentCohomologyZeroEquiv A κ) z :=
      (Pi.smul_apply _ _ z).symm
    _ = componentCohomologyZeroEquiv A
        ((componentCohomologyZeroEquiv A x hz0) • κ) z :=
      congrArg (fun w : ZerothHomotopy ↥A.space → ℚ => w z)
        (LinearEquiv.map_smul (componentCohomologyZeroEquiv A) _ κ).symm

/-- **H⁰ MONOGENICITY FROM NONVANISHING (the transposed reduction).**  On an
analytification with subsingleton path-component quotient and nonempty
carrier, ANY nonzero degree-`0` class generates ALL of `H⁰` as a ℚ-module.
This is the verbatim transposition of the kernel-checked ambient reduction
`mono_zero_of_pathJoined` (`GSTProjectiveAnalyticConnectedness.lean:501-575`)
onto an arbitrary analytification: the path-joined premise is weakened to the
subsingleton component quotient, and the nonemptiness of the component index
is a hypothesis instead of a by-contradiction derivative.  The generator
scalar is the machine-value quotient `E x z₀ / E κ z₀`. -/
theorem h0_monogenic_of_nonzero
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V)
    (hsub : Subsingleton (ZerothHomotopy ↥A.space))
    (hne : Nonempty ↥A.space)
    (κ : RationalSingularCohomology A 0) (hκ0 : κ ≠ 0) :
    ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ := by
  have hz0 : ZerothHomotopy ↥A.space :=
    ZerothHomotopy.mk (Classical.choice hne)
  have hκ : ∀ z : ZerothHomotopy ↥A.space,
      componentCohomologyZeroEquiv A κ z =
        componentCohomologyZeroEquiv A κ hz0 :=
    fun z => congrArg (componentCohomologyZeroEquiv A κ)
      (@Subsingleton.elim (ZerothHomotopy ↥A.space) hsub z hz0)
  have hg0 : componentCohomologyZeroEquiv A κ hz0 ≠ 0 := by
    intro h
    apply hκ0
    apply (componentCohomologyZeroEquiv A).injective
    have hzero : componentCohomologyZeroEquiv A κ = 0 :=
      funext (fun z => (hκ z).trans h)
    exact hzero.trans (LinearEquiv.map_zero (componentCohomologyZeroEquiv A)).symm
  intro x
  refine ⟨componentCohomologyZeroEquiv A x hz0 *
    (componentCohomologyZeroEquiv A κ hz0)⁻¹, ?_⟩
  apply (componentCohomologyZeroEquiv A).injective
  funext z
  have hx : componentCohomologyZeroEquiv A x z =
      componentCohomologyZeroEquiv A x hz0 :=
    congrArg (componentCohomologyZeroEquiv A x)
      (@Subsingleton.elim (ZerothHomotopy ↥A.space) hsub z hz0)
  have hsmul : componentCohomologyZeroEquiv A
      ((componentCohomologyZeroEquiv A x hz0 *
        (componentCohomologyZeroEquiv A κ hz0)⁻¹) • κ)
      = (componentCohomologyZeroEquiv A x hz0 *
        (componentCohomologyZeroEquiv A κ hz0)⁻¹) •
        componentCohomologyZeroEquiv A κ :=
    LinearEquiv.map_smul (componentCohomologyZeroEquiv A) _ κ
  calc componentCohomologyZeroEquiv A x z
      = componentCohomologyZeroEquiv A x hz0 := hx
    _ = (componentCohomologyZeroEquiv A x hz0 *
          (componentCohomologyZeroEquiv A κ hz0)⁻¹) *
          componentCohomologyZeroEquiv A κ hz0 := by
      rw [mul_assoc, inv_mul_cancel₀ hg0, mul_one]
    _ = (componentCohomologyZeroEquiv A x hz0 *
          (componentCohomologyZeroEquiv A κ hz0)⁻¹) *
          componentCohomologyZeroEquiv A κ z := by
      rw [hκ z]
    _ = (componentCohomologyZeroEquiv A x hz0 *
          (componentCohomologyZeroEquiv A κ hz0)⁻¹) •
          componentCohomologyZeroEquiv A κ z :=
      (smul_eq_mul _ _).symm
    _ = ((componentCohomologyZeroEquiv A x hz0 *
            (componentCohomologyZeroEquiv A κ hz0)⁻¹) •
          componentCohomologyZeroEquiv A κ) z :=
      (Pi.smul_apply _ _ z).symm
    _ = componentCohomologyZeroEquiv A
          ((componentCohomologyZeroEquiv A x hz0 *
            (componentCohomologyZeroEquiv A κ hz0)⁻¹) • κ) z :=
      congrArg (fun w : ZerothHomotopy ↥A.space → ℚ => w z)
        hsmul.symm

/-! ## §3 The fiber-level fundamental generator -/

/-- **THE FUNDAMENTAL GENERATOR, AUGMENTATION FORM.**  For ANY Hodge datum on
ANY smooth projective complex scheme whose analytification has subsingleton
component quotient and nonempty carrier: if the machine reads the fundamental
component cycle's class as the constant-`1` function (the augmentation
equation — the exact missing leaf of the C-0 gate), then the empty-word
certificate seeded with the fundamental component cycle generates the whole
weight-`0` fiber.  This is the body of `canonical_weight_zero_generator` at
the datum level. -/
theorem fundamental_generator_of_augmentation
    {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    (hsub : Subsingleton (ZerothHomotopy ↥H.analytification.space))
    (hne : Nonempty ↥H.analytification.space)
    (haug : componentCohomologyZeroEquiv H.analytification
      (H.cycleClass 0 (codimensionZeroFundamentalCycle V)) = fun _ => 1) :
    ∀ x : ClassicalHodgeFiber V H 0, ∃ q : ℚ,
      x = q • (emptyWordSeedCertificate (codimensionZeroFundamentalCycle V)
        (fundamentalCycle_hodge_zero V H)).seed := by
  intro x
  obtain ⟨q, hq⟩ :=
    h0_monogenic_of_augmentation H.analytification hsub hne _ haug x.1
  exact ⟨q, Subtype.ext hq⟩

/-- **THE FUNDAMENTAL GENERATOR, NONVANISHING FORM.**  The strictly weaker
leaf suffices: if the fundamental component cycle's class is merely NONZERO
(as is constructed at the ambient projective worlds,
`ambientFundamentalClass_ne_zero`), the empty-word certificate seeded with the
fundamental component cycle still generates the whole weight-`0` fiber. -/
theorem fundamental_generator_of_nonvanishing
    {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    (hsub : Subsingleton (ZerothHomotopy ↥H.analytification.space))
    (hne : Nonempty ↥H.analytification.space)
    (hκ0 : H.cycleClass 0 (codimensionZeroFundamentalCycle V) ≠ 0) :
    ∀ x : ClassicalHodgeFiber V H 0, ∃ q : ℚ,
      x = q • (emptyWordSeedCertificate (codimensionZeroFundamentalCycle V)
        (fundamentalCycle_hodge_zero V H)).seed := by
  intro x
  obtain ⟨q, hq⟩ :=
    h0_monogenic_of_nonzero H.analytification hsub hne _ hκ0 x.1
  exact ⟨q, Subtype.ext hq⟩

/-! ## §4 THE C-0 PACKAGE: the gate body discharged from the leaf -/

/-- **THE C-0 PACKAGE THEOREM (execution-order item 7).**  The EXACT body of
`GSTUniversalGenuineClosure.canonical_weight_zero_generator inp` at `V`,
proved from the corpus's own weight-`0` machinery plus the augmentation
equation at `V` (the missing leaf, isolated as the explicit hypothesis
`haug`): on a connected nonempty carrier, every weight-`0` fiber element of
the canonical genuine family is a rational multiple of the empty-word seed of
the fundamental component cycle.

CONSUMER NOTE: with this theorem as `hC0`, the GREEN consumer
`GSTUniversalGenuineClosure.canonical_weight_zero_free inp hC0 V hconn hne`
fires — the weight-`0` chart of the canonical family at `V` carries a
Krylov-cyclic certificate UNCONDITIONALLY in `hconn`/`hne` (see
`canonical_weight_zero_chart_of_augmentation` below for the assembled modus
ponens).  The leaf `haug` is the weight-`0` row of the G0-C cycle-class
construction: classical (the fundamental class evaluates to `1` on each
path component), and constructed in the corpus at the ambient projective
worlds (`ambientCycleClassZero_read`). -/
theorem weight_zero_generator_discharged (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton (ZerothHomotopy ↥(inp.analytification V).space))
    (hne : Nonempty ↥(inp.analytification V).space)
    (haug : componentCohomologyZeroEquiv (inp.analytification V)
      ((canonicalGenuineFamilyOf inp V).cycleClass 0
        (codimensionZeroFundamentalCycle V)) = fun _ => 1) :
    ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) 0, ∃ q : ℚ,
      x = q • (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate
        (codimensionZeroFundamentalCycle V)
        (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero V
          (canonicalGenuineFamilyOf inp V))).seed :=
  fundamental_generator_of_augmentation (canonicalGenuineFamilyOf inp V) hconn hne haug

/-- **THE C-0 PACKAGE THEOREM, NONVANISHING FORM.**  The same exact gate body
from the strictly weaker leaf — mere nonvanishing of the fundamental component
cycle's class at `V` (the ambient-world reading `ambientFundamentalClass_ne_zero`
is of exactly this shape). -/
theorem weight_zero_generator_discharged_of_nonvanishing (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton (ZerothHomotopy ↥(inp.analytification V).space))
    (hne : Nonempty ↥(inp.analytification V).space)
    (hκ0 : (canonicalGenuineFamilyOf inp V).cycleClass 0
      (codimensionZeroFundamentalCycle V) ≠ 0) :
    ∀ x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) 0, ∃ q : ℚ,
      x = q • (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate
        (codimensionZeroFundamentalCycle V)
        (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero V
          (canonicalGenuineFamilyOf inp V))).seed :=
  fundamental_generator_of_nonvanishing (canonicalGenuineFamilyOf inp V) hconn hne hκ0

/-- **THE NAMED HYPOTHESIS C-0, DISCHARGED FROM THE AUGMENTATION LEAF.**  If
the augmentation equation holds for the canonical family at EVERY smooth
projective complex scheme, then the named hypothesis
`canonical_weight_zero_generator inp` of the universal closure holds outright
— no connectedness hypothesis survives at this level, because the gate body
itself carries `hconn`/`hne` pointwise. -/
theorem canonical_weight_zero_generator_of_augmentation (inp : ClassicalG0Inputs)
    (haug : ∀ V : SmoothProjectiveComplexScheme,
      componentCohomologyZeroEquiv (inp.analytification V)
        ((canonicalGenuineFamilyOf inp V).cycleClass 0
          (codimensionZeroFundamentalCycle V)) = fun _ => 1) :
    GSTUniversalGenuineClosure.canonical_weight_zero_generator inp :=
  fun V hconn hne => weight_zero_generator_discharged inp V hconn hne (haug V)

/-- **THE NAMED HYPOTHESIS C-0, DISCHARGED FROM NONVANISHING.**  If the
fundamental component cycle's class is nonzero for the canonical family at
EVERY smooth projective complex scheme, the named hypothesis
`canonical_weight_zero_generator inp` holds outright. -/
theorem canonical_weight_zero_generator_of_nonvanishing (inp : ClassicalG0Inputs)
    (hκ0 : ∀ V : SmoothProjectiveComplexScheme,
      (canonicalGenuineFamilyOf inp V).cycleClass 0
        (codimensionZeroFundamentalCycle V) ≠ 0) :
    GSTUniversalGenuineClosure.canonical_weight_zero_generator inp :=
  fun V hconn hne => weight_zero_generator_discharged_of_nonvanishing inp V hconn hne (hκ0 V)

/-- **THE WEIGHT-ZERO CHARTS CLOSE (the consumer fires).**  Given the
augmentation leaf at every scheme, the weight-`0` chart of the canonical
genuine family at every connected nonempty carrier carries a Krylov-cyclic
certificate — assembled by the GREEN consumer
`canonical_weight_zero_free` with
`canonical_weight_zero_generator_of_augmentation` as its `hC0`.  This is the
unconditional (given `hconn`/`hne`) weight-`0` chart closure demanded of the
C-0 discharge. -/
theorem canonical_weight_zero_chart_of_augmentation (inp : ClassicalG0Inputs)
    (haug : ∀ V : SmoothProjectiveComplexScheme,
      componentCohomologyZeroEquiv (inp.analytification V)
        ((canonicalGenuineFamilyOf inp V).cycleClass 0
          (codimensionZeroFundamentalCycle V)) = fun _ => 1)
    (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton (ZerothHomotopy ↥(inp.analytification V).space))
    (hne : Nonempty ↥(inp.analytification V).space) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) 0,
      C.IsKrylovCyclic :=
  GSTUniversalGenuineClosure.canonical_weight_zero_free inp
    (canonical_weight_zero_generator_of_augmentation inp haug) V hconn hne

/-! ## §5 The residual isolation: the leaf is genuine

The augmentation equation is NOT derivable from the G0-D spine laws.  The
zero-cycle-class datum `zeroCycleClassData H` (the cycle-class field replaced
by zero, the analytification and bigrading untouched) satisfies EVERY field of
`GeometricCycleClassSpine` (`zeroCycleClassSpine`), yet on any nonempty
carrier its weight-`0` fiber — which is all of `H⁰`, hence contains the
nonzero constant-`1` class — is NOT generated by the fundamental seed: the
seed's class is zero, so every multiple of it is zero.  The missing leaf is
therefore exactly the weight-`0` nonvanishing/augmentation row of the genuine
G0-C cycle-class construction, independent of the spine. -/

/-- **THE RESIDUAL LEAF IS GENUINE.**  For any Hodge datum on any smooth
projective complex scheme with nonempty honest carrier: the zero-cycle-class
datum carries a full G0-D spine, but the weight-`0` generator property FAILS
for it.  Hence no discharge of `canonical_weight_zero_generator` can avoid
consuming a weight-`0` nonvanishing/augmentation hypothesis on the cycle-class
field — the spine laws alone do not provide it. -/
theorem zero_spine_datum_refutes_weight_zero_generator
    {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    (hne : Nonempty ↥H.analytification.space) :
    Nonempty (GeometricCycleClassSpine V (zeroCycleClassData H)) ∧
      ¬ (∀ x : ClassicalHodgeFiber V (zeroCycleClassData H) 0, ∃ q : ℚ,
          x = q • (emptyWordSeedCertificate (codimensionZeroFundamentalCycle V)
            (fundamentalCycle_hodge_zero V (zeroCycleClassData H))).seed) := by
  refine ⟨⟨zeroCycleClassSpine H⟩, ?_⟩
  intro hgen
  -- a component point, from the nonemptiness of the honest carrier
  have hz0 : ZerothHomotopy ↥H.analytification.space :=
    ZerothHomotopy.mk (Classical.choice hne)
  -- the constant-one function is nonzero on the nonempty component index
  have hone : (fun _ => (1 : ℚ)) ≠
      (0 : ZerothHomotopy ↥H.analytification.space → ℚ) := by
    intro h0
    have h1 : (1 : ℚ) = 0 := by
      have h := congrFun h0 hz0
      simpa using h
    exact zero_ne_one h1.symm
  -- the constant-one class lands in the weight-zero fiber (which is all of H⁰);
  -- routed through §1's fiber membership receipt (compiled) so that no fresh
  -- `Module ℚ` instance synthesis on the degree-0 cohomology is needed here
  have hmem : (componentCohomologyZeroEquiv H.analytification).symm
      (fun _ => (1 : ℚ)) ∈
      rationalHodgeSubspace ((zeroCycleClassData H).hodgeBigrading 0) :=
    mem_weight_zero_fiber V (zeroCycleClassData H)
      ((componentCohomologyZeroEquiv H.analytification).symm (fun _ => (1 : ℚ)))
  obtain ⟨q, hq⟩ := hgen
    ⟨(componentCohomologyZeroEquiv H.analytification).symm (fun _ => (1 : ℚ)), hmem⟩
  -- transport the fiber equation down to the cohomology value
  have hval : (componentCohomologyZeroEquiv H.analytification).symm
      (fun _ => (1 : ℚ)) =
      q • (zeroCycleClassData H).cycleClass 0 (codimensionZeroFundamentalCycle V) :=
    congrArg (fun w : ClassicalHodgeFiber V (zeroCycleClassData H) 0 => w.1) hq
  -- the zero datum's fundamental class is zero, so the multiple collapses
  have hcl0 : (zeroCycleClassData H).cycleClass 0
      (codimensionZeroFundamentalCycle V) = 0 := by
    simp
  rw [hcl0, smul_zero] at hval
  -- hence the constant-one class is zero — contradicting its reading
  apply hone
  have hE : componentCohomologyZeroEquiv H.analytification
      ((componentCohomologyZeroEquiv H.analytification).symm (fun _ => (1 : ℚ))) =
      (fun _ => (1 : ℚ)) :=
    (componentCohomologyZeroEquiv H.analytification).apply_symm_apply (fun _ => (1 : ℚ))
  rw [hval] at hE
  -- `E 0 = fun _ => 1` is the intended contradiction target (the zero datum's
  -- fundamental class IS 0); close it by the explicit equiv map-zero term —
  -- the corpus's kernel-checked idiom (`GSTProjectiveAnalyticConnectedness.
  -- lean:517-518`), which needs no `map_zero` pattern rewrite
  exact hE.symm.trans
    (LinearEquiv.map_zero (componentCohomologyZeroEquiv H.analytification))

/-! ## Receipts -/

#check mem_weight_zero_fiber
#check h0_nonvanishing_of_augmentation
#check h0_monogenic_of_augmentation
#check h0_monogenic_of_nonzero
#check fundamental_generator_of_augmentation
#check fundamental_generator_of_nonvanishing
#check weight_zero_generator_discharged
#check weight_zero_generator_discharged_of_nonvanishing
#check canonical_weight_zero_generator_of_augmentation
#check canonical_weight_zero_generator_of_nonvanishing
#check canonical_weight_zero_chart_of_augmentation
#check zero_spine_datum_refutes_weight_zero_generator

#print axioms mem_weight_zero_fiber
#print axioms h0_nonvanishing_of_augmentation
#print axioms h0_monogenic_of_augmentation
#print axioms h0_monogenic_of_nonzero
#print axioms fundamental_generator_of_augmentation
#print axioms fundamental_generator_of_nonvanishing
#print axioms weight_zero_generator_discharged
#print axioms weight_zero_generator_discharged_of_nonvanishing
#print axioms canonical_weight_zero_generator_of_augmentation
#print axioms canonical_weight_zero_generator_of_nonvanishing
#print axioms canonical_weight_zero_chart_of_augmentation
#print axioms zero_spine_datum_refutes_weight_zero_generator

end GSTWeightZeroGateDischarge

end -- noncomputable section

/-!
MODULE STATUS (F-2, execution-order item 7 — the C-0 gate discharge).

DISCHARGED: the exact body of
`GSTUniversalGenuineClosure.canonical_weight_zero_generator inp` at every `V`,
from the augmentation equation at `V` (`weight_zero_generator_discharged`) and
from the strictly weaker nonvanishing of the fundamental component cycle's
class (`weight_zero_generator_discharged_of_nonvanishing`); the wholesale
named hypothesis from the leaf at every scheme
(`canonical_weight_zero_generator_of_augmentation` /
`_of_nonvanishing`); and the weight-`0` chart closure through the GREEN
consumer `canonical_weight_zero_free`
(`canonical_weight_zero_chart_of_augmentation`).

RESIDUAL (isolated, not faked): the augmentation equation
`componentCohomologyZeroEquiv (inp.analytification V)
  ((canonicalGenuineFamilyOf inp V).cycleClass 0
    (codimensionZeroFundamentalCycle V)) = fun _ => 1`
— the weight-`0` row of the G0-C cycle-class construction at an ARBITRARY
smooth projective complex scheme.  §5 proves it is independent of the G0-D
spine laws (the zero-cycle datum carries a full spine and fails the gate), so
it must be constructed from the genuine geometry (classical: the fundamental
class of a connected carrier evaluates to `1` under the augmentation
`H⁰ → ℚ^{π₀}`; constructed in the corpus at the ambient projective worlds).
ZERO `sorry`, ZERO new axioms, ZERO `native_decide`; expected axiom set for
every receipt above: `[propext, Classical.choice, Quot.sound]`.
-/
