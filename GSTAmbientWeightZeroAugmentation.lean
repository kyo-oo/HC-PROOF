import Mathlib
import GSTProjectiveAnalyticConnectedness
import GSTClassicalHodgeCodimensionZeroFundamentalCycle
import GSTClassicalHodgeNativeCycleCosmicShadow
import GSTWeightZeroUniversalDischarge
import GSTG0GateDischargeGAGA
import GSTCanonicalGenuineFamily

/-!
# WAVE 11 — LANE 11-a: THE AMBIENT WEIGHT-ZERO AUGMENTATION READING

The wave-10 round record named the single remaining premise of the weight-0
chart at the ambient projective world: the augmentation reading — the genuine
weight-zero cycle-class map at `projectiveWorld n` together with the nonvanishing
of the fundamental component cycle's class.  This module CONSTRUCTS the map and
discharges the premise, all `n` at once, no hypothesis:

* `ambientCycleClassZero n` — the genuine weight-0 class map of the ambient
  projective world: the total-coefficient augmentation `nativeCycleMass`
  transported through the degree-0 component machine `componentCohomologyZeroEquiv`
  (the value receipt `ambientCycleClassZero_read` is the augmentation equation).
* `ambientFundamentalClass n` — the class of the canonical fundamental component
  cycle; `ambientFundamentalClass_ne_zero` is the augmentation reading (the class
  reads as the number of irreducible components, nonzero).
* `ambient_weight_zero_chart_cyclic` — THE ROW: at every ambient projective world,
  any `HodgeBigradedBettiData` whose analytification is the constructed ambient
  one and whose weight-0 class map is the genuine augmentation (stated through
  the analytification-identification transport `ambientCycleClassZeroAlong hA`
  (a cases-defined cast that iota-melts at a reflexive identification, the
  type-correct form of the genuine-augmentation hypothesis) carries a
  Krylov-cyclic weight-0 certificate (the wave-4 empty-word engine, the wave-10
  monogenicity reduction, and this lane's nonvanishing, assembled).
* `canonical_ambient_weight_zero_cyclic` — the same row at the canonical genuine
  family of any `ClassicalG0Inputs` record whose analytification and weight-0 class
  map at the ambient world are the constructed ones.

## Engineering notes (the pre-write check receipts)

* The class maps of `HodgeBigradedBettiData` are typed at the datum's own
  analytification, so the genuine-augmentation hypotheses ride the
  analytification identification `hA` through `ambientCycleClassZeroAlong`, a
  transport DEFINED BY CASES on the identification (the corpus's own
  kernel-reducible cast discipline, `GSTFiniteLineGeneralMLaw` §2.0): it
  iota-melts to the constructed map at `rfl`.  The bare elaborator `▸` transport
  was tried in round 1 (run 48623841321) and does NOT melt — it keeps an opaque
  `Eq.symm`-residue after the `subst`, leaving the value equation unsolved; the
  cases-defined cast is the repair (recorded in the AUDIT notes).
* `GSTClassicalHodgeCodimensionZeroDegreeApex` is NOT inside any certified
  `GSTHodgeProofSpineLib` cone (its import would add 36 unvetted modules,
  including the strict-correspondence family, to the spine build); the apex
  point construction is TRANSPLANTED here verbatim (§0.5), under this lane's
  namespace, per the campaign's restatement convention — the transplanted
  `apexCodimensionZeroPoint` keeps the source's spelling so the drafted
  statements stay intact.
* The base point of `complexBase = Spec ℂ` is mirrored from the wave-8/9
  points-gate modules' private `complexBasePoint` (`GSTProjectivePointsGate.lean:1254`),
  so the ambient world's underlying scheme is nonempty through a complex
  point's underlying section value.

The higher-weight class maps of the canonical family remain the named classical
debt (the linear-subspace fundamental classes); nothing here claims them.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTG0GateDischargeGAGA
open GSTProjectivePointsGate
open GSTProjectiveHodgeBigrading
open GSTProjectiveAnalyticConnectedness
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTClassicalHodgeNativeCycleCosmicShadow
open GSTNativeCodimensionCyclePresentation
open GSTCompactNativeCyclePresentation
open GSTClassicalHodgePointKernelOperatorLift
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTWeightZeroUniversalDischarge
open GSTCanonicalGenuineFamily
open GSTComponentCohomologyZero

namespace GSTAmbientWeightZeroAugmentation

/-! ## §0 The ambient degree-0 machine and the constant-class map -/

/-- The ambient degree-0 component machine (the wave-46 H⁰ machine at the
ambient world's analytification). -/
noncomputable def ambientZeroEquiv (n : ℕ) :
    RationalSingularCohomology (projectiveWorldAnalytification n) 0 ≃ₗ[ℚ]
      (ZerothHomotopy ↥((projectiveWorldAnalytification n).space) → ℚ) :=
  componentCohomologyZeroEquiv (projectiveWorldAnalytification n)

/-- The constant-function linear map (the ℚ-scaling of the unit augmentation
function on the component space). -/
noncomputable def componentConstantMap {V : SmoothProjectiveComplexScheme}
    (A : AnalytificationData V) :
    ℚ →ₗ[ℚ] (ZerothHomotopy ↥(A.space) → ℚ) where
  toFun q _ := q
  map_add' := by
    intro q r
    funext c
    rfl
  map_smul' := by
    intro q r
    funext c
    rfl

/- AUDIT(Pi): the two linearity fields close by `funext` + `rfl` because the
Pi-module structure on `ZerothHomotopy ↥A.space → ℚ` iota-reduces at the pin
(`Pi.add_apply`, `Pi.smul_apply` are definitional).  If `rfl` fails at the
`RingHom.id ℚ`-displayed smul goal, close by
`show (q + r) _ = q + r from rfl` / `simp [Pi.smul_apply]`. -/

/-- **THE GENUINE WEIGHT-ZERO CLASS MAP OF THE AMBIENT PROJECTIVE WORLD.**
The total-coefficient augmentation of codimension-0 cycles, read through the
degree-0 component machine: the class of a component combination is the
constant function of its total coefficient. -/
noncomputable def ambientCycleClassZero (n : ℕ) :
    codimensionCycles (projectiveWorld n).X 0 →ₗ[ℚ]
      RationalSingularCohomology (projectiveWorldAnalytification n) 0 :=
  (ambientZeroEquiv n).symm.toLinearMap.comp
    ((componentConstantMap (projectiveWorldAnalytification n)).comp
      (nativeCycleMass (projectiveWorld n) 0))

/-- **THE AUGMENTATION EQUATION** (the value receipt of the genuine map): the
machine reads the class of any codimension-0 cycle as the constant function of
its total coefficient. -/
theorem ambientCycleClassZero_read (n : ℕ)
    (Z : codimensionCycles (projectiveWorld n).X 0) :
    ambientZeroEquiv n (ambientCycleClassZero n Z) =
      fun _ => nativeCycleMass (projectiveWorld n) 0 Z := by
  exact LinearEquiv.apply_symm_apply _ _

/- AUDIT(comp): `apply_symm_apply` closes at the composition shape by the
definitional iota of `LinearMap.comp`-application and the `where`-projection
of `componentConstantMap`; if the unifier stalls at the composed spelling,
first `simp only [ambientCycleClassZero, LinearMap.comp_apply]` then
`exact LinearEquiv.apply_symm_apply _ _`. -/

/-! ## §0.5 The apex point transplant (verbatim mirror)

`GSTClassicalHodgeCodimensionZeroDegreeApex` is not inside any certified
`GSTHodgeProofSpineLib` cone (importing it would pull 36 unvetted modules,
including the strict-correspondence family, into the spine build), so the
apex construction is mirrored VERBATIM here under this lane's namespace
(the campaign's restatement convention for closure modules; the source is
`GSTClassicalHodgeCodimensionZeroDegreeApex.lean:51-109`, CI-green in its own
lanes).  The math is Mathlib-only: a maximal irreducible component of a chosen
point of a nonempty carrier, its sober generic point, maximality in the
specialization order — hence a genuine coheight-zero point. -/

/-- A maximal irreducible component selected from one arbitrary point of a
nonempty projective carrier. -/
noncomputable def apexIrreducibleComponent
    (V : SmoothProjectiveComplexScheme) [Nonempty V.X] : Set V.X :=
  irreducibleComponent (Classical.choice (inferInstance : Nonempty V.X))

/-- The selected component is genuinely an irreducible component. -/
theorem apexIrreducibleComponent_mem
    (V : SmoothProjectiveComplexScheme) [Nonempty V.X] :
    apexIrreducibleComponent V ∈ irreducibleComponents V.X := by
  unfold apexIrreducibleComponent
  exact irreducibleComponent_mem_irreducibleComponents _

/-- The selected component is irreducible. -/
theorem apexIrreducibleComponent_irreducible
    (V : SmoothProjectiveComplexScheme) [Nonempty V.X] :
    IsIrreducible (apexIrreducibleComponent V) :=
  (apexIrreducibleComponent_mem V).1

/-- Its sober generic point. -/
noncomputable def apexGenericPoint
    (V : SmoothProjectiveComplexScheme) [Nonempty V.X] : V.X :=
  (apexIrreducibleComponent_irreducible V).genericPoint

/-- The closure of the chosen generic point is exactly the selected maximal
irreducible component. -/
theorem apexGenericPoint_closure
    (V : SmoothProjectiveComplexScheme) [Nonempty V.X] :
    closure ({apexGenericPoint V} : Set V.X) = apexIrreducibleComponent V := by
  exact (apexIrreducibleComponent_irreducible V).closure_genericPoint
    (isClosed_of_mem_irreducibleComponents _ (apexIrreducibleComponent_mem V))

/-- The generic point of a maximal irreducible component is maximal in the
specialization order. -/
theorem apexGenericPoint_isMax
    (V : SmoothProjectiveComplexScheme) [Nonempty V.X] :
    IsMax (apexGenericPoint V) := by
  intro y hle
  have hySpec : y ⤳ apexGenericPoint V := hle
  have hmem : apexGenericPoint V ∈ closure ({y} : Set V.X) :=
    specializes_iff_mem_closure.mp hySpec
  have hsubset : apexIrreducibleComponent V ⊆ closure ({y} : Set V.X) := by
    rw [← apexGenericPoint_closure V]
    exact closure_minimal (by simpa using hmem) isClosed_closure
  have hback : closure ({y} : Set V.X) ⊆ apexIrreducibleComponent V :=
    (apexIrreducibleComponent_mem V).2
      isIrreducible_singleton.closure hsubset
  have hclosure : closure ({y} : Set V.X) = apexIrreducibleComponent V :=
    Set.Subset.antisymm hback hsubset
  have hyGeneric : IsGenericPoint y (apexIrreducibleComponent V) := hclosure
  have hηGeneric : IsGenericPoint (apexGenericPoint V) (apexIrreducibleComponent V) :=
    apexGenericPoint_closure V
  have hEq : y = apexGenericPoint V := hyGeneric.eq hηGeneric
  simpa [hEq]

/-- The selected generic point is therefore an actual codimension-zero point. -/
noncomputable def apexCodimensionZeroPoint
    (V : SmoothProjectiveComplexScheme) [Nonempty V.X] :
    CodimensionPoint V.X 0 :=
  ⟨apexGenericPoint V,
    Order.coheight_eq_zero.mpr (apexGenericPoint_isMax V)⟩

/-! ## §1 The augmentation reading at the fundamental cycle -/

/-- The mass of a realized finite presentation equals the presentation mass
(the total-coefficient sum) — the bridge from the cycle-side mass to the
Finsupp-side mass. -/
theorem nativeCycleMass_realize (V : SmoothProjectiveComplexScheme) (p : Nat)
    (φ : FiniteCodimensionPresentation V.X p) :
    nativeCycleMass V p (realizeFiniteCodimensionPresentation V.X p φ) =
      presentationMass φ := by
  letI : CompactSpace V.X := smoothProjectiveCompactSpace V
  change presentationMass
      (presentationOfNativeCycle V.X p
        (realizeFiniteCodimensionPresentation V.X p φ)) = _
  rw [presentation_realizeFiniteCodimensionPresentation]

/- AUDIT(sum): the corpus-green route (the native-mass bridge audit's own
`nativeCycleMass_codimensionZeroFundamentalCycle_eq_card` pattern): `change`
unfolds `nativeCycleMass` to `presentationMass ∘ presentationOfNativeCycle`
through the definitional `letI`-instance, and the compact point normal form
roundtrip `presentation_realizeFiniteCodimensionPresentation`
(`GSTClassicalHodgePointKernelOperatorLift.lean:101`) recovers the presentation
exactly.  If the `change` stalls at the internal `letI`-instance, spell the
LinearMap-level form `presentationMass (presentationOfNativeCycleLinear V.X p
(realizeFiniteCodimensionPresentation V.X p φ)) = _` (also definitional). -/

/-- The mass of the fundamental component cycle is the number of irreducible
components of the ambient world. -/
theorem ambientFundamentalMass_eq_card (n : ℕ) :
    nativeCycleMass (projectiveWorld n) 0
        (codimensionZeroFundamentalCycle (projectiveWorld n)) =
      ((codimensionZeroPointFinset (projectiveWorld n)).card : ℚ) := by
  have h1 : nativeCycleMass (projectiveWorld n) 0
      (codimensionZeroFundamentalCycle (projectiveWorld n)) =
      presentationMass (codimensionZeroPresentation (projectiveWorld n)) :=
    nativeCycleMass_realize (projectiveWorld n) 0 _
  rw [h1]
  simp [codimensionZeroPresentation, presentationMass]

/- AUDIT(presentation): the drafted statement's RHS lands in ℚ, so the card
carries the explicit `(... : ℚ)` cast (the native-mass bridge audit's own
vintage shape).  The closer is the audit module's own green simp
(`GSTClassicalHodgeNativeMassBridgeAudit.lean:165-170`): unfold the canonical
presentation to its component finset sum, `presentationMass` to coefficient
sums, `presentationMass_single` reduces each unit atom to one, and the
remaining `∑ 1 = card` is `Finset.sum_const`-arithmetic. -/

/-- The ambient world has a complex point (the cone-quotient nonemptiness through
the wave-8 points gate, the wave-10 pattern). -/
theorem ambientComplexPoint_nonempty (n : ℕ) :
    Nonempty (ComplexPoint (projectiveWorld n)) := by
  obtain ⟨q₀⟩ := projectiveConeSpace_nonempty n
  exact ⟨(ambientPointsEquiv n).symm ((theProjectivePointsGate.equiv n).symm q₀)⟩

/-- The base point of the one-point base `complexBase = Spec ℂ` — the zero
prime of the field (the wave-8/9 points-gate modules' private
`complexBasePoint` mirror, `GSTProjectivePointsGate.lean:1254`). -/
noncomputable def ambientComplexBasePoint : complexBase :=
  (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum (CommRingCat.of ℂ))

/-- The underlying scheme of the ambient world is nonempty. -/
theorem ambient_scheme_nonempty (n : ℕ) : Nonempty (projectiveWorld n).X := by
  obtain ⟨x⟩ := ambientComplexPoint_nonempty n
  exact ⟨x.1 ambientComplexBasePoint⟩

/- AUDIT(schemept): the drafted `ambientPointOf` route returns a
`ProjectiveSpacePoint n` (a base-point morphism), not a point of the
underlying scheme; the underlying-map route is the corpus's own (the scheme
morphism `x.1 : complexBase ⟶ (projectiveWorld n).X` applies to the base
point through the scheme-morphism coercion, the points-gate's
`p.1 complexBasePoint` pattern, `GSTProjectivePointsGate.lean:1450`). -/

/-- The apex receipt: a genuine coheight-zero point lies in the canonical
component finset. -/
theorem apex_mem_codimensionZeroPointFinset
    (V : SmoothProjectiveComplexScheme) [Nonempty V.X] :
    apexCodimensionZeroPoint V ∈ codimensionZeroPointFinset V := by
  classical
  unfold codimensionZeroPointFinset
  refine Finset.mem_map.mpr ⟨⟨(apexCodimensionZeroPoint V).1,
      (Set.Finite.mem_toFinset (finite_coheight_zero V)).mpr
        (apexCodimensionZeroPoint V).2⟩,
    Finset.mem_attach _ _, rfl⟩

/- AUDIT(finset): `codimensionZeroPointFinset` is the def by `classical` +
`hs.toFinset.attach.map ⟨fun x => ⟨x.1, _⟩, _⟩`; the proof unfolds it and
mirrors ITS OWN proof pieces (`Set.Finite.mem_toFinset`, `Finset.mem_map`,
`Finset.mem_attach`) — the same unfold discipline the corpus applies to the
sibling `codimensionZeroPresentation`
(`GSTClassicalHodgeExactVerticalCutRay.lean:225`).  The final `rfl` is
`Subtype`-val: the two `CodimensionPoint`-components agree on the point, and
the membership proofs are proof-irrelevant at the coheight equation.  If the
post-unfold `let`-residue blocks the `refine`, first
`simp only [codimensionZeroPointFinset]`, or `show` the goal at the spelled
map body
`Finset.map (fun x => ⟨x.1, (Set.Finite.mem_toFinset (finite_coheight_zero V)).mp x.2⟩)
  ((finite_coheight_zero V).toFinset.attach)`
and then `refine Finset.mem_map.mpr ⟨_, Finset.mem_attach _ _, rfl⟩`. -/

/-- **THE AUGMENTATION READING: the fundamental component cycle has nonzero
total coefficient at the ambient world.** -/
theorem ambientFundamentalMass_ne_zero (n : ℕ) :
    nativeCycleMass (projectiveWorld n) 0
      (codimensionZeroFundamentalCycle (projectiveWorld n)) ≠ 0 := by
  haveI : Nonempty (projectiveWorld n).X := ambient_scheme_nonempty n
  have hapex := apex_mem_codimensionZeroPointFinset (projectiveWorld n)
  have hcard : 0 < (codimensionZeroPointFinset (projectiveWorld n)).card :=
    Finset.card_pos.mpr ⟨apexCodimensionZeroPoint (projectiveWorld n), hapex⟩
  rw [ambientFundamentalMass_eq_card n]
  exact_mod_cast ne_of_gt hcard

/- AUDIT(cast): the card is a ℕ landing in ℚ — `exact_mod_cast`
(`ne_of_gt hcard : card ≠ 0`, cast to `((card : ℕ) : ℚ) ≠ 0` by
`Nat.cast_ne_zero`); the native-mass bridge audit's own vintage pattern
(`exact_mod_cast hcard` at `GSTClassicalHodgeNativeMassBridgeAudit.lean:189`). -/

/-- The fundamental component class of the ambient world. -/
noncomputable def ambientFundamentalClass (n : ℕ) :
    RationalSingularCohomology (projectiveWorldAnalytification n) 0 :=
  ambientCycleClassZero n (codimensionZeroFundamentalCycle (projectiveWorld n))

/-- The reading of the fundamental component class through the ambient
machine: the constant function of the fundamental cycle's mass (the number
of irreducible components). -/
theorem ambientFundamentalClass_read (n : ℕ) :
    ambientZeroEquiv n (ambientFundamentalClass n) =
      fun _ => nativeCycleMass (projectiveWorld n) 0
        (codimensionZeroFundamentalCycle (projectiveWorld n)) :=
  ambientCycleClassZero_read n _

/-- **THE AUGMENTATION READING, CLASS FORM: the fundamental component cycle's
class is nonzero at every ambient projective world.** -/
theorem ambientFundamentalClass_ne_zero (n : ℕ) :
    ambientFundamentalClass n ≠ 0 := by
  intro h0
  have hz : ambientZeroEquiv n (ambientFundamentalClass n) = 0 := by
    rw [h0, map_zero]
  rw [ambientFundamentalClass_read n] at hz
  obtain ⟨pt⟩ : Nonempty ↥((projectiveWorldAnalytification n).space) :=
    ⟨(projectiveWorldAnalytification n).pointsEquiv
      (Classical.choice (ambientComplexPoint_nonempty n))⟩
  have hval : nativeCycleMass (projectiveWorld n) 0
      (codimensionZeroFundamentalCycle (projectiveWorld n)) = 0 := by
    have hfun := congrFun hz (ZerothHomotopy.mk pt)
    simpa using hfun
  exact ambientFundamentalMass_ne_zero n hval

/- AUDIT(zero-eval): `hz` after the read-rewrite is the constant-function-vs-
zero equation at the component function space; evaluating at the component
point `ZerothHomotopy.mk pt` (built from the analytification's carrier through
`pointsEquiv`) and `simpa` (beta + `Pi.zero_apply`) gives the mass equation.
If the `simpa` shape differs, close by
`rw [Pi.zero_apply] at hfun; exact hfun`. -/

/-! ## §2 THE ROW: the weight-0 chart closure at the ambient world -/

/-- Transport of the genuine ambient weight-0 class map along an
analytification identification, DEFINED BY CASES on the identification
(the corpus's kernel-reducible cast discipline): at a reflexive
identification it iota-melts to the constructed map, deterministically,
with no dependence on the elaborator's `▸`-residue (whose post-`subst`
`Eq.symm`-opacity is the round-1 CI receipt, run 48623841321). -/
noncomputable def ambientCycleClassZeroAlong {n : ℕ}
    {A : AnalytificationData (projectiveWorld n)}
    (hA : A = projectiveWorldAnalytification n) :
    codimensionCycles (projectiveWorld n).X 0 →ₗ[ℚ]
      RationalSingularCohomology A 0 := by
  cases hA
  exact ambientCycleClassZero n

/- AUDIT(along): the cast is the corpus's cases-defined transport discipline
(`GSTFiniteLineGeneralMLaw` §2.0's `cases h; exact …` shape): after a `subst`
of the identification the major premise is the literal `rfl`, so the
cases-tree iota-melts to `ambientCycleClassZero n` at default transparency
(delta on this def + iota on `Eq.refl`); the elaborator's own `▸`-transport
was the round-1 failure (it rides an opaque `Eq.symm`-major that no `rfl`
can reduce).  If `cases hA` errors on the implicit `A`, make `A` explicit or
use `match hA with | rfl => ambientCycleClassZero n` (same tree). -/

/-- **THE ROW ENGINE.**  At the ambient world, any destructured
`HodgeBigradedBettiData` with analytification `A` identified to the
constructed ambient one (`hA`) and genuine augmentation class map (the
cases-transported equality) has its weight-0 Hodge fiber generated by the
empty-word fundamental seed: the wave-10 monogenicity reduction fed with
this lane's augmentation reading.  The `subst`-elimination of `hA` (the
corpus's kernel-reducible cast discipline at variable equations) melts the
cases-defined cast, after which everything is stated at the constructed
analytification. -/
theorem ambient_fundamental_generator_of_genuine (n : ℕ)
    (A : AnalytificationData (projectiveWorld n))
    (hbig : ∀ p : Nat,
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (hcl : ∀ p : Nat,
      codimensionCycles (projectiveWorld n).X p →ₗ[ℚ]
        RationalSingularCohomology A (2 * p))
    (hA : A = projectiveWorldAnalytification n)
    (genuine : hcl 0 = ambientCycleClassZeroAlong hA) :
    ∀ x : ClassicalHodgeFiber (projectiveWorld n)
        (⟨A, hbig, hcl⟩ : HodgeBigradedBettiData (projectiveWorld n)) 0,
      ∃ q : ℚ,
        x = q • (emptyWordSeedCertificate
          (codimensionZeroFundamentalCycle (projectiveWorld n))
          (fundamentalCycle_hodge_zero (projectiveWorld n)
            (⟨A, hbig, hcl⟩ : HodgeBigradedBettiData (projectiveWorld n)))).seed := by
  subst hA
  have hκval : hcl 0 (codimensionZeroFundamentalCycle (projectiveWorld n))
      = ambientFundamentalClass n :=
    congrArg (fun (M : codimensionCycles (projectiveWorld n).X 0 →ₗ[ℚ]
        RationalSingularCohomology (projectiveWorldAnalytification n) 0) =>
        M (codimensionZeroFundamentalCycle (projectiveWorld n))) genuine
  have hκ0 : hcl 0 (codimensionZeroFundamentalCycle (projectiveWorld n)) ≠ 0 := by
    rw [hκval]
    exact ambientFundamentalClass_ne_zero n
  have hmono := mono_zero_of_pathJoined n
    (hcl 0 (codimensionZeroFundamentalCycle (projectiveWorld n))) hκ0
    (ambientJoinPath n)
  intro x
  obtain ⟨r, hr⟩ := hmono x.1
  exact ⟨r, Subtype.ext hr⟩

/- AUDIT(row-engine): the drafted row statements compare class maps typed at
DIFFERENT analytifications (the datum's own vs the constructed one), so the
genuine-augmentation hypothesis must ride the analytification identification
`hA`.  ROUND-1 CI RECEIPT (run 48623841321, unsolved goal at the drafted
`rw [genuine]`): the elaborator's `▸`-transport of `ambientCycleClassZero n`
along `hA` rides an `Eq.symm`-major that stays opaque after the `subst`, so
it does NOT melt and the value equation cannot close — repair: the transport
is the cases-defined `ambientCycleClassZeroAlong`, which after `subst hA`
(hA := rfl) iota-melts to `ambientCycleClassZero n`; `hκval` then closes by
`congrArg` at the linear-map level (default-transparency defeq: both sides
reduce to `ambientCycleClassZero n` applied at the fundamental cycle, by
delta on the cast + iota on the literal `rfl`).  `rw [genuine]` is
deliberately NOT used (its trailing auto-`rfl` runs at reducible
transparency and would not unfold the cast); if `congrArg`'s unification
stalls at the `2 * 0` domain ascription, drop the explicit ascription of the
mapped linear map (`congrArg (fun M => M (codimensionZeroFundamentalCycle
(projectiveWorld n))) genuine`); if `subst` itself errors, fall back to
`cases hA` (same elimination). -/

/-- **THE WEIGHT-ZERO CHART AT THE AMBIENT WORLD.**  At every ambient projective
world, every `HodgeBigradedBettiData` whose analytification is the constructed
ambient one and whose weight-0 class map is the genuine augmentation carries
a Krylov-cyclic weight-0 certificate: the empty correspondence word seeded
with the canonical fundamental component cycle.  Assembled from the wave-10
monogenicity reduction, this lane's augmentation reading, and the wave-4
monogenic weight-0 engine. -/
theorem ambient_weight_zero_chart_cyclic (n : ℕ)
    (H : HodgeBigradedBettiData (projectiveWorld n))
    (hA : H.analytification = projectiveWorldAnalytification n)
    (genuine : H.cycleClass 0 = ambientCycleClassZeroAlong hA) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n) H 0,
      C.IsKrylovCyclic := by
  obtain ⟨A, hbig, hcl⟩ := H
  exact weight_zero_cyclic_of_fundamental_generator
    (ambient_fundamental_generator_of_genuine n A hbig hcl hA genuine)

/- AUDIT(seed): the wave-4 generator form asks
`x = q • (emptyWordSeedCertificate (codimensionZeroFundamentalCycle V)
  (fundamentalCycle_hodge_zero V H)).seed` — the seed's underlying value is
`H.cycleClass 0 (codimensionZeroFundamentalCycle V)` by rfl, and the smul on
the subtype coe is rfl, so the engine's `Subtype.ext hr` typechecks; the
`2 * 0` vs `0` degree display is definitional (`Nat.mul` on the zero
argument). -/

/-- **THE ROW AT THE CANONICAL GENUINE FAMILY.**  Any classical input record
whose analytification and weight-0 class map at the ambient world are the
constructed genuine ones carries the weight-0 generator row at the ambient world. -/
theorem canonical_ambient_weight_zero_generator (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hcl : inp.cycleClass (projectiveWorld n) 0 = ambientCycleClassZeroAlong hA) :
    ∀ x : ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0,
      ∃ q : ℚ,
        x = q • (emptyWordSeedCertificate
          (codimensionZeroFundamentalCycle (projectiveWorld n))
          (fundamentalCycle_hodge_zero (projectiveWorld n)
            (canonicalGenuineFamilyOf inp (projectiveWorld n)))).seed :=
  ambient_fundamental_generator_of_genuine n
    (inp.analytification (projectiveWorld n))
    (inp.hodgeBigrading (projectiveWorld n))
    (inp.cycleClass (projectiveWorld n)) hA hcl

/-- **THE CANONICAL ROW, CERTIFICATE FORM.** -/
theorem canonical_ambient_weight_zero_cyclic (n : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hcl : inp.cycleClass (projectiveWorld n) 0 = ambientCycleClassZeroAlong hA) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0,
      C.IsKrylovCyclic :=
  ambient_weight_zero_chart_cyclic n
    (canonicalGenuineFamilyOf inp (projectiveWorld n)) hA hcl

/- AUDIT(canonical): the canonical datum's fields are the input record's
fields by rfl (`canonicalGenuineFamilyOf_analytification`,
`canonicalGenuineFamilyOf_cycleClass`), so the row's hypotheses are consumed
defeq-directly; if the elaborator stalls at the transported spellings, insert
`rw [canonicalGenuineFamilyOf_analytification]`/`rw [
canonicalGenuineFamilyOf_cycleClass]` at the call's argument hypotheses. -/

/-! ## §3 The zero-chart datum receipt -/

/-- The ambient zero-chart datum: the wave-8 analytification, the wave-9 pure
bigrading, and the genuine weight-0 class map of this lane (the higher-weight
class maps are the zero placeholders pending the linear-subspace fundamental
classes — the named next lanes; nothing here claims them). -/
noncomputable def ambientZeroChartDatum (n : ℕ) :
    HodgeBigradedBettiData (projectiveWorld n) where
  analytification := projectiveWorldAnalytification n
  hodgeBigrading := fun p => theProjectiveHodgeBigrading.bigrading n p
  cycleClass := fun p =>
    match p with
    | 0 => ambientCycleClassZero n
    | _ => 0

theorem ambientZeroChartDatum_cycleClass_zero (n : ℕ) :
    (ambientZeroChartDatum n).cycleClass 0 = ambientCycleClassZero n :=
  rfl

/-- The weight-0 chart of the constructed zero-chart datum is cyclic at every
ambient projective world — the row receipt. -/
theorem ambientZeroChartDatum_cyclic (n : ℕ) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n)
        (ambientZeroChartDatum n) 0,
      C.IsKrylovCyclic :=
  ambient_weight_zero_chart_cyclic n (ambientZeroChartDatum n) rfl rfl

/-! ## Receipts -/

#check ambientZeroEquiv
#check componentConstantMap
#check ambientCycleClassZero
#check ambientCycleClassZero_read
#check nativeCycleMass_realize
#check ambientFundamentalMass_eq_card
#check ambientComplexPoint_nonempty
#check ambientComplexBasePoint
#check ambient_scheme_nonempty
#check apexIrreducibleComponent
#check apexGenericPoint
#check apexGenericPoint_isMax
#check apexCodimensionZeroPoint
#check apex_mem_codimensionZeroPointFinset
#check ambientFundamentalMass_ne_zero
#check ambientFundamentalClass
#check ambientFundamentalClass_read
#check ambientFundamentalClass_ne_zero
#check ambientCycleClassZeroAlong
#check ambient_fundamental_generator_of_genuine
#check ambient_weight_zero_chart_cyclic
#check canonical_ambient_weight_zero_generator
#check canonical_ambient_weight_zero_cyclic
#check ambientZeroChartDatum
#check ambientZeroChartDatum_cycleClass_zero
#check ambientZeroChartDatum_cyclic

#print axioms ambientZeroEquiv
#print axioms componentConstantMap
#print axioms ambientCycleClassZero
#print axioms ambientCycleClassZero_read
#print axioms nativeCycleMass_realize
#print axioms ambientFundamentalMass_eq_card
#print axioms ambientComplexPoint_nonempty
#print axioms ambientComplexBasePoint
#print axioms ambient_scheme_nonempty
#print axioms apexIrreducibleComponent
#print axioms apexGenericPoint
#print axioms apexGenericPoint_isMax
#print axioms apexCodimensionZeroPoint
#print axioms apex_mem_codimensionZeroPointFinset
#print axioms ambientFundamentalMass_ne_zero
#print axioms ambientFundamentalClass
#print axioms ambientFundamentalClass_read
#print axioms ambientFundamentalClass_ne_zero
#print axioms ambientCycleClassZeroAlong
#print axioms ambient_fundamental_generator_of_genuine
#print axioms ambient_weight_zero_chart_cyclic
#print axioms canonical_ambient_weight_zero_generator
#print axioms canonical_ambient_weight_zero_cyclic
#print axioms ambientZeroChartDatum
#print axioms ambientZeroChartDatum_cycleClass_zero
#print axioms ambientZeroChartDatum_cyclic

end GSTAmbientWeightZeroAugmentation

end -- noncomputable section
