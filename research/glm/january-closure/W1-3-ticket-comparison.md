# W1-3 — Ticket comparison from the centered-patch interior to an independently given α/q

GLM-PROPOSED (January work order, Wave 1, worker 3). Tree `4b21d8a4` (merges `cf52e068`). Companion Lean: `GLMProposed/GLMJanW13.lean` (Mathlib-only, unchecked, no placeholders).

## Verdict

No owner-native ticket comparison from the interior interaction to an independently given
`α`/`q` is constructed in the owner's sources, and none can be derived from the interior's
chart data alone. Two independent blocks, each checked against the definitions:

* **Type gap (b).** The interior is a membership `x ∈ (RingHom.ker (ev 2))^m` in an abstract
  `CommRing R`. No definition in the repo takes that datum to `codimensionCycles V.X p` or to
  the cohomology of `V.X`. The only constructed ideal→cycle route is
  `nativeJacobianSheaf` → `stalkLength` → `pulseCycle`, whose input is the Jacobian of ONE
  homogeneous polynomial on the projective embedding.
* **Free-field gap (d).** Even granting a bridge `κ`, `q (H.cycleClass p (κ d)) ≠ 0` is not a
  function of the chart datum, `α`, `q`: `cycleClass` is a raw field of `HodgeBigradedBettiData`
  and the owner's own `zeroCycleClassData` keeps the Hodge fibre and zeroes the class.
  Countermodel below (same datum, same fibre, same `α`, `q`; opposite truth values).

Every existing map returning a cycle of prescribed class either selects a `Classical.choose` on an existence statement that is the target (or its `p = 1` case, or a visible point), or acts on supplied cycles/points. None is a derivation from the interior.

## (a) Exact types

**Cycle space** — `GSTGeometricRealizationStage2D.lean:42-46`:
```lean
noncomputable def codimensionCycles (X : Scheme.{u}) (p : Nat) :
    Submodule ℚ (AlgebraicCycle X ℚ) where
  carrier := {Z | Z.support ⊆ {x : X | Order.coheight x = p}}
```

**Hodge fibre** — `GSTGeometricRealizationStage2G.lean:103-109` and
`GSTClassicalHodgeFiberedCosmology.lean:44-48`:
```lean
noncomputable def rationalHodgeSubspace {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ] {p : Nat}
    (D : HodgeBigrading VQ (2 * p)) : Submodule ℚ VQ :=
  ((D.ppComponent).restrictScalars ℚ).comap (complexificationMapQ VQ)
abbrev ClassicalHodgeFiber (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) := rationalHodgeSubspace (H.hodgeBigrading p)
```

**The record that carries the cycle-class map** — `GSTGeometricRealizationStage2G.lean:126-137`
(`RationalSingularCohomology A n` is `GSTGeometricRealizationStage2F.lean:96-99`):
```lean
structure HodgeBigradedBettiData (V : SmoothProjectiveComplexScheme) where
  analytification : AnalytificationData V
  hodgeBigrading : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology analytification (2 * p)) (2 * p)
  cycleClass : ∀ p : Nat, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2 * p)
```
`cycleClass` is a **field**. The fibre depends only on `hodgeBigrading`.

**The owner's comparison shape** — `GSTNativeActualQFSL.lean:42-46`:
```lean
def QFSL : Prop :=
  ∀ (p : ℕ) (q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (a : RationalSingularCohomology H.analytification (2*p)),
    a ∈ rationalHodgeSubspace (H.hodgeBigrading p) → q a ≠ 0 →
    ∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0
```
So `α : ClassicalHodgeFiber V H p` (a subtype; `α.1` the cohomology class) and
`q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ`.

**Centered-patch interior and its type** — `GSTNativeCenteredPatchBirth.lean` (whole file is
in `{R K : Type*} [CommRing R] [Field K]`, `:9`; it imports only `GSTNativeMarkedFiniteJet` and
contains no `Scheme`, `Cycle`, `cohomology`, `Proj` or `codimension` token):
```lean
def sectionAt (H f g a b : R) : R := H+a*f+b*g+a*b*f*g                    -- :11
theorem interior (P : Ideal R) (m : Nat) (H f g a b : R)                  -- :39-41
    (hf : f-1 ∈ P^m) (hg : g-1 ∈ P^m) :
    sectionAt H f g a b - (H+a+b+a*b) ∈ P^m := by
  ...  sectionAt H f g a b-(H+a+b+a*b) = a*(f-1)+b*(g-1)+a*b*(f*g-1)    -- :49-50
theorem exact_interaction (ev : Fin 3 → R →+* K) (c : K →+* R)           -- :56-63
    (hc : ∀ i x, ev i (c x)=x) (hsep : ∀ i j, i≠j → ∃ v:R, ev i v≠ev j v) (m : Nat) :
    ∃ f g:R, ∀ H a b:R,
      sectionAt H f g a b-(H+a) ∈ (RingHom.ker (ev 0))^m ∧
      sectionAt H f g a b-(H+b) ∈ (RingHom.ker (ev 1))^m ∧
      sectionAt H f g a b-(H+a+b+a*b) ∈ (RingHom.ker (ev 2))^m
```
The interior is the ring element `x := a*(f-1)+b*(g-1)+a*b*(f*g-1) : R`; its **entire
certified content** is `x ∈ (RingHom.ker (ev 2))^m`. No length is computed, no point of a
scheme appears, and `R` is never tied to `V.X`. `centered H f g a b = a*b*f*g` (`:16-18`),
`sevenReturn H f g = 14*f*g` (`:76-79`) are likewise plain ring elements.

## (b) Maps from chart/ideal data to `codimensionCycles V.X p` or to cohomology of X

Source: every `def`/`abbrev` returning an element of `codimensionCycles V.X p` (112
declarations) or a single `RationalSingularCohomology` class on arbitrary `V`, plus Astra's
three. Fixed-example worlds (`quadricWorld`, `finitePointWorld`, `projectiveWorld`, …) excluded.

### B1. CONSTRUCTED (geometry, no choice on the target)
```lean
-- GSTNativeCodimensionCyclePresentation.lean:33-34, 37-41, 51-52, 57-61
abbrev CodimensionPoint (X : Scheme.{u}) (p : Nat) := {x : X // Order.coheight x = p}
noncomputable def codimensionPointCycle (X : Scheme.{u}) (p : Nat) (x : CodimensionPoint X p) :
    codimensionCycles X p := by ... Function.locallyFinsuppWithin.single x.1 (1 : ℚ) ...
abbrev FiniteCodimensionPresentation (X : Scheme.{u}) (p : Nat) := CodimensionPoint X p →₀ ℚ
noncomputable def realizeFiniteCodimensionPresentation (X : Scheme.{u}) (p : Nat)
    (φ : FiniteCodimensionPresentation X p) : codimensionCycles X p :=
  φ.sum fun x q => q • codimensionPointCycle X p x
-- GSTNativePulseCycleAssembly.lean:121-122, 49-50, 165-166, 168-175
def stalkLength (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ stalkIdeal I x)
def bankCycle (S : Finset X) (m : X → ℚ) : AlgebraicCycle X ℚ :=
  ∑ x ∈ S, Function.locallyFinsuppWithin.single x (m x)
def pulseCycle (I : X.IdealSheafData) (S : Finset X) : AlgebraicCycle X ℚ :=
  bankCycle S (fun x => (stalkLength I x).toNat)
theorem pulseCycle_exact (I) (p) (S) (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hsupport : (I.support : Set X) ⊆ ⋃ x ∈ S, closure ({x} : Set X)) (hfinite : ∀ x ∈ S, stalkLength I x ≠ ⊤) : ... -- :168-175
-- GSTNativeLinearAxisJacobianSheaf.lean:85-87 — the only IdealSheafData built from polynomial data
def nativeJacobianSheaf (g : Y ⟶ Spec (CommRingCat.of K)) (n : ℕ) (f : MvPolynomial σ K)
    (hf : f.IsHomogeneous n) : Y.IdealSheafData :=
  smoothJacobianSheaf g (chart e a ha) (fun i => localSection e a ha i n f hf)
-- GSTNativeAllGradePulseEncoder.lean:24-30 — pulseSet V p = {Z | ActualGradePulse p Z}
def ActualGradePulse (p : ℕ) (Z : AlgebraicCycle X ℚ) : Prop :=
  ∃ (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1) (N : ℕ) (F : MvPolynomial σ K) (hF : F.IsHomogeneous N) (S : Finset X),
    let I := nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N F hF
    (∀ y, Order.coheight y = p → stalkLength I y ≠ ⊤ ∧ Z y = (stalkLength I y).toNat) ∧
    Z = pulseCycle I S ∧ Z.support ⊆ {x : X | Order.coheight x = p}
```
Also constructed, but acting only on **supplied** cycles/points/morphisms or confined to one
grade: `codimensionZeroFundamentalCycle V : codimensionCycles V.X 0`
(`GSTClassicalHodgeCodimensionZeroFundamentalCycle.lean:92`),
`principalCutCycle V (x : V.X) : codimensionCycles V.X 1` (`GSTClassicalHodgePrincipalCutNativeCycle.lean:46`),
`smoothProjectiveNativePushforward V (f : V.X ⟶ V.X) (p)` (`GSTClassicalHodgeProjectivePointTransport.lean:188`),
`GSTPermanentGeometryReserve.source/birth (k) : PermanentSigma →ₗ[ℚ] codimensionCycles k.1.X k.2`
(`GSTPermanentGeometryReserve.lean:48, 58`; `birth` is `Finsupp.linearCombination` of `codimensionPointCycle`
over supplied `(chart, point)` addresses).

Classification of B1: `realizeFiniteCodimensionPresentation` is the universal constructed
map; its input is a finitely supported function on **supplied coheight-p points**.
`pulseCycle` is the universal constructed ideal→cycle map: coefficients are stalk lengths
(natural numbers) of an ideal sheaf `I`, and its support `S : Finset X` with `hgrade` is
supplied. The only constructor of `I` from polynomial data is the Jacobian of one
homogeneous polynomial. Nothing in B1 accepts `(ker (ev 2))^m`-membership in an abstract
ring; nothing converts `Module.length` into a coefficient except `pulseCycle` itself.

### B2. SUPPLIED (the cycle, the class, or a prescribed-class existence is a field/parameter)
```lean
-- GSTGeometricRealizationStage2G.lean:134-137 — the comparison map itself
cycleClass : ∀ p : Nat, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2 * p)
-- GSTGeometricRealizationStage2D.lean:83, 90-92 — a supplied cycle basis with prescribed addresses
  cycleClass : codimensionCycles X p →ₗ[ℚ] Coh
  ...
  basisCycle : Fin N -> codimensionCycles X p
  basisCycle_address : ∀ i : Fin N, i ∈ hodgeSupport -> encode (cycleClass (basisCycle i)) = addressBasis i
-- GSTClassicalHodgeCycleOperatorNaturality.lean:50-60
structure CycleClassOperatorPair (V) (H) (p : Nat) where
  cycleOperator : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p
  cohomologyOperator : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p)
  cycleClass_natural : (H.cycleClass p).comp cycleOperator = cohomologyOperator.comp (H.cycleClass p)
-- GSTUniversalLefschetzCurveCycles.lean:77-80 — the target at p = 1 as a hypothesis
def DivisorsRepresentHodge11 (H : HodgeBigradedBettiData V) : Prop :=
  ∀ beta : ClassicalHodgeFiber V H 1, ∃ D : codimensionCycles V.X 1, H.cycleClass 1 D = beta.1
-- GSTClassicalHodgeFiniteSourceCorrection.lean:52-55 — the target on source varieties
def SourceAlgebraicity (S : SourceSystem X H p ι) : Prop :=
  ∀ i (v : ClassicalHodgeFiber (S.source i) (S.data i) (S.codim i)),
    ∃ Z : codimensionCycles (S.source i).X (S.codim i), (S.data i).cycleClass (S.codim i) Z = v.1
```
Consumers of supplied fields (same class): `seedCycle (C) := realizeFiniteCodimensionPresentation
V.X p C.seedPresentation` (`CanonicalProjectorLanding.lean:94`, `ProjectorSeedLanding.lean:92`,
`PerSheetProjectorLanding.lean:85`, `MicroscopicProjectorCriterion.lean:86`,
`PointKernelCyclicCrown.lean:91`); `eulerCertifiedCycle (P) (readout) (sources : Fin n →
codimensionCycles V.X p) (inverse) (alpha) := ∑ j, (inverse.mulVec (readout alpha)) j • sources j`
(`GSTActualXHodgeResidualProjection.lean:2438`); `gstTwoKoszulOriginalXTargetCycle (ZP ZQ :
codimensionCycles X.X p) (a b : ℚ) := ((2*a-b)/6) • ZP + ((2*b-a)/6) • ZQ` (`:277`);
`selectSmoothCenter (C1 C2 : codimensionCycles X.X p) := if Q … C1 ≠ 0 then C1 else C2` (`:2107`);
`nativePointImage (K : FiniteClosedCorrespondence V) (p) (x : CodimensionPoint V.X p)`
(`GSTClassicalHodgeFiniteClosedCorrespondence.lean:143`); `nativeWord/commutator/powerOrbit`
as `E.cycleOperator (spineNativeTower G p)` (`GSTClassicalHodgeActualNoncommutativeNativeFrame.lean:46`,
`GSTClassicalHodgeNativeGeometricPowerOrbit.lean:49`). These build new cycles from
supplied cycles and supplied operators; none starts from ideal data.

### B3. TARGET-IN-DISGUISE (`Classical.choose` on an existence statement that is the target)
```lean
-- GSTGeometricRealizationStage2G.lean:197-200 — chooses from the TARGET STATEMENT as a hypothesis h
noncomputable def bigradedCycleSelector (V) (H) (h : BigradedBettiHodgeStatement V H) (p : Nat) (alpha) : codimensionCycles V.X p :=
  Classical.choose ((bigradedBettiHodgeStatement_iff_explicit_witness V H).mp h p alpha halpha)
-- GSTGeometricRealizationStage2E.lean:140-146 (via Stage2F.lean:196 bettiCycleSelector)
noncomputable def classicalCycleSelector (V) (H) (R : Stage2EClassRealization V H p N) (alpha : H.hodgePP p) : codimensionCycles V.X p :=
  Classical.choose (hodge_class_has_classical_cycle V H R alpha.1 alpha.2)   -- :113-121: ∃ Z, H.cycleClass p Z = alpha
-- GSTClassicalHodgeKernelMassCalibration.lean:510-512 — "choose Z so that its class equals α"
noncomputable def rangeCycleRepresentative (a : LinearMap.range (H.cycleClass p)) : codimensionCycles V.X p :=
  Classical.choose a.property
-- GSTClassicalHodgeClosedCorrespondenceSpectralAmplifier.lean:308-312 — chooses a q-visible POINT (forbidden atom)
noncomputable def extractedBasisCycle (R : ClosedCorrespondenceWindowRealization G W) (i : Fin W.N) (hvis : R.PointVisible i) : codimensionCycles V.X p := by
  let x : CodimensionPoint V.X p := Classical.choose hvis            -- PointVisible, :297-301
-- GSTClassicalHodgeFullCorrespondenceGSTPlaneCompletion.lean:571-575 (Completeness :57-62)
noncomputable def basisCycle (G) (hplane : FullCorrespondenceGSTPlaneCompleteness G) (q) (j) : codimensionCycles V.X q :=
  let P := Classical.choose (hplane q j); P.cycleEval G (codimensionZeroFundamentalCycle V)
-- GSTClassicalHodgeRankFreeLimitlessAssembly.lean:71-73; GSTClassicalHodgeOpenAIGeometricPeriodCertificates.lean:163-168
(Classical.choice (hcert i)).extractedBasisCycle ; (Classical.choice (h q j)).normalizedNativeCycle
-- GSTActualXHodgeResidualProjection.lean:770-773; GSTFiniteDominantAllCodimensionDescent.lean:74-77; GSTUniversalChowRetractToTarget.lean:733-736
F.degree⁻¹ • F.nativePull (Classical.choose (F.projective_hodge_has_cycles …))        -- supplied on P
F.degree⁻¹ • F.nativePush (Classical.choose (hY (F.pull_preserves_hodge alpha hAlpha)))  -- hY : HodgeAtWeight Y HY p (:545-550) = target on Y
-- GSTUniversalCodimensionTwoPrimitiveExtraction.lean:73-77, GSTUniversalFourfoldPrimitiveExtraction.lean:75-79, GSTUniversalPrimitiveDivisorConstruction.lean:107-109
let D : codimensionCycles V.X 1 := Classical.choose (h11 beta)     -- h11 : DivisorsRepresentHodge11 H
```
Each consumes as a hypothesis `∃ Z, H.cycleClass p Z = α` (at `p`, at `p = 1`, on another
variety, or for a visible point) and returns a witness. That is the comparison assumed, not
derived; `extractedBasisCycle` is additionally the "chosen q-visible atom" the order forbids.

### B4. Astra's three declarations (`origin/research/gst-astra-projection:GSTAstraProjection.lean`)
```lean
def Masks {B : Type*} (J : Ideal R) (P : B → Ideal R) : Prop :=                         -- :199-203
  ∃ u : B → R, ∀ T : Finset B, (∀ i, (∑ j ∈ T, u j) ∉ P i ↔ i ∈ T) ∧ …
theorem exact_masks {B : Type*} (J : Ideal R) (P : B → Ideal R) [∀ i, (P i).IsPrime]    -- :205-209
    (le : ∀ i, J ≤ P i) (sep : ∀ i j, i ≠ j → ¬ P i ≤ P j) (h : ∀ i, J.map … = maximalIdeal …) : Masks J P
theorem homogeneous_masks {B ι : Type*} [Fintype B] (x : B → X) (hx : ∀ b, x b ∈ embeddedU X e a) -- :255-266
    (N : ℕ) (G : ι → MvPolynomial σ K) (hG : ∀ i,(G i).IsHomogeneous N) (hc : ∀ b, x b ∈ globalCut e G)
    (mask : Masks (cutIdeal e a ha N G hG) (fun b => chartPrime … ⟨x b,hx b⟩)) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ H : B → MvPolynomial σ K, (∀ b, (H b).IsHomogeneous D) ∧
      ∀ T : Finset B, closure {y : X | y ∈ globalCut e G ∧ y ∈ embeddedU X e a ∧
        (∑ b ∈ T, H b) ∉ (e y).asHomogeneousIdeal} = ⋃ b ∈ T, closure ({x b} : Set X)
theorem finite_branch_bank {B} [Fintype B] [DecidableEq B] (f : Y ⟶ Spec (.of L)) [Smooth f]  -- :334-369
    (n p : ℕ) (hp : 0 < p) (hpn : p ≤ n) (hbound : ∀ y : Y, Order.coheight y ≤ n)
    (x : B → Y) (hx : Function.Injective x) (hgrade : ∀ b, Order.coheight (x b) = p) : … ∧
    (Masks J Q ∧ (∃ D₀, … closure … = ⋃ b ∈ T, closure ({x b} : Set Y)) ∧ ∀ b, … Q b ∈ J.minimalPrimes ∧ …
      Module.length (Localization.AtPrime (Q b)) ((Localization.AtPrime (Q b)) ⧸ I) = 1)
```
Classification: `exact_masks` CONSTRUCTED, output ring elements `u : B → R`.
`homogeneous_masks` and `finite_branch_bank` are theorems; output is homogeneous polynomials
and a **set-theoretic** identity `closure {…} = ⋃ b ∈ T, closure {x b}`, plus the length-1
receipt `Module.length … = 1`. No `AlgebraicCycle`, no `codimensionCycles`, no cohomology.
The coheight-p points `x : B → Y` with `hgrade` are **inputs** (SUPPLIED); the length is `= 1`
(reducedness), not a multiplicity. To turn the output into a cycle one would still call
`realizeFiniteCodimensionPresentation` on supplied points.

### What the inventory shows
No CONSTRUCTED map has the interior's type as input; every map outputting a cycle of
prescribed Hodge class is B3; every map from the owner's chart objects (cut ideals, masks, jets)
is B4 and stops at closed subsets of supplied points.

## (c) The ticket comparison that would be needed (owner types)

```lean
-- κ is the MISSING construction: from the interior datum to a native cycle on this very X.
-- Its type may not mention α, q, or H.cycleClass.  Nothing below is in the repo.
theorem needed_ticket_comparison
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
    {R K : Type*} [CommRing R] [Field K] (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x, ev i (c x) = x) (hsep : ∀ i j, i ≠ j → ∃ v : R, ev i v ≠ ev j v) (m : ℕ)
    (f g H₀ a b : R)                                   -- interior datum, exactly exact_interaction :56-63
    (hL : sectionAt H₀ f g a b - (H₀ + a) ∈ (RingHom.ker (ev 0))^m)
    (hR : sectionAt H₀ f g a b - (H₀ + b) ∈ (RingHom.ker (ev 1))^m)
    (hC : sectionAt H₀ f g a b - (H₀ + a + b + a*b) ∈ (RingHom.ker (ev 2))^m)
    (κ : R → codimensionCycles V.X p)                    -- the bridge (must be built from ev, m, not from α, q)
    (α : ClassicalHodgeFiber V H p)
    (q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) (hq : q α.1 ≠ 0)
    (hZ : κ (sectionAt H₀ f g a b - (H₀ + a + b + a*b)) ∈ pulseSet V p) :   -- optional owner-native side condition
    q (H.cycleClass p (κ (sectionAt H₀ f g a b - (H₀ + a + b + a*b)))) ≠ 0
```
Hypotheses it carries: (i) the interior datum `(R, K, ev, c, hc, hsep, m, f, g, H₀, a, b, hL, hR, hC)`
— identical to `exact_interaction`; (ii) the bridge `κ`; (iii) `(α, q, hq)`. The `pulseSet`
side condition is what `QFSL` requires; it is not needed for the abstract obstruction.
For `κ` to be admissible under the work order its body must be built from B1 objects
(`realizeFiniteCodimensionPresentation`, `codimensionPointCycle`, `pulseCycle`) applied to data
constructed from the interior — and B1 accepts no abstract-ring ideal-power datum.

## (d) Independent-derivation test

**Question.** Does any candidate comparison use only (i) the ideal/length data of the interior
and (ii) the given `α`, `q`, without choosing `Z` so that its class equals `α` by definition?

**Answer.** No. B3 chooses `Z` by `Classical.choose` on `∃ Z, H.cycleClass p Z = α` (or a
special case); B1/B2/B4 need supplied points or cycles. The precise mechanism that blocks
derivation from (i)+(ii):

**Blocking definition** — `HodgeBigradedBettiData.cycleClass` is a field with no defining
equation tying it to any geometry (`GSTGeometricRealizationStage2G.lean:134-137`), and the
owner's own record keeps the fibre while erasing the class
(`GSTClassicalHodgeStage2GSemanticRigidity.lean:42-47, 49-51, 54-57`):
```lean
noncomputable def zeroCycleClassData (H : HodgeBigradedBettiData V) : HodgeBigradedBettiData V where
  analytification := H.analytification
  hodgeBigrading := H.hodgeBigrading
  cycleClass := fun _ => 0
theorem zeroCycleClassData_cycleClass (H) (p) : (zeroCycleClassData H).cycleClass p = 0 := rfl
theorem zeroCycleClassData_rationalHodgeSubspace (H) (p) :
    rationalHodgeSubspace ((zeroCycleClassData H).hodgeBigrading p) = rationalHodgeSubspace (H.hodgeBigrading p) := rfl
```
`zeroCycleClassSpine H` (`GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181`) shows this
record satisfies every spine law (`algebraic_is_hodge`, pushforward naturality, principal cut).

**Countermodel.** Fix `V, H, p, α, q` with `q α.1 ≠ 0`, any chart datum `d`, any bridge value
`Z := κ d`, and a linear functional `φ : codimensionCycles V.X p →ₗ[ℚ] ℚ`. Two records:
```lean
H₀ := zeroCycleClassData H
H₁ : HodgeBigradedBettiData V := ⟨H.analytification, H.hodgeBigrading,
       fun p' => if p' = p then φ.smulRight α.1 else 0⟩
```
Both have `hodgeBigrading := H.hodgeBigrading`, hence `ClassicalHodgeFiber V Hᵢ p = ClassicalHodgeFiber V H p`
by `rfl`, the same `α`, the same `q`, the same chart datum `d`. Both classes land in the fibre
(`H₁.cycleClass p Z = φ Z • α.1 ∈ rationalHodgeSubspace (H.hodgeBigrading p)` by `Submodule.smul_mem`).
Arithmetic (`map_smul`, `smul_eq_mul`, `mul_ne_zero` over `ℚ`):
* `q (H₀.cycleClass p Z) = q 0 = 0` — comparison **false**.
* `q (H₁.cycleClass p Z) = q (φ Z • α.1) = φ Z * q α.1 ≠ 0` iff `φ Z ≠ 0` — comparison **true** whenever `Z ≠ 0` (choose `φ` with `φ Z ≠ 0`, which exists for `Z ≠ 0`).
* If `Z = 0`: `H.cycleClass p 0 = 0` in every record, so the comparison is **false in every record**.

So for every bridge: either its value is the zero cycle (comparison refutable), or two records
with identical `(d, fibre, α, q)` disagree (comparison underivable). This is
`GLMProposed/GLMJanW13.lean`: `ticketComparison_not_determined_by_chart_data`,
`ticketComparison_false_when_cycle_zero`, `ticketComparison_dichotomy`,
`no_chart_data_predicate_decides_ticketComparison` (no record-independent proposition is
equivalent to the comparison), with `#print axioms` (standard Mathlib axioms only, via
`Module.Free.chooseBasis`; mirrors the owner's `GSTNativeActualQFSL.separating_read`, `:20-39`).

**The interior datum specifically.** `hC` is membership in an ideal power, and an ideal
power is closed under `0` and under every ring multiple:
`ideal_power_datum_contains_zero_and_all_multiples : (0 : R) ∈ P ^ m ∧ ∀ (s : R) {x : R}, x ∈ P ^ m → s * x ∈ P ^ m`
(`GLMJanW13.lean`, from `Ideal.zero_mem` and `Ideal.mul_mem_left`, the same lemmas
`incoming_left` uses at `GSTNativeCenteredPatchBirth.lean:23-25`). At `a = b = 0` the interior
difference is literally `0` (`interior_difference_at_origin`, by `ring`). Hence `hC` alone
cannot separate the zero section from `f*g`, and carries no multiplicity: a comparison read off `hC` would have to hold at the zero
section, where `q (H.cycleClass p 0) = 0`. A bridge that escapes this must use the
representatives `f, g, a, b` through a B1 constructor, and no B1 constructor accepts them:
`pulseCycle` needs an `IdealSheafData`, whose only polynomial-data constructor
`nativeJacobianSheaf` takes the Jacobian of one homogeneous `MvPolynomial σ K` on the projective
embedding, not a product of jets in an abstract ring evaluated into an abstract field.
