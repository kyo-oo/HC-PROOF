# SWEEP-C1 — The Clay statement + the X hypothesis engine spine (full comprehension report)

Mission: read in full the Clay statement file and the six engine-spine files of the X =
`NativeGSTSingleFoldOrbitLaw` campaign; return the exact battle map of the final
universal step (`clay_closed_of_gst` fires once X holds at EVERY `(V, H)`).

Files read in full:
1. `GSTClassicalHodgeExactClayStatement.lean` (245 lines)
2. `GSTUniversalHodgeClosureLaw.lean` (strike 122)
3. `GSTHypothesisComplete.lean` (888 lines)
4. `HodgeConjecture.lean` (1465 lines)
5. `GSTHodgeSingleHypothesisConditional.lean`
6. `GSTNativeSingleFoldOrbitLawLanding.lean`
7. `GSTPositiveDimensionalLawLanding.lean` (808 lines)

Supporting definitions verified at source: `GSTProjectiveOverC.lean`,
`GSTGeometricRealizationStage2D/2F/2G.lean`,
`GSTClassicalHodgeFiberedCosmology.lean`,
`GSTClassicalHodgeCycleOperatorNaturality.lean`,
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean`,
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean`,
`GSTNativeCodimensionCyclePresentation.lean`,
`GSTCompactNativeCyclePresentation.lean`,
`GSTClassicalHodgePointNormalForm.lean`,
`GSTCompleteSingleFoldOrbitLaw.lean`,
`GSTHodgeConjectureGrandFamilyClosure.lean`.

---

## SECTION 1 — THE CLAY STATEMENTS (`GSTClassicalHodgeExactClayStatement.lean`)

Namespace `GSTClassicalHodgeExactClayStatement`; section variables
`{V : SmoothProjectiveComplexScheme}` and `(H : HodgeBigradedBettiData V)`.
Imports: `GSTClassicalHodgePointNormalForm`, `GSTCompactNativeCyclePresentation`.
Opened namespaces include `GSTProjectiveOverC`, `GSTGeometricRealizationStage2D/2F/2G`,
`GSTNativeCodimensionCyclePresentation`, `GSTCompactNativeCyclePresentation`,
`GSTClassicalHodgePointNormalForm`.

### 1.1 The two elementwise Clay forms (exact definitions)

```lean
/-- Literal elementwise rational Hodge conjecture. Every rational `(p,p)` class is
the cycle class of one rational algebraic codimension-p cycle. -/
def EveryHodgeClassIsRationalAlgebraic : Prop :=
  ∀ p : Nat,
  ∀ alpha : RationalSingularCohomology H.analytification (2 * p),
    alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∃ Z : codimensionCycles V.X p,
        H.cycleClass p Z = alpha

/-- Fully expanded wording: every rational Hodge class is a FINITE rational linear
combination of classes of genuine codimension-p irreducible algebraic subvarieties
(represented by their generic points). -/
def EveryHodgeClassIsFiniteRationalCombination : Prop :=
  ∀ p : Nat,
  ∀ alpha : RationalSingularCohomology H.analytification (2 * p),
    alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∃ phi : FiniteCodimensionPresentation V.X p,
        phi.sum (fun x q =>
          q • H.cycleClass p (codimensionPointCycle V.X p x)) = alpha
```

### 1.2 The equivalence theorems (exact statements + proof structure)

```lean
theorem everyHodgeClassIsRationalAlgebraic_iff_stage2G :
    EveryHodgeClassIsRationalAlgebraic H ↔ BigradedBettiHodgeStatement V H
```
Proof: `constructor`; both directions are `intro h p alpha halpha; exact h …` — the
elementwise form and the subspace-inclusion form
(`BigradedBettiHodgeStatement := ∀ p, rationalHodgeSubspace (H.hodgeBigrading p) ≤
LinearMap.range (H.cycleClass p)`) are *definitionally* the same statement
(`mem_rationalHodgeSubspace_iff` is `Iff.rfl`). **The repo's Stage-2G target is
EXACTLY the ordinary elementwise rational Hodge conjecture.**

```lean
theorem rationalAlgebraic_iff_finiteRationalCombination :
    EveryHodgeClassIsRationalAlgebraic H ↔
      EveryHodgeClassIsFiniteRationalCombination H
```
Proof: (⇒) given `⟨Z, hZ⟩`, install `CompactSpace V.X := smoothProjectiveCompactSpace V`,
take `phi := presentationOfNativeCycle V.X p Z`, and use
`linearMap_realizeFiniteCodimensionPresentation V.X p (H.cycleClass p) phi` plus
`realize_presentationOfNativeCycle V.X p Z` (the compact roundtrip) to convert the
one-cycle witness into the finite point-sum witness. (⇐) realize the presentation
(`realizeFiniteCodimensionPresentation`) and apply the same linearity law. **On a
projective carrier the one-cycle wording and the literal finite
rational-combination wording are equivalent.**

```lean
theorem exact_rational_hodge_conjecture_normal_form :
    BigradedBettiHodgeStatement V H ↔ EveryHodgeClassIsRationalAlgebraic H
  := (everyHodgeClassIsRationalAlgebraic_iff_stage2G H).symm

theorem exact_rational_hodge_conjecture_finite_sum :
    BigradedBettiHodgeStatement V H ↔ EveryHodgeClassIsFiniteRationalCombination H
  := (exact_rational_hodge_conjecture_normal_form H).trans
      (rationalAlgebraic_iff_finiteRationalCombination H)
```
**EXACT CLAY-STYLE NORMAL FORM: all three formulations coincide** — (1) the Stage-2G
range inclusion, (2) every rational Hodge class has an algebraic-cycle representative,
(3) every rational Hodge class is a finite rational linear combination of irreducible
codimension-p algebraic cycle classes.

### 1.3 The spectral-kernel section (the "two boxed formulas" conversion)

```lean
abbrev SpectralComplexCohomology (p : Nat) : Type :=
  Complexification (RationalSingularCohomology H.analytification (2 * p))

abbrev SpectralGenerator (p : Nat) : Type :=
  SpectralComplexCohomology H p →ₗ[ℂ] SpectralComplexCohomology H p

noncomputable def rationalSpectralKernel (p : Nat) (G : SpectralGenerator H p) :
    Submodule ℚ (RationalSingularCohomology H.analytification (2 * p)) :=
  ((LinearMap.ker G).restrictScalars ℚ).comap
    (complexificationMapQ (RationalSingularCohomology H.analytification (2 * p)))

theorem rationalSpectralKernel_eq_rationalHodge
    (p : Nat) (G : SpectralGenerator H p)
    (hG : LinearMap.ker G = (H.hodgeBigrading p).ppComponent) :
    rationalSpectralKernel H p G = rationalHodgeSubspace (H.hodgeBigrading p)

theorem exactHodge_iff_spectralKernel_in_nativeRange
    (G : ∀ p : Nat, SpectralGenerator H p)
    (hG : ∀ p : Nat, LinearMap.ker (G p) = (H.hodgeBigrading p).ppComponent) :
    EveryHodgeClassIsRationalAlgebraic H ↔
      ∀ p : Nat, rationalSpectralKernel H p (G p) ≤ LinearMap.range (H.cycleClass p)

def CycleClassHodgeCompatible : Prop :=
  ∀ p : Nat, LinearMap.range (H.cycleClass p) ≤
    rationalHodgeSubspace (H.hodgeBigrading p)

theorem exactHodge_iff_nativeRange_eq_spectralKernel
    (G : ∀ p : Nat, SpectralGenerator H p)
    (hG : ∀ p : Nat, LinearMap.ker (G p) = (H.hodgeBigrading p).ppComponent)
    (hcycle : CycleClassHodgeCompatible H) :
    EveryHodgeClassIsRationalAlgebraic H ↔
      ∀ p : Nat, LinearMap.range (H.cycleClass p) = rationalSpectralKernel H p (G p)
```
Semantics: a chosen complex Hodge-charge generator `G_p` with spectral kernel exactly
H^(p,p) identifies the rational spectral kernel with the rational Hodge fiber; the
conjecture is then a pure cycle-class RANGE condition (≤, or = under source
compatibility). No surjectivity is built into `G`; `CycleClassHodgeCompatible` (the
true "(p,p)-type of algebraic cycle classes" property, which Stage-2G's abstract
`cycleClass` does not assert) is retained as an explicit source-semantics hypothesis.

### 1.4 The semantic substrata (every field, exact types)

**`SmoothProjectiveComplexScheme`** (`GSTProjectiveOverC.lean:75`):
```lean
structure SmoothProjectiveComplexScheme where
  X : Scheme
  structureMap : X ⟶ complexBase          -- complexBase := Spec (.of ℂ)
  smooth : Smooth structureMap
  projective : ProjectiveOverC X structureMap
```
with `complexBase : Scheme := Spec (.of ℂ)`, `projectiveSpace n := Proj (ProjectiveGrading n)`
(`ProjectiveGrading n := MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ`),
`projectiveSpaceToBase n : projectiveSpace n ⟶ complexBase`, and
```lean
structure ProjectiveOverC (X : Scheme) (structureMap : X ⟶ complexBase) where
  n : Nat
  immersion : X ⟶ projectiveSpace n
  closedImmersion : IsClosedImmersion immersion
  over_base : immersion ≫ projectiveSpaceToBase n = structureMap
```

**`AnalytificationData`** (`GSTGeometricRealizationStage2F.lean:60`):
```lean
structure AnalytificationData (V : SmoothProjectiveComplexScheme) where
  space : TopCat
  pointsEquiv : ComplexPoint V ≃ space
```
where `ComplexPoint V := {f : complexBase ⟶ V.X // f ≫ V.structureMap = 𝟙 complexBase}`
(the C-valued points over the identity point of Spec ℂ). No cohomology is bundled.

**`RationalSingularCohomology`** (`Stage2F`, abbrev):
`RationalSingularCohomology A n : Type := rationalSingularCohomologyObj A n` — the
n-th homology of the rational singular cochain complex
`((singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient).obj A.space |>.linearYonedaObj ℚ rationalCoefficient`
— Mathlib's genuine rational singular cohomology of the supplied analytification's
space, with `AddCommGroup`/`Module ℚ` instances. NOT a supplied vector space.

**`codimensionCycles`** (`GSTGeometricRealizationStage2D.lean:42`):
```lean
noncomputable def codimensionCycles (X : Scheme.{u}) (p : Nat) :
    Submodule ℚ (AlgebraicCycle X ℚ) where
  carrier := {Z | Z.support ⊆ {x : X | Order.coheight x = p}}
  -- add_mem'/smul_mem' proved; membership iff support ⊆ coheight-p locus (Iff.rfl)
```
Native Mathlib algebraic cycles supported on the coheight-p locus (for p = 1 exactly
the Weil-divisor support condition).

**`HodgeBigrading` / `HodgeBigradedBettiData`** (`GSTGeometricRealizationStage2G.lean:77,126`):
```lean
structure HodgeBigrading (VQ) [AddCommGroup VQ] [Module ℚ VQ] (n : Nat) where
  component : Fin (n + 1) → Submodule ℂ (Complexification VQ)  -- H^(a,n-a)
  independent : iSupIndep component
  spans : (⨆ a, component a) = ⊤
-- Complexification VQ := TensorProduct ℚ ℂ VQ
-- complexificationMapQ VQ : VQ →ₗ[ℚ] Complexification VQ := TensorProduct.mk ℚ ℂ VQ 1
-- ppIndex p : Fin (2p+1) := ⟨p, _⟩;  D.ppComponent : Submodule ℂ (Complexification VQ) :=
--   D.component (ppIndex p)

structure HodgeBigradedBettiData (V : SmoothProjectiveComplexScheme) where
  analytification : AnalytificationData V
  hodgeBigrading : ∀ p : Nat,
    HodgeBigrading (RationalSingularCohomology analytification (2 * p)) (2 * p)
  cycleClass : ∀ p : Nat,
    codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology analytification (2 * p)
```
NOTE: `cycleClass` is a *supplied* ℚ-linear map (the abstract Stage-2G package
permits a noncanonical cycleClass — canonical instantiation is an explicit
formalization obligation recorded in the corpus).

**`rationalHodgeSubspace`** (`Stage2G:103`):
```lean
noncomputable def rationalHodgeSubspace {VQ} [AddCommGroup VQ] [Module ℚ VQ] {p : Nat}
    (D : HodgeBigrading VQ (2 * p)) : Submodule ℚ VQ :=
  ((D.ppComponent).restrictScalars ℚ).comap (complexificationMapQ VQ)
-- mem_rationalHodgeSubspace_iff : Iff.rfl
```
Rational Hodge classes are NOT input data — they are the pullback of the complex
H^(p,p) summand along the canonical rational-to-complex embedding.

**`BigradedBettiHodgeStatement`** (`Stage2G:152`):
```lean
def BigradedBettiHodgeStatement (V) (H) : Prop :=
  ∀ p : Nat, rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)
```

**`ClassicalHodgeFiber`** (`GSTClassicalHodgeFiberedCosmology.lean:44`, abbrev):
`ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)` — the
genuine rational (p,p) fiber as a subtype-carrying `Submodule ℚ
(RationalSingularCohomology H.analytification (2*p))`.

**The finite-presentation machinery** (`GSTNativeCodimensionCyclePresentation.lean`,
`GSTCompactNativeCyclePresentation.lean`, `GSTClassicalHodgePointNormalForm.lean`):
```lean
abbrev CodimensionPoint (X) (p) := {x : X // Order.coheight x = p}
noncomputable def codimensionPointCycle (X) (p) (x : CodimensionPoint X p) :
    codimensionCycles X p                       -- the unit cycle at x
abbrev FiniteCodimensionPresentation (X) (p) := CodimensionPoint X p →₀ ℚ
noncomputable def realizeFiniteCodimensionPresentation (X) (p) (φ) :
    codimensionCycles X p := φ.sum fun x q => q • codimensionPointCycle X p x
theorem linearMap_realizeFiniteCodimensionPresentation (cl : codimensionCycles X p →ₗ[ℚ] Coh)
    (φ) : cl (realizeFiniteCodimensionPresentation X p φ)
          = φ.sum (fun x q => q • cl (codimensionPointCycle X p x))
noncomputable def presentationOfNativeCycle (X) [CompactSpace X] (p) (Z) :
    FiniteCodimensionPresentation X p          -- coefficients of Z at codim-p points
theorem realize_presentationOfNativeCycle : the compact roundtrip (Z unchanged)
-- smoothProjectiveCompactSpace V : CompactSpace V.X  (projectivity ⇒ compactness)
```

---

## SECTION 2 — THE UNIVERSAL BRIDGE (`GSTUniversalHodgeClosureLaw.lean`, strike 122)

### 2.1 The exact statement of `the_universal_gst_hodge_closure_law`

Seven conjuncts (kernel-certified, no `sorry`/new axioms/`native_decide`; CI lane
`gst-universal-hodge-closure-law.yml`):

```lean
theorem the_universal_gst_hodge_closure_law :
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
      NativeGSTSingleFoldOrbitLaw V H →
        EveryHodgeClassIsRationalAlgebraic H ∧
          EveryHodgeClassIsFiniteRationalCombination H) ∧                          -- (1) the bridge
    (∀ w : NativeGSTWorld,
      EveryHodgeClassIsRationalAlgebraic (NativeGSTWorld.hodgeData w)) ∧           -- (2) Route 1
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
        (h0cyc : ∃ C : RealizedCorrespondenceKrylovCertificate V H 0, C.IsKrylovCyclic)
        (h1cyc : ∃ C : RealizedCorrespondenceKrylovCertificate V H 1, C.IsKrylovCyclic)
        (hstash : ∀ p : ℕ, 1 < p →
          H.hodgeBigrading p =
            stashBigrading (RationalSingularCohomology H.analytification (2 * p)) (2 * p)),
      EveryHodgeClassIsRationalAlgebraic H ∧
        EveryHodgeClassIsFiniteRationalCombination H) ∧                            -- (3) Route 2
    (∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
        (hspace : A.space = TopCat.of (sphereUnionSpace 1))
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
        (Z₀ : codimensionCycles V.X 0) (hZ₀ : Z₀ ≠ 0)
        (Z₁ : codimensionCycles V.X 1) (hZ₁ : Z₁ ≠ 0),
      ∃ H : HodgeBigradedBettiData V,
        NativeGSTSingleFoldOrbitLaw V H ∧
          (∃ x ∈ rationalHodgeSubspace (H.hodgeBigrading 1), x ≠ 0) ∧
          EveryHodgeClassIsRationalAlgebraic H) ∧                                  -- (4) Route 3
    (∀ (M : ℕ) (hM : NeZero M) (V : SmoothProjectiveComplexScheme)
        (hWX : V.X = finiteLineScheme M)
        (hWmap : hWX ▸ V.structureMap = finiteLineStructureMap M)
        (A : AnalytificationData V) (hspace : A.space = TopCat.of (sphereUnionSpace M))
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
        (Z₀ : codimensionCycles V.X 0) (hZ₀ : Z₀ ≠ 0)
        (Z₁ : codimensionCycles V.X 1) (hZ₁ : Z₁ ≠ 0)
        (R₁ : RealizedFiniteClosedCorrespondence V (finiteLineHodgeData …) 1)
        (hR₁ : ∀ j : Fin M, R₁.cohomologyOperator (spherePointClassWorld … j) =
          spherePointClassWorld … (cyclicPred M j))
        (R₀ : RealizedFiniteClosedCorrespondence V (finiteLineHodgeData …) 0)
        (hR₀ : ∀ j : Fin M, R₀.cohomologyOperator (sphereComponentClass … j) =
          sphereComponentClass … (cyclicPred M j)),
      EveryHodgeClassIsRationalAlgebraic (finiteLineHodgeData M V A hspace ω Z₀ hZ₀ Z₁ hZ₁) ∧
      EveryHodgeClassIsFiniteRationalCombination (finiteLineHodgeData M V A hspace ω Z₀ hZ₀ Z₁ hZ₁)) ∧ -- (5) Route 4
    Function.Injective (NativeGSTWorld.fin) ∧                                     -- (6) infinitude
    (∃ ω : singularCohomologyOf (TopCat.of unitSphereType) 2,
      ∀ (M : ℕ) (hM : NeZero M),
        EveryHodgeClassIsRationalAlgebraic
          (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
            (finiteLineAnalytificationUnconditional_space M) ω))                  -- (7) omega receipt
```

Proof body — exactly seven component citations in one anonymous constructor:
```lean
⟨native_gst_single_fold_orbit_law_complete_consequences.1,   -- (1) the universal bridge
  native_gst_unified_world_family_exactHodge,                -- (2) Route 1 executed
  universal_route_two_closure,                                -- (3) Route 2 weld (this file)
  complete_route_three_one_line,                              -- (4) Route 3, consumed verbatim
  universal_route_four_closure,                               -- (5) Route 4 weld (this file)
  the_complete_single_fold_orbit_law_package.2.2,             -- (6) family infinitude
  every_hodge_class_is_rational_algebraic_unconditional⟩      -- (7) omega receipt (fence run
                                                              --     46609250672 at 7c2b9021)
```

### 2.2 How the conditional bridge converts X into BOTH Clay forms

Conjunct (1) is `native_gst_single_fold_orbit_law_complete_consequences.1`
(from `GSTCompleteSingleFoldOrbitLaw.lean`), whose first conjunct is literally
```lean
fun V H hlaw => ⟨exactHodge_of_one_GST_fold_orbit hlaw,
                finiteRationalCombination_of_one_GST_fold_orbit hlaw⟩
```
i.e. the two conditional theorems of `GSTHodgeSingleHypothesisConditional.lean`:

* **`exactHodge_of_one_GST_fold_orbit (h : NativeGSTSingleFoldOrbitLaw V H) :
  EveryHodgeClassIsRationalAlgebraic H`** — proof: `intro p alpha halpha; obtain
  ⟨C, hcyc⟩ := h p; exact C.exists_cycle hcyc alpha halpha`. The Krylov machinery
  inside `exists_cycle`: cyclicity gives `span (range C.hodgeOrbit) = ⊤`; every orbit
  vector is algebraic (`hodgeOrbit_algebraic`, via the exact commuting square
  `nativeOrbit_cycleClass : H.cycleClass p (C.nativeOrbit n) = (C.hodgeOrbit n).1`,
  i.e. every orbit vector is the class of an ACTUAL native cycle — the realized-word
  algebra's `cycleClass_cycleOperator` naturality); hence
  `algebraicHodgeSubspace_eq_top`; hence the target class lies in
  `AlgebraicHodgeSubspace`, which by
  `smoothProjective_cycleClass_range_eq_atomic_span` is exactly the native cycle-class
  range — yielding the explicit `Z`.
* **`finiteRationalCombination_of_one_GST_fold_orbit`** — composes the above with
  `rationalAlgebraic_iff_finiteRationalCombination` (the compact-presentation
  machinery of Section 1.2).

**Intermediate engines consumed by the bridge** (full trace):
1. the **realized correspondence word algebra**
   (`RealizedCorrespondenceWord = List (ℚ × RealizedFiniteClosedCorrespondence V H p)`;
   `realizedWordPair : word → CycleClassOperatorPair` via `zero`/`smul`/`add`
   recursion; `cycleClass_cycleOperator` naturality square;
   `realizedWord_range_stable`, `realizedWord_atomic_stable`);
2. the **Krylov finale machinery** (`RealizedCorrespondenceKrylovCertificate`,
   `hodgeOperator`, `seed`, `nativeOrbit`, `hodgeOrbit`,
   `nativeOrbit_cycleClass`, `hodgeOrbit_algebraic`, `IsKrylovCyclic`,
   `algebraicHodgeSubspace_eq_top`, `exists_cycle`);
3. the **atomic-span / algebraic-Hodge identification**
   (`mem_AlgebraicHodgeSubspace_iff`,
   `smoothProjective_cycleClass_range_eq_atomic_span`);
4. the **compact finite-presentation machinery**
   (`smoothProjectiveCompactSpace`, `presentationOfNativeCycle`,
   `realize_presentationOfNativeCycle`,
   `linearMap_realizeFiniteCodimensionPresentation`).

**NOT consumed:** the pattern-closure quadric engines (`quadric_world_pattern_closure`,
strike 124, `GSTRealizationWeld.lean`/`GSTQuadricWorld.lean`/`GSTQuadricSmoothness.lean`).
Those are a parallel, later strike family (closes BOTH conjecture forms at the
assembled quadric world) and are *not* among this file's imports or citations — the
universal closure law's open set is the union of
`GSTHodgeConjectureModusPonensWorldFamily.lean`'s and
`GSTCompleteSingleFoldOrbitLaw.lean`'s (port note UC-3). The "Krylov machinery" and
the "realized word algebra" above ARE the bridge's engines.

### 2.3 The two new welds in this file

```lean
theorem universal_route_two_closure (V) (H) (h0cyc : ∃ C : … 0, C.IsKrylovCyclic)
    (h1cyc : ∃ C : … 1, C.IsKrylovCyclic) (hstash : ∀ p : ℕ, 1 < p → …) :
    EveryHodgeClassIsRationalAlgebraic H ∧ EveryHodgeClassIsFiniteRationalCombination H :=
  native_gst_single_fold_orbit_law_complete_consequences.1 V H
    (complete_route_two_live_core V H h0cyc h1cyc hstash)

theorem universal_route_four_closure (M) (hM : NeZero M) … (frozen plug-in gates) … :
    EveryHodgeClassIsRationalAlgebraic (finiteLineHodgeData M V A hspace ω Z₀ hZ₀ Z₁ hZ₁) ∧
    EveryHodgeClassIsFiniteRationalCombination (finiteLineHodgeData …) :=
  native_gst_single_fold_orbit_law_complete_consequences.1 V (finiteLineHodgeData …)
    (complete_route_four_general_M M V hWX hWmap A hspace ω Z₀ hZ₀ Z₁ hZ₁ R₁ hR₁ R₀ hR₀)
```
Each weld is exactly one certified law-discharge (`complete_route_two_live_core` /
`complete_route_four_general_M`) consumed by the universal conditional's projection
`.1`. The four route bodies live in `GSTCompleteSingleFoldOrbitLaw.lean`
(`native_gst_single_fold_orbit_law_complete : NativeGSTCompleteLawDomain`, assembled
from `complete_route_one_family` = `native_gst_unified_world_family_orbit_law`,
`complete_route_two_live_core` = `native_gst_unified_family_live_core_extension`,
`complete_route_three_one_line` = `positive_dimensional_live_weight_law`,
`complete_route_four_general_M` = `native_GST_single_fold_orbit_law_finiteLine`).

---

## SECTION 3 — X'S FULL ARCHITECTURE

### 3.1 The exact definition of X (`GSTHodgeSingleHypothesisConditional.lean:50`)

```lean
def NativeGSTSingleFoldOrbitLaw
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat,
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.IsKrylovCyclic
```
"ONE genuinely realized native/cohomological correspondence word and ONE genuine
algebraic native seed at every Hodge weight, with a cyclic orbit." The module does NOT
assert existence of the geometry; it isolates the unified target instead of separately
requiring F/G/D/R.

**The certificate structure**
(`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51`) — every field:
```lean
structure RealizedCorrespondenceKrylovCertificate
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat) where
  word : RealizedCorrespondenceWord V H p
        -- = List (ℚ × RealizedFiniteClosedCorrespondence V H p)
  word_hodge : ∀ alpha : ClassicalHodgeFiber V H p,
    (realizedWordPair word).cohomologyOperator alpha.1 ∈
      rationalHodgeSubspace (H.hodgeBigrading p)
  seedCycle : codimensionCycles V.X p
  seed_hodge : H.cycleClass p seedCycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)
```
Derived objects: `hodgeOperator : Module.End ℚ (ClassicalHodgeFiber V H p)` (the word's
cohomological operator restricted to the fiber, well-typed by `word_hodge`);
`seed : ClassicalHodgeFiber V H p`;
`nativeOrbit : Nat → codimensionCycles V.X p` (0 ↦ seedCycle,
n+1 ↦ `(realizedWordPair C.word).cycleOperator (nativeOrbit n)`);
`hodgeOrbit : Nat → ClassicalHodgeFiber V H p` (0 ↦ seed, n+1 ↦ hodgeOperator (hodgeOrbit n));
`nativeOrbit_cycleClass : ∀ n, H.cycleClass p (C.nativeOrbit n) = (C.hodgeOrbit n).1`
(the exact commuting square along the whole orbit);
`hodgeOrbit_algebraic` (every orbit vector is algebraic);
```lean
def IsKrylovCyclic (C : RealizedCorrespondenceKrylovCertificate V H p) : Prop :=
  Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
```

**The letter structure** (`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67`):
```lean
structure RealizedFiniteClosedCorrespondence (V) (H) (p) where
  geometry : FiniteClosedCorrespondence V
  cohomologyOperator :
    RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)
  realizes_on_points : geometry.RealizesAmbientOnPoints (H := H) cohomologyOperator
-- derived: operatorPair : CycleClassOperatorPair V H p (with
--   operatorPair_cycle : cycleOperator = geometry.nativeOperator p);
-- HodgeCompatible (fiber preservation, separate property);
-- graphRealized : every scheme-endomorphism graph is a realized letter
--   (via GeometricCycleClassSpine.pushforward_naturality).
```
**The operator-pair square** (`GSTClassicalHodgeCycleOperatorNaturality.lean:50`):
```lean
structure CycleClassOperatorPair (V) (H) (p) where
  cycleOperator : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p
  cohomologyOperator :
    RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)
  cycleClass_natural :
    (H.cycleClass p).comp cycleOperator = cohomologyOperator.comp (H.cycleClass p)
```

**X's stronger sibling in the same file** (the scalar-certificate version):
```lean
def NativeGSTSingleFoldDeterminantLaw (V) (H) : Prop :=
  ∃ F : GSTHodgeChannelFinale.Stage2GHodgeFiniteness V H,
    UniversalGSTKrylovHankelNondegeneracy F
-- with exactHodge_of_one_GST_fold_determinant / finiteRationalCombination_of_one_GST_fold_determinant
-- (via full_hodge_of_universal_Krylov_Hankel_geometry): the finite-dimensional +
-- nonzero Hankel moment determinant route; the "nonzero determinant is the genuine
-- hard geometry; it is NOT proved here."
```

### 3.2 What `GSTNativeSingleFoldOrbitLawLanding.lean` provides

The **cost classification and first discharge** of X (previously X was only ever
assumed, never discharged at any `(V, H)`):

* **Dead weights are FREE** (`Subsingleton (ClassicalHodgeFiber V H p)`, in
  particular `rationalHodgeSubspace … = ⊥`): `emptyWordKrylovCertificate` — the empty
  word `[]` (whose `realizedWordPair [] = CycleClassOperatorPair.zero`, so
  `word_hodge` is the zero-membership fact) with the zero seed cycle; cyclicity by
  `isKrylovCyclic_of_subsingleton` (the top of a subsingleton module is spanned by 0).
* **Monogenic live weights are FREE** (the fiber is generated as a submodule by
  `cl Z` of ONE genuine cycle): empty word with that cycle as seed; cyclicity by
  `isKrylovCyclic_of_monogenic` (the orbit already contains the generator at index 0;
  spans close under rational multiples).
* **Live weights of rank ≥ 2**: the genuine geometric core — untouched here.
* Discharges: `native_GST_single_fold_orbit_law_of_subsingleton_weights`,
  `native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights`,
  `every_hodge_class_is_rational_algebraic_of_dead_or_monogenic_weights`,
  `native_GST_single_fold_orbit_law_cost_package_of_dead_or_monogenic_weights`.
* **No free lunch**: `hodgeOrbit_zero_ne_zero_of_isKrylovCyclic`,
  `exists_nonzero_algebraic_hodge_class_of_isKrylovCyclic`,
  `exists_nonzero_algebraic_hodge_class_of_law` — at a live weight cyclicity FORCES a
  nonzero algebraic Hodge class (the seed itself); the law is never vacuous at a live
  weight, so no cheap discharge of rank ≥ 2 is possible.
* Disclosure: at monogenic weights the class hypothesis already implies the Clay
  conclusion directly by ℚ-linearity (`exists_cycle_of_mem_hodgeFiber_of_monogenic`);
  the composition through the law closes the LAW's status, not new Hodge content.
* **§7 the native⇒typed FS bridge** (one direction only; no typed⇒native transport
  exists anywhere in the repository): `certFold` (the `GSTFold` carried by a
  certificate: `cycleClass := H.cycleClass p`, `native := (realizedWordPair C.word).cycleOperator`,
  `betti := (realizedWordPair C.word).cohomologyOperator`, `natural :=
  cycleClass_cycleOperator`), `certData` (the `GSTHypothesisData` with
  `hodgeFiber := rationalHodgeSubspace (H.hodgeBigrading p)`, `seed := C.seedCycle`),
  `certFold_nativeOrbit` (the fold orbit IS the certificate's native orbit),
  `certFold_orbitClass_eq_hodgeOrbit`, `span_orbitClasses_eq_hodgeFiber`
  (cyclicity ⇔ the typed spanning law at the GENUINE fiber),
  `gst_hypothesis_complete_of_isKrylovCyclic`, **`gst_FS_of_native_law`** (X ⇒ typed
  FS law at every weight), `native_GST_single_fold_orbit_law_master_package`,
  `master_package_of_dead_or_monogenic_weights`.
* Frame wire: `twelve_cell_world_FS_law` (the owner's twelve-cell world,
  `GSTHypothesisSpanning.worldData`, Krylov determinant certificate
  −1149656584000 ≠ 0 at a live rank-12 fiber), `every_frame_FS_law` (every certified
  `IntersectionChowFrame (Fin 12) A B` wires into the FS framework) — direct
  re-citations, NOT consequences of the native law.

### 3.3 The sphereUnion gate theorems (`GSTPositiveDimensionalLawLanding.lean`)

The lane's closing module — merges three certified engines
(`positive_dimensional_live_core_law` = the wave-46 weight-dispatch; the honest
point-class family `spherePointClass`/`cycle_pointClass`/`spherePointClass_indep`
from waves 58-59; `span_range_cyclicIterate` from `GSTCyclicOrbitSpan`) into the
complete reduction of X on the sphere-union world.

**THE LAW THEOREM (exact statement):**
```lean
theorem native_GST_single_fold_orbit_law_of_sphereUnion_gate
    {M : ℕ} (hM : 0 < M)
    (hspace : H.analytification.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hone : H.hodgeBigrading 1 =
      spanBigrading (spherePointClassWorld M hspace ω) 1 (by omega))
    (hstash : ∀ p : ℕ, 1 < p →
      H.hodgeBigrading p =
        stashBigrading (RationalSingularCohomology H.analytification (2 * p)) (2 * p))
    (R₁ : RealizedFiniteClosedCorrespondence V H 1)
    (hR₁ : ∀ j : Fin M, R₁.cohomologyOperator
        (spherePointClassWorld M hspace ω j) =
      spherePointClassWorld M hspace ω (cyclicPred M j))
    (Z₁ : codimensionCycles V.X 1)
    (hZ₁ : H.cycleClass 1 Z₁ = spherePointClassWorld M hspace ω ⟨0, hM⟩)
    (R₀ : RealizedFiniteClosedCorrespondence V H 0)
    (hR₀ : ∀ j : Fin M, R₀.cohomologyOperator
        (sphereComponentClass M hM hspace j) =
      sphereComponentClass M hM hspace (cyclicPred M j))
    (Z₀ : codimensionCycles V.X 0)
    (hZ₀ : H.cycleClass 0 Z₀ = sphereComponentClass M hM hspace ⟨0, hM⟩) :
    NativeGSTSingleFoldOrbitLaw V H
```
Proof: `positive_dimensional_live_core_law ?_ ?_ hstash` fed with the two explicit
certificates `sphereUnionCertificateZero`/`sphereUnionCertificateOne` (single M-cycle
letter `[(1, R₀)]` / `[(1, R₁)]` with the honest component/point-class seeds) whose
cyclicity is discharged by `sphereUnionCertificateZero_isKrylovCyclic` /
`sphereUnionCertificateOne_isKrylovCyclic` (the orbit IS the rotated honest family —
`sphereUnionCertificate{Zero,One}_hodgeOrbit` — the rotated family spans what the
family spans — `span_range_cyclicIterate` — and the family's span IS the designed
fiber — `rationalHodgeSubspace_one_eq_span` / weight-0: the whole H⁰ via
`span_range_sphereComponentClass` and `rationalHodgeSubspace_eq_top_of_degree_zero`).

**THE MASTER PACKAGE THEOREM (exact statement):**
```lean
theorem positive_dimensional_package_of_sphereUnion_gate
    {M : ℕ} (hM : 2 ≤ M)
    (hspace : H.analytification.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hone : H.hodgeBigrading 1 = spanBigrading (spherePointClassWorld M hspace ω) 1 (by omega))
    (hstash : ∀ p : ℕ, 1 < p → H.hodgeBigrading p =
      stashBigrading (RationalSingularCohomology H.analytification (2 * p)) (2 * p))
    (R₁ : … 1) (hR₁ : …) (Z₁ : codimensionCycles V.X 1)
    (hZ₁ : H.cycleClass 1 Z₁ = spherePointClassWorld M hspace ω ⟨0, by omega⟩)
    (R₀ : … 0) (hR₀ : …) (Z₀ : codimensionCycles V.X 0)
    (hZ₀ : H.cycleClass 0 Z₀ = sphereComponentClass M (by omega) hspace ⟨0, by omega⟩) :
    NativeGSTSingleFoldOrbitLaw V H ∧
    EveryHodgeClassIsRationalAlgebraic H ∧
    ¬ Subsingleton (ClassicalHodgeFiber V H 0) ∧
    ¬ Subsingleton (ClassicalHodgeFiber V H 1) ∧
    ∃ Z : codimensionCycles V.X 1,
      H.cycleClass 1 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 1) ∧
      H.cycleClass 1 Z ≠ 0
```
(the exact-Hodge consequence through `exactHodge_of_one_GST_fold_orbit`; the liveness
receipts `weightZero_fiber_not_subsingleton` (component machine) and
`weightOne_fiber_not_subsingleton` — the ONLY place the fenced sphere-machine core
`hω : ω ≠ 0` is consumed; and the no-free-lunch nonzero algebraic seed via
`exists_nonzero_algebraic_hodge_class_of_law`).

Supporting machinery in the file: `rationalSingularCohomology_two_eq` /
`sphereUnionCoe` / `spherePointClassWorld` (the honest point-class family
world-typed); `spherePointClassWorld_rotate_of_pullback` (letter honesty: the family
equation is exactly the green `cycle_pointClass` under the pullback-operator gate);
`sphereComponentClass` (the degree-0 component family through
`componentCohomologyZeroEquivFinM`/`sphereUnion_cohomology_zero`) and
`span_range_sphereComponentClass`; `rationalHodgeSubspace_one_eq_span` (the designed
weight-1 fiber); `realizedWordPair_single_cohomologyOperator` (single-letter word
algebra); the two certificates with their orbit and cyclicity theorems; the pairwise
distinctness lemmas `spherePointClass_pair_ne` / `spherePointClassWorld_pair_ne` /
`sphereComponentClass_pair_ne`.

**THE GATES (the remaining classical inputs, precisely fenced):** (1) the letter
gates `R₀, R₁ + hR₀, hR₁` — genuine realized closed correspondences rotating the two
honest families by the cyclic predecessor (for the planned carrier: the graphs of the
M-cycle automorphism); (2) the seed gates `Z₀, Z₁ + hZ₀, hZ₁` — honest cycles whose
classes are the 0-th component/point class; (3) the bigrading design `hone, hstash`
— the honest Hodge-theoretic shape (all of H² is (1,1) spanned by point classes;
weights ≥ 2 stashed dead-for-dimension-reasons). Everything else is proved
unconditionally. The ω-disclosure: ω's nonvanishing is NOT a law input; it enters
exactly one place — the liveness receipts.

### 3.4 The typed shadow (`GSTHypothesisComplete.lean`)

**`GSTFold`** (§1, the typed carrier of the owner's Part-1 structure):
```lean
structure GSTFold (A) [AddCommGroup A] [Module ℚ A] (B) [AddCommGroup B] [Module ℚ B] where
  cycleClass : A →ₗ[ℚ] B
  native : Module.End ℚ A
  betti : Module.End ℚ B
  natural : ∀ z : A, cycleClass (native z) = betti (cycleClass z)
```
Unconditional fold laws proved for it: `owner_first_fold_class` (cl(Z + NZ) = cl Z +
T(cl Z)), `owner_NZ_decomposition`, `nativeOrbit_natural` (the all-n orbit law
`cl (N^n Z) = T^n (cl Z)`), `wave_commutator_natural` (GST curvature transport),
`foldOrbitP_closed`/`foldOrbitE_closed` (closed spectral orbit form
`N^n z = (z − Pz) + 2^n • Pz` — the two-pole resolvent), `projector_fold_natural`,
`cumulOrbitP_closed`/`cumulOrbitE_closed` (`Σ_{k≤n} N^k z = (n+1)(z−Pz) + (2^{n+1}−1)Pz`),
`cumul_fold_natural`, `userSum_plus_seed` (owner zero-base convention),
`formal_resolvent_germ` (`(I−N)S_n = z − N^{n+1}z`).

**§3 the P¹×P¹ wave/curvature witness**: `witnessPh` = ½[[1,1],[1,1]],
`witnessPk` = [[½,¼],[1,½]], `witnessT` = I + P_h + P_k = [[2,¾],[3⁄2,2]], seed
(1,1), detector ℓ = (−4/3, 4/3); both projectors idempotent; commutator exactly
diag(3/8, −3/8); orbit values Th = (11/4, 7/2), T²h = (65/8, 89/8); Krylov
independence of {h, Th}; **Hankel moment determinant ℓ(h)ℓ(T²h) − ℓ(Th)² = −1 ≠ 0**
unconditionally on the rational coordinate model.

**§4 the owner's twelve-cell wave fold** (faithful restatement, SURVIVE source as
parameter): `TwelveCell = Fin 4 × Fin 3`; `shuffleCell` (radix fold, order five),
`mirrorCell`, `cmSign`; `WaveSignal12 = TwelveCell → ℚ`; `U12` (U⁵ = I),
`J12` (J² = −I), `M12` (diagonal source), `seed12` (e_{(0,0)} + e_{(0,1)}),
`F12 = U + J + b•M`; laws `U12_five`, `J12_square`, `J12_commutes_U12`,
`curvature_at_max` (CM curvature value exactly 2 at maxCell (3,2) for every source
with src(0,0)=0, src(3,2)=2), `F12_CM_defect` (J(F_b u) − F_b(J u) = b•(J(Mu) − M(Ju))),
`F12_curvature_fixed` (value 2b at the fixed cell).

**§5 the complete hypothesis (typed) and the landing:**
```lean
def orbitClassSet (W : GSTFold A B) (z : A) : Set B :=
  Set.range fun n : ℕ => W.cycleClass (nativeOrbit W z n)

structure GSTHypothesisData (A) [AddCommGroup A] [Module ℚ A]
    (B) [AddCommGroup B] [Module ℚ B] where
  fold : GSTFold A B
  hodgeFiber : Submodule ℚ B
  seed : A

def GSTHypothesisComplete (D : GSTHypothesisData A B) : Prop :=
  D.hodgeFiber ≤ Submodule.span ℚ (orbitClassSet D.fold D.seed)

theorem gst_hypothesis_landing (D : GSTHypothesisData A B) (h : GSTHypothesisComplete D) :
    ∀ β : B, β ∈ D.hodgeFiber → ∃ z : A, D.fold.cycleClass z = β
```
(the landing is trivial linear algebra once the spanning law holds —
`span_orbitClasses_le_range`; **the spanning law is the hypothesis's one falsifiable
content**, the same line the FS lock `fslock_round49` of `GSTLawStackRound49.lean`
isolates; it is NOT assumed or proved here). Capstones §6:
`the_complete_GST_hypothesis_law_package`, `the_twelve_cell_fold_law_package`.

---

## SECTION 4 — `HodgeConjecture.lean`'s ROLE (compressed)

It is the corpus's **original public top-level landing face / master root** ("the
public top-level landing face for the Hodge development"), predating the X campaign.
Its content:

* **The target**: `ClassicalHodgeTarget V H : Prop := BigradedBettiHodgeStatement V H`
  — definitionally the Stage-2G statement; `classicalHodgeTarget_iff_explicit_witness`
  gives the elementwise cycle-witness form. Via
  `everyHodgeClassIsRationalAlgebraic_iff_stage2G` (Section 1.2) this is EXACTLY
  `EveryHodgeClassIsRationalAlgebraic` — same target, different file/generation.
* **A museum of conditional landing routes** (all inputs, none discharged):
  `classicalHodgeTarget_of_compact_realization` (Stage-2G obligation), integrated
  CM/Gale/Kuga-Satake programs, CupGysin GST geometry, geometric determinant
  generation, triangular period geometry, **the Krylov-Hankel one-correspondence
  route `classicalHodgeTarget_of_universal_Krylov_Hankel_geometry`** (the direct
  ancestor of X's determinant version), projective-degree Krylov, corrected zeta
  geometry, weightwise CM complex structure (rank ≤ 2), actual-correspondence
  irreducibility, charged geometric frames, universe-indexed realizations,
  basis-cycle bridges (`classicalHodgeTarget_iff_basis_cycle_bridges`), the
  channel-finale/quotient obligations, the full limitless crown, and the
  geometry-first brute-force conserved-spine + projective-two-generator route
  (`classicalHodgeTarget_of_conserved_spine_and_projective_two_generators`).
* **Semantic firewalls**: `not_classicalHodgeTarget_of_zero_cycleClass` and
  `geometric_spine_laws_alone_cannot_establish_classicalHodgeTarget` (a zero-cycle-class
  model admits every spine field while the target fails — explicitly rejecting
  "spine laws ⇒ Hodge").
* **Rounds 52–60 curvature-memory tower** arranged as public theorems (jet/tower
  squares, infinite tower square law, flat criterion, carrier-convolution
  associativity, cascade annihilation, morphism transport, functoriality) and
  `hodge_conjecture_master_assembly` (the campaign's assembled conjunction under the
  geometry-first inputs F G D R).
* **Relation to the Clay file**: the Clay file is the exact elementwise/finite-sum
  normal-form layer; `HodgeConjecture.lean` is the older campaign root with
  `ClassicalHodgeTarget` ≡ `BigradedBettiHodgeStatement` ≡ (by the Clay file's
  iff-chain) `EveryHodgeClassIsRationalAlgebraic`. The X spine
  (`GSTUniversalHodgeClosureLaw.lean`) does NOT import it; the two are parallel
  generations targeting the same Stage-2G statement.

## SECTION 5 — THE X-UNIVERSALITY GAP MAP (compressed)

X at an arbitrary `(V, H)` = `∀ p, ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
C.IsKrylovCyclic`. Per-weight obligations, split by nature:

**Constructive data obligations (explicit witnesses):**
1. `C.word : List (ℚ × RealizedFiniteClosedCorrespondence V H p)` — each letter needs
   (a) `geometry : FiniteClosedCorrespondence V` (genuine finite closed
   correspondence; graphs of endomorphisms are certified letters via `graphRealized`,
   which needs a `GeometricCycleClassSpine V H` + pushforward naturality), and (b) a
   `cohomologyOperator` with `realizes_on_points` — an independently proved
   cohomological realization on point-cycle generators.
2. `C.seedCycle : codimensionCycles V.X p` — a genuine native codimension-p algebraic
   cycle.

**Prop obligations:**
3. `word_hodge` — the word's cohomological action preserves the genuine rational
   Hodge fiber (Hodge compatibility, provable from geometry, cf. `HodgeCompatible`).
4. `seed_hodge` — the seed's class is of (p,p) type.
5. `IsKrylovCyclic` — `span ℚ (range hodgeOrbit) = ⊤`: the single word's orbit of the
   single seed spans the WHOLE rational (p,p) fiber. **This is the hard core.**

**Per-weight cost (from the landing file):** dead weights (subsingleton fiber) FREE
(empty word, zero seed); monogenic weights FREE (empty word, generator seed); live
rank ≥ 2 — the genuine battle (no-free-lunch: cyclicity there forces a nonzero
algebraic Hodge class, i.e. real algebraicity content — the Hodge-conjecture core
itself). Practical route to 5 at rank ≥ 2: the determinant version — supply
`Stage2GHodgeFiniteness` + `UniversalGSTKrylovHankelNondegeneracy` (nonzero
Krylov/Hankel moment determinant), which yields the Clay conclusion directly AND
the certificate existence.

**What the four route-families cover vs the gap:** Route 1 = the constructed
`NativeGSTWorld` family (finite point worlds + twelve-point fold world) —
weights ≥ 1 dead, weight 0 spanned by cyclic indicator classes; Route 2 = any world
but its gates ARE X at weights 0/1 (plus the stash bigrading for p ≥ 2) — a dispatch,
not a discharge of the hard content; Route 3 = the assembled one-line datum on the
honest 2-sphere analytification; Route 4 = M disjoint P¹'s with the frozen plug-in
gates. **The gap: arbitrary smooth projective worlds of dimension ≥ 2 with live
Hodge weights of rank ≥ 2** (surfaces, abelian varieties, …): there one must
construct genuine correspondence words + seeds with cyclic orbits (or prove the
universal Hankel nondegeneracy) at EVERY weight. Additional standing gaps recorded in
the corpus: (a) the bridge `gst_FS_of_native_law` is native ⇒ typed ONLY — the
twelve-cell spanning world (rank-12, determinant −1149656584000 ≠ 0) does NOT
discharge X at any concrete `(V, H)`; realizing it as a `RealizedCorrespondenceWord`
on a concrete world is the open geometric instantiation task; (b) `H` itself is a
supplied abstract datum (noncanonical `cycleClass` permitted) — canonical-data
instantiation is an explicit formalization obligation. When X is finally universal
(∀ V H), `clay_closed_of_gst` fires through conjunct (1) of
`the_universal_gst_hodge_closure_law`: BOTH
`EveryHodgeClassIsRationalAlgebraic` and `EveryHodgeClassIsFiniteRationalCombination`
at every world.
