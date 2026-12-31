# W6-2 — Original-X geometry audit (Wave 6, audit 2)

Question: in the spine's types, is `V` the original smooth projective complex variety with genuine algebraic cycles and genuine rational cohomology, or a model/finite world standing in for it?

Answer: `V` is the genuine Mathlib scheme — not a model world — and its cycle groups and the cohomology *carrier* are Mathlib constructions. But the analytic topology, the Hodge bigrading, the cycle-class map and the five spine laws are **fields of the supplied record** `inp : ClassicalG0Inputs`, and the spine laws are satisfied by the zero cycle-class map (repo theorem `zeroCycleClassSpine`). The model worlds are terms of the *same* type `SmoothProjectiveComplexScheme` as `V`; the spine types do not separate "original X" from a model world.

Target under audit: `GSTHypothesis (canonicalGenuineFamilyOf inp)`, i.e.
```lean
-- GSTHodgeProofSpine.lean:13-16
abbrev HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V
def GSTHypothesis (data : HodgeDataFamily) : Prop :=
  ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)
-- GSTHodgeSingleHypothesisOrbitCore.lean:29-34
def NativeGSTSingleFoldOrbitLaw (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
```

## 1. The spine types: (a) Mathlib-built, (b) supplied record, (c) finite combinatorial

| Object | file:line | Class |
|---|---|---|
| `SmoothProjectiveComplexScheme` | GSTProjectiveOverC.lean:75-79 | (a) |
| `AnalytificationData` | GSTGeometricRealizationStage2F.lean:60-63 | (b) record; constructed inhabitant exists (§2) |
| `rationalSingularChains/Cochains`, `rationalSingularCohomologyObj`, `RationalSingularCohomology` | GSTGeometricRealizationStage2F.lean:71-99 | (a) — Mathlib homology of the dual cochain complex of a **supplied** space |
| `codimensionCycles` | GSTGeometricRealizationStage2D.lean:42-46 | (a) |
| `CodimensionPoint`, `codimensionPointCycle` | GSTNativeCodimensionCyclePresentation.lean:33-34, 37-41 | (a) |
| `HodgeBigrading`, `rationalHodgeSubspace` | GSTGeometricRealizationStage2G.lean:77-85, 103-109 | (b) |
| `HodgeBigradedBettiData` | GSTGeometricRealizationStage2G.lean:126-137 | (b) |
| `GeometricCycleClassSpine` (+5 laws) | GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92 | (b) |
| `GeometricPushforwardNaturality` | GSTClassicalHodgePrimitivePushforwardNaturality.lean:47-58 | (b) (cycle side (a), cohomology operator supplied) |
| `GradedCycleClassOperatorPair` | GSTClassicalHodgeCrossWeightNativePropagation.lean:46-58 | (b) (cycle operator pinned to a (a) construction by `principalCutPair_native`) |

No spine type is (c). The (c) worlds live outside the spine: `TwelveCell := Fin 4 × Fin 3`, `WaveSignal12 := TwelveCell → ℚ` (GSTHypothesisComplete.lean:503, 537), `GSTHypothesisData A B` with `fold : GSTFold A B`, `hodgeFiber : Submodule ℚ B`, `seed : A` (:715-719) — no scheme, no cohomology, no `HodgeBigradedBettiData`.

**Defining Lean.**

```lean
-- GSTProjectiveOverC.lean:37, 49-50, 65-70, 75-79
abbrev complexBase : Scheme := Spec (.of ℂ)
noncomputable abbrev projectiveSpace (n : Nat) : Scheme := Proj (ProjectiveGrading n)
structure ProjectiveOverC (X : Scheme) (structureMap : X ⟶ complexBase) where
  n : Nat
  immersion : X ⟶ projectiveSpace n
  closedImmersion : IsClosedImmersion immersion
  over_base : immersion ≫ projectiveSpaceToBase n = structureMap
structure SmoothProjectiveComplexScheme where
  X : Scheme
  structureMap : X ⟶ complexBase
  smooth : Smooth structureMap
  projective : ProjectiveOverC X structureMap
```
`Scheme`, `Smooth` (Mathlib `class Smooth (f : X ⟶ Y) : Prop`, Morphisms/Smooth.lean:62), `IsClosedImmersion` (Morphisms/ClosedImmersion.lean:45), `Spec`, `Proj`, `MvPolynomial.homogeneousSubmodule` are all Mathlib. `ProjectiveOverC` is a repo-made witness: the pinned Mathlib has no `IsProjective` morphism class (grep of `Mathlib/AlgebraicGeometry/`: none). The type has no irreducibility, connectedness, or nonemptiness field (repo's own note: GSTOffWorldWeightZero.lean:78-82).

```lean
-- GSTGeometricRealizationStage2F.lean:51-53, 60-63
abbrev ComplexPoint (V : SmoothProjectiveComplexScheme) :=
  { f : complexBase ⟶ V.X // f ≫ V.structureMap = 𝟙 complexBase }
structure AnalytificationData (V : SmoothProjectiveComplexScheme) where
  space : TopCat
  pointsEquiv : ComplexPoint V ≃ space
```

```lean
-- GSTGeometricRealizationStage2D.lean:42-46
noncomputable def codimensionCycles (X : Scheme.{u}) (p : Nat) :
    Submodule ℚ (AlgebraicCycle X ℚ) where
  carrier := {Z | Z.support ⊆ {x : X | Order.coheight x = p}}
-- GSTNativeCodimensionCyclePresentation.lean:33-34, 37-39, 41
abbrev CodimensionPoint (X : Scheme.{u}) (p : Nat) := {x : X // Order.coheight x = p}
noncomputable def codimensionPointCycle (X : Scheme.{u}) (p : Nat)
    (x : CodimensionPoint X p) : codimensionCycles X p := by
  classical
  refine ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℚ), ?_⟩
```

```lean
-- GSTGeometricRealizationStage2G.lean:77-85, 103-109, 126-137
structure HodgeBigrading (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] (n : Nat) where
  component : Fin (n + 1) → Submodule ℂ (Complexification VQ)
  independent : iSupIndep component
  spans : (⨆ a, component a) = ⊤
noncomputable def rationalHodgeSubspace {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {p : Nat} (D : HodgeBigrading VQ (2 * p)) : Submodule ℚ VQ :=
  ((D.ppComponent).restrictScalars ℚ).comap (complexificationMapQ VQ)
structure HodgeBigradedBettiData (V : SmoothProjectiveComplexScheme) where
  analytification : AnalytificationData V
  hodgeBigrading : ∀ p : Nat, HodgeBigrading (RationalSingularCohomology analytification (2 * p)) (2 * p)
  cycleClass : ∀ p : Nat, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2 * p)
```
(`Complexification VQ := TensorProduct ℚ ℂ VQ`, `complexificationMapQ VQ x = (1 : ℂ) ⊗ₜ[ℚ] x`, :54-70.) A `HodgeBigrading` is *any* internal direct-sum decomposition of the complexification indexed by `Fin (n+1)`; no conjugation symmetry, no reality, no link to the scheme (the file says so, :30-36).

```lean
-- GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92
structure GeometricCycleClassSpine (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) where
  algebraic_is_hodge :
    ∀ p : Nat, ∀ Z : codimensionCycles V.X p,
      H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  pushforward_naturality :
    ∀ p : Nat, ∀ f : V.X ⟶ V.X, GeometricPushforwardNaturality V H p f
  principalCutPair : ∀ p : Nat, GradedCycleClassOperatorPair V H p (p + 1)
  principalCutPair_native : ∀ p : Nat, (principalCutPair p).cycleOperator = successorNativeOperator V p
  principalCut_hodge :
    ∀ p : Nat, ∀ alpha : RationalSingularCohomology H.analytification (2 * p),
      alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      (principalCutPair p).cohomologyOperator alpha ∈ rationalHodgeSubspace (H.hodgeBigrading (p + 1))
```
The two auxiliary laws supply a cohomology operator and only ask a square to commute:
```lean
-- GSTClassicalHodgePrimitivePushforwardNaturality.lean:47-58
structure GeometricPushforwardNaturality (V) (H) (p : Nat) (f : V.X ⟶ V.X) where
  cohomologyPushforward :
    RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p)
  naturality : ∀ Z : codimensionCycles V.X p,
      H.cycleClass p (smoothProjectiveNativePushforward V f p Z) = cohomologyPushforward (H.cycleClass p Z)
-- GSTClassicalHodgeCrossWeightNativePropagation.lean:46-58
structure GradedCycleClassOperatorPair (V) (H) (p q : Nat) where
  cycleOperator : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X q
  cohomologyOperator :
    RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * q)
  cycleClass_natural : ∀ Z : codimensionCycles V.X p,
      H.cycleClass q (cycleOperator Z) = cohomologyOperator (H.cycleClass p Z)
```
Cycle-side constructions are (a): `smoothProjectiveNativePushforward` (GSTClassicalHodgeProjectivePointTransport.lean:188-194), `successorNativeOperator` (GSTClassicalHodgePrincipalCutSuccessorOperator.lean:177-184; built from the closed subscheme `pointClosureScheme V x = (pointClosureIdeal V x).subscheme`, GSTClassicalHodgePointClosurePrincipalCut.lean:50-52, and the coordinate-hyperplane cut `relativeCutSet`). No law says `cohomologyOperator` is cup product with a hyperplane class.

## 2. Where ℂ and the analytic space enter

- ℂ enters only algebraically: `Spec (.of ℂ)` and `Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ)` (above). `ComplexPoint V` is the set of scheme morphisms `Spec ℂ → V.X` over the identity (Stage2F:51-53).
- The analytic space is the record `AnalytificationData` (`space : TopCat` + `pointsEquiv`). It is not `Scheme.topologicalSpace` (that is the Zariski space, used only for `CompactSpace V.X`), and not a Mathlib `AnalyticSpace` (the pinned Mathlib has no such class/structure; the repo imports none).
- The type pins the point set only. The topology is free: `degenerateAnalytification` uses `TopCat.discrete.obj (ComplexPoint V)` (GSTDegenerateFamilyRefutation.lean:106-109).
- Constructed inhabitant (G0-A): `honestTopology G V := TopologicalSpace.induced (coneImage G V) inferInstance` (GSTG0GateDischargeGAGA.lean:278-281), with `projectiveConeSpace n := Quotient (projectiveConeSetoid n)` carrying `TopologicalSpace.coinduced Quotient.mk _` from the subspace topology on `{x : Fin (n+1) → ℂ // x ≠ 0}` (:187-204); assembled at :312-316; unconditional at `GSTProjectivePointsGate.g0A_analytification_unconditional` (GSTProjectivePointsGate.lean:1940-1943) via the constructed gate `theProjectivePointsGate` (:1916).
- In the canonical family the analytification is the field `inp.analytification` (GSTCanonicalGenuineFamily.lean:211), and `canonicalGenuineFamilyOf_analytification ... := rfl` (:303-306).

Cohomology is Mathlib's, of the supplied space:
```lean
-- GSTGeometricRealizationStage2F.lean:71-75, 79-84, 89-93, 96-99
noncomputable def rationalSingularChains {V} (A : AnalytificationData V) : ChainComplex (ModuleCat ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient).obj A.space
noncomputable def rationalSingularCochains {V} (A : AnalytificationData V) : CochainComplex (ModuleCat ℚ) ℕ :=
  (rationalSingularChains A).linearYonedaObj ℚ rationalCoefficient
noncomputable def rationalSingularCohomologyObj {V} (A : AnalytificationData V) (n : Nat) : ModuleCat ℚ :=
  (rationalSingularCochains A).homology n
abbrev RationalSingularCohomology {V} (A : AnalytificationData V) (n : Nat) : Type :=
  rationalSingularCohomologyObj A n
```
Mathlib: `singularChainComplexFunctor : C ⥤ TopCat.{w} ⥤ ChainComplex C ℕ` (SingularHomology/Basic.lean:36-38); `ChainComplex.linearYonedaObj X A Y := ((((linearYoneda A C).obj Y).rightOp.mapHomologicalComplex _).obj X).unop` — "in degree `i` consists of the module of morphisms `X.X i ⟶ Y`" (CategoryTheory/Abelian/Ext.lean:55-61). So `RationalSingularCohomology A n = Hⁿ(Hom_ℚ(C_•(A.space; ℚ), ℚ))`: genuine singular cohomology of `A.space` — genuine cohomology of X(ℂ) **only if** the supplied `A` carries the classical topology.

## 3. Cycles

- `AlgebraicCycle X R` is Mathlib's `abbrev ... := Function.locallyFinsupp X R` (AlgebraicCycle/Basic.lean:44-45), functions on the scheme's points with locally finite support. `codimensionCycles X p` is a `Submodule ℚ (AlgebraicCycle X ℚ)`, not a supplied module.
- For `V`, `CompactSpace V.X` is Zariski quasi-compactness pulled back from `Proj` (GSTCompactNativeCyclePresentation.lean:115-130), so locally-finite = finite support, and `codimensionCycles V.X p` is the free ℚ-space on `CodimensionPoint V.X p`: `presentationOfNativeCycleLinear X p : codimensionCycles X p →ₗ[ℚ] FiniteCodimensionPresentation X p` (GSTClassicalHodgePointKernelOperatorLift.lean:76-79) is left-inverse to `realizePresentationLinear` (:60-64; `presentation_realizeFiniteCodimensionPresentation` :101). `FiniteCodimensionPresentation X p := CodimensionPoint X p →₀ ℚ` (GSTNativeCodimensionCyclePresentation.lean:51-52).
- `codimensionPointCycle X p x` is the unit cycle `Function.locallyFinsuppWithin.single x.1 1` supported at the coheight-`p` point `x` — the prime cycle of the irreducible closed subset `closure {x}` (genuine, (a)). The identification "coheight-p points ↔ codimension-p irreducible subvarieties" is a property of the point poset; the repo uses coheight, not a Mathlib codimension API.
- No cycle in the spine is a "supplied module"; the supplied part is only the *class map*.

```lean
-- GSTClassicalHodgeAtomicSpan.lean:48-51, 129-136
def pointCycleClassSpan (p : Nat) (cl : codimensionCycles X p →ₗ[ℚ] Coh) : Submodule ℚ Coh :=
  Submodule.span ℚ (pointCycleClassSet p cl)
theorem smoothProjective_cycleClass_range_eq_atomic_span
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat) :
    LinearMap.range (H.cycleClass p) = pointCycleClassSpan p (H.cycleClass p) := by
  letI : CompactSpace V.X := smoothProjectiveCompactSpace V
  exact cycleClass_range_eq_pointCycleClassSpan p (H.cycleClass p)
```
What it proves: for **any** supplied `cl`, its range is the span of the classes of the unit point cycles — a normal-form statement (every native cycle is a finite rational combination of point cycles). It says nothing about which classes are Hodge and nothing about surjectivity onto Hodge classes.

```lean
-- GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:164-177
noncomputable def AlgebraicHodgeSubspace (V) (H) (p : Nat) : Submodule ℚ (ClassicalHodgeFiber V H p) :=
  (pointCycleClassSpan p (H.cycleClass p)).comap (rationalHodgeSubspace (H.hodgeBigrading p)).subtype
@[simp] theorem mem_AlgebraicHodgeSubspace_iff (alpha : ClassicalHodgeFiber V H p) :
    alpha ∈ AlgebraicHodgeSubspace V H p ↔ alpha.1 ∈ pointCycleClassSpan p (H.cycleClass p) := Iff.rfl
```
What it proves: nothing beyond the definition (`Iff.rfl`). "Algebraic Hodge class" = a Hodge class lying in the span of the supplied point-cycle classes. For `cycleClass = 0` that span is `span ℚ {0} = ⊥` (GLM-PROPOSED: one-line `Submodule.span_eq_bot` consequence), so no nonzero Hodge class is "algebraic" in that datum.

## 4. The model-world refutation

```lean
-- GSTOffWorldWeightZero.lean:340-351 (verbatim duplicate GSTCorpusCorrections.lean:306-315)
theorem modelWorldFamily_not_GSTHypothesis_of_nonempty_offWorld (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n) (h₅ : V ≠ quadricWorld m)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ GSTHypothesis (modelWorldFamily M ω n κ m Q) := by
  intro h
  exact modelWorld_offWorldWeightZero_row_refuted M ω n κ m Q V
    h₁ h₂ h₃ h₄ h₅ hne (h V 0)
```
Mechanism (:254-262): any datum with `cycleClass 0 = 0` on a nonempty carrier admits no cyclic weight-0 certificate, because the weight-0 fiber is all of `H⁰` (`mem_weight_zero_fiber`, GSTWeightZeroGateDischarge.lean:90-95) and `H⁰` carries the nonzero class `arbitraryFundamentalClass V A` (GSTG0CArbitraryWorld.lean:201-203, 219-221).

Which spine types the model world inhabits — all of them, with the same types as the "original" objects:
- `finitePointWorld (N) : SmoothProjectiveComplexScheme := ⟨Spec (CommRingCat.of (Fin N → ℂ)), …, ⟨1, …⟩⟩` (GSTFinitePointWorldCarrier.lean:79-80, 735-739); `finiteLineWorld M` (GSTFiniteLineOverBase.lean:331-334); `twelvePointWorld` (GSTTwelvePointWorldCarrier.lean:663-665); `projectiveWorld n` (GSTProjectiveHodgeBigrading.lean:299-301); `quadricWorld m` (GSTQuadricWorld.lean:121-123).
- The `(M+1)`-point world: every point has `Order.coheight = 0` (GSTFinitePointWorldCarrier.lean:753-754), `H⁰ ≃ₗ[ℚ] (Fin N → ℚ)` (`finitePointCohomologyIso`, GSTFinitePointCohomology.lean:477-480), and `H^{2p}` is a subsingleton for `p > 0` (`finitePointCohomology_subsingleton`, :607). So its positive-weight Hodge fibers are dead and the law there is weight 0 only.
- `finitePointHodgeData N : HodgeBigradedBettiData (finitePointWorld N)` (GSTFinitePointHodgeData.lean:405-417): discrete analytification, `zeroBigrading`/`deadBigrading`, `zeroCycleClass`/`deadCycleClass`.
- `modelWorldFamily M ω n κ m Q : HodgeDataFamily` (GSTModelWorldClosure.lean:276-295): a `dite` dispatch on the five worlds; every other `V` gets `offWorldDatum V` (:187-192) = honest analytification + `stashBigrading` + `fun _ => 0`.

```lean
-- GSTPositiveDimensionalLiveCoreKit.lean:212-220
/-- THE DEAD-WEIGHT ENGINE.  For any degree `n`, the `(⊤, ⊥, …, ⊥)`
bigrading: slot 0 absorbs the whole complexification, all other slots are
zero.  Legal for EVERY `n`, with NO condition on the underlying rational
group. -/
def stashBigrading (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] (n : ℕ) : HodgeBigrading VQ n where
  component := stashComponents VQ n
  independent := stashComponents_indep n
  spans := stashComponents_spans n
```
`stashBigrading_ppComponent_eq_bot (p) (hp : 0 < p) : (stashBigrading VQ (2 * p)).ppComponent = ⊥` (:225-227): a legal `HodgeBigrading` with empty `(p,p)` part at every positive weight. The type `HodgeBigrading` therefore does not encode "the Hodge decomposition of X".

Implication for any route through model worlds:
- `HodgeDataFamily` is a function type. A GSTHypothesis proof for a family whose values are constructed on five worlds (`modelWorld_GSTHypothesis`, GSTModelWorldClosure.lean:473-519, needs `hQ` and `hoff0`) imposes nothing at an off-world; the off-world value must be built, and the stash+zero patch is refuted above. The five worlds do not enumerate `SmoothProjectiveComplexScheme` (no such lemma exists in the repo; the dispatch tests `V = world` by classical `dite`).
- `GSTHypothesisSpanningProof` proves `Submodule.span ℚ (Set.range worldOrbit) = ⊤` in `WaveSignal12 = Fin 4 × Fin 3 → ℚ` (:463-464) and `the_world_landing : ∀ β : WaveSignal12, β ∈ ⊤ → ∃ z : WaveSignal12, worldFold.cycleClass z = β` (:497-500) — `worldData : GSTHypothesisData WaveSignal12 WaveSignal12` (:475-478). It is not a statement about any `HodgeBigradedBettiData V`.
- `GSTQuadricFinalAssembly.quadric_world_hodge_closure_of_gates` (:201-) is a statement at `quadricWorld m` under gates `G0 G2 G3 α β hαβ G5 Z hZne W W_hodge hconj`.
- A patched family (e.g. `modelWorldFamilyAugmented`, GSTOffWorldWeightZero.lean:531) is still one term of `HodgeDataFamily`; its off-world rows are hypotheses (`modelWorldAugmented_GSTHypothesis`, :588, with a connectedness gate on every off-world).

## 5. Verdict — supplied record vs. construction, for `canonicalGenuineFamilyOf inp`

`canonicalGenuineFamilyOf inp := fun V => canonicalGenuineHodgeDataOf inp.analytification inp.hodgeBigrading inp.cycleClass V` (GSTCanonicalGenuineFamily.lean:162-173, 296-299); `ClassicalG0Inputs` (:189-284) has four fields.

| Geometric object | How it enters the canonical family | file:line |
|---|---|---|
| Scheme `X`, smoothness, projective embedding | Mathlib construction; `X = V.X` | GSTProjectiveOverC.lean:37-79 |
| Algebraic cycles of codimension `p` | Mathlib `AlgebraicCycle` submodule, free on coheight-`p` points | GSTGeometricRealizationStage2D.lean:42-46 |
| Analytic topology on `X(ℂ)` | **field** `inp.analytification`; a construction exists but is not forced | field :211; construction GSTProjectivePointsGate.lean:1940-1943 |
| Rational cohomology `H^{2p}(X(ℂ), ℚ)` | Mathlib singular cohomology of the *field's* space | GSTGeometricRealizationStage2F.lean:71-99 |
| Hodge bigrading / rational `(p,p)` classes | **field** `inp.hodgeBigrading`; type admits `stashBigrading` | field :230-231; GSTPositiveDimensionalLiveCoreKit.lean:216-220 |
| Cycle-class map | **field** `inp.cycleClass`; type admits `fun _ _ => 0` | field :252-254 |
| Spine laws (5) | **field** `inp.spine`; satisfied by the zero class map | field :282-284; GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181 |

Consequence for "for each original smooth projective complex X and p":
- The quantifier `∀ V : SmoothProjectiveComplexScheme` does range over the original schemes, and `p` over all `Nat`; nothing restricts `V` to a finite world.
- But the statement proved at each `V` is about `rationalHodgeSubspace (inp.hodgeBigrading V p)` and `LinearMap.range (inp.cycleClass V p)`. These are the Hodge classes and cycle classes *of X* only for the input whose `hodgeBigrading` is X's Hodge decomposition and whose `cycleClass` is X's fundamental-class map. The repo itself grades G0-B, G0-C, G0-D "classical-unimplemented" at arbitrary `V` (GSTCanonicalGenuineFamily.lean:64-94) and builds spine laws at arbitrary `V` only from further named gates (`ArbitraryGysinData`, `ArbitraryLefschetzData`, `ArbitraryAlgebraicIsHodge`, GSTG0DArbitraryWorld.lean:157, 203, 254).
- The spine laws do not select that input. Exact gap: `ClassicalG0Inputs` has an inhabitant with zero cycle-class map whose canonical family fails `GSTHypothesis` at every nonempty world (§6). Hence `GSTHypothesis (canonicalGenuineFamilyOf inp)` is not a theorem for arbitrary `inp`; any proof must either exhibit the genuine `inp` or carry hypotheses that exclude the zero-class record — and the spine field does not do so.

## 6. `zeroCycleClassSpine`: location and statement

Verified: `zeroCycleClassSpine` is defined exactly once in the repo, at `GSTClassicalHodgeGeometricCycleClassSpine.lean:162`; `GSTUniversalGenuineClosure.lean` contains no such definition (its only "Spine" occurrences are references to `GSTHodgeProofSpine`, :18-22, :366-406). W6-1's own text (W6-1-hidden-hypotheses.md:309) cites the correct file; the file attribution in the task brief is wrong, the claim is right.

```lean
-- GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181
noncomputable def zeroCycleClassSpine
    (H : HodgeBigradedBettiData V) :
    GeometricCycleClassSpine V
      (GSTClassicalHodgeStage2GSemanticRigidity.zeroCycleClassData H) where
  algebraic_is_hodge := by
    intro p Z
    exact Submodule.zero_mem _
  pushforward_naturality := fun p f => {
    cohomologyPushforward := 0
    naturality := by intro Z; rfl }
  principalCutPair := fun p => {
    cycleOperator := successorNativeOperator V p
    cohomologyOperator := 0
    cycleClass_natural := by intro Z; rfl }
  principalCutPair_native := by intro p; rfl
  principalCut_hodge := by
    intro p alpha halpha
    exact Submodule.zero_mem _
```
with `zeroCycleClassData H := { analytification := H.analytification, hodgeBigrading := H.hodgeBigrading, cycleClass := fun _ => 0 }` (GSTClassicalHodgeStage2GSemanticRigidity.lean:42-46) and the companion `spine_laws_do_not_force_hodge` (:186-198 of the spine file; `not_bigradedBettiHodge_zeroCycleClass`, Rigidity :73-84).

GLM-PROPOSED (unchecked) — `/home/z/projects/draft-2ed48a66-2742-4262-bbd1-6487cd30f1da/glm/lean/GLMW6-2.lean`:
```lean
noncomputable def glmZeroInputs : ClassicalG0Inputs where
  analytification := glmAnalytification            -- g0A_analytification_unconditional
  hodgeBigrading := glmHodgeBigrading              -- stashBigrading at every degree
  cycleClass := fun _ _ => 0
  spine := fun V => zeroCycleClassSpine (glmDatum V)
theorem glmZeroInputs_zeroCycleClassData (V : SmoothProjectiveComplexScheme) :
    zeroCycleClassData (canonicalGenuineFamilyOf glmZeroInputs V) =
      canonicalGenuineFamilyOf glmZeroInputs V := rfl
theorem glmZeroInputs_not_GSTHypothesis (V) (hne : Nonempty ↥(glmAnalytification V).space) :
    ¬ GSTHypothesis (canonicalGenuineFamilyOf glmZeroInputs) :=
  not_GSTHypothesis_of_zeroCycleClass_at_live_world _ V (glmZeroInputs_zeroCycleClassData V) 0
    (arbitraryFundamentalClass V (glmAnalytification V))
    (mem_weight_zero_fiber V _ (arbitraryFundamentalClass V (glmAnalytification V)))
    (arbitraryFundamentalClass_ne_zero V (glmAnalytification V) hne)
theorem glm_not_forall_inputs :
    ¬ ∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp)
```
Uncompiled. The two load-bearing steps are the `rfl` of `glmZeroInputs_zeroCycleClassData` (structure eta + projection of the literal `0`; the corpus' `zeroCycleClassData_degenerateFamily … := rfl`, GSTDegenerateFamilyRefutation.lean:132-134, is the precedent) and the definitional unfolding `glmAnalytification V ≡ g0A_analytification_unconditional V` in the types of `arbitraryFundamentalClass` and `mem_weight_zero_fiber` (the precedent is `offWorldDatum_not_orbitLaw`, GSTOffWorldWeightZero.lean:280-288).
