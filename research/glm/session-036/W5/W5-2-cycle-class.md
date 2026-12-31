# W5-2 — The genuine cycle class (G0-C): fundamental class, or free linear map?

Branch `glm53/universal-gst-word`, head `d3b23085`. Paths relative to `repos/HC-PROOF/`. Mathlib = `/tmp/mathlib-src/mathlib4-4.33.0-rc2`. No Lean was run; every line reference was read from the tree.

## 0. Verdict

**A free linear map, constrained only by the five spine laws — and the laws pin down kernel and range inclusions, never a single value of `cl`.**

* `ClassicalG0Inputs.cycleClass : ∀ V p, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology (analytification V) (2 * p)` (`GSTCanonicalGenuineFamily.lean:252-254`) is a bare field. Nothing in its type, and nothing in the five laws of the `spine` field (`:282-284`), refers to a construction from cycles.
* The five laws hold of `cl` iff (§2.1): every class of `cl p` is Hodge (law 1); `ker (cl p)` is stable under every endomorphic pushforward (law 2); `ker (cl p)` is stable under the principal-cut successor (laws 3+4). Law 5 constrains only the existentially quantified cohomological operator and adds nothing about `cl`. The repo proves the two kernel equivalences itself (`GSTClassicalHodgeGeometricSpineKernelReduction.lean:152-155`, `:216-220`).
* **No.** The laws do not force `range cl ≠ ⊥` at any weight, positive or zero: `zeroCycleClassSpine` (`GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181`) proves all five laws for the zero map. The module says so (`:152-158`): "zero still satisfies every field".
* Every place that narrows `cl` beyond the spine is a named hypothesis (a `structure` of fields), never a construction: `AmbientLinearSubspaceClassData` (`GSTG0DebtPn.lean:201-215`, ℙⁿ) and `ArbitraryFundamentalClassData` (`GSTG0CArbitraryWorld.lean:396-414`, arbitrary `V`). The only genuinely constructed class map is the weight-0 augmentation (`arbitraryCycleClassZero`, `GSTG0CArbitraryWorld.lean:144-148`), and the repo records that it is the genuine map exactly at connected carriers (`:328-333`).
* Consequence for the target (§4, §5): the type `ClassicalG0Inputs` carries a degenerate record (honest analytification, stash bigrading, zero class map, zero spine) at which `GSTHypothesis (canonicalGenuineFamilyOf inp)` is false. The target is therefore a statement about one specific record whose `cycleClass` is the fundamental-class map, and "is the fundamental-class map" is not expressed by any field of the record.

## 1. Exact definitions

**`codimensionCycles`** — `GSTGeometricRealizationStage2D.lean:42-59`:
```lean
noncomputable def codimensionCycles
    (X : Scheme.{u}) (p : Nat) :
    Submodule ℚ (AlgebraicCycle X ℚ) where
  carrier :=
    {Z | Z.support ⊆ {x : X | Order.coheight x = p}}
  zero_mem' := by
    intro x hx
    exact (hx rfl).elim
  add_mem' := by
    intro Z W hZ hW
    exact (Function.support_add _ _).trans (Set.union_subset hZ hW)
  smul_mem' := by
    intro a Z hZ x hx
    apply hZ
    show Z x ≠ 0
    intro hzx
    apply hx
    simp [hzx]
```
(Mathlib's `AlgebraicCycle X R := Function.locallyFinsupp X R`, `Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean:44-45`.)

**`CodimensionPoint`, `codimensionPointCycle`** — `GSTNativeCodimensionCyclePresentation.lean:33-48`:
```lean
abbrev CodimensionPoint (X : Scheme.{u}) (p : Nat) :=
  {x : X // Order.coheight x = p}

noncomputable def codimensionPointCycle
    (X : Scheme.{u}) (p : Nat) (x : CodimensionPoint X p) :
    codimensionCycles X p := by
  classical
  refine ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℚ), ?_⟩
  intro y hy
  have hyx : y = x.1 := by
    by_contra hne
    apply hy
    simp [Function.locallyFinsuppWithin.single_apply, hne]
  subst y
  exact x.2
```

**Carriers of the laws.** `KernelStable` — `GSTClassicalHodgeNativeOperatorCohomologyRealization.lean:46-49`:
```lean
def KernelStable (A : Cycles V p →ₗ[ℚ] Cycles V p) : Prop :=
  ∀ Z : Cycles V p, H.cycleClass p Z = 0 → H.cycleClass p (A Z) = 0
```
`GradedKernelStable` — `GSTClassicalHodgeGradedNativeCohomologyRealization.lean:53-56`:
```lean
def GradedKernelStable (A : SourceCycles V p →ₗ[ℚ] TargetCycles V q) : Prop :=
  ∀ Z : SourceCycles V p, H.cycleClass p Z = 0 → H.cycleClass q (A Z) = 0
```
`GeometricPushforwardNaturality` — `GSTClassicalHodgePrimitivePushforwardNaturality.lean:47-58`:
```lean
structure GeometricPushforwardNaturality
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (f : V.X ⟶ V.X) where
  cohomologyPushforward :
    RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)
  naturality :
    ∀ Z : codimensionCycles V.X p,
      H.cycleClass p (smoothProjectiveNativePushforward V f p Z) =
        cohomologyPushforward (H.cycleClass p Z)
```
`GradedCycleClassOperatorPair` — `GSTClassicalHodgeCrossWeightNativePropagation.lean:46-58`:
```lean
structure GradedCycleClassOperatorPair
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p q : Nat) where
  cycleOperator : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X q
  cohomologyOperator :
    RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * q)
  cycleClass_natural :
    ∀ Z : codimensionCycles V.X p,
      H.cycleClass q (cycleOperator Z) = cohomologyOperator (H.cycleClass p Z)
```
Native sides (both constructed, not gated): `smoothProjectiveNativePushforward (V) (f : V.X ⟶ V.X) (p) : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p` (`GSTClassicalHodgeProjectivePointTransport.lean:188-193`); `successorNativeOperator (V) (p) : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X (p + 1)` (`GSTClassicalHodgePrincipalCutSuccessorOperator.lean:177-184`).

**`GeometricCycleClassSpine` and the five laws** — `GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92`:
```lean
structure GeometricCycleClassSpine
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) where
  /-- Algebraic cycles have Hodge type `(p,p)`. -/
  algebraic_is_hodge :
    ∀ p : Nat, ∀ Z : codimensionCycles V.X p,
      H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)

  /-- Proper/projective self-transport is compatible with cycle classes. -/
  pushforward_naturality :
    ∀ p : Nat, ∀ f : V.X ⟶ V.X,
      GeometricPushforwardNaturality V H p f

  /-- The genuine projective principal-cut successor has a graded
  cohomological realization with an exact cycle-class commuting square. -/
  principalCutPair :
    ∀ p : Nat,
      GradedCycleClassOperatorPair V H p (p + 1)

  /-- The native side of that graded pair is exactly the geometry-built
  principal-cut successor operator. -/
  principalCutPair_native :
    ∀ p : Nat,
      (principalCutPair p).cycleOperator =
        successorNativeOperator V p

  /-- Principal-cut/Lefschetz transport preserves the genuine Hodge sector. -/
  principalCut_hodge :
    ∀ p : Nat,
    ∀ alpha : RationalSingularCohomology H.analytification (2 * p),
      alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      (principalCutPair p).cohomologyOperator alpha ∈
        rationalHodgeSubspace (H.hodgeBigrading (p + 1))
```

| Law | In words | Classical property of the fundamental class | What it pins on `cl` |
|---|---|---|---|
| `algebraic_is_hodge` | for every weight `p` and every ℚ-linear codimension-`p` cycle `Z`, the class of `Z` lies in the rational `(p,p)` fibre of the bigrading | algebraic ⇒ Hodge: `cl(Z) ∈ H^{2p}(V) ∩ H^{p,p}` (Chern roots of the normal bundle are `(1,1)`; Kähler identities) | `range (cl p) ≤ rationalHodgeSubspace (hodgeBigrading p)` |
| `pushforward_naturality` | for every `p` and every scheme endomorphism `f : V.X ⟶ V.X` there is a linear operator `P` on `H^{2p}` with `cl(f_* Z) = P (cl Z)` for all `Z`; `P` is supplied, not fixed | functoriality: `cl(f_* Z) = f_* (cl Z)` for proper `f` (Gysin) — but the spine never identifies `P` with the cohomological `f_*` | `ker (cl p)` stable under `smoothProjectiveNativePushforward V f p`, for every `f` |
| `principalCutPair` | for every `p` there is a pair (cycle operator `A`, cohomology operator `L`, square `cl_{p+1}(A Z) = L (cl_p Z)`); both operators are supplied | existence of the cut pair: cup with the hyperplane class realises the cut on classes — but the spine never identifies `L` with cup-`ℓ` | part of the next row |
| `principalCutPair_native` | the cycle operator of law 3 is `successorNativeOperator V p` | the native side is the geometric cut, not a free operator | `ker (cl p)` stable under `successorNativeOperator V p` (graded) |
| `principalCut_hodge` | the supplied `L` of law 3 sends the weight-`p` Hodge fibre into the weight-`p+1` Hodge fibre | cup product with a `(1,1)` class preserves Hodge sectors | nothing about `cl` (§2.1, GLM-PROPOSED) |

## 2. Which linear maps `cl` satisfy all five laws

### 2.1 What the laws pin down

Repository theorems (owner, unconditional):
* Law 2 ⟺ kernel stability: `geometricPushforwardNaturality_nonempty_iff_kernelStable (p) (f : V.X ⟶ V.X) : Nonempty (GeometricPushforwardNaturality V H p f) ↔ KernelStable (H := H) (smoothProjectiveNativePushforward V f p)` (`GSTClassicalHodgeGeometricSpineKernelReduction.lean:152-155`). The cohomological operator is a *field* of a structure, hence existential; the only content is that `cl Z = 0` implies `cl (f_* Z) = 0`.
* Laws 3+4 ⟺ graded kernel stability: `principalCutPair_nonempty_iff_kernelStable (p) : (∃ T : GradedCycleClassOperatorPair V H p (p + 1), T.cycleOperator = successorNativeOperator V p) ↔ GradedKernelStable (H := H) (successorNativeOperator V p)` (`:216-220`).
* The repo's reduced spine `KernelReducedGeometricCycleClassSpine` (`:273-280`) stores exactly: law 1, kernel stability under all pushforwards, kernel stability under the successor, and Hodge-preservation for the *manufactured* operator `gradedAmbientOperator` (`PrincipalCutKernelRealization.hodge`, `:229-240`). That operator is `Classical.choose (LinearMap.exists_extend …)` (`GSTClassicalHodgeGradedNativeCohomologyRealization.lean:109-113`), an arbitrary extension, so the repo keeps law 5 as a field.

GLM-PROPOSED (`glm/lean/GLMW5-2.lean`, §A, Mathlib-only): for the existential form of law 3 that `GeometricCycleClassSpine` actually uses, law 5 is a theorem of law 1 at the next weight: compose any operator `P` of law 2/3 with a linear projection onto `range (cl p)`; the composite sends all of `H^{2p}` into `range (cl (p+1)) ≤ Hodge_{p+1}` (`exists_hodgePreserving_principalCutPair`). Hence

> the five laws hold for `cl` ⟺ `range (cl p) ≤ Hodge_p` for all `p`, `ker (cl p)` is `f_*`-stable for all `f`, and `ker (cl p)` is `succ_p`-stable for all `p` (`abstractSpineLaws_iff`).

Not pinned by any law: a nonzero value on any cycle (`cl([V]) = 1`, `cl(W) ≠ 0` for integral `W`); injectivity; surjectivity onto the Hodge fibre (that is the Hodge conjecture); multiplicativity or intersection product; pullback along non-endomorphisms; identification of `P` with the cohomological `f_*` or of `L` with cup-`ℓ`. The repo states the last point itself: the classical content of the Gysin gate is "kernel stability (the obstruction) plus the identification of the manufactured operator with the classical Gysin pushforward (which the spine interface does not see)" (`GSTG0DArbitraryWorld.lean:415-421`). Also: any `cl` is determined by its values on point cycles (`cycleClass_eq_of_pointCycle_agree`, `GSTG0CArbitraryWorld.lean:347-366`), so the construction debt of G0-C is exactly the letters `W ↦ cl(W)` on irreducible subvarieties.

### 2.2 Constructors in the repo

| Name | Where | What `cl` is | Fundamental class of a genuine variety, or formal? |
|---|---|---|---|
| `zeroCycleClassSpine (H : HodgeBigradedBettiData V) : GeometricCycleClassSpine V (zeroCycleClassData H)` | `GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181` | `(zeroCycleClassData H).cycleClass p = 0` (`GSTClassicalHodgeStage2GSemanticRigidity.lean:42-51`); proof bodies: `algebraic_is_hodge := Submodule.zero_mem _`, `cohomologyPushforward := 0`, `cohomologyOperator := 0`, all squares `rfl` | formal; the zero map; all five laws hold; `range = ⊥` |
| `AmbientLinearSubspaceClassData` | `GSTG0DebtPn.lean:201-215` | a **gate** (structure), not a construction: `fundamentalClass : ∀ n p, codimensionCycles (projectiveWorld n).X p →ₗ[ℚ] RationalSingularCohomology (projectiveWorldAnalytification n) (2 * p)`, `subspace_ne_zero : ∀ n p (hp : p ≤ n), fundamentalClass n p (ambientSubspaceCycle n p hp) ≠ 0`, `augmentation : ∀ n, fundamentalClass n 0 = ambientCycleClassZero n` | free linear map constrained by one nonzero value per weight `p ≤ n` and by the weight-0 slot; its spine `theAmbientSpine` (`:474-485`) needs two further gates `AmbientGysinData` (`:388-401`), `AmbientLefschetzData` (`:421-431`) |
| `g0C_ambient_subspace_row` | `GSTG0DebtPn.lean:371-378` | a theorem derived from the two gates: the subspace class is nonzero and generates `H^{2p}(ℙⁿ)` | not a construction |
| `g0C_…` at `GSTProjectivePointsGate.lean` | — | **does not exist**: `rg 'g0C' GSTProjectivePointsGate.lean` returns nothing; that file contains only G0-A (`g0A_analytification_unconditional`, `:1940`; `g0A_unconditional_eq_gagaProduct`, `:1948`). The only `g0C_` declaration in the repo is `GSTG0DebtPn.lean:371` | — |
| `ambientProjectiveCycleClassWeight n kappa p : Z ↦ nativeCycleMass (projectiveWorld n) p Z • kappa p` | `GSTAmbientProjectiveChartLaw.lean:199-206` | mass-to-class reading with a free class family `kappa : (p : Nat) → H^{2p}(ℙⁿ)`; "the identification with the honest fundamental-class map is the ledgered classical input" | formal; `kappa = 0` gives the zero map |
| `ambientCycleClassZero n`, `arbitraryCycleClassZero V A : codimensionCycles V.X 0 →ₗ[ℚ] RationalSingularCohomology A 0` | `GSTAmbientWeightZeroAugmentation.lean:127`; `GSTG0CArbitraryWorld.lean:144-148` | the total-coefficient augmentation read through `componentCohomologyZeroEquiv` (degree-0 cohomology = functions on path components) | the genuine weight-0 class map exactly at connected carriers; at disconnected carriers it collapses distinct component classes (`augmentation_collapses_component_classes`, `:328-333`) |
| `ArbitraryFundamentalClassData` | `GSTG0CArbitraryWorld.lean:396-414` | a **gate**: free `fundamentalClass : ∀ V p, …` on the honest analytification, plus `connected_augmentation`, `fundamental_reads_unit`, `point_ne_zero : ∀ V p (x : CodimensionPoint V.X p), fundamentalClass V p (codimensionPointCycle V.X p x) ≠ 0` | free linear map constrained by three fields; `point_ne_zero` is the only place in the repo that forces a nonzero value at positive weight, and it is a hypothesis |
| `cycleClassFromPointGeometry A (pt : CodimensionPoint V.X p → H^{2p})`, `bornCycleClass V A p (ℓ : CodimensionPoint V.X p → H^{2p})` | `GSTClassicalHodgeGeometricCycleClassPointRigidity.lean:55-66`; `GSTFundamentalClassWeightOne.lean:351-357` | the ℚ-linear extension of a free point-class assignment | formal; the geometric content is exactly the letters, which are not constructed |
| `fundamentalClassTransport p (h : A.space = A'.space) (cl)` | `GSTFundamentalClassAboveWeightZero.lean:798-805` | composition of `cl` with the cast along an equality of analytification spaces | formal |
| `zeroCycleClass` (finite point world) | `GSTFinitePointHodgeData.lean:212-215` | the multiplicity vector through `finitePointCohomologyIso` | genuine degree map at weight 0 of a finite scheme |

### 2.3 Do the laws force `range cl ≠ ⊥` at a positive weight? No

* World (repo-proved): any `H : HodgeBigradedBettiData V`; `zeroCycleClassSpine H`; then `LinearMap.range ((zeroCycleClassData H).cycleClass p) = ⊥` for every `p`, and `spine_laws_do_not_force_hodge` (`GSTClassicalHodgeGeometricCycleClassSpine.lean:186-198`) shows the laws coexist with a nonzero Hodge class outside the range.
* World (GLM-PROPOSED, `glm/lean/GLMW5-2.lean` §B, `degenerateInputs`): the input record with `analytification := g0A_analytification_unconditional`, `hodgeBigrading := fun V p => stashBigrading _ (2 * p)` (the `(⊤, ⊥, …, ⊥)` bigrading, `GSTPositiveDimensionalLiveCoreKit.lean:216-220`), `cycleClass := fun _ _ => 0`, `spine := fun V => zeroCycleClassSpine _`. It is a term of `ClassicalG0Inputs`; its family has `range = ⊥` at every world and weight while all five laws hold.
* Abstractly (`zeroCycleClassMap_satisfies_spine_laws`, `range_zeroCycleClassMap`, `not_hodge_le_range_zeroCycleClassMap`): the zero map satisfies the five laws for every Hodge fibre, every pushforward family and every successor, and its range is `⊥`.

## 3. Mathlib's supply at 4.33.0-rc2

Searches over `/tmp/mathlib-src/mathlib4-4.33.0-rc2/Mathlib` (8302 files):
* `AlgebraicCycle`: only `Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean` (80 lines). `abbrev AlgebraicCycle (X : Scheme.{u}) (R : Type*) [Zero R] := Function.locallyFinsupp X R` (`:44-45`); `mapCoeff` (`:55-56`); `map [QuasiCompact f] (wx : X → N) (wy : Y → N) (c : AlgebraicCycle X R) : AlgebraicCycle Y R` (`:69-71`, stacks 02R3); `map_id` (`:74-77`). No `WeilDivisor`, `IsWeilDivisor`, `RationalEquivalent`, `Cycle` for schemes (only `List.Cycle`).
* `ChowGroup`, `IntersectionTheory`, `fundamentalClass`/`FundamentalClass`, `cycleClass`, `Mapper`, `Gysin`: **0 files** each.
* Hodge theory: **0** (matches of "Hodge" are p-adic Hodge theory in `RingTheory/Perfectoid/` and "Hodges" in model theory). Kähler: `RingTheory/Kaehler/` is Kähler differentials. `deRham`: 0; "de Rham": comments only. `ComplexManifold`: 0. `AnalyticSpace`/analytification of schemes: 0. Cup product / cohomology ring: 0. Poincaré duality: 0 (`Geometry/Manifold/PoincareConjecture.lean` is the conjecture's statement). `SingularCohomology`: 0 — the repo builds `rationalSingularCochains`/`RationalSingularCohomology` itself (`GSTGeometricRealizationStage2F.lean:71-94`) from `singularChainComplexFunctor` (`Mathlib/AlgebraicTopology/SingularHomology/Basic.lean:36`).
* Morphisms: `class IsProper` (`Mathlib/AlgebraicGeometry/Morphisms/Proper.lean:42`), `IsClosedImmersion`, `class Smooth` (`Morphisms/Smooth.lean:62`); no `IsProjective` class.
* Linear algebra used by §A: `LinearMap.quotKerEquivRange` (`Mathlib/LinearAlgebra/Isomorphisms.lean:39`, `quotKerEquivRange_symm_apply_image` `:62-63`), `Submodule.liftQ` (`Mathlib/LinearAlgebra/Quotient/Basic.lean:120`, `liftQ_apply` `:125`), `Submodule.exists_isCompl` (`Mathlib/LinearAlgebra/Basis/VectorSpace.lean:280`), `LinearMap.exists_extend` (`:289-290`), `Submodule.projection`/`range_projection`/`projection_apply_of_mem_left` (`Mathlib/LinearAlgebra/Projection.lean:138`, `:179`, `:171-172`), `LinearMap.range_zero` (`Mathlib/Algebra/Module/Submodule/Range.lean:182`).
* `Mathlib/AlgebraicTopology/SingularHomology/HomologyZero.lean:48` `singularHomology₀Iso_sigma_desc_id` — the homology counterpart of the repo's `componentCohomologyZeroEquiv`.
* `Mathlib/LinearAlgebra/Orientation.lean` — orientation of vector spaces; no fundamental class of a manifold.

Which spine field could be built from Mathlib today: **none as a geometric statement.** Law 1 needs a Hodge decomposition (absent). Law 2 needs a cohomological pushforward for proper maps of compact analytic spaces (absent; no cup product, no cohomology of schemes). Laws 3-4 need cup product with a hyperplane class (absent). Law 5 needs the Hodge type of a cup product (absent). Mathlib supplies only the scaffolding: the ambient `Function.locallyFinsupp` cycle type and a pushforward `AlgebraicCycle.map` (the repo's `smoothProjectiveNativePushforward` is its own point-presentation construction; the comparison lives in `GSTClassicalHodgeShiftedCyclePushforward.lean:17,79`), and the extension/projection lemmas that turn laws 2 and 3-4 into kernel statements.

## 4. How the target depends on `cl`

The target: `GSTHypothesis (data) := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)` (`GSTHodgeProofSpine.lean:15-16`), with
```lean
def NativeGSTSingleFoldOrbitLaw (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
```
(`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`). The certificate carries a realized correspondence word `word` with `word_hodge`, a seed cycle `seedCycle` with `seed_hodge : H.cycleClass p seedCycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)`, and `IsKrylovCyclic := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` (`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62`, `:123-125`), with `H.cycleClass p (C.nativeOrbit n) = (C.hodgeOrbit n).1` (`:99-110`).

`exists_cycle` — `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:140-155`:
```lean
theorem exists_cycle
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (hcyc : C.IsKrylovCyclic)
    (alpha : RationalSingularCohomology H.analytification (2 * p))
    (halpha : alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = alpha := by
  let a : ClassicalHodgeFiber V H p := ⟨alpha, halpha⟩
  have htop := C.algebraicHodgeSubspace_eq_top hcyc
  have ha : a ∈ AlgebraicHodgeSubspace V H p := by
    rw [htop]
    trivial
  rw [mem_AlgebraicHodgeSubspace_iff] at ha
  rw [← smoothProjective_cycleClass_range_eq_atomic_span V H p] at ha
  rcases ha with ⟨Z, hZ⟩
  exact ⟨Z, hZ⟩
```
`smoothProjective_cycleClass_range_eq_atomic_span` — `GSTClassicalHodgeAtomicSpan.lean:129-136`:
```lean
theorem smoothProjective_cycleClass_range_eq_atomic_span
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat) :
    LinearMap.range (H.cycleClass p) =
      pointCycleClassSpan p (H.cycleClass p) := by
  letI : CompactSpace V.X := smoothProjectiveCompactSpace V
  exact cycleClass_range_eq_pointCycleClassSpan p (H.cycleClass p)
```
with `pointCycleClassSpan p cl := Submodule.span ℚ (Set.range (fun x : CodimensionPoint X p => cl (codimensionPointCycle X p x)))` (`:40-51`) and `AlgebraicHodgeSubspace V H p := (pointCycleClassSpan p (H.cycleClass p)).comap (rationalHodgeSubspace (H.hodgeBigrading p)).subtype` (`GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:164-170`).

So the entire chain sees `cl` only through `LinearMap.range (H.cycleClass p)`, equivalently through the point-cycle classes.

* **Rank 1** (`Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1`, `ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)`, `GSTClassicalHodgeFiberedCosmology.lean:44-47`). At such a weight the target is exactly the proposition about `cl`
  `∃ Z₀ : codimensionCycles V.X p, H.cycleClass p Z₀ ≠ 0 ∧ H.cycleClass p Z₀ ∈ rationalHodgeSubspace (H.hodgeBigrading p)`,
  and under spine law 1 this is `LinearMap.range (H.cycleClass p) ≠ ⊥`. (⇐) `exists_cyclic_certificate_of_finrank_one_seed (Z) (hZ : cl Z ∈ Hodge_p) (hne : cl Z ≠ 0) (hrank : finrank = 1) : ∃ C, C.IsKrylovCyclic` (`GSTAmbientRankOneClosure.lean:125-139`), through the empty word (`exists_cyclic_certificate_of_monogenic_chart`, `GSTUniversalGenuineClosure.lean:159-170`). (⇒) a rank-1 fibre is nonzero, so pick `α ≠ 0` in it; `exists_cycle` returns `Z` with `cl Z = α`. This is the content of the ℙⁿ rows (`ambient_cyclic_certificate_of_gates`, `GSTG0DebtPn.lean:509-518`): the only property of `cl` consumed is `D.subspace_ne_zero`.
* **Rank n.** The target at weight `p` is: there exist a realized word pair `(A, T)` (`A` on cycles, `T` on `H^{2p}`, `cl (A Z) = T (cl Z)`, `T (Hodge_p) ⊆ Hodge_p`) and a seed `Z₀` with `cl Z₀ ∈ Hodge_p`, such that
  `rationalHodgeSubspace (H.hodgeBigrading p) = Submodule.span ℚ (Set.range (fun k : ℕ => H.cycleClass p (A^[k] Z₀)))`.
  About `cl` alone this says: the Hodge fibre is the cyclic ℚ-span of the classes of ONE native orbit; in particular `rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)` (`= pointCycleClassSpan p (H.cycleClass p)`, `bigradedBettiHodgeStatement_iff_atomic_span`, `GSTClassicalHodgeAtomicSpan.lean:142-157`). The orbit law is strictly stronger than that range inclusion: it demands one cyclic generator realised by a correspondence.
* **Negative control.** `noOrbitLawForZeroCycleClass (H) (p) (a) (ha : a ∈ rationalHodgeSubspace (H.hodgeBigrading p)) (hne : a ≠ 0) : ¬ NativeGSTSingleFoldOrbitLaw V (zeroCycleClassData H)` (`GSTHodgeProofScope.lean:14-21`). At weight 0 the fibre is `⊤` for any Hodge data (`rationalHodgeSubspace_eq_top_of_degree_zero`, `GSTFinitePointHodgeData.lean:460-463`), so the degenerate record of §2.3 fails the target at every world with nonempty honest analytification (`arbitraryFundamentalClass_ne_zero`, `GSTG0CArbitraryWorld.lean:219-231`).

## 5. The Lean proposal

`glm/lean/GLMW5-2.lean` (GLM-PROPOSED unchecked, no placeholder, 298 lines). §A is Mathlib-only: `GradedPair`, `AbstractSpineLaws` (the five laws on `cl p : C p →ₗ[ℚ] H p` with abstract `Hodge`, `push`, `succ`), `zeroCycleClassMap_satisfies_spine_laws`, `range_zeroCycleClassMap`, `not_hodge_le_range_zeroCycleClassMap`, `exists_extension_of_kernel_stable`, `pushforward_naturality_iff_kernelStable`, `principalCutPair_iff_kernelStable`, `exists_hodgePreserving_principalCutPair`, `abstractSpineLaws_iff`. §B is typed against the repository: `degenerateInputs : ClassicalG0Inputs`, `not_GSTHypothesis_degenerateInputs`, `not_forall_inputs_GSTHypothesis`. Nothing in the file restates or alters the target.

## 6. Exact gaps

1. No construction of a `cycleClass` with a nonzero value at any positive weight exists anywhere in the repo; the closest items are the two gates of §2.2.
2. Whether laws 2-3-4 plus `AmbientLinearSubspaceClassData.subspace_ne_zero` pin `cl` at ℙⁿ to the degree reading is not proved in the repo and is not asserted here.
3. `point_ne_zero` of `ArbitraryFundamentalClassData` is classically true for the fundamental class (Poincaré duality against a complementary section) but is a hypothesis; no proof is in the repo or Mathlib.
4. §A's `exists_hodgePreserving_principalCutPair` applies to the existential law 3 of `GeometricCycleClassSpine`; it does not discharge the repo's `PrincipalCutKernelRealization.hodge`, which is stated for a fixed manufactured operator.
