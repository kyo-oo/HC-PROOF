# A.5 — Realize the selected factors over the original scheme (GLM worker 05, 2027-01-01)

Labels: OWNER (quoted, file:line at HEAD 3be37040; every owner file cited is byte-identical to
DOT's base a0e6144c), GLM-PROPOSED (Lean, unchecked), GLM-INFERENCE (paper), OPEN.
Arithmetic check of the counter-models: `python3 -I /tmp/w05_check/check_w05.py` (check, not proof).
Paper source: DOT c928fd72, 0923-ist.md §3 ("Deterministic finite-degree genuine coefficient factor
acquisition test") and 0953-ist.md §3 ("Supercritical tangential grid forces actual component").

## 1. Target statement

DOT's construction ends with an idempotent `e ∈ A` in a finite `K(P^p)`-algebra `A` (the generic
fibre algebra of a finite projection π : Y → P^p of a pure grade-p cut Y); the field factors it
selects are the "shared" codim-p primes W (all second-row residues vanish). The target is a native
object on `V.X` for each such W.

**Target (exact Lean).** For `V : SmoothProjectiveComplexScheme`, `H : HodgeBigradedBettiData V`,
`p : ℕ`: a term `W : CodimensionPoint V.X p`, its cycle `codimensionPointCycle V.X p W :
codimensionCycles V.X p` and its class `H.cycleClass p (codimensionPointCycle V.X p W) :
RationalSingularCohomology H.analytification (2 * p)`, produced from the section data of the two
cuts WITHOUT supplying W, or (failing that) the exact statement of what must be supplied.

### (a) Dictionary: DOT object → owner Lean name

| DOT object (paper) | owner Lean name | file:line | status |
|---|---|---|---|
| very ample line bundle L, its global sections | no `LineBundle`/`Picard` type in the native layer. Sections are `F : ι → MvPolynomial σ K`, `(F i).IsHomogeneous N`, through `e : X ⟶ Proj (grade σ K)` `[IsClosedImmersion e]`; vanishing at `x` is `F i ∈ (e x).asHomogeneousIdeal` | GSTNativeHomogeneousCutGeneration.lean:19-20; `cut_member` GSTNativeProperCutStep.lean:27-35 | OWNER (implicit `e^* O(N)`) |
| chart ring / chart functions | `embeddedU X e a := e ⁻¹ᵁ Proj.basicOpen _ a`, `embeddedA X e a := Γ(X, embeddedU X e a)`; dehomogenisation `actualFrac X e a ha d g hg` | GSTNativeEmbeddedLinearAxisPencil.lean:16-19, 36-39 | OWNER |
| homogenisation of a chart family | `actual_homogeneous_family (a) (ha : a.IsHomogeneous 1) (v : ι → embeddedA X e a) : ∃ N₀, ∀ N ≥ N₀, ∃ P : ι → MvPolynomial σ K, ∃ hP : ∀ i, (P i).IsHomogeneous N, ∀ i, actualFrac X e a ha N (P i) (hP i) = v i` | GSTNativeHomogeneousCutGeneration.lean:24-29 | OWNER (see (c)) |
| complete cut (p rows) | `globalCut e F : Set X := (fun x => e x) ⁻¹' zeroLocus (Set.range F)`; `supportIdeal e F : X.IdealSheafData := vanishingIdeal ⟨globalCut e F, _⟩` with `(supportIdeal e F).support = globalCut e F` | GSTNativeHomogeneousCutGeneration.lean:138-139; GSTNativeProperCutStep.lean:19-25 | OWNER |
| regular sequence / ideal sheaf of the cut | ABSENT as `RegularSequence` (its only occurrence is the import in GSTClassicalHodgeLocalRegularCutDimension.lean:2). Local replacement: `actual_local_cut P : ∃ v : Fin (r P) → A, P ∈ (span v).minimalPrimes ∧ (span v).map _ = m P ∧ length (R P ⧸ …) = 1`, `R P := Localization.AtPrime P`, `r P := (m P).spanFinrank` | GSTNativeLocalCutGeneration.lean:16-18, 87-91 | OWNER (local, not global) |
| ideal sheaf data | Mathlib v4.33.0-rc2 `Scheme.IdealSheafData`: `ideal : ∀ U : X.affineOpens, Ideal Γ(X,U)`, `supportSet := ⋂ U, zeroLocus (ideal U)`; the owner's `I.support` | Mathlib AlgebraicGeometry/IdealSheaf/Basic.lean:65-74 | MATHLIB |
| components of the cut (generic points) | `mixedSet I := genericPoints (I.support) '' _`, `mixedBank I : Finset X`, `mem_mixedBank`, `actual_support_decomposes : (I.support) = ⋃ x ∈ mixedBank I, closure {x}` | GSTNativeActualMixedBranchBank.lean:13-21, 23-24, 26-45 | OWNER |
| grade of the components | `cut_generic_grade (f) [Smooth f] (N r) (F : Fin r → …) (hF) (hlow : ∀ x ∈ globalCut e F, (r:ℕ∞) ≤ Order.coheight x) : ∀ y ∈ mixedBank (supportIdeal e F), Order.coheight y = r` | GSTNativeProperCutStep.lean:50-64 | OWNER |
| properness of a cut | `proper_family (f) (S : Finset X) (p) (hS) : ∃ N₀, ∀ N ≥ N₀, ∀ r ≤ p, ∀ F : Fin r → …, ∃ G, (∀ i, G i - F i ∈ (vanishingIdeal t).toIdeal^2) ∧ (∀ x ∈ globalCut e G, (r:ℕ∞) ≤ Order.coheight x)` (t = image of S) | GSTNativeProperFamily.lean:40-48 | OWNER (S supplied; `S = ∅` is free) |
| generic point W of a codim-p subvariety | `abbrev CodimensionPoint (X : Scheme.{u}) (p : Nat) := {x : X // Order.coheight x = p}`; `codimensionPointCycle X p x : codimensionCycles X p := ⟨single x.1 1, _⟩` | GSTNativeCodimensionCyclePresentation.lean:33-34, 37-48 | OWNER |
| chart prime at W | `chartPrime (hU : IsAffineOpen U) (x : U) : Ideal Γ(X,U) := (hU.primeIdealOf x).asIdeal`; `chartPrime_height : (chartPrime hU x).height = Order.coheight (x : X)`; `primeStalkEquiv` | GSTNativeActualPrimeBank.lean:20, 25-30, 55-59 | OWNER |
| finite projection π : Y → P^p of the cut | ABSENT for the cut. The owner has a finite projection of ALL of X: `projection e N F hF hbf : X ⟶ Proj (grade τ K)`, `projection_finite`, under `hbf : ∀ x : X, ∃ i, F i ∉ (e x).asHomogeneousIdeal`; `finite_from_empty_bank`; `actual_singular_finite_projection : ∃ f : X ⟶ Proj (grade (ULift (Fin (n+1))) K), IsFinite f` | GSTNativeActualFiniteProjection.lean:19, 38-42, 83-86, 112-134; GSTNativeSingularFiniteProjection.lean:110-132 | ABSENT (see (d)) |
| equation-level projection certificate | `actual_projection_equation_bank (f) (n p) (hp) (hpn) (hbound) (x : B → X) (hx) (hgrade) : ∃ a ha hmem N₀, ∀ N ≥ N₀, ∃ G : Fin p → …, (∀ b, x b generic in globalCut e G ∧ …) ∧ (∀ y ∈ mixedBank (supportIdeal e G), coheight y = p) ∧ ∃ F : Fin (n+1) → …, globalCut e F = ∅ ∧ ∃ j : Fin p ↪ Fin (n+1), F ∘ j = G` | GSTNativeProjectionEquationBank.lean:21-43 | OWNER (bank supplied) |
| field norm `N(g)` on the sheets | ABSENT. `Algebra.norm` occurs once in the repo, on ℂ (GSTNativeContactOrientation.lean:29). Mathlib's `Algebra.norm` (cf. `Algebra.norm_eq_matrix_det`, RingTheory/NormTrace.lean:27) is unused here | — | ABSENT |
| generic algebra A, residues a_i ∈ A, idempotent / Fitting selector, rank-max `a(t)` | ABSENT (no `IsIdempotentElem`/`Fitting`/`minpoly` in any GSTNative* file; `Module.Finite` occurs only for residue fields, GSTNativeResidueSection.lean:163, never for a generic-fibre algebra of a projection) | — | ABSENT |
| owner-side selection of components | `actual_homogeneous_subset_mask (p) (hp) (x : B → X) (hx) (hgrade) (T : Finset B) : ∃ N₀, ∀ N ≥ N₀, ∃ F, F.IsHomogeneous N ∧ ∀ i, F ∈ (e (x i)).asHomogeneousIdeal ↔ i ∉ T`; `actual_select (I) (T : Finset X) (hT : T ⊆ mixedBank I) : ∃ A, (destroy I A).support = ⋃ x ∈ T, closure {x}` | GSTNativeHomogeneousBranchMask.lean:36-40; GSTNativeActualMixedBranchBank.lean:66-70 | OWNER (T supplied) |
| symbolic powers I_W^{(m)} | ABSENT as a named object. Ordinary powers `(P i)^m` in the chart ring; at the stalk `map_pow` turns them into `(maximalIdeal (Localization.AtPrime P))^m`, which IS the symbolic power localised at P | GSTNativeCenteredPrimePatch.lean:40-42, 140-142; GSTNativePrimeJetBank.lean:64-80 (esp. 76-78) | OWNER (stalk form) |
| class map | `structure HodgeBigradedBettiData (V) : analytification : AnalytificationData V; hodgeBigrading; cycleClass : ∀ p, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2 * p)` | GSTGeometricRealizationStage2G.lean:126-137 | OWNER |

**Wiring for arbitrary V (OWNER).** `e := V.projective.immersion`, `n := V.projective.n`,
`σ := Fin (n+1)`, `K := ℂ`: `projectiveSpace n = Proj (ProjectiveGrading n)` with
`ProjectiveGrading n = MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ` (GSTProjectiveOverC.lean:40-50)
is `grade (Fin (n+1)) ℂ` (GSTNativeLinearAxisChart.lean:10) by `rfl`. Instances:
`IsClosedImmersion e := V.projective.closedImmersion`, `Smooth f := V.smooth` (GSTProjectiveOverC.lean:81-87),
`IsNoetherian V.X := smoothProjectiveIsNoetherian V` (GSTSmoothProjectiveNoetherian.lean:50-52),
`V.X.IsSeparated` (local instance, GSTNativeActualPulseRange.lean:17-21). The owner already uses
exactly this wiring in `pulseSet`/`ActualGradePulse` (GSTNativeActualPulseRange.lean:24-26;
variables at GSTNativeAllGradePulseEncoder.lean:16-19).

### What "W is realized over the original scheme" means (exact Lean)

`W : {x : V.X // Order.coheight x = p}`: a point of the scheme `V.X`, i.e. the homogeneous prime
`(e W.1).asHomogeneousIdeal` of `ℂ[X_0..X_n]`, equivalently the chart prime `chartPrime hU ⟨W.1, _⟩`
of height `p` (`chartPrime_height`). Its cycle is `codimensionPointCycle V.X p W =
⟨Function.locallyFinsuppWithin.single W.1 (1:ℚ), _⟩ : codimensionCycles V.X p` and its class is
`H.cycleClass p (codimensionPointCycle V.X p W)`. Weighted presentations are linear (OWNER):
`linearMap_realizeFiniteCodimensionPresentation_single : cl (realizeFiniteCodimensionPresentation X p (single x q)) = q • cl (codimensionPointCycle X p x)`
(GSTNativeCodimensionCyclePresentation.lean:150-158).

## 2. Construction / proof

### (b) The realization lemma on paper

Owner data for the paper's `s_1..s_p` (one line bundle) and `g_1..g_p`:
`F G : Fin p → MvPolynomial (Fin (n+1)) ℂ`, `hF : ∀ i, (F i).IsHomogeneous N`,
`hG : ∀ i, (G i).IsHomogeneous M`. Paper hypotheses in owner form:
* "pure grade-p complete cut": `hlow : ∀ x ∈ globalCut e F, (p:ℕ∞) ≤ Order.coheight x`;
* "W is a component of Y": `z ∈ mixedBank (supportIdeal e F)`; by `mem_mixedBank` and
  `supportIdeal_support` this says `∃ z' ∈ genericPoints (globalCut e F), ↑z' = z`;
* "I_W contains (s_i) locally at W": `cutIdeal e a ha N F hF ≤ chartPrime hU ⟨z, _⟩` in any chart
  `a` with `z ∈ embeddedU V.X e a` (OWNER `globalCut_chart_iff`, GSTNativeHomogeneousCutGeneration.lean:145-162),
  equivalently `∀ i, F i ∈ (e z).asHomogeneousIdeal` (OWNER `cut_member`);
* "the zero scheme is cut at W with multiplicity one": `chartPrime hU ⟨z,_⟩ ∈ (cutIdeal e a ha N F hF).minimalPrimes ∧ Module.length (Localization.AtPrime P) (… ⧸ J.map _) = 1`, the form the owner proves in `actual_projective_global_sharp_cut` (:208-228);
* "g_i vanish on W": `∀ i, G i ∈ (e z).asHomogeneousIdeal` ⟺ `z ∈ globalCut e G` (OWNER `cut_member`).

**Lemma R1 (GLM-PROPOSED, glue of OWNER pieces).** Under `hlow`, `hzF : z ∈ mixedBank (supportIdeal e F)`
and `hzG : z ∈ globalCut e G`, put `W := ⟨z, cut_generic_grade e f N p F hF hlow z hzF⟩ :
CodimensionPoint V.X p`. Then `(W : V.X) = z` and both tuples vanish at `z`. Proof: the grade is
the conclusion of `cut_generic_grade`; `z ∈ globalCut e F` follows from `(mem_mixedBank _ z).mp hzF`
and `supportIdeal_support e F`; vanishing is `cut_member`. ∎

In the direction "closed zero set → generic point → `CodimensionPoint`" **no owner lemma is
missing**: `mixedBank` (GSTNativeActualMixedBranchBank.lean:13-21) supplies the generic point,
`cut_generic_grade` (GSTNativeProperCutStep.lean:50-64) the grade, `chartPrime`/`chartPrime_height`
(GSTNativeActualPrimeBank.lean:20, 25-30) the chart prime of height p. What is missing are the two
INPUTS of R1, and they are exactly the paper's content:

1. **The point `z` (OPEN in Lean).** No owner theorem produces a point of a `globalCut` from the
   sections. The only existential statement over a cut is `cut_has_low_generalization :
   (x : X) → x ∈ globalCut e F → ∃ y ∈ globalCut e F, x ≤ y ∧ coheight y ≤ k`
   (GSTNativeOrdinaryCutGrade.lean:15-18), which already needs a point `x` of the cut. Grep for
   `Nonempty (globalCut`, `globalCut e _ ≠ ∅` over all `.lean`: no hits. Every owner producer of a
   grade-p point takes the point(s) as a FREE input: `actual_projective_sharp_cut` (GSTNativeHomogeneousCutGeneration.lean:116-131),
   `actual_projective_global_sharp_cut` (:208-228), `proper_simultaneous_bank` (GSTNativeActualProperSimultaneousCut.lean:22-40),
   `actual_projection_equation_bank` (GSTNativeProjectionEquationBank.lean:21-43),
   `actual_homogeneous_subset_mask` (GSTNativeHomogeneousBranchMask.lean:36-40),
   `actual_seven_axis_birth` (GSTNativeSevenAxisBirth.lean:28-29), `actual_projective_common_prime_bank`
   (GSTNativeActualPrimeBank.lean:71-74). The one existential producer,
   `every_ambient_successor_point_has_directed_cut_component : (z : CodimensionPoint V.X (p+1)) → ∃ x : V.X, coheight x = p ∧ …`
   (GSTClassicalHodgePointClosureRelativeCut.lean:512-515), descends from a supplied grade-(p+1) point.
2. **`hlow`** is a hypothesis; the owner obtains it from `proper_family` (GSTNativeProperFamily.lean:40-48)
   relative to a SUPPLIED bank `S` (with `S = ∅` it is free, but then nonemptiness is untouched).

**Owner-native selection of the shared factors (GLM-INFERENCE).** Since `mixedBank (supportIdeal e F)`
enumerates the components of Y and `z ∈ globalCut e G` is a closed condition, the shared factors are
the filtered bank `{z ∈ mixedBank (supportIdeal e F) | ∀ i, G i ∈ (e z).asHomogeneousIdeal}` (no
norm, no idempotent), and R1 turns each of its elements into a `CodimensionPoint`. DOT's identity
"shared ⟺ field factor with all residues 0" becomes this filter. What DOT's machinery adds is
(i) the DEGREE FORCING that the filter is nonempty (supercritical marks) and (ii) a rank test;
(i) is the open item, see (d).

**Where `genuine_prime_interaction`'s primes live (OWNER).** `GSTNativeCenteredPrimePatch` is stated
over `variable {R : Type*} [CommRing R]` (GSTNativeCenteredPrimePatch.lean:14) with
`P : Fin 3 → Ideal R`, `hp : ∀ i, (P i).IsPrime`, `hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i` as FREE
inputs (`genuine_prime_patch` :35-37, `genuine_prime_interaction` :136-138). The separators
`u i` come from `finite_prime_separators` (GSTNativePrimeJetBank.lean:14-34), the common unit is
`T := ∑ i, u i` (:45), the waves `W i := cutWave T (u i) m` (:59). These are abstract-ring
statements. The only owner bridge to `V.X` is `actual_projective_common_prime_bank`
(GSTNativeActualPrimeBank.lean:71-81): it instantiates `R := embeddedA X e a` (the chart ring of X,
a ring on X) and `P b := chartPrime hU ⟨x b, _⟩`, constructing ONLY the chart `a`; the bank
`x : B → X`, `hx : Injective x`, `hcodim : ∀ b, coheight (x b) = p` is supplied. No file in the repo
instantiates `genuine_prime_interaction` (or `genuine_centered_branch_birth`, `genuine_center_nonzero`,
`genuine_prime_seam_cancel`) on a scheme chart ring: grep shows zero users outside the file.

### (c) Can `actual_homogeneous_family` be instantiated on an arbitrary V?

**Yes, but it produces no vanishing data.** Type (GSTNativeHomogeneousCutGeneration.lean:19-29):
`variable {σ K : Type u} [Field K] {X : Scheme.{u}} (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]`;
`theorem actual_homogeneous_family {ι} [Fintype ι] (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (v : ι → embeddedA X e a) : ∃ N₀, ∀ N ≥ N₀, ∃ P : ι → MvPolynomial σ K, ∃ hP : ∀ i, (P i).IsHomogeneous N, ∀ i, actualFrac X e a ha N (P i) (hP i) = v i`.
* FREE (supplied): the chart `a` with `ha`, and the chart functions `v`.
* CONSTRUCTED: `N₀`, the homogeneous lifts `P`, and `hP` (via `actualChartMap_surjective`, GSTNativeEmbeddedLinearAxisPencil.lean:27-34, and `commonHomogeneousFamily`).

It is a homogenisation lemma: it knows nothing about primes, points or vanishing, so it cannot
produce the tuple `(s, g)` of (b) by itself. The owner's way to produce such a tuple is to run
`actual_projective_global_sharp_cut e f z p hz` TWICE (two degrees `N`, `M`) at the SAME supplied
point `z : V.X, hz : coheight z = p`: each run gives a pure p-row family for which `z` is a generic
point with multiplicity one, hence `z` is shared and R1 applies. Conclusion: "for every supplied W
a realising tuple exists" is OWNER; "a W exists" is gap (b).1. Likewise `proper_simultaneous_bank`
(inputs `x : B → X` free; `a`, `G` constructed).

### (d) Failed identity, blocking definition, smallest closing statement

**Failed identity.** DOT: `W = field factor of A = (π_* 𝒪_Y)_η selected by e ∈ A`. Owner:
`W : {x : V.X // coheight x = p}`. The right side has no owner type for the left side.

**Blocking definitions.**
1. `variable (hbf : ∀ x : X, ∃ i, F i ∉ (e x).asHomogeneousIdeal)` and
   `def projection : X ⟶ Proj (targetGrade (τ:=τ) (K:=K))` (GSTNativeActualFiniteProjection.lean:19, 38-42):
   the owner's finite projection is a morphism from ALL of `X` and needs basepoint-freeness on all
   of `X`. DOT's π : Y → P^p is basepoint-free only on the p-fold Y. Restricting `projection` to Y is
   not available: Y is only a closed SET (`globalCut e F`) or an `IdealSheafData` (`supportIdeal e F`);
   Mathlib's `IdealSheafData.subscheme`/`gluedTo` (IdealSheaf/Subscheme.lean:454, 330) are used in
   the repo only for point closures (GSTClassicalHodgePointClosurePrincipalCut.lean:52-64), never for
   a cut; no generic-fibre algebra, residue map `g ↦ a_g`, `Algebra.norm` or idempotent exists in the
   native layer (table (a)). Hence DOT's degree forcing of a nonempty shared bank has no
   owner-native proof route.
2. `abbrev CodimensionPoint (X) (p) := {x : X // Order.coheight x = p}` (GSTNativeCodimensionCyclePresentation.lean:33-34)
   together with the universally supplied banks of (b).1: the owner never converts sections into a point.

**Smallest closing statement (scheme level, no algebra).** It is the nonemptiness of a complete
cut; properness is OWNER (`proper_family`, `S = ∅`), grade is OWNER (`cut_generic_grade`), so this
one lemma turns sections into a realised `CodimensionPoint`:

```lean
/-- NONEMPTINESS: `p` positive-degree rows have a common zero on a scheme carrying a point of
coheight ≥ p.  GLM-PROPOSED.  `hfin`, `hP` are standard Mathlib facts to be discharged:
coheight does not drop along a finite map; `P^{p-1}` has no point of coheight ≥ p. -/
theorem globalCut_nonempty (V : SmoothProjectiveComplexScheme) (p N : ℕ) (hN : 0 < N)
    (htop : ∃ y : V.X, (p : ℕ∞) ≤ Order.coheight y)
    (hfin : ∀ {Y : Scheme} (π : V.X ⟶ Y), IsFinite π → ∀ y : V.X, Order.coheight y ≤ Order.coheight (π y))
    (hP : ∀ q : Proj (grade (Fin p) ℂ), Order.coheight q + 1 ≤ (p : ℕ∞))
    (F : Fin p → MvPolynomial (Fin (V.projective.n + 1)) ℂ) (hF : ∀ i, (F i).IsHomogeneous N) :
    (globalCut V.projective.immersion F).Nonempty
```
GLM-INFERENCE proof: if the cut were empty, `finite_from_empty_bank` (GSTNativeActualFiniteProjection.lean:112-134,
`τ := Fin p`, `hN`) gives a finite `π : V.X → Proj (grade (Fin p) ℂ)`; for `y` with `p ≤ coheight y`,
`p ≤ coheight y ≤ coheight (π y) ≤ p - 1`, contradiction (`IsFinite → IsIntegralHom` is Mathlib
Morphisms/Finite.lean:117; integral extensions do not lower Krull dimension). For `p = 0` the cut
is `V.X`, nonempty by `htop`.

## 3. Paid / assumed / open

* PAID (OWNER): `mixedBank`/`mem_mixedBank`/`actual_support_decomposes` (GSTNativeActualMixedBranchBank.lean:13-45);
  `cut_generic_grade` (GSTNativeProperCutStep.lean:50-64); `cut_has_low_generalization` (GSTNativeOrdinaryCutGrade.lean:15-48);
  `proper_family` (GSTNativeProperFamily.lean:40-48); `actual_projective_global_sharp_cut` (GSTNativeHomogeneousCutGeneration.lean:208-228);
  `chartPrime`, `chartPrime_height`, `actual_projective_common_prime_bank` (GSTNativeActualPrimeBank.lean:20-30, 71-95);
  `globalCut_chart_iff` (GSTNativeHomogeneousCutGeneration.lean:145-162); `codimensionPointCycle`,
  `linearMap_realizeFiniteCodimensionPresentation_single` (GSTNativeCodimensionCyclePresentation.lean:37-48, 150-158);
  `finite_from_empty_bank` (GSTNativeActualFiniteProjection.lean:112-134).
* PAID (DOT, paper only): identification of shared factors with killed field factors, deterministic
  rank selection, false-positive bound `d B L^{p-1}`, supercritical forcing.
* ASSUMED: `H.cycleClass` is a field of `HodgeBigradedBettiData`; `hbound : ∀ y : V.X, coheight y ≤ n`
  wherever the owner's finite-projection lemmas are invoked (the owner always takes it as a
  hypothesis, e.g. GSTNativeSingularFiniteProjection.lean:111).
* OPEN: `globalCut_nonempty`; the owner-native forcing of a nonempty shared bank (DOT 0953 §3),
  which needs a finite projection of the cut and a norm that the owner does not construct.

## 4. Counter-model / failed identity (smallest models)

`V.X = P²` (σ = Fin 3), `p = 1`, `F 0 = X_0 * X_1`: `Y = L_0 ∪ L_1`, pure and reduced of degree
2, `mixedBank (supportIdeal e F) = {(X_0), (X_1)}`. Good projection π = [X_0 + X_1 : X_2] : Y → P¹,
`A = K(t) × K(t)`, `t = X_2/(X_0+X_1)`.
* `G 0 = X_0`: residue `a_G = (0, 1)`; one killed factor; owner filter `{(X_0)}`; R1 gives
  `W = ⟨(X_0), _⟩ : CodimensionPoint P² 1`. Identity `|filter| = #{killed factors}`: 1 = 1.
* `G 0 = X_2`: residue `a_G = (t, t)`, `N(a_G) = t² ≠ 0`, no killed factor; filter `= ∅` although
  the common cut `V(X_0X_1, X_2)` is two points. The norm vanishes at `t = 0` on both sheets: these
  are DOT's false-positive lifts (bound `d B L^{p-1} = 2`), so two marks do not force a shared
  factor. Identity: 0 = 0. (Check script: 200/200 zeros on L_0, 0/200 on L_1 for the first model;
  9/200 and 12/200 for the second.)

The failure is not a wrong dictionary; it is that the RIGHT side of the identity (residues, killed
factors, norm degree) is not expressible in the owner's Lean, while the LEFT side (the filtered
bank) has no owner theorem making it nonempty from degree data.

## 5. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

Statement-only (`Prop`-valued) candidates, the idiom of W03 §5.

```lean
namespace W05
open GSTProjectiveOverC GSTNativeCodimensionCyclePresentation GSTGeometricRealizationStage2D
open GSTNativeHomogeneousCutGeneration GSTNativeProperCutStep GSTNativeActualMixedBranchBank
open AlgebraicGeometry MvPolynomial

/-- Shared-component predicate on the original scheme: `z` is a component of the pure cut `F`
on which every row of `G` vanishes identically. No detector, norm or finite algebra enters. -/
def SharedComponent {X : Scheme.{0}} {k N M p : ℕ}
    (e : X ⟶ Proj (grade (σ := Fin (k + 1)) (K := ℂ)))
    (F G : Fin p → MvPolynomial (Fin (k + 1)) ℂ) (z : X) : Prop :=
  z ∈ mixedBank (supportIdeal e F) ∧ z ∈ globalCut e G

/-- REALIZATION (Lemma R1): a shared component of a pure p-cut is a native codimension-p point
whose carrier is exactly `z`. The witness is `⟨z, cut_generic_grade e f N p F hF hlow z hzF⟩`. -/
def RealizeShared {X : Scheme.{0}} {k N M p : ℕ}
    (e : X ⟶ Proj (grade (σ := Fin (k + 1)) (K := ℂ))) [IsClosedImmersion e] [IsNoetherian X]
    (f : X ⟶ Spec (.of ℂ)) [Smooth f]
    (F G : Fin p → MvPolynomial (Fin (k + 1)) ℂ) (hF : ∀ i, (F i).IsHomogeneous N)
    (hG : ∀ i, (G i).IsHomogeneous M)
    (hlow : ∀ x ∈ globalCut e F, (p : ℕ∞) ≤ Order.coheight x) (z : X)
    (hz : SharedComponent e F G z) : Prop :=
  ∃ W : CodimensionPoint X p, (W : X) = z ∧
    (∀ i, F i ∈ (e z).asHomogeneousIdeal) ∧ (∀ i, G i ∈ (e z).asHomogeneousIdeal)

/-- The realised class is linear in the weight: the owner's singleton presentation law. -/
theorem realized_class_smul {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
    (p : ℕ) (W : CodimensionPoint V.X p) (c : ℚ) :
    H.cycleClass p (realizeFiniteCodimensionPresentation V.X p (Finsupp.single W c)) =
      c • H.cycleClass p (codimensionPointCycle V.X p W) :=
  linearMap_realizeFiniteCodimensionPresentation_single V.X p _ W c

/-- Glue lemma (not a new definition): a grade-p point of the common cut of a pure p-cut is a
component of that cut. Proof from `cut_has_low_generalization`, `cut_generic_grade`,
`Order.coheight_strictAnti` and the `irreducibleComponent`/`genericPoints` steps of
`chart_minimal_global_generic` (GSTNativeHomogeneousCutGeneration.lean:178-201). -/
def GradePPointIsComponent {X : Scheme.{0}} {k N M p : ℕ}
    (e : X ⟶ Proj (grade (σ := Fin (k + 1)) (K := ℂ))) [IsNoetherian X]
    (F G : Fin p → MvPolynomial (Fin (k + 1)) ℂ)
    (hlow : ∀ x ∈ globalCut e F, (p : ℕ∞) ≤ Order.coheight x) (y : X)
    (hyF : y ∈ globalCut e F) (hyG : y ∈ globalCut e G) (hgrade : Order.coheight y = p) : Prop :=
  y ∈ mixedBank (supportIdeal e F)

/-- OPEN TARGET: a pure p-cut with a component, obtained from sections alone
(`globalCut_nonempty` + `proper_family` with `S = ∅` + `cut_has_low_generalization`). -/
def ExistsRealizedCutComponent (V : SmoothProjectiveComplexScheme) (p : ℕ) : Prop :=
  ∃ N : ℕ, ∃ F : Fin p → MvPolynomial (Fin (V.projective.n + 1)) ℂ,
    (∀ i, (F i).IsHomogeneous N) ∧
    (∀ x ∈ globalCut V.projective.immersion F, (p : ℕ∞) ≤ Order.coheight x) ∧
    ∃ W : CodimensionPoint V.X p, W.1 ∈ globalCut V.projective.immersion F
end W05
```

`RealizeShared` holds unconditionally (R1). `ExistsRealizedCutComponent V p` holds for every `p`
with `∃ y : V.X, p ≤ coheight y` once `globalCut_nonempty` is admitted as a THEOREM (never as an
axiom); `W` is then fed to `proper_simultaneous_bank` to produce the realising tuple `(s, g)` of
(b)/(c) with `SharedComponent e F G W.1`.

**Verdict.** The dictionary (a) is complete and the realization lemma R1 is OWNER glue. The
passage DOT → owner is blocked at one definition: the owner's finite projection lives on X
(GSTNativeActualFiniteProjection.lean:19, 38-42), not on the cut, so DOT's norm-forced
nonemptiness of the shared bank has no native route; the smallest native substitute is
`globalCut_nonempty`, after which `cut_generic_grade` realises the factor.
