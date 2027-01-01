# W33 (E.33) — Live native seeds and empty fibres (GLM worker 33)

Labels: OWNER (quoted, file:line) / GLM-PROVED / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE (paper) / OPEN.
Tree read: `136ef5b9` on `glm53/universal-gst-word` (all file:line below are from this tree; `GSTSWordFusion.lean` is present
in it at the pin's lines). No lake/lean was run; Mathlib names are flagged "confirm" (no Mathlib checkout in the clone).

## 0. Verdict

1. EMPTY FIBRE: the requested statement `Subsingleton (ClassicalHodgeFiber V H p) → ∃ C, C.IsKrylovCyclic` is ALREADY owner Lean
   (`GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber`, `:89-98`); its witness
   `GSTHodgeProofSpine.zeroWordCertificate` is a TOTAL constructor (no hypothesis), so `seed_hodge` is satisfied by the zero cycle.
2. LIVE SEED: a `NativeHodgeSeed` is exactly the hypothesis triple of Astra's `word_or_native_trap`; under the spine law
   `algebraic_is_hodge`, `LiveSeed ↔ H.cycleClass p ≠ 0` at the chart (GLM-INFERENCE, four lines).
3. SEED-FREE LIVE CHARTS DO NOT EXIST IN A GST-HONEST FAMILY: the orbit of a zero seed is `{0}`, so `IsKrylovCyclic` fails on every
   certificate whose seed class is `0` whenever the fibre is not `⊥`. Hence `GSTHypothesis` forces a live seed at every live chart
   (Theorem C1), and a record with `U ≠ ⊥` and `cl_p = 0` at ONE grade refutes `GSTHypothesis` (Theorem C3: grade-local form of
   the owner's / GLMW62's refutation, by a direct orbit argument that bypasses `closeAt`).
4. Vanishing of `RationalSingularCohomology (V.analytification) (2p)` above `2 · dim V` is ABSENT from the corpus (only the
   projective-space model carries it as a supplied field); the reduction `Subsingleton E → DeadStratum` is one line (A3).

## (a) Empty fibres in the owner's Lean

OWNER definitions. `ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)` (`GSTClassicalHodgeFiberedCosmology.lean:44-48`),
a `Submodule ℚ (RationalSingularCohomology H.analytification (2 * p))` built as `((D.ppComponent).restrictScalars ℚ).comap
(complexificationMapQ VQ)` (`GSTGeometricRealizationStage2G.lean:103-109`); `H.cycleClass p` is a linear map
`codimensionCycles V.X p →ₗ[ℚ] E` (field of `HodgeBigradedBettiData`, `:126-137`).
`GSTStratificationGate.DeadStratum V H p := Subsingleton (ClassicalHodgeFiber V H p)` (`GSTStratificationGate.lean:123-125`);
`chartHodgeStatement_of_dead_stratum (hdead : DeadStratum V H p) : ChartHodgeStatement V H p` (`:299-302`).

OWNER certificates (all with `word := []`, so `(realizedWordPair []).cohomologyOperator = 0`):
```lean
-- GSTHodgeTriangularDischarge.lean:56-71, namespace GSTHodgeProofSpine : NO hypothesis at all
noncomputable def zeroWordCertificate (V) (H) (p : ℕ) : RealizedCorrespondenceKrylovCertificate V H p where
  word := []; word_hodge := ⋯ (zero operator, Submodule.zero_mem); seedCycle := 0; seed_hodge := by rw [map_zero]; exact zero_mem _
-- GSTUniversalGenuineClosure.lean:116-130 (twin: GSTStratificationGate.lean:187-200), any Hodge seed cycle Z
noncomputable def emptyWordSeedCertificate (Z : codimensionCycles V.X p) (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)) : RealizedCorrespondenceKrylovCertificate V H p
```
Hypothesis check for the zero seed (asked): `seed_hodge : H.cycleClass p 0 ∈ U` holds for EVERY `V, H, p`, honest bigrading or not:
`H.cycleClass p 0 = 0` by `map_zero`, and `0 ∈ U` by `Submodule.zero_mem`. `word_hodge` needs only `0 ∈ U` likewise. So the
zero certificate exists unconditionally; only its CYCLICITY needs the dead hypothesis.

OWNER (`GSTHypothesisBBHSAssembler.lean:89-98`), which is literally the requested statement:
```lean
theorem exists_cyclic_certificate_of_subsingleton_fiber {V} {H} {p : ℕ} (hsub : Subsingleton (ClassicalHodgeFiber V H p)) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  letI := hsub; refine ⟨GSTHodgeProofSpine.zeroWordCertificate V H p, ?_⟩
  apply top_unique; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
```
Paper proof in owner names: `IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` (`KrylovFinale.lean:123-125`),
a submodule of the ℚ-module `↥U`. On a subsingleton every submodule is `⊤` (`top_unique`: `∀ x ∈ S, x ∈ ⊤`), which is the
owner's proof. OWNER twin for an ARBITRARY certificate: `GSTNativeSingleFoldOrbitLawLanding.isKrylovCyclic_of_subsingleton
(hsub) (C) : C.IsKrylovCyclic` (`:193-200`). GLM-PROPOSED twins (unchecked, `GLMProposed/GLMW51.lean`):
`isKrylovCyclic_of_subsingleton_hodgeFiber` `:121-130` (every certificate), `zeroWordCertificate_isKrylovCyclic_of_ppComponent_eq_bot`
`:134-139`, `emptyWordSeedCertificate_isKrylovCyclic_of_ppComponent_eq_bot` `:143`, via `subsingleton_hodgeFiber_of_ppComponent_eq_bot`
`:101` ← `classicalHodgeFiber_eq_bot_of_ppComponent_eq_bot` `:66` ← `rationalHodgeSubspace_eq_bot_of_ppComponent_eq_bot` `:49`.
Note GLMW51's route assumes the stronger `ppComponent = ⊥`; `DeadStratum` (subsingleton rational fibre) is enough and is the owner's.

A2. `DeadStratum ↔ U = ⊥` (GLM-INFERENCE; bridging lemma, confirm Mathlib `Submodule.eq_bot_iff` / `Submodule.top_eq_bot`):
(⟹) `x ∈ U` gives `⟨x, hx⟩ = (0 : ↥U)` by `Subsingleton.elim`, so `x = 0` as `(0 : ↥U).val = 0`; (⟸) `a b : ↥U` have
`a.val = 0 = b.val`, so `Subtype.ext`. Hence `¬ DeadStratum ↔ ∃ α : ↥U, α ≠ 0`, the live-chart form used by the owner
(`canonical_live_chart_discharge`, `GSTUniversalGenuineClosure.lean:277-287`, hypothesis `hb`).

A3. Vanishing above the dimension — ABSENCE and the one-line reduction.
* ABSENT (OPEN): no owner theorem of the form `dim V < p → Subsingleton (RationalSingularCohomology (inp.analytification V) (2 * p))`
  for arbitrary `V`. Searches for `vanish`/`dim` over `GST*.lean` return only: the SUPPLIED field of the projective-space model
  `AmbientProjectiveCohomologyData.vanishing : ∀ n p, n < p → Subsingleton (RationalSingularCohomology (projectiveWorldAnalytification n) (2 * p))`
  (`GSTG0DebtPn.lean:170-172`), graded by the owner "classical-unimplemented — NOT in Mathlib at the pinned vintage" (`:162-163`);
  the PROVED zero-dimensional case `finitePoint_cohomology_subsingleton_of_identification` (`GSTConstructibleHCRegistry.lean:203`);
  and the remark that positive-dimensional worlds have a non-discrete analytification (`GSTPositiveDimensionalLiveCoreKit.lean:13-16`).
* Reduction (GLM-INFERENCE, independent of the bigrading): `Subsingleton E → DeadStratum V H p`. Every `α : ↥U` has
  `α.val = 0` (`Subsingleton.elim` on `E`), so `α = 0` by `Subtype.ext`. So `U_p = ⊥` above the dimension needs ONLY the
  topological vanishing `H^{2p}(X^an,ℚ) = 0` for `2p > 2n`, not honesty of the bigrading.
* Paper fact (classical topology; may only AUTHENTICATE, OPEN in Lean): `V.X` smooth projective over `ℂ` of dimension `n` has
  `X^an` a compact oriented real `2n`-manifold, so `H^{k}(X^an,ℚ) = 0` for `k > 2n`. Owner's own acknowledgement of the point:
  "This need not even be inhabitable if the Hodge fiber vanishes at an intermediate weight" (`GSTClassicalHodgeGeometryFirstGlobalPropagation.lean:148-151`).
* Consequence for the universal target: `p > dim V` is free (given A3 + the classical vanishing); `p = 0` has a live seed given
  `D : ProjectiveDegreeTraceSemantics V H` and `[Nonempty V.X]` (`codimensionZeroPoint_cycleClass_ne_zero`,
  `GSTClassicalHodgeZeroWeightLocalSeed.lean:93`) but cyclicity at `p = 0` is paid only under connectedness
  (`canonical_weight_zero_generator`, `GSTUniversalGenuineClosure.lean:312-320`, hypothesis `Subsingleton (ZerothHomotopy _)`,
  classical-unimplemented). The nontrivial range is `0 < p ≤ dim V`, plus disconnected weight `0` (item 34).

## (b) Live seeds

OWNER (`GSTClassicalHodgeNativeWordFromArbitrarySeed.lean:47-51`, namespace `GSTClassicalHodgeNativeWordFromArbitrarySeed`, implicit `{V} {H} {p}`):
```lean
structure NativeHodgeSeed where
  cycle : codimensionCycles V.X p
  class_is_hodge : H.cycleClass p cycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  class_ne_zero : H.cycleClass p cycle ≠ 0
```
with `hodgeClass S : ClassicalHodgeFiber V H p := ⟨H.cycleClass p S.cycle, S.class_is_hodge⟩` (`:56-59`).
OWNER open obligation (`GSTClassicalHodgeGeometryFirstGlobalPropagation.lean:459-470`; `canonicalApexCutCycle` `:420-425` is
`p` principal cuts on the codim-`0` generic point, needs `[Nonempty V.X]`; `canonicalApexCutCycle_is_hodge` `:429-435` is unconditional):
```lean
theorem canonicalApexCutCycle_live_ne_zero_of_positive [Nonempty V.X] (G : GeometricCycleClassSpine V H) (D : ProjectiveDegreeTraceSemantics V H)
    (positive_cut : ∀ (p : Nat), 0 < p → (∃ alpha : ClassicalHodgeFiber V H p, alpha ≠ 0) → H.cycleClass p (canonicalApexCutCycle G p) ≠ 0) :
    ∀ (p : Nat), (∃ alpha : ClassicalHodgeFiber V H p, alpha ≠ 0) → H.cycleClass p (canonicalApexCutCycle G p) ≠ 0
```
The weight-`0` case is OWNER-paid given `D` (`canonicalApexCutCycle_zero_ne_zero`, `:449-455`).

B1. Definition (GLM-PROPOSED name) and the dichotomy (GLM-INFERENCE). Fix `(V, H, p)`, `cl := H.cycleClass p`, `U := ClassicalHodgeFiber V H p`:
```lean
def LiveSeed (V) (H) (p : ℕ) : Prop := ∃ a : codimensionCycles V.X p, H.cycleClass p a ∈ U ∧ H.cycleClass p a ≠ 0
```
`LiveSeed ↔ Nonempty (NativeHodgeSeed V H p)` (reorder the conjunction: `⟨a, ha, hz⟩ ↦ ⟨⟨a, ha, hz⟩⟩`).
`LiveSeed ↔ ∃ v, v ∈ U ∧ v ∈ LinearMap.range cl ∧ v ≠ 0` (`⟨a, ha, hz⟩ ↦ ⟨cl a, ha, ⟨a, rfl⟩, hz⟩` and back). So at any chart:
* LIVE CHART, seed present: `range cl ∩ U` contains a nonzero vector, i.e. some nonzero Hodge class is algebraic at `(V, p)`
  (owner form: `AlgebraicHodgeSubspace V H p ≠ ⊥`, the pullback of `range cl` to `U`, `GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:164-170`).
* LIVE CHART, seed absent: `∀ a, cl a = 0 ∨ cl a ∉ U`. Under the spine law `algebraic_is_hodge : ∀ p Z, cl Z ∈ U`
  (`GSTClassicalHodgeGeometricCycleClassSpine.lean:64-66`) the second disjunct is void, so this is `∀ a, cl a = 0`, i.e. `cl = 0`.
B2. Under the spine law: `LiveSeed V H p ↔ H.cycleClass p ≠ 0` (GLM-INFERENCE). (⟸) `cl ≠ 0` gives `a` with `cl a ≠ 0`
(`LinearMap.ext_iff`); `algebraic_is_hodge p a` gives `cl a ∈ U`. (⟹) if `cl = 0` every `cl a = 0`. For the canonical family
`H := canonicalGenuineFamilyOf inp V` the spine law is OWNER: `canonical_algebraic_is_hodge (inp) (V) (p) (Z)`
(`GSTCanonicalGenuineFamily.lean:321-326`, conditional on the record field `inp.spine V`, G0-D). Hence at the honest family
`class_is_hodge` is FREE for every cycle and `class_ne_zero` is the WHOLE seed obligation: `LiveSeed ↔ (canonicalGenuineFamilyOf inp V).cycleClass p ≠ 0`.
B3. `positive_cut` is a NAMED-CYCLE strengthening of `LiveSeed`: with `G := inp.spine V`, `positive_cut` and `¬ DeadStratum V H p`
give `⟨canonicalApexCutCycle G p, canonicalApexCutCycle_is_hodge G p, positive_cut p hp hlive⟩ : NativeHodgeSeed`, so
`positive_cut → ∀ p, 0 < p → ¬ DeadStratum V H p → LiveSeed V H p`. The converse (`Law → positive_cut`) is NOT derivable from the
definitions (a certificate's `seedCycle` is arbitrary; the law asserts existence only) — OPEN for the honest family. Paper
(GLM-INFERENCE, classical, authenticates only): classically the apex cut cycle carries `ω^p ∪ [X]` for a hyperplane class `ω`,
nonzero for `p ≤ dim X` (hard Lefschetz) and the hypothesis `(∃ alpha, alpha ≠ 0)` removes `p > dim X` where `U_p = ⊥` (A3); this
uses that the SUPPLIED cut `principalCutPair` is the hyperplane section, which no field of `GeometricCycleClassSpine` states.
B4. Astra's `word_or_native_trap` needs exactly a live seed. OWNER-Astra (`GSTSWordFusion.lean:480-488`, HEAD and pin `d1aaaedf`):
```lean
theorem word_or_native_trap [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ U) (hz : H.cycleClass p a ≠ 0) : (∃ C, C.seedCycle = a ∧ C.IsKrylovCyclic) ∨ ∃ α q b, …
```
`(a, ha, hz)` is verbatim `(S.cycle, S.class_is_hodge, S.class_ne_zero)` of a `NativeHodgeSeed S`; the only extra is the finiteness
instance (never available for arbitrary `V`, W01 §5). The trap cannot even be stated at a seed-free chart, and its third case
exhibits another live seed `b` (`H.cycleClass p b ∈ U ∧ ≠ 0`, `:485`). So "seed at every live chart" (Theorem C1) is the exact
input contract of Astra's dichotomy and of `chartTarget_of_seed_noTrap` (W01 §7).

## (c) Seed-free charts: the universal target is FALSE there, not free

C0. Lemma (GLM-INFERENCE; GLM-PROPOSED Lean below; GLMSingleWord pattern `hodgeOrbit_eq` `GLMSingleWord.lean:58-64` is the
induction). Let `C : RealizedCorrespondenceKrylovCertificate V H p` with `H.cycleClass p C.seedCycle = 0`. Then `∀ n, C.hodgeOrbit n = 0`.
Proof. `C.seed = ⟨H.cycleClass p C.seedCycle, _⟩ = 0` (`KrylovFinale.lean:78-81`, `Subtype.ext`). `C.hodgeOperator` is a
`Module.End ℚ ↥U` (`:68-75`), `C.hodgeOrbit 0 = C.seed`, `C.hodgeOrbit (n+1) = C.hodgeOperator (C.hodgeOrbit n)` (`:92-96`).
Induction on `n`: base `C.seed = 0`; step `map_zero`. Hence `Set.range C.hodgeOrbit ⊆ {0}`, so
`Submodule.span ℚ (Set.range C.hodgeOrbit) ≤ span ℚ {0} = ⊥` (confirm Mathlib `Submodule.span_eq_bot`). If `C.IsKrylovCyclic`
then this span is `⊤`, so `(⊤ : Submodule ℚ ↥U) = ⊥`, i.e. every `x : ↥U` equals `0` — `Subsingleton ↥U` (confirm
`Submodule.top_eq_bot`). Contradiction with `¬ DeadStratum V H p`. (No finiteness of `U` is used.)
C1. Theorem (live-seed necessity, GLM-INFERENCE):
```lean
theorem liveSeed_of_orbitLaw {V} {H} {p} (hne : ¬ Subsingleton (ClassicalHodgeFiber V H p)) (h : NativeGSTSingleFoldOrbitLaw V H p) : LiveSeed V H p
```
Proof. `h` gives `C` with `C.IsKrylovCyclic`; C0 gives `H.cycleClass p C.seedCycle ≠ 0`; with `C.seed_hodge` the seed cycle is live.
Family form, the exact theorem asked for:
```lean
theorem liveSeed_of_GSTHypothesis (data : HodgeDataFamily) (h : GSTHypothesis data) (V) (p : ℕ)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (data V) p)) : LiveSeed V (data V) p := liveSeed_of_orbitLaw hne (h V p)
-- canonical family, spine law applied (B2):
theorem cycleClass_ne_zero_of_GSTHypothesis (inp : ClassicalG0Inputs) (h : GSTHypothesis (canonicalGenuineFamilyOf inp)) (V) (p : ℕ)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) : (canonicalGenuineFamilyOf inp V).cycleClass p ≠ 0
```
So `GSTHypothesis (canonicalGenuineFamilyOf inp) → ∀ V p, U_p ≠ ⊥ → range (cl_p) ∩ U_p ≠ {0}`: the universal target FORCES a nonzero
algebraic Hodge class at every live chart. This is the first nontrivial case of `ChartHodgeStatement V H p := U ≤ range cl`
(`GSTStratificationGate.lean:115-118`): strictly weaker in general, but an EQUIVALENCE on fibres of rank ≤ 1 (if `U = ℚ·α`,
`α ≠ 0`, then `U ≤ range cl ↔ LiveSeed`), which is the owner's monogenic stratum (`exists_cyclic_certificate_of_monogenic_stratum`, `:232-240`).
C2. Chart trichotomy (GLM-INFERENCE, from C1 and (a)): for every `(V, H, p)`,
`DeadStratum V H p ∨ LiveSeed V H p ∨ ¬ NativeGSTSingleFoldOrbitLaw V H p`, with `DeadStratum → NativeGSTSingleFoldOrbitLaw` (owner (a))
and `Law → DeadStratum ∨ LiveSeed` (C1). At a live chart the law is equivalent to "a cyclic certificate exists FROM a live seed"
(every cyclic certificate has one). A seed-free live chart is therefore a refutation witness of the law, never a free case.
C3. Contrapositive — grade-local refutation (GLM-INFERENCE; generalises GLMW52/GLMW62 from grade `0` to any grade):
```lean
theorem not_GSTHypothesis_of_zero_cycleClass_at_live_grade (data : HodgeDataFamily) (V) (p : ℕ)
    (hzero : ∀ a, (data V).cycleClass p a = 0) (hne : ¬ Subsingleton (ClassicalHodgeFiber V (data V) p)) : ¬ GSTHypothesis data :=
  fun h => not_isKrylovCyclic_of_seedClass_eq_zero hne (h V p).choose (hzero _) (h V p).choose_spec
```
Comparison with the owner engine: `GSTHodgeProofSpine.noOrbitLawForZeroCycleClass` (`GSTHodgeProofScope.lean:14-21`) and
`not_GSTHypothesis_of_zeroCycleClass_at_live_world` (`GSTDegenerateFamilyRefutation.lean:240-247`) need `zeroCycleClassData (data V) = data V`
(cl is zero at ALL grades of `V`) and route through `closeAt`/`exists_cycle` and `nonzero_hodge_not_in_zeroCycleClass_range`.
C3 needs the zero class at ONE grade and proves `¬ GSTHypothesis` directly (C0); it is the strictly stronger theorem.
GLMW62's instance is `p := 0`, `a := arbitraryFundamentalClass V A` (`GSTG0CArbitraryWorld.lean:201`, `_ne_zero` `:219`,
`mem_weight_zero_fiber` `GSTWeightZeroGateDischarge.lean:90`) for the record `glmZeroInputs` (W08 Part 2; LEAN-UNCHECKED).
C4. Consequence for the integrator (GLM-INFERENCE): any theorem `… → GSTHypothesis (canonicalGenuineFamilyOf inp)` must have a
hypothesis implying `NondegenerateCycleClass inp` (definition in §5), because the record type does not (W08 (c)). The owner's
`positive_cut` at live weights (for every `V` with `[Nonempty V.X]`, `G := inp.spine V`) implies it (B3); empty worlds are dead
at every grade (`E = 0`), so the condition is vacuous there. This is a NECESSARY condition, not a route to the target.

## 1. Paid / assumed / open

* PAID (OWNER): dead charts free (`exists_cyclic_certificate_of_subsingleton_fiber`, `isKrylovCyclic_of_subsingleton`,
  `chartHodgeStatement_of_dead_stratum`); `zeroWordCertificate` total; spine law of the canonical family (`canonical_algebraic_is_hodge`);
  weight-`0` nonvanishing given `D` (`canonicalApexCutCycle_zero_ne_zero`, `codimensionZeroPoint_cycleClass_ne_zero`).
* PAID (GLM-PROPOSED, unchecked): GLMW51 `:121-155`; GLMS37W08 `fixed_bank_iff` (the detector form of "nonzero Hodge class in the span").
* NEW (this item, GLM-INFERENCE, paper only): A2, A3-reduction, B1, B2, C0, C1, C2, C3, C4.
* ASSUMED (supplied, no constructor for the honest family): `inp.spine`; `ProjectiveDegreeTraceSemantics`; `positive_cut`;
  `[FiniteDimensional ℚ U]`; `AmbientProjectiveCohomologyData.vanishing` (model only).
* OPEN: vanishing `H^{2p}(X^an) = 0` for `p > dim X` in Lean; a constructor of a live seed for arbitrary `V` at `0 < p ≤ dim V`
  (equivalently, by B2, `cl_p ≠ 0`; the owner's candidate is `positive_cut`); cyclicity at `p = 0` for disconnected `X`; `Law → positive_cut`.

## 2. Counter-models and failed identities

* F1 "the zero certificate is always cyclic" — FALSE at every live chart. Smallest model M0: `E = ℚ`, `U = ⊤`, `cl = 0`
  (`zeroCycleClassData H` of any datum with a nonzero Hodge class, `GSTClassicalHodgeStage2GSemanticRigidity.lean:42-46`).
  `zeroWordCertificate` has orbit `{0}`, span `⊥ ≠ ⊤`. This is exactly `noOrbitLawForZeroCycleClass` and Theorem C0.
* F2 "the universal target is free (or vacuous) at a seed-free live chart" — FALSE: the target is refuted there (C2, C3).
  Model: the record `glmZeroInputs` at `p = 0` of any nonempty world (W08 (d)).
* F3 "GSTHypothesis → positive_cut" — not derivable (B3); no geometric counter-model is claimed.
* F4 (audit of the reduction A3): the paper vanishing uses the classical topology of `X^an`; under the brief it may only
  authenticate an owner-native vanishing statement, which does not exist for arbitrary `V` (OPEN), so "p > dim V is free" is
  GLM-INFERENCE, not Lean.

## 3. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

Imports: `GSTHypothesisBBHSAssembler`, `GSTHodgeTriangularDischarge`, `GSTClassicalHodgeNativeWordFromArbitrarySeed`,
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale`, `GSTCanonicalGenuineFamily`, `GSTHodgeProofSpine`, `GLMSingleWord` (pattern).
```lean
def LiveSeed (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∃ a : codimensionCycles V.X p, H.cycleClass p a ∈ ClassicalHodgeFiber V H p ∧ H.cycleClass p a ≠ 0
def NondegenerateCycleClass (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), ¬ Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) →
    (canonicalGenuineFamilyOf inp V).cycleClass p ≠ 0

theorem deadStratum_iff_eq_bot {V H p} : DeadStratum V H p ↔ ClassicalHodgeFiber V H p = ⊥ := ⋯                 -- A2
theorem deadStratum_of_cohomology_subsingleton {V H p} (h : Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    DeadStratum V H p := ⋯                                                                                        -- A3
theorem exists_cyclic_certificate_of_dead : Subsingleton (ClassicalHodgeFiber V H p) →
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic :=                     -- (a): owner lemma, arrow form
  GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber
theorem not_isKrylovCyclic_of_seedClass_eq_zero {V H p} (hne : ¬ Subsingleton (ClassicalHodgeFiber V H p))
    (C : RealizedCorrespondenceKrylovCertificate V H p) (h0 : H.cycleClass p C.seedCycle = 0) : ¬ C.IsKrylovCyclic := ⋯   -- C0
theorem nativeHodgeSeed_of_isKrylovCyclic {V H p} (hne : ¬ Subsingleton (ClassicalHodgeFiber V H p))
    (C : RealizedCorrespondenceKrylovCertificate V H p) (hc : C.IsKrylovCyclic) :
    GSTClassicalHodgeNativeWordFromArbitrarySeed.NativeHodgeSeed (V := V) (H := H) (p := p) :=
  ⟨C.seedCycle, C.seed_hodge, fun h0 => not_isKrylovCyclic_of_seedClass_eq_zero hne C h0 hc⟩                 -- C1
theorem liveSeed_of_orbitLaw {V H p} (hne : ¬ Subsingleton (ClassicalHodgeFiber V H p)) (h : NativeGSTSingleFoldOrbitLaw V H p) :
    LiveSeed V H p := ⋯                                                                                          -- C1
theorem liveSeed_iff_cycleClass_ne_zero {V H p} (G : GeometricCycleClassSpine V H) :
    LiveSeed V H p ↔ H.cycleClass p ≠ 0 := ⋯                                                                    -- B2
theorem nativeHodgeSeed_of_positive_cut {V H p} [Nonempty V.X] (G : GeometricCycleClassSpine V H) (hp : 0 < p)
    (hlive : ∃ alpha : ClassicalHodgeFiber V H p, alpha ≠ 0)
    (hpos : H.cycleClass p (canonicalApexCutCycle G p) ≠ 0) : Nonempty (GSTClassicalHodgeNativeWordFromArbitrarySeed.NativeHodgeSeed (V := V) (H := H) (p := p)) := ⋯   -- B3
theorem liveSeed_of_GSTHypothesis (data : HodgeDataFamily) (h : GSTHypothesis data) (V) (p : ℕ)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (data V) p)) : LiveSeed V (data V) p := ⋯
theorem nondegenerateCycleClass_of_GSTHypothesis (inp : ClassicalG0Inputs) (h : GSTHypothesis (canonicalGenuineFamilyOf inp)) :
    NondegenerateCycleClass inp := ⋯                                                                             -- C1 family form
theorem not_GSTHypothesis_of_zero_cycleClass_at_live_grade (data : HodgeDataFamily) (V) (p : ℕ)
    (hzero : ∀ a, (data V).cycleClass p a = 0) (hne : ¬ Subsingleton (ClassicalHodgeFiber V (data V) p)) :
    ¬ GSTHypothesis data := ⋯                                                                                   -- C3
-- GLMW62 grade-0 instance (glmZeroInputs_not_GSTHypothesis, GLMW62.lean:91, own hypotheses) is the p := 0 case of the theorem above
```
Owner lemmas to reuse (file:line): `GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber` `GSTHypothesisBBHSAssembler.lean:89-98`;
`GSTHodgeProofSpine.zeroWordCertificate` `GSTHodgeTriangularDischarge.lean:56-71`; `GSTUniversalGenuineClosure.emptyWordSeedCertificate` `:116-130`;
`GSTStratificationGate.emptyWordSeedCertificate` `:187-200`, `DeadStratum` `:123-125`, `ChartHodgeStatement` `:115-118`,
`chartHodgeStatement_of_dead_stratum` `:299-302`; `GSTNativeSingleFoldOrbitLawLanding.isKrylovCyclic_of_subsingleton` `:193-200`;
`RealizedCorrespondenceKrylovCertificate.seed/hodgeOperator/hodgeOrbit/IsKrylovCyclic` `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:78-81/68-75/92-96/123-125`;
`NativeHodgeSeed` `GSTClassicalHodgeNativeWordFromArbitrarySeed.lean:47-51`; `canonical_algebraic_is_hodge` `GSTCanonicalGenuineFamily.lean:321-326`;
`GeometricCycleClassSpine.algebraic_is_hodge` `GSTClassicalHodgeGeometricCycleClassSpine.lean:64-66`; `canonicalApexCutCycle`/`_is_hodge`/`_live_ne_zero_of_positive`
`GSTClassicalHodgeGeometryFirstGlobalPropagation.lean:420-425/429-435/459-470`; `GSTHypothesis` `GSTHodgeProofSpine.lean:15-16`;
`NativeGSTSingleFoldOrbitLaw` `GSTHodgeSingleHypothesisOrbitCore.lean:29-34` (namespace `GSTHodgeSingleHypothesisConditional`);
`noOrbitLawForZeroCycleClass` `GSTHodgeProofScope.lean:14-21`; `word_or_native_trap` `GSTSWordFusion.lean:480-488`;
`zeroCycleClassData` `GSTClassicalHodgeStage2GSemanticRigidity.lean:42-46`; `GLMW51.lean:49,66,101,121,134`; `GLMSingleWord.lean:58-74`.
Mathlib to confirm: `map_zero`, `Submodule.zero_mem`, `top_unique`, `Submodule.span_eq_bot`, `Submodule.top_eq_bot`, `LinearMap.ext_iff`.
