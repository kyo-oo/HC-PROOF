# W37 (E.37) — Wire the surviving constructions into the universal signature (GLM worker 37)

Labels: OWNER (quoted, file:line) / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE (paper) / OPEN.
Tree read: `136ef5b9` on `glm53/universal-gst-word` (working tree; `git status` clean except this campaign's files).
No lake/lean was run. Lean file: `GLMProposed/GLMUCW37.lean` (297 lines, namespace `GLMUC37`, GLM-PROPOSED/unchecked).
Mathlib names were checked by grep in the pinned source `/tmp/mathlib-src/mathlib4-4.33.0-rc2`, not by compilation.

## 0. Verdict

Everything the campaign produced that can be wired into `GSTHypothesis (canonicalGenuineFamilyOf inp)` is of one of two kinds:
a NECESSARY CONDITION on that hypothesis (§2, §3 below) or a FREE CASE of it (§4). Nothing here is an acquisition:
for no record `inp` does this file prove `GSTHypothesis (canonicalGenuineFamilyOf inp)` except records whose canonical
family is dead or monogenic at EVERY chart (a hypothesis, not a constructed record).

## 1. Target statements (exact Lean types; all in `namespace GLMUC37`, `{V} {H} {p}` section variables)

`U := ClassicalHodgeFiber V H p` (OWNER `GSTClassicalHodgeFiberedCosmology.lean:44-48`), `cl := H.cycleClass p`
(OWNER field, `GSTGeometricRealizationStage2G.lean:126-137`). Notation `H' := canonicalGenuineFamilyOf inp V`.

| # | Declaration | Statement | Role |
|---|---|---|---|
| 0 | `not_subsingleton_iff_exists_ne_zero` | `¬ Subsingleton M ↔ ∃ a : M, a ≠ 0` | Mathlib bridge |
| 1a | `hodgeOrbit_eq_zero_of_seedCycle_eq_zero (C) (h0 : cl C.seedCycle = 0)` | `∀ n, C.hodgeOrbit n = 0` | **(1) orbit-zero lemma** |
| 1b | `span_hodgeOrbit_eq_bot_of_seedCycle_eq_zero (C) (h0)` | `Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊥` | (1) |
| 1c | `not_isKrylovCyclic_of_seedCycle_eq_zero (hne) (C) (h0)` | `¬ C.IsKrylovCyclic` | (1) |
| d | `LiveSeed V H p : Prop` | `∃ a : codimensionCycles V.X p, cl a ∈ rationalHodgeSubspace (H.hodgeBigrading p) ∧ cl a ≠ 0` | def |
| 2a | `liveSeed_of_isKrylovCyclic (hne) (C) (hcyc : C.IsKrylovCyclic)` | `LiveSeed V H p` | **(2)** certificate form |
| 2b | `liveSeed_of_cyclic_certificate (hne) (h : ∃ C, C.IsKrylovCyclic)` | `LiveSeed V H p` | **(2)** p-slice form (as asked) |
| 2c | `liveSeed_of_GSTHypothesis (h : GSTHypothesis data) (V) (p) (hne)` | `LiveSeed V (data V) p` | **(2)** family form (as asked) |
| 2d | `liveSeed_of_GSTHypothesis_canonical (inp) (h) (V) (p) (hne)` | `LiveSeed V H' p` | (2) universal signature |
| 2e | `cycleClass_ne_zero_of_GSTHypothesis_canonical (inp) (h) (V) (p) (hne)` | `H'.cycleClass p ≠ 0` | necessary condition |
| 2f | `inputCycleClass_ne_zero_of_GSTHypothesis_canonical (inp) (h) (V) (p) (hne)` | `inp.cycleClass V p ≠ 0` | necessary condition, record field |
| 2g | `liveSeed_iff_cycleClass_ne_zero_canonical (inp) (V) (p)` | `LiveSeed V H' p ↔ H'.cycleClass p ≠ 0` | W33 B2 |
| 3a | `not_exists_cyclic_of_zero_cycleClass (hne) (hzero : ∀ a, cl a = 0)` | `¬ (∃ C, C.IsKrylovCyclic)` | **(3)** p-slice (as asked) |
| 3b | `not_GSTHypothesis_of_zero_cycleClass_at_live_grade (V) (p) (hzero) (hne)` | `¬ GSTHypothesis data` | (3) family |
| 3c | `not_GSTHypothesis_canonical_of_zero_cycleClass_at_live_grade (inp) (V) (p) (hzero) (hne)` | `¬ GSTHypothesis (canonicalGenuineFamilyOf inp)` | **(3)** record form (as asked) |
| 3d | `not_GSTHypothesis_canonical_of_zero_inputCycleClass (inp) (V) (p) (hzero : ∀ a, inp.cycleClass V p a = 0) (hne)` | `¬ GSTHypothesis (canonicalGenuineFamilyOf inp)` | (3) record field |
| 3e | `chart_trichotomy (V) (H) (p)` | `DeadStratum V H p ∨ LiveSeed V H p ∨ ¬ (∃ C, C.IsKrylovCyclic)` | W33 C2 |
| 4a | `exists_cyclic_certificate_of_dead_or_monogenic (h : DeadStratum V H p ∨ MonogenicStratum V H p)` | `∃ C, C.IsKrylovCyclic` | **(4)** combined free case |
| 4b | `chartHodgeStatement_of_dead_or_monogenic (h)` | `ChartHodgeStatement V H p` | (4) |
| 4c | `GSTHypothesis_canonical_of_dead_or_monogenic (inp) (h : ∀ V p, DeadStratum V H' p ∨ MonogenicStratum V H' p)` | `GSTHypothesis (canonicalGenuineFamilyOf inp)` | (4) universal signature |

`hne : ¬ Subsingleton (ClassicalHodgeFiber V H p)` throughout; every theorem has a `#print axioms` line (19 theorems).

## 2. Names with file:line (all read in the working tree)

OWNER, imported roots (each registered exactly once as a lake root: `lakefile.toml:2137, :934, :197, :2146, :2145`):
`GSTHodgeProofSpine`, `GSTHodgeSingleHypothesisOrbitCore`, `GSTGeometricRealizationStage2G`, `GSTCanonicalGenuineFamily`,
`GSTStratificationGate` (the import list of the parallel session's `GLMJanAcceptance.lean:31-35`).
* `GSTHypothesis`, `HodgeDataFamily` — `GSTHodgeProofSpine.lean:15-16`, `:13`.
* `NativeGSTSingleFoldOrbitLaw V H := ∀ p, ∃ C, C.IsKrylovCyclic` — `GSTHodgeSingleHypothesisOrbitCore.lean:29-34`.
* `RealizedCorrespondenceKrylovCertificate` `:51-62`; `hodgeOperator : Module.End ℚ U` `:68-75`; `seed = ⟨cl C.seedCycle, _⟩` `:78-81`;
  `hodgeOrbit 0 = C.seed`, `hodgeOrbit (n+1) = C.hodgeOperator (C.hodgeOrbit n)` `:92-96`; `IsKrylovCyclic := span ℚ (range C.hodgeOrbit) = ⊤` `:123-125`
  — all `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean`.
* `canonicalGenuineFamilyOf` `GSTCanonicalGenuineFamily.lean:296-299`; `ClassicalG0Inputs` `:189`;
  `canonicalGenuineFamilyOf_cycleClass … := rfl` `:310-313`; `canonical_algebraic_is_hodge` `:321-326` (spine law, used by 2g).
* `ChartHodgeStatement` `GSTStratificationGate.lean:115-118`; `DeadStratum` `:123-125`; `MonogenicStratum` `:130-135`;
  `exists_cyclic_certificate_of_monogenic_stratum` `:232-241`; `chartHodgeStatement_of_dead_stratum` `:299-303`;
  `chartHodgeStatement_of_monogenic_stratum` `:322-326`.
* `GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber` — `GSTHypothesisBBHSAssembler.lean:89-98`
  (certificate `GSTHodgeProofSpine.zeroWordCertificate`, `GSTHodgeTriangularDischarge.lean:56-71`).
* `codimensionCycles` — `GSTGeometricRealizationStage2D.lean:42`; `rationalHodgeSubspace`, `HodgeBigradedBettiData` — `GSTGeometricRealizationStage2G.lean:103-109`, `:126`.

OWNER, NOT imported (lake root `lakefile.toml:933`, but outside the owner's active import cone: it imports
`GSTHypothesisSpanningCompilerFace`, see the restatement note `GSTHypothesisBBHSAssembler.lean:23-29`): the twins in
`GSTNativeSingleFoldOrbitLawLanding.lean` — `hodgeOrbit_zero_ne_zero_of_isKrylovCyclic` `:276-299` (its inline induction `:281-289`
is the proof of 1a; its span step `:290-295` is 1b), `exists_nonzero_algebraic_hodge_class_of_isKrylovCyclic` `:310-323` (= 2a with
`hlive : ∃ a : U, a ≠ 0`), `exists_nonzero_algebraic_hodge_class_of_law` `:328-337` (= 2b), `native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights` `:241-262`.
No standalone `∀ n, C.hodgeOrbit n = 0` lemma exists in the owner tree; 1a is the standalone form of the owner's inline step.
`GSTHodgeProofSpine.noOrbitLawForZeroCycleClass` — `GSTHodgeProofScope.lean:14-21` (needs the zero class at ALL grades).

Mathlib (pinned `v4.33.0-rc2` source): `not_subsingleton_iff_nontrivial` `Mathlib/Logic/Nontrivial/Defs.lean:107`; `exists_ne` `:61`;
`Submodule.span_le` `Mathlib/LinearAlgebra/Span/Defs.lean:82`; `Submodule.mem_bot` `Mathlib/Algebra/Module/Submodule/Lattice.lean:74`;
`Submodule.mem_top` `:143`; `Submodule.coe_zero := rfl` `Mathlib/Algebra/Module/Submodule/Defs.lean:275` (behind `Subtype.ext h0`);
`LinearMap.zero_apply := rfl` `Mathlib/Algebra/Module/LinearMap/Defs.lean:793` (behind the definitional pass `⇑(0 : _ →ₗ[ℚ] _) a ≡ 0`);
`LinearMap.ext` `:225-227` and its generated `LinearMap.ext_iff` (used by pinned Mathlib itself, `Mathlib/Algebra/Module/LinearMap/Basic.lean:145`).
Verified but NOT used: `Submodule.span_eq_bot` `Span/Defs.lean:535`, `Set.range_const` `Mathlib/Data/Set/Image.lean:869` (after `hzero n`
the range is not syntactically `range (fun _ => 0)`; the owner's `span_le` route needs no range congruence).
NOT in the pinned source: `Submodule.top_eq_bot` (W33 asked to confirm it; it does not exist), hence the `mem_top` + `rw` route.

## 3. Proofs (dependencies)

* 1a: `C.seed = 0` by `Subtype.ext h0`; induction on `n`, `change C.hodgeOperator (C.hodgeOrbit n) = 0` (definitional equation of
  `hodgeOrbit`), `rw [ih]`, `map_zero` — the owner's inline step (`GSTNativeSingleFoldOrbitLawLanding.lean:281-289`).
* 1b: `le_antisymm`, `Submodule.span_le`, `rintro x ⟨n, rfl⟩`, `hzero n`, `Submodule.mem_bot` (owner `:290-295`).
* 1c: `a ≠ 0` from `hne` (row 0); `a ∈ ⊤` (`Submodule.mem_top`); `rw [← hcyc', 1b] at hmem` gives `a ∈ ⊥` (owner `:296-299`).
* 2a: witness `⟨C.seedCycle, C.seed_hodge, fun h0 => 1c hne C h0 hcyc⟩` (owner `:310-323`). 2b-2d: unboxing.
* 2e: `LinearMap.ext_iff.mp h0 a` from a zero cycle-class map contradicts the live seed of 2d. 2f: definitional (`rfl` receipt `:310-313`).
* 2g: forward is 2e; backward: if no live seed, the spine law `canonical_algebraic_is_hodge` makes every class zero, so `cl = 0` by `LinearMap.ext`.
* 3a: contrapositive of 2a. 3b-3d: apply 3a at `(V, p)` to the certificate that `GSTHypothesis data` supplies at that slice.
* 3e: `by_cases` on `Subsingleton U` and on `LiveSeed V H p`; the third case is 3a.
* 4a: `rcases`; dead → `exists_cyclic_certificate_of_subsingleton_fiber`; monogenic → `exists_cyclic_certificate_of_monogenic_stratum`.
  4b: same split over `chartHodgeStatement_of_dead_stratum` / `_monogenic_stratum`. 4c: `fun V p => 4a (h V p)`.
Residual CI risks (honest): the `change` in 1a and the definitional passes in 2f/3d and in `Or.inl hsub` (unfolding `DeadStratum`) were not compiled.

## 4. What each theorem means for the universal signature — NECESSARY CONDITION ONLY

* 2d/2e/2f: `GSTHypothesis (canonicalGenuineFamilyOf inp)` FORCES, at every chart `(V, p)` with a non-subsingleton rational fibre,
  a native cycle `a` of `V.X` with `cl a ≠ 0`, and (owner spine law) forces `inp.cycleClass V p ≠ 0`. Consequence (W33 C4): any theorem
  `… → GSTHypothesis (canonicalGenuineFamilyOf inp)` must carry a hypothesis implying this nonvanishing; the record type does not (`ClassicalG0Inputs`, `:189`).
  `LiveSeed` is the first nontrivial case of `ChartHodgeStatement V H p` (`GSTStratificationGate.lean:115-118`): strictly weaker in general,
  EQUIVALENT on fibres of rank ≤ 1 (GLM-INFERENCE).
* 3c/3d: a record with `inp.cycleClass V p = 0` at ONE live chart `(V, p)` REFUTES the universal signature (grade-local: one weight, one world).
  Combined with 2g: for the canonical family, at a live chart, `GSTHypothesis` ⟹ `cl ≠ 0` ⟹ `LiveSeed`; `cl = 0` ⟹ `¬ GSTHypothesis`.
* 3e: a seed-free live chart is never a free case of the p-slice law.
* 4a-4c: the only free cases: dead (`U` subsingleton) and monogenic (`U = ℚ · cl Z`) charts, by the owner's two theorems.
  4c is a SUFFICIENT condition on a record; its hypothesis is not shown to hold for any record with a live chart of rank ≥ 2.

## 5. What is NOT proved

* ACQUISITION: `GSTHypothesis (canonicalGenuineFamilyOf inp)` is not proved for any record with a live chart of rank ≥ 2 (OPEN, the general case).
* SEED CONSTRUCTION: no `a` with `cl a ≠ 0` is constructed for the canonical family; 2g reduces this to the nonvanishing of the record's
  `cycleClass` field, which is a named hypothesis of the owner (`positive_cut`, W33 B3), not a theorem.
* SUFFICIENCY: `LiveSeed` does not imply cyclicity (W34 M2: `E = U = ℚ²`, `cl Z = e₁`, licence `{0}`).
* Vanishing `H^{2p}(X^an, ℚ) = 0` for `p > dim X` (so `p > dim V` is not free in Lean); the acceptance equivalence is NOT restated here
  (it is `GLMJanAcceptance.acceptanceTarget_iff_chartHodgeStatement`, `GLMProposed/GLMJanAcceptance.lean:78`, LEAN-UNCHECKED); 4b supplies its
  right-hand side on the free strata only.
* Integrator actions not done here (owner files): register `GLMProposed.GLMUCW37` in `lakefile.toml` (`GLMProposedLib`, `:2786-2823`) and in the
  CI matrix (`.github/workflows/glm-universal-gst.yml:144`).

## 6. Counter-models (quoted from W33, not reproved)

* M0: `E = ℚ`, `U = ⊤`, `cl = 0` (`zeroCycleClassData`, `GSTClassicalHodgeStage2GSemanticRigidity.lean:42`): the chart is live, the zero
  certificate has orbit span `⊥ ≠ ⊤` (1c), and the record is refuted at that grade by 3b/3c.
* "The universal target is free at a seed-free live chart" — FALSE (3e): such a chart refutes the p-slice law.
