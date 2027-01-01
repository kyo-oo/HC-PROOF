# W40 (E.40) — Independent reproduction of the best result and the exact remaining statement (GLM worker 40)

Labels: OWNER (file:line quoted) / GLM-PROVED (Lean, CI green) / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE (paper) / OPEN.
Mathlib pin `/tmp/mathlib-src/mathlib4-4.33.0-rc2`: present; every Mathlib line below was read there. No lake/lean was run;
every CI cell says "not compiled". Read in full: `GLMProposed/GLMJanAcceptance.lean` (141 lines), `GLMProposed/GLMS37W02.lean`
(149), `GLMProposed/GLMUCW37.lean` (298). `GLMProposed/GLMUCW35.lean`: ABSENT (§6, flag F5).

## 0. Verdict

1. (B1) REPRODUCED a third time on paper (§2, via the quotient `F ⧸ range cl`) and audited line by line (§3). The two Lean files
   state the SAME target (same quantifier order, no `[FiniteDimensional]`, same reading of "independent q"); they differ only in
   typing (owner names vs abstract ℚ-spaces) and in the side-results.
2. The only external engine, Mathlib `Submodule.exists_dual_map_eq_bot_of_notMem` (`Mathlib/LinearAlgebra/Dual/Lemmas.lean:319-326`),
   needs `Projective R (M ⧸ p)`. Over ℚ this holds for EVERY module (`Module.Free.of_divisionRing` + `Module.Projective.of_free`),
   so the bare `inferInstance` in both files is legitimate and no finite-dimensionality is needed (§2.3). Integrally it is false (§6).
3. No GLM file of the campaign is GLM-PROVED: nothing was compiled by any worker (brief rule 1); the files are registered as lake
   roots (`lakefile.toml:2794-2795`, `:2828`), so the integrator (W39) can compile them.
4. The exact remaining statement (§5) is, at every LIVE chart, the owner's `ChartHodgeStatement V H p`, i.e. the rational Hodge
   conjecture at `(X, p)`. It is NECESSARY for the universal target, implied by the orbit law, not sufficient for it, owner-paid on
   dead and monogenic charts, and acquired by no route of either session (W38 §0).
5. Build flag F5: `lakefile.toml:2828` registers `GLMProposed.GLMUCW35`; the file `GLMProposed/GLMUCW35.lean` does not exist.

## 1. Target statement (exact Lean types; OWNER definitions)

```lean
-- OWNER GSTStratificationGate.lean:115-118
def ChartHodgeStatement (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)
-- GLM-PROPOSED GLMJanAcceptance.lean:67-71 (same in GLMS37W02.lean:52-53 with F, C, cl abstract)
def AcceptanceTarget (V) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ α : RationalSingularCohomology H.analytification (2 * p),
    α ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
        q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0
-- GLM-PROPOSED GLMJanAcceptance.lean:78-79
theorem acceptanceTarget_iff_chartHodgeStatement (H) (p) : AcceptanceTarget V H p ↔ ChartHodgeStatement V H p
```
Types (OWNER): `H.cycleClass p : codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p)`
(`GSTGeometricRealizationStage2G.lean:134-137`); `codimensionCycles V.X p : Submodule ℚ (AlgebraicCycle X ℚ)`
(`GSTGeometricRealizationStage2D.lean:42-46`, so `Z` ranges over the coerced subtype: genuine native codim-`p` cycles);
`RationalSingularCohomology` is an abbrev (`GSTGeometricRealizationStage2F.lean:96-98`, `Type`);
`rationalHodgeSubspace D := ((D.ppComponent).restrictScalars ℚ).comap (complexificationMapQ VQ)`
(`GSTGeometricRealizationStage2G.lean:103-109`), a `Submodule ℚ VQ` with `VQ := RationalSingularCohomology analytification (2*p)`.
Main theorem (B1), family form (GLMJanAcceptance.lean:110-114):
`(∀ inp : ClassicalG0Inputs, ∀ p, ∀ W, AcceptanceTarget W (canonicalGenuineFamilyOf inp W) p) ↔ (∀ inp, ∀ W, EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp W))`.

## 2. (a) Third independent derivation of (B1) — GLM-INFERENCE (paper), from scratch

Fix `(V, H, p)`. Write `F := RationalSingularCohomology H.analytification (2*p)`, `C := ↥(codimensionCycles V.X p)`,
`cl := H.cycleClass p : C →ₗ[ℚ] F`, `U := rationalHodgeSubspace (H.hodgeBigrading p) ≤ F`, `K := range cl ≤ F`,
`F* := F →ₗ[ℚ] ℚ`. Statement (A) is `AcceptanceTarget V H p`; statement (H) is `U ≤ K`.

**Step 1 ((H) ⇒ (A)).** Let `α ∈ U`, `q ∈ F*`, `q α ≠ 0`. By (H) there is `Z ∈ C` with `cl Z = α`. Then `q (cl Z) = q α ≠ 0`. ∎

**Step 2 (separating functional, via the quotient).** Suppose `α ∉ K`.
(i) `π := Submodule.mkQ K : F →ₗ[ℚ] F ⧸ K`. Then `π α ≠ 0`, because `π α = 0 ↔ α ∈ K`
(Mathlib `Submodule.Quotient.mk_eq_zero`, `Mathlib/LinearAlgebra/Quotient/Defs.lean:98`).
(ii) `F ⧸ K` is a ℚ-vector space (`AddCommGroup`, `:137` of the same file). A nonzero vector of a ℚ-vector space has a nonzero
linear functional: extend `{π α}` to a basis (Zorn; Mathlib `Module.Free.of_divisionRing`, `Mathlib/LinearAlgebra/Basis/VectorSpace.lean:156-157`,
built from `Basis.extend`) and take the coordinate functional, rescaled so that `φ (π α) = 1`. In Mathlib this is
`Module.Projective.exists_dual_ne_zero` (`Dual/Lemmas.lean:197-198`), which needs `Projective ℚ (F ⧸ K)`.
(iii) `q := φ ∘ₗ π ∈ F*`. Then `q α = φ (π α) ≠ 0`, and for every `Z ∈ C`: `cl Z ∈ K`, so `π (cl Z) = 0` and `q (cl Z) = 0`.

**Step 3 ((A) ⇒ (H)).** If some `α ∈ U` had `α ∉ K`, Step 2 gives `q` with `q α ≠ 0` and `q (cl Z) = 0` for all `Z`;
(A) would give `Z` with `q (cl Z) ≠ 0` — a contradiction. Hence `U ≤ K`. ∎

Consequence: (A) is neither weaker nor stronger than (H); any construction paying (A) at arbitrary `X` IS the rational Hodge
statement at `(X, p)`, and no statement strictly weaker than (H) can pay (A).

### 2.3 The Mathlib lemma: exact signature, hypotheses, availability over ℚ at this pin

```lean
-- Mathlib/LinearAlgebra/Dual/Lemmas.lean:319-322 (verbatim, `open Module` in force; `Dual R M` is an abbrev for `M →ₗ[R] R`, Dual/Defs.lean:62)
theorem Submodule.exists_dual_map_eq_bot_of_notMem
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {p : Submodule R M}
    {x : M} (hx : x ∉ p) (hp' : Projective R (M ⧸ p)) :
    ∃ f : Dual R M, f x ≠ 0 ∧ p.map f = ⊥
```
* Hypotheses: `R` a `Ring` (commutativity NOT required), `M` an additive group with an `R`-module structure, `p ≤ M`, `x ∉ p`, and
  **`hp' : Projective R (M ⧸ p)`**. Its proof (`:323-326`) is Step 2 verbatim: a nonzero functional on `M ⧸ p` (`:326`,
  `Projective.exists_dual_ne_zero R hx` after `mk_eq_zero`), composed with `mkQ` (`:324`).
* Over ℚ at this pin `hp'` is an INSTANCE, for every `M ⧸ p`, finite-dimensional or not: `Module.Free.of_divisionRing`
  (priority 100; `[DivisionRing K] [AddCommGroup V] [Module K V]`, `Mathlib/LinearAlgebra/Basis/VectorSpace.lean:156-157`) gives
  `Module.Free ℚ (M ⧸ p)`; `Module.Projective.of_free` (priority 100; `[Module.Free R P]`, `Mathlib/Algebra/Module/Projective.lean:161-162`)
  gives `Projective ℚ (M ⧸ p)`; `AddCommGroup (M ⧸ p)` is `Submodule.Quotient.addCommGroup` (`Mathlib/LinearAlgebra/Quotient/Defs.lean:137`).
  Typeclass search therefore resolves the bare `inferInstance` of GLMJanAcceptance.lean:53 and GLMS37W02.lean:73.
  No `[FiniteDimensional ℚ F]` is present or needed in either file.
* Axiom cost: `Basis.extend` uses Zorn's lemma, so the expected `#print axioms` line of §3 is `[propext, Classical.choice, Quot.sound]`
  — EXPECTED, not observed (no run).
* Over `ℤ` the lemma is FALSE (§6, counter-model 2): the separation is rational by necessity.

## 3. (b) Line-by-line audit of `GLMJanAcceptance.lean` (J) and `GLMS37W02.lean` (W02)

### 3.1 Mathlib names (all confirmed at the pin)
| Name | Used at | Location |
|---|---|---|
| `Submodule.exists_dual_map_eq_bot_of_notMem` | J:53, W02:73 | Dual/Lemmas.lean:319-326 (§2.3) |
| `Module.Dual` (abbrev) | type of `q` | Dual/Defs.lean:62 — abbrev, so `K.map q` elaborates without unfolding |
| `Submodule.map`, `Submodule.mem_map` (`Iff.rfl`) | J:56, W02:76 | Algebra/Module/Submodule/Map.lean:90-92 |
| `Submodule.mem_bot` | J:58, W02:79 | Algebra/Module/Submodule/Lattice.lean:72-75 — under `variable (R) in`, so `(Submodule.mem_bot ℚ)` is the correct explicit form |
| `LinearMap.range`, `LinearMap.mem_range`, `.mpr/.mp` | J:82,87,89,118,122; W02:77,104,139 | Algebra/Module/Submodule/Range.lean:68 |
| `Set.range` (in owner `IsKrylovCyclic`) | — | core |

### 3.2 Owner names (all confirmed in the working tree)
| Name | Used at | Location |
|---|---|---|
| `SmoothProjectiveComplexScheme` | J:62 | GSTProjectiveOverC.lean:75 |
| `HodgeBigradedBettiData` (`.analytification`, `.hodgeBigrading`, `.cycleClass`) | J:67-71 | GSTGeometricRealizationStage2G.lean:126-137 |
| `RationalSingularCohomology` | J:68,70 | GSTGeometricRealizationStage2F.lean:96-98 |
| `rationalHodgeSubspace` | J:69 | GSTGeometricRealizationStage2G.lean:103-109 |
| `codimensionCycles` | J:71 | GSTGeometricRealizationStage2D.lean:42-46 |
| `ChartHodgeStatement` | J:79 | GSTStratificationGate.lean:115-118 (docstring cites `:115`, correct) |
| `NativeGSTSingleFoldOrbitLaw` | J:95 | GSTHodgeSingleHypothesisOrbitCore.lean:29-34 |
| `exactHodge_of_one_GST_fold_orbit` | J:97,131 | GSTHodgeSingleHypothesisOrbitCore.lean:40-45 |
| `EveryHodgeClassIsRationalAlgebraic` | J:114,130 | GSTClassicalHodgeExactClayStatement.lean:49-54 (`variable {V}` :43, `(H)` :44) |
| `HodgeDataFamily`, `GSTHypothesis` | J:101-102 | GSTHodgeProofSpine.lean:13, :15-16 |
| `ClassicalG0Inputs`, `canonicalGenuineFamilyOf` | J:111-114 | GSTCanonicalGenuineFamily.lean:189, :296-299 |
Imports J:31-35: all five files exist. Opens J:37-40: all nine namespaces exist (`GSTHodgeProofSpine` is declared at
GSTHodgeProofSpine.lean:11; `GSTHodgeSingleHypothesisConditional` at GSTHodgeSingleHypothesisConditional.lean:39 and is not referenced
by name in J — redundant; harmless if reachable, deletable otherwise). W02 imports `Mathlib` only (W02:31) and uses no owner name.

### 3.3 Fragile-looking steps and robust alternatives
| Where | Step | Why it works / risk | Robust alternative |
|---|---|---|---|
| J:56, W02:76 | `have hmem : q z ∈ K.map q := ⟨z, hz, rfl⟩` | anonymous constructor on `∈` through `Membership`/`SetLike`; works because `Submodule.mem_map` is `Iff.rfl` (Map.lean:90-92); Mathlib's own proofs at Dual/Lemmas.lean:345-346, :362-363 rewrite first | `Submodule.mem_map.mpr ⟨z, hz, rfl⟩` |
| J:57, W02:78 | `rw [hqmap] at hmem` | motive `fun s => q z ∈ s`, not dependent; the LHS `K.map q` is syntactically identical to the lemma's `p.map f` (both from the same `q : Dual ℚ M`, abbrev) | keep |
| J:81 | `intro hacc α hα` on goal `ChartHodgeStatement V H p` | unfolds a default-reducibility `def` and `≤`; standard | keep; J:82 `show …` is redundant but harmless |
| J:84-86 | `exists_functional_vanishing_on (LinearMap.range (H.cycleClass p)) hαK` then `hacc α hα q hqα` | instances `[AddCommGroup M] [Module ℚ M]` on `M := RationalSingularCohomology …` and the `q : Dual ℚ M` vs `M →ₗ[ℚ] ℚ` of `AcceptanceTarget` come from the same typeclass search on the same abbrev — no mismatch found | keep |
| J:87 | `LinearMap.mem_range.mpr ⟨Z, rfl⟩` | `Range.lean:68`; `RingHomSurjective (RingHom.id ℚ)` instance | keep |
| J:90, J:98, W02:105 | `⟨Z, by rw [hZ]; exact hq⟩` | `hZ : H.cycleClass p Z = α` (from `mem_range.mp`), motive `fun x => q x ≠ 0` | keep; avoid `hZ ▸ hq` (direction-fragile) |
| J:97, J:131 | `exactHodge_of_one_GST_fold_orbit h p α hα` | the OWNER theorem has ONE explicit argument, `(h)`, and returns the `def` `EveryHodgeClassIsRationalAlgebraic H`; `p α hα` apply through the def (application elaboration unfolds it) | `(exactHodge_of_one_GST_fold_orbit h) p α hα` |
| J:102-103 | `acceptanceTarget_of_orbitLaw V (data V) (h V) p` | section `variable (V)` (J:62) occurs in the return type only, hence is the leading explicit argument | keep |
| J:117, J:120 | `(… W _ p).mp (h inp p W)`; `rw [acceptanceTarget_iff_chartHodgeStatement]` | LHS binds `∀ inp p W`, RHS `∀ inp W (∀ p …)`: swapped by `intro`; the `rw` rewrites the whole goal (trivial motive) | `(acceptanceTarget_iff_chartHodgeStatement W _ p).mpr` |
| J:130 | `fun p α hα => …` against the def `EveryHodgeClassIsRationalAlgebraic` | lambda elaborated against an unfolded def | keep |
| W02:99-100 | `by_contra hα; … exists_detector_of_notMem_range cl hα` | `hα : ¬ (α ∈ range cl)` vs expected `α ∉ range cl`: defeq (`Not`) | keep |
| W02:140 | `rw [← hc]; exact hq0 c` on goal `q α = 0` | rewrites the single `α`; hazard only if `α` occurred elsewhere in the goal | `calc q α = q (cl c) := by rw [hc]; _ = 0 := hq0 c` |
| both | `rintro rfl` | NOT used in either file | — |
| both | universes | W02 `{F C : Type*}`; J `M : Type` (owner `VQ : Type`); lemma is `{R M : Type*}` | none |
| both | `#print axioms` (J:135-140, W02:143-148) | info only; expected `[propext, Classical.choice, Quot.sound]` | — |
Scan: no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` in J, W02, GLMUCW37, GLMS37W14, GLMS37W16.

### 3.4 Differences between the two statements
1. Quantifier order: IDENTICAL, `∀ α, α ∈ U → ∀ q, q α ≠ 0 → ∃ Z, q (cl Z) ≠ 0` (J:68-71, W02:53). (W38's
   `UniversalAcquisition`, W38:255-258, binds `∀ q, ∀ α : ↥U`; equivalent because the binders are independent.)
2. `[FiniteDimensional]`: in NEITHER file; needed by NEITHER (§2.3).
3. "Independent q": NEITHER file formalises "independent". `q` is an arbitrary `→ₗ[ℚ] ℚ` subject only to `q α ≠ 0`. The equivalence
   (A) ⟺ (H) holds BECAUSE `q` is unrestricted (§6, counter-model 3); "independent" is read as "not constrained by the construction".
4. Typing: J is owner-typed and proves orbit-law consequences (J:94-103), the universal family iff (J:110-122) and
   `hodge_of_GSTHypothesis_canonical` (J:127-131); W02 is abstract (`F C : Type*`) and adds the Hahn–Banach "blind-detector" form
   (W02:130-141). J's Hodge side is the OWNER def; W02 defines its own `HodgeSlice` (W02:59).
5. Instantiation: with `F, C, cl, U` as in §2, `GLMS37W02.AcceptanceTarget U cl` and `GLMS37W02.HodgeSlice U cl` unfold to
   `GLMJanAcceptance.AcceptanceTarget V H p` and `ChartHodgeStatement V H p` literally (all three are defs over the same owner terms),
   so `GLMS37W02.acceptance_iff_hodge_slice (rationalHodgeSubspace (H.hodgeBigrading p)) (H.cycleClass p)` IS the statement of J:78-79.
   The two proofs (J:80-90, W02:97-105) are the same six-line argument; §2 is a third, written from the quotient.
6. Label of both files: GLM-PROPOSED (unchecked); registered at `lakefile.toml:2794-2795`.

## 4. (c) Audit of `GLMUCW37.lean` (B2) — GLM-PROPOSED, unchecked; `GLMUCW35.lean` ABSENT

* Imports (GLMUCW37.lean:25-29) exist. `exists_cyclic_certificate_of_subsingleton_fiber` lives in `GSTHypothesisBBHSAssembler`
  (not imported directly) but `GSTStratificationGate.lean` imports `GSTHypothesisBBHSAssembler`, so it is reachable. Opens (:31-34):
  `GSTClassicalHodgeFiberedCosmology` (GSTClassicalHodgeFiberedCosmology.lean:40), `GSTHypothesisBBHSAssembler` (:78) exist.
* Owner names, all confirmed: `RealizedCorrespondenceKrylovCertificate` with fields `seedCycle : codimensionCycles V.X p` and
  `seed_hodge : H.cycleClass p seedCycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)` (GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean,
  structure; exactly the two components of `LiveSeed`); `hodgeOperator` (:68); `seed C := ⟨H.cycleClass p C.seedCycle, C.seed_hodge⟩`;
  `hodgeOrbit | 0 => C.seed | n+1 => C.hodgeOperator (C.hodgeOrbit n)` (:92-96, DEFINITIONAL, so the `zero`/`show` steps of :66-69
  are valid); `IsKrylovCyclic := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` (:123-125, definitional, so `hcyc'` at :96 is `hcyc`);
  `ClassicalHodgeFiber := rationalHodgeSubspace (H.hodgeBigrading p)` (abbrev, GSTClassicalHodgeFiberedCosmology.lean:44-47);
  `DeadStratum V H p := Subsingleton (ClassicalHodgeFiber V H p)` (GSTStratificationGate.lean:123-125, DEFINITIONAL, so
  `Or.inl hsub` :237 and `exists_cyclic_certificate_of_subsingleton_fiber hdead` :253 typecheck); `MonogenicStratum` (:130-135);
  `exists_cyclic_certificate_of_monogenic_stratum` (:232-241), `chartHodgeStatement_of_dead_stratum` (:299-303),
  `chartHodgeStatement_of_monogenic_stratum` (:322-326); `canonicalGenuineFamilyOf_cycleClass` (GSTCanonicalGenuineFamily.lean:310-313, `rfl`),
  `canonical_algebraic_is_hodge` (:321-326, via `inp.spine V`); `exactHodge_of_one_GST_fold_orbit`; `GSTHypothesis`, `HodgeDataFamily`.
* Mathlib names, all confirmed: `not_subsingleton_iff_nontrivial` (Logic/Nontrivial/Defs.lean:107, a `lemma`),
  `Nontrivial.exists_ne` (:61, `[Nontrivial α] (x)`, dot-notation use at :50 is right), `Submodule.span_le` (LinearAlgebra/Span/Defs.lean:82),
  `Submodule.mem_bot` (Lattice.lean:74), `Submodule.mem_top` (Lattice.lean:143, `@[simp] lemma`), `LinearMap.ext_iff` (generated by
  `@[ext] LinearMap.ext`, Algebra/Module/LinearMap/Defs.lean:224-226), `Subtype.ext` (core, implication form — used so at the pin,
  e.g. Mathlib/Order/Category/NonemptyFinLinOrd.lean:213), `Submodule.coe_zero` (Algebra/Module/Submodule/Defs.lean:275, `rfl`, so
  `↑(0 : ↥U) ≡ 0`).
* Fragile steps: (i) :98 `rw [← hcyc', …] at hmem` rewrites `⊤` backwards — the first match fixes `R M` and the instances, so it is
  safe here, but it is the classic `⊤`-pattern hazard; robust: `have hbot : (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p)) = ⊥ := by
  rw [← hcyc']; exact span_hodgeOrbit_eq_bot_of_seedCycle_eq_zero C h0` then `exact ha ((Submodule.mem_bot ℚ).mp (by rw [hbot]; exact Submodule.mem_top))`.
  (ii) :83 `rintro x ⟨n, rfl⟩` — a `rfl`-pattern on a variable introduced in the same `rintro` (safe); robust
  `intro x hx; obtain ⟨n, rfl⟩ := (Set.mem_range).mp hx`. (iii) :64 `Subtype.ext h0` needs `↑C.seed ≡ H.cycleClass p C.seedCycle`
  (owner `seed` def) — holds. (iv) :180-183 double `Classical.byContradiction` — fine.
* Content: §0-§2 (:46-183) reproduce the OWNER's own inline step (`GSTNativeSingleFoldOrbitLawLanding.lean:276-299`, same `show`,
  `rintro x ⟨n, rfl⟩`, `mem_top` idioms). All statements are NECESSARY conditions (`liveSeed_of_GSTHypothesis_canonical` :140-145,
  `cycleClass_ne_zero_of_GSTHypothesis_canonical` :150-157, `LiveSeed ↔ cycleClass p ≠ 0` :172-183) or refutations (:189-228), or free
  cases assembled from owner theorems (:249-275). No acquisition (its own header :21-23). Consistent with W33-live-seeds.md §0.
* (B3) bank arithmetic: `GLMUCW35.lean` ABSENT. Session-037's files `GLMS37W14.lean` (superincreasing weights, `decode_injective_fin`,
  `one_shot`, `pow_superincreasing`), `GLMS37W16.lean` (the 2-dimensional symplectic model `B`, `A = span {β}`, `cl = id`,
  `alpha_not_algebraic`) and `GLMS37W35.lean` (`diag_*`, `shift_*`, `dual_expansion`) are `import Mathlib` only, abstract, unchecked;
  not audited line by line here (budget) — they involve no owner name.

## 5. (d) The EXACT remaining statement (owner Lean) — GLM-PROPOSED name, GLM-INFERENCE relations

```lean
def RemainingAcquisition (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ¬ Subsingleton (ClassicalHodgeFiber V H p) → ChartHodgeStatement V H p
```
Honest universal form (W38 §d End 1): `∀ inp : ClassicalG0Inputs, Genuine inp → ∀ V p, RemainingAcquisition V (canonicalGenuineFamilyOf inp V) p`.
Logical relations (all at one chart `(V, H, p)`):
* EQUIVALENT to `ChartHodgeStatement V H p` — the dead case is OWNER-paid (`chartHodgeStatement_of_dead_stratum`, GSTStratificationGate.lean:299-303),
  so the restriction to live charts removes nothing.
* EQUIVALENT to `AcceptanceTarget V H p` (B1, §2-3; GLM-PROPOSED J:78-90) and to W38's detector form `UniversalAcquisition V H p` (W38:255-258).
* IMPLIED BY `NativeGSTSingleFoldOrbitLaw V H` (OWNER `exactHodge_of_one_GST_fold_orbit`, GSTHodgeSingleHypothesisOrbitCore.lean:40-45,
  at grade `p`), hence by `GSTHypothesis data` at `H = data V` and by `GSTHypothesis (canonicalGenuineFamilyOf inp)` at
  `H = canonicalGenuineFamilyOf inp V`. So it is NECESSARY for the universal target at every live chart.
* NOT sufficient for the orbit law (OPEN): `ChartHodgeStatement` gives one cycle per Hodge class; `IsKrylovCyclic` demands ONE
  certificate whose orbit spans the fibre. The gap `ChartHodgeStatement V H p → ∃ C, C.IsKrylovCyclic` is open for fibres of rank ≥ 2 (W37 §5).
* IMPLIES the W33 necessary conditions: `→ (¬ Subsingleton U → LiveSeed V H p)` (take `a ≠ 0` in `↥U`, its cycle `Z`:
  `cl Z = ↑a ≠ 0` and `∈ U`); for the canonical family `LiveSeed ↔ cycleClass p ≠ 0` under the OWNER spine law
  `canonical_algebraic_is_hodge` (GLMUCW37.lean:172-183). So `RemainingAcquisition` is strictly stronger than the campaign's
  necessary conditions and strictly weaker than the orbit law.
* Owner-paid cases: dead — `DeadStratum V H p → ChartHodgeStatement V H p` (Gate:299-303) and `→ ∃ C, C.IsKrylovCyclic`
  (`GSTHypothesisBBHSAssembler.lean:89-91`); monogenic — `MonogenicStratum V H p → ChartHodgeStatement V H p` (Gate:322-326) and
  `→ ∃ C, C.IsKrylovCyclic` (Gate:232-241). No live chart of rank ≥ 2 is paid by any route of either session (W38 §0.1-2).
Classical meaning. For `X := V.X` smooth projective over ℂ and `0 < p ≤ dim X`: `rationalHodgeSubspace (H.hodgeBigrading p)` is the
pullback of the complex `H^{p,p}` summand under `complexificationMapQ` (`GSTGeometricRealizationStage2G.lean:103-109`;
`mem_rationalHodgeSubspace_iff : … ↔ complexificationMapQ VQ alpha ∈ D.ppComponent`, `Iff.rfl`, `:111-118`), i.e. the rational
`(p,p)` classes `Hdg^{2p}(X(ℂ))_ℚ`; `codimensionCycles V.X p` is the ℚ-space of rational algebraic cycles supported in coheight `p`
(`GSTGeometricRealizationStage2D.lean:42-46`); for the canonical family `H.cycleClass p` is the classical cycle-class map (the `c₁`
of `𝒪(W)` for Cartier `W`, extended ℚ-linearly). So `RemainingAcquisition V H p` at a live chart says: every rational Hodge class of
type `(p,p)` on `X` is a ℚ-combination of classes of algebraic cycles of codimension `p` on `X` — THE RATIONAL HODGE CONJECTURE AT
`(X, p)`. The owner's ledger (GSTCanonicalGenuineFamily.lean:246-248, OWNER): "This is the map whose surjectivity onto the rational
`(p,p)` classes is the Hodge conjecture; the map itself is classical and must NOT be assumed surjective here."
Consequently the campaign's literal universal target (`GSTHypothesis (canonicalGenuineFamilyOf inp)` for arbitrary honest `inp`)
requires the Hodge conjecture at every live `(X, p)`; no acquisition is possible without it, and the unrestricted `∀ inp` form is
refutable because `ClassicalG0Inputs` does not exclude the zero cycle class (W38 §d End 2; GLMUCW37.lean:211-218).

## 6. Counter-models and failed identities

1. Seed-free live chart (W33 C3; GLMUCW37.lean:189-206): `U ≠ ⊥` and `cl = 0` at one grade `p`. Then `ChartHodgeStatement V H p` is
   FALSE (any `a ≠ 0` in `U` is not in `range cl = ⊥`), so `RemainingAcquisition`, `AcceptanceTarget` and `GSTHypothesis data` all fail
   there. Smallest model: `F = ℚ`, `U = ⊤`, `C = 0`, `cl = 0`.
2. Integral separation fails (why §2.3 is ℚ-specific): `R = ℤ`, `M = ℤ`, `p = 2ℤ`, `x = 1`: `x ∉ p`, but `p.map f = ⊥` forces
   `2 f 1 = 0`, so `f 1 = 0` for every `f`; `Projective ℤ (ℤ ⧸ 2ℤ)` is false.
3. "Independent q" as an unrestricted quantifier: `F = ℚ²`, `K = ℚ·e₁`, `α = e₂`, detector set `Q = {q₁}` with `q₁ (x) = x₁`. Then
   `q₁ α = 0`, so `∀ q ∈ Q, q α ≠ 0 → …` holds VACUOUSLY while `α ∉ K`. Any restriction of the detector set that stops separating
   `K` from `α` weakens the target below (H); both files quantify over ALL of `F*`, which is exactly why (A) ⟺ (H).
4. Failed identity (not a route): `ChartHodgeStatement V H p → ∃ C, C.IsKrylovCyclic` is not derivable from the campaign's lemmas
   for rank ≥ 2 (W37 §5); the orbit law is strictly stronger than the remaining statement.
5. Flags. F5 (build): `lakefile.toml:2828` registers `GLMProposed.GLMUCW35`; `GLMProposed/GLMUCW35.lean` does not exist in the
   working tree. F6 (docstring): GLMS37W02.lean:17 cites `GLMJanAcceptance.lean:83` for `AcceptanceTarget V H p`; the def is at :67-71.

## 7. (e) Reproduction table

| Result | Independent derivations (count, where) | Lean files | CI state | Verdict |
|---|---|---|---|---|
| (B1) `AcceptanceTarget V H p ↔ ChartHodgeStatement V H p` (+ family form, + blind-detector form) | 3: GLMJanAcceptance.lean:78-90 (owner-typed); GLMS37W02.lean:94-105, :130-141 (abstract); W40 §2 (paper, quotient) | GLMJanAcceptance.lean (141 lines), GLMS37W02.lean (149 lines) | not compiled (registered lakefile.toml:2794-2795; no run seen) | Reproduced. Statements identical (§3.4); separator hypotheses available over ℚ with no `[FiniteDimensional]`; no fragile step found that fails |
| (B2) live-seed necessity and grade-local refutation | 2: W33-live-seeds.md §b-c (paper); GLMUCW37.lean:46-240 (Lean), mirroring OWNER GSTNativeSingleFoldOrbitLawLanding.lean:276-299 | GLMUCW37.lean (298 lines) | not compiled (registered lakefile.toml:2828) | Audited, consistent; all names resolve; necessary conditions and free cases only, no acquisition |
| (B3) bank arithmetic (decode, dominance, fixed schedule) | session-037 only: GLMS37W14/W16/W35 (abstract, `import Mathlib`) | GLMUCW35.lean ABSENT | not compiled | NOT reproduced here (budget; no owner name involved); build flag F5 |
| Universal target `GSTHypothesis (canonicalGenuineFamilyOf inp)`, honest `inp` | 0 | none | — | OPEN; requires §5 (Hodge strength) plus the cyclic-certificate gap |

## 8. Candidate Lean statement for the integrator (GLM-PROPOSED, unchecked; owner imports as GLMJanAcceptance.lean:31-35)

```lean
namespace GLMUC40
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2G
open GSTClassicalHodgeExactClayStatement GSTStratificationGate GSTCanonicalGenuineFamily
open GSTClassicalHodgeFiberedCosmology GSTHypothesisBBHSAssembler GSTHodgeProofSpine

/-- The exact remaining statement at one chart: on a live chart, the owner's p-slice of the rational Hodge statement. -/
def RemainingAcquisition (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ¬ Subsingleton (ClassicalHodgeFiber V H p) → ChartHodgeStatement V H p

theorem remainingAcquisition_iff_chartHodgeStatement (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) : RemainingAcquisition V H p ↔ ChartHodgeStatement V H p := by
  constructor
  · intro h
    by_cases hdead : DeadStratum V H p
    · exact chartHodgeStatement_of_dead_stratum hdead
    · exact h hdead
  · intro hcl hlive; exact hcl

/-- Necessary for the universal target: the orbit law pays it (OWNER `exactHodge_of_one_GST_fold_orbit`). -/
theorem remainingAcquisition_of_orbitLaw (H : HodgeBigradedBettiData V)
    (h : NativeGSTSingleFoldOrbitLaw V H) (p : ℕ) : RemainingAcquisition V H p := fun _ =>
  (GLMJanAcceptance.acceptanceTarget_iff_chartHodgeStatement V H p).mp
    (GLMJanAcceptance.acceptanceTarget_of_orbitLaw V H h p)

/-- It implies the W33 necessary condition (live seed at every live chart). -/
theorem liveSeed_of_remainingAcquisition (H : HodgeBigradedBettiData V) (p : ℕ)
    (h : RemainingAcquisition V H p) (hne : ¬ Subsingleton (ClassicalHodgeFiber V H p)) : GLMUC37.LiveSeed V H p := by
  obtain ⟨a, ha⟩ := GLMUC37.not_subsingleton_iff_exists_ne_zero.mp hne
  obtain ⟨Z, hZ⟩ := LinearMap.mem_range.mp ((remainingAcquisition_iff_chartHodgeStatement V H p).mp h hne a a.2)
  exact ⟨Z, hZ ▸ a.2, fun h0 => ha (Subtype.ext (hZ.trans h0))⟩
end GLMUC40
```
Integrator notes. `liveSeed_of_remainingAcquisition` uses `GLMUC37` (import `GLMProposed.GLMUCW37`) and `GLMJanAcceptance`; the
`▸`/`Subtype.ext` steps are the ones to check first on compilation (robust form: rewrite with `hZ : H.cycleClass p Z = ↑a` by `rw`).
No new axiom, no `sorry`, no changed target; `RemainingAcquisition` is a NAME for the owner's statement restricted to live charts.
