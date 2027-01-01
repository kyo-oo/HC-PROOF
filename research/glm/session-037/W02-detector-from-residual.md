# W02 — Detector from a residual Hodge direction; acceptance ⇔ Hodge slice  (GLM session 037)

## Assignment
Boss task A.2 in abstract form: from `α ∈ U`, `α ∉ range cl`, construct a detector
`q : F →ₗ[ℚ] ℚ` vanishing on `range cl` with `q α ≠ 0`; prove the acceptance target is
equivalent to the Hodge slice. Files: `GLMProposed/GLMS37W02.lean` (new), this report.
`GLMProposed/GLMJanAcceptance.lean` was not touched (another worker's repair target).

## Answer in one sentence
The detector exists (separation lemma, through Mathlib's `Submodule.exists_dual_map_eq_bot_of_notMem`),
and `∀ α ∈ U, ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c, q (cl c) ≠ 0` is provably EQUIVALENT to
`U ≤ LinearMap.range cl`; therefore any construction which, for ARBITRARY smooth projective `X`,
returns a genuine codimension-`p` cycle read by every detector `q` with `q α ≠ 0` is exactly the
rational Hodge statement at `(X, p)` — neither weaker nor stronger.
Label: **ABSTRACT-LEAN-UNCHECKED** (Lean written, never compiled); content **REDUCED** + **HODGE-STRENGTH**.

## Exact statements relied on (file:line, quoted)
1. Mathlib v4.33.0-rc2, `Mathlib/LinearAlgebra/Dual/Lemmas.lean:319-322`, read from the raw source at
   tag `v4.33.0-rc2` (it sits inside `namespace Submodule`; `Dual R M` is `Module.Dual R M`):
   ```lean
   theorem exists_dual_map_eq_bot_of_notMem
       {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {p : Submodule R M}
       {x : M} (hx : x ∉ p) (hp' : Projective R (M ⧸ p)) :
       ∃ f : Dual R M, f x ≠ 0 ∧ p.map f = ⊥
   ```
   Conjunct order is `f x ≠ 0` first; the explicit `Projective` argument is supplied by `inferInstance`
   exactly as the repository does.
2. Repository usages (owner files, CI-compiled):
   * `GSTRelativeGramTrace.lean:102-103` — `obtain ⟨f, hfx, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance`
     (ℚ-world, after `intro x hx` / `by_contra hn` on a `≤` goal at `:100-101`).
   * `GSTNativeComplexAxisContact.lean:33-34` — `obtain ⟨g, hgu, hgspan⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance`,
     then `rw [hgspan, Submodule.mem_bot] at hm` (`:38`).
3. Owner definition mirrored, `GSTStratificationGate.lean:115-118`:
   `def ChartHodgeStatement (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
   rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
4. Acceptance target mirrored, `GLMProposed/GLMJanAcceptance.lean:83-89` (GLM-proposed, CI-red on four
   fixable errors, repair assigned elsewhere):
   `∀ α : RationalSingularCohomology H.analytification (2 * p), α ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
   ∀ q : … →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0`.
5. `GSTGeometricRealizationStage2G.lean:134-136`: `cycleClass : ∀ p : Nat, codimensionCycles V.X p →ₗ[ℚ]
   RationalSingularCohomology analytification (2 * p)` — the cycle-class map IS a ℚ-linear map out of the
   ℚ-space of genuine cycles, so the abstract theorem instantiates verbatim.
6. `LinearMap.mem_range` (`.mp` at `GSTTelescopeComposite.lean:85`, `.mpr` at `GSTChartHCArbitraryLive.lean:190`);
   `Submodule.mem_bot` (111 matching lines in the repository).
7. F1 (BRIEF §3), `research/glm/january-closure/W-A-acceptance-reduction.md`: the same reduction in the
   owner's vocabulary; this note re-derives it as Mathlib-only Lean.

## Result
Setting: `F`, `C` ℚ-vector spaces, `cl : C →ₗ[ℚ] F`, `U : Submodule ℚ F`.

**Lemma (separation).** If `α ∉ LinearMap.range cl` then there is `q : F →ₗ[ℚ] ℚ` with
`(∀ c : C, q (cl c) = 0) ∧ q α ≠ 0`.
*Proof.* Apply item 1 with `p := LinearMap.range cl`: `q` with `q α ≠ 0` and
`(LinearMap.range cl).map q = ⊥`. For every `c`, `q (cl c)` lies in `(LinearMap.range cl).map q = ⊥`,
so `q (cl c) = 0`. ∎

**Theorem.** `(∀ α : F, α ∈ U → ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c : C, q (cl c) ≠ 0) ↔ U ≤ LinearMap.range cl`.
*Proof.* (←) Given `α ∈ U`, choose `c` with `cl c = α`; then `q (cl c) = q α ≠ 0` for every `q` with `q α ≠ 0`.
(→) Let `α ∈ U`. If `α ∈ LinearMap.range cl` we are done; otherwise the lemma gives `q` with `q ∘ cl = 0`
and `q α ≠ 0`, and the target returns `c` with `q (cl c) ≠ 0` — contradicting `q (cl c) = 0`. ∎

**Corollary (blind-detector / Hahn–Banach form).** The target holds at `(U, cl)` iff every `q` with
`q ∘ cl = 0` satisfies `q = 0` on `U`.

**Instantiation at a chart `(V, H, p)`.** `C := codimensionCycles V.X p`, `F := RationalSingularCohomology H.analytification (2 * p)`,
`cl := H.cycleClass p`, `U := rationalHodgeSubspace (H.hodgeBigrading p)`. The left side is exactly
`AcceptanceTarget V H p` (item 4) and the right side exactly `ChartHodgeStatement V H p` (item 3).

**Consequence (HODGE-STRENGTH, stated plainly).** Let Φ be any construction which, for ARBITRARY smooth
projective `X` — every `V` with every admissible `H` — every rational Hodge ticket
`α ∈ rationalHodgeSubspace (H.hodgeBigrading p)` and every detector `q` with `q α ≠ 0`, returns a genuine
codimension-`p` cycle `Z : codimensionCycles V.X p` with `q (H.cycleClass p Z) ≠ 0`. Then at every such
`(V, H, p)` every rational Hodge class is the class of a genuine cycle: `ChartHodgeStatement V H p` holds.
Conversely, wherever `ChartHodgeStatement V H p` holds, such a Φ exists trivially (return a cycle
representing `α`). So "return a genuine cycle read by every detector" is the rational Hodge statement at
`(X, p)`. Nothing in this note produces such a cycle; the equivalence only identifies what producing one means.

Scope caveats (so the label is exact):
* The equivalence concerns the quantified statement (for ALL `α ∈ U` and ALL `q`). A cycle for ONE ticket
  and ONE detector says only `q (cl Z) ≠ 0` and is strictly weaker.
* The equivalence is at one chart and one `p`; the universal claim is its family version.
* The separation uses classical logic (`Projective` instance via choice); the detector is not canonical.

## Lean file
`GLMProposed/GLMS37W02.lean` — 148 lines, `import Mathlib` only, no repository import. Label:
**ABSTRACT-LEAN-UNCHECKED** (written in a sandbox with no Lean toolchain; never compiled).
Theorems: `exists_detector_of_notMem_range` (separation lemma), `acceptance_iff_hodge_slice` (MAIN,
fully explicit binders), `acceptance_of_hodge_slice`, `hodge_slice_of_acceptance`,
`acceptanceTarget_iff_hodgeSlice` (named definitions `AcceptanceTarget`, `HodgeSlice`),
`acceptance_iff_blind_detectors`; `#print axioms` for all six (expected `[propext, Classical.choice, Quot.sound]`).
Every Mathlib identifier used (`Submodule.exists_dual_map_eq_bot_of_notMem`, `LinearMap.range`,
`LinearMap.mem_range`, `Submodule.mem_bot`, `Submodule.map`) occurs in a `.lean` file of this repository;
the separation lemma's signature was checked against the `v4.33.0-rc2` source. Residual CI risks:
`refine ⟨q, ?_, hqα⟩` passes a `Module.Dual ℚ F` where `F →ₗ[ℚ] ℚ` is expected (definitional unfolding,
as in both repository usages); `intro α hαU` on a `≤` goal follows `GSTRelativeGramTrace.lean:100`.

## Places that supply the wanted cycle under another name
None found for arbitrary `X` (consistent with F5). Conditional suppliers only:
`exactHodge_of_one_GST_fold_orbit` / `finiteRationalCombination_of_one_GST_fold_orbit`
(`GSTHodgeProofSpine.lean:22-26`) return a genuine cycle for a Hodge class FROM a cyclic orbit certificate,
i.e. under the hypothesis `NativeGSTSingleFoldOrbitLaw V H`; the degenerate datum of F4
(`zeroCycleClassSpine`) supplies nothing (range `⊥`, so only `U = 0` passes).

## Slice audit
No slice assigned to W02.

## Repair notes
None assigned (`GLMJanAcceptance.lean` belongs to another worker; untouched).

## What remains
1. Compile `GLMProposed/GLMS37W02.lean` on CI (matrix `verify-glm-proposed-mathlib`); until that job is
   green the file stays ABSTRACT-LEAN-UNCHECKED.
2. The repository-typed bridge `AcceptanceTarget V H p ↔ ChartHodgeStatement V H p`
   (`GLMProposed/GLMJanAcceptance.lean:95`) is this proof in the owner's vocabulary; its repair is assigned elsewhere.
3. The geometric content is untouched and OPEN — it is the Hodge conjecture slice. The surviving statement,
   with every quantifier, is:
   `∀ V : SmoothProjectiveComplexScheme, ∀ H : HodgeBigradedBettiData V, ∀ p : ℕ, ChartHodgeStatement V H p`
   (or its restriction to `canonicalGenuineFamilyOf inp` for genuine records). By F4 the literal statement over
   ALL records `inp : ClassicalG0Inputs` is believed FALSE (zero cycle-class datum); the honest open statement is
   restricted to records satisfying G0-A…G0-D. No detector-side argument weakens it: by the theorem above, any
   proof of the acceptance target at `(V, H, p)` IS a proof of `ChartHodgeStatement V H p`.
