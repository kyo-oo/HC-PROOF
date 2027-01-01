# W37 — Wire the surviving acceptance reduction into the universal signature (GLM session 037)

## Assignment
Repair the CI-red, repo-typed file `GLMProposed/GLMJanAcceptance.lean` (reduction
`AcceptanceTarget V H p ↔ ChartHodgeStatement V H p`) without changing any statement, and state
what is still free for the canonical family `canonicalGenuineFamilyOf inp`.

## Answer in one sentence
The four CI errors are repaired by two edits (one `open`, one helper proof rewritten on the
owner-verified Mathlib lemma `Submodule.exists_dual_map_eq_bot_of_notMem`); no statement changed;
the single free statement left for the canonical family is
`∀ inp V p, ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p`.   Label: `LEAN-UNCHECKED`

## Exact statements relied on (file:line, quoted)
* `GSTStratificationGate.lean:115-118` — `def ChartHodgeStatement (V) (H) (p : ℕ) : Prop := rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`
* `GSTClassicalHodgeExactClayStatement.lean:49-53` — `def EveryHodgeClassIsRationalAlgebraic : Prop := ∀ p : Nat, ∀ alpha : RationalSingularCohomology H.analytification (2 * p), alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = alpha`
* `GSTHodgeSingleHypothesisOrbitCore.lean:40-42` — `theorem exactHodge_of_one_GST_fold_orbit (h : NativeGSTSingleFoldOrbitLaw V H) : EveryHodgeClassIsRationalAlgebraic H`
* `GSTGeometricRealizationStage2D.lean:42` — `noncomputable def codimensionCycles (X : Scheme.{u}) (p : Nat) : Submodule ℚ (AlgebraicCycle X ℚ)`, in `namespace GSTGeometricRealizationStage2D` (`:31`); owner files open it (`GSTStratificationGate.lean:96`, `GSTCanonicalGenuineFamily.lean:141`).
* `GSTCanonicalGenuineFamily.lean:162-173` — `canonicalGenuineHodgeDataOf … where analytification := analytification V | hodgeBigrading := hodgeBigrading V | cycleClass := cycleClass V`; `:296-299` — `def canonicalGenuineFamilyOf (inp : ClassicalG0Inputs) : GSTHodgeProofSpine.HodgeDataFamily := fun V => canonicalGenuineHodgeDataOf inp.analytification inp.hodgeBigrading inp.cycleClass V`
* Mathlib lemma as used by the owner (CI green): `GSTNativeComplexAxisContact.lean:34` `obtain ⟨g, hgu, hgspan⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance` (ℂ) and `GSTRelativeGramTrace.lean:103-107` (ℚ): `obtain ⟨f, hfx, hmap⟩ := … hn inferInstance; have hmem : f y ∈ (LinearMap.range (gramOperator z)).map f := ⟨y, hy, rfl⟩; rw [hmap] at hmem; exact (Submodule.mem_bot ℚ).mp hmem`.

## Result
### Repair notes (CI log `work/ci-logs/GLMJanAcceptance.log`, lines 13034-13057)
Diagnosis from the log body: `Submodule.Quotient.mk K` has type `Submodule ℚ M ⧸ ?m` — in this Mathlib
`Submodule.Quotient.mk` is the quotient-class constructor taking the *element*, so `K` was taken as
the element and the result applied to `α`/`z` ("Function expected"). The owner's quotient map is
`Submodule.mkQ K` and the owner's iff lemma takes an explicit `K`: `(Submodule.Quotient.mk_eq_zero K).mp h`
(`GSTNativeComplementDualRemoval.lean:19`, `GSTClassicalHodgeAtomicAnnihilator.lean:66-67`).

Exact edits (`git diff`: 11 insertions, 28 deletions; verified against `HEAD` = working copy before edit):
1. Line 38 `open`: added `GSTGeometricRealizationStage2D` → fixes `87:24 Unknown identifier codimensionCycles` (namespace was never opened in this file; same open as the owner's `GSTStratificationGate.lean:96`).
2. Deleted the helper `exists_functional_ne_zero` (now unused; it had no CI error, nothing in the repo imports this file for it — `GLMW53.lean`, `GLMJanW13.lean`, `GLMJanW16.lean` carry their own copies) and removed its `#print axioms` line.
3. Rewrote the proof of `exists_functional_vanishing_on` (signature unchanged) on Mathlib's `Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance` (owner form, ℚ case verified in `GSTRelativeGramTrace.lean`): `hqα : q α ≠ 0`, `hqmap : K.map q = ⊥`; for `z ∈ K`, `⟨z, hz, rfl⟩ : q z ∈ K.map q`, rewrite by `hqmap`, `(Submodule.mem_bot ℚ).mp` gives `q z = 0`. This removes the two "Function expected" errors (`64:13`, `70:16`), the unknown name `71:6` (`Submodule.Quotient.mk_eq_zero.mpr` — wrong: the lemma has an explicit `K`), and a latent one: the old line 72 `rw […, Submodule.mkQ_apply, hz0, …]` rewrote the goal to the `Quotient.mk` form before `rw [hz0]` (whose side is `Submodule.mkQ K z`), a mismatch CI never reached.
4. Nothing else changed: `AcceptanceTarget`, all five theorems, the header and the `#print axioms` lines of the theorems are byte-identical to `HEAD`.

Residual risk, stated honestly: the conclusion shape of the Mathlib lemma (`∃ f, f x ≠ 0 ∧ p.map f = ⊥`) is read off its two CI-green owner usages (`hfx (hspan hx)` closes `False` with `hspan hx : f x = 0`; `rw [hmap]` rewrites `(range …).map f`); the Mathlib source is not in this sandbox, so it is verified only through those usages. The CI warnings at `106:17/106:26` (`rw [hZ]` does nothing) are attributed to error recovery from the unknown `codimensionCycles` and should disappear; if they persist, replace `by rw [hZ]; exact hq` (two places) by `by simp only [hZ]; exact hq`.

### Public declarations of the repaired file (quoted)
```lean
theorem exists_functional_vanishing_on {M : Type*} [AddCommGroup M] [Module ℚ M]
    (K : Submodule ℚ M) {α : M} (hα : α ∉ K) :
    ∃ q : M →ₗ[ℚ] ℚ, (∀ z ∈ K, q z = 0) ∧ q α ≠ 0
def AcceptanceTarget (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ α : RationalSingularCohomology H.analytification (2 * p),
    α ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
        q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0
theorem acceptanceTarget_iff_chartHodgeStatement (H : HodgeBigradedBettiData V) (p : ℕ) :
    AcceptanceTarget V H p ↔ ChartHodgeStatement V H p
theorem acceptanceTarget_of_orbitLaw (H : HodgeBigradedBettiData V)
    (h : NativeGSTSingleFoldOrbitLaw V H) (p : ℕ) : AcceptanceTarget V H p
theorem acceptanceTarget_of_GSTHypothesis {data : HodgeDataFamily} (p : ℕ)
    (h : GSTHypothesis data) : AcceptanceTarget V (data V) p
theorem universal_acceptance_iff_universal_hodge :
    (∀ inp : ClassicalG0Inputs, ∀ p : ℕ, ∀ W : SmoothProjectiveComplexScheme,
        AcceptanceTarget W (canonicalGenuineFamilyOf inp W) p) ↔
      (∀ inp : ClassicalG0Inputs, ∀ W : SmoothProjectiveComplexScheme,
        EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp W))
theorem hodge_of_GSTHypothesis_canonical (inp : ClassicalG0Inputs)
    (h : GSTHypothesis (canonicalGenuineFamilyOf inp)) (W : SmoothProjectiveComplexScheme) :
    EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp W)
```
(`V : SmoothProjectiveComplexScheme` is the section `variable`.)

## Lean file (if any)
`GLMProposed/GLMJanAcceptance.lean` — declarations above; `#print axioms` kept for all six theorems.
Label: `LEAN-UNCHECKED` — repaired in a sandbox without Lean; the file has never been compiled in this
form and only CI (job `verify-glm-proposed-repo`, target `GLMProposed.GLMJanAcceptance`) can confirm it.

## Places that supply the wanted cycle under another name
* `GSTHodgeSingleHypothesisOrbitCore.lean:40` `exactHodge_of_one_GST_fold_orbit` — supplies `Z` from the hypothesis `NativeGSTSingleFoldOrbitLaw V H` (one cyclic certificate per `p`), i.e. from a hypothesis strictly stronger than the target (BRIEF F3), not from free data.
* `GSTGeometricRealizationStage2D.lean:130` `hodge_class_has_codimension_cycle` and `:139` `codimension_hodge_subspace_le_cycleClass_range` — supply the cycle only inside a supplied structure `R : CodimensionHodgeRealization N p X Coh`, whose fields (`hodge`, `cycleClass`, injective `encode`, `basisCycle`) already pack the wanted surjectivity; no instance is constructed for arbitrary `V`.
* `GSTUniversalGenuineClosure.lean:387-391` `universal_GSTHypothesis_of_inputs` (quoted in BRIEF §2) — `GSTHypothesis (canonicalGenuineFamilyOf inp)` from two hypotheses `hC1`, `hC2`; it is a hypothesis route, and it gives the target through `acceptanceTarget_of_GSTHypothesis`.
* none found that constructs a cycle for arbitrary `X` from free data (BRIEF F5).

## What remains
The one free statement to supply, in the owner's vocabulary (`ChartHodgeStatement`, `GSTStratificationGate.lean:115-118`):
```lean
∀ inp : ClassicalG0Inputs, ∀ V : SmoothProjectiveComplexScheme, ∀ p : ℕ,
  ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p
```
Unfolded (`canonicalGenuineHodgeDataOf` sets `hodgeBigrading := inp.hodgeBigrading V`, `cycleClass := inp.cycleClass V`):
`∀ inp V p, rationalHodgeSubspace (inp.hodgeBigrading V p) ≤ LinearMap.range (inp.cycleClass V p)`,
equivalently for every rational Hodge class `α ∈ rationalHodgeSubspace (inp.hodgeBigrading V p)` of
`RationalSingularCohomology (inp.analytification V) (2 * p)` a genuine `Z : codimensionCycles V.X p`
with `inp.cycleClass V p Z = α`.

By `acceptanceTarget_iff_chartHodgeStatement` this is EQUIVALENT to the wanted
`∀ inp V p, AcceptanceTarget V (canonicalGenuineFamilyOf inp V) p`, not merely sufficient. It is the
rational Hodge statement at `(X, p)`: it says that every rational class of Hodge type `(p,p)` on
`X = V.X` (the rational `(p,p)` Hodge subspace of `H^{2p}(X^an, ℚ)`) is the cycle class of a genuine
codimension-`p` algebraic cycle on that very `X`, i.e. that the cycle-class map is surjective onto the
rational `(p,p)` classes — which the owner's ledger names "the Hodge conjecture" (`GSTCanonicalGenuineFamily.lean:246-248`).

Two honest caveats. (a) The statement is `HODGE-STRENGTH`: on arbitrary `X` it is the chart Hodge statement
itself, so no construction can supply it without Hodge-theoretic input; the owner grades the inputs
G0-B, G0-C, G0-D `classical-unimplemented` (`:64, :74, :88`). (b) Quantified over ALL records `inp` it
is believed false (BRIEF F4: a degenerate zero cycle-class record satisfies the spine laws, and then
the range is `0`), so the supply must arrive as a hypothesis on `inp` — the owner's own route
`hC1 : canonical_fiber_finiteness inp`, `hC2 : canonical_live_chart_discharge inp` — or as a
construction of a non-degenerate record; the refutations `GLMW52.lean`, `GLMW62.lean` are CI-red.
