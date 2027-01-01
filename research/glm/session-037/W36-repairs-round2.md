# W36 — CI repairs, round 2 (GLM session 037)

All repaired files below are `LEAN-UNCHECKED`: there is no Lean toolchain in this sandbox, nothing was
compiled. They stay `LEAN-UNCHECKED` until CI passes on the commit containing them. Evidence: CI run
53099410139 (commit 58c25b32), logs under `work/ci-logs/run3/`. No statement was changed; no
`sorry`/`admit`/`native_decide`/`axiom`/`opaque` introduced (grep-checked). Every Mathlib identifier
used below occurs in an owner `.lean` file of this repository (grep-verified; owner files compile on CI).

## 1. `GLMProposed/GLMS37W17.lean` (Mathlib-only) — REPAIRED, confidence HIGH

* Error (`:91:4`): `apply Submodule.span_le.mpr` could not unify with the goal
  `∀ x ∈ Submodule.span ℚ (Set.range fun n => (W ^ n) u), W x ∈ K`.
* Diagnosis from the goal state (context: `h : ¬(∀ x ∈ span, W x ∈ K)`, `no : ∀ n, (W ^ n) u ∈ K`
  after `by_contra no; push_neg at no; apply h`): the goal is a `∀ … ∈` statement, not a `≤`, so
  `span_le.mpr` cannot be applied. Moreover — and this differs from the brief's suggested repair —
  this theorem has NO hypothesis `hW : ∀ x ∈ K, W x ∈ K` (its statement is
  `(∃ n, (W ^ n) u ∉ K) ↔ ¬(∀ x ∈ span (orbit), W x ∈ K)`), so `exact hW x (hspan x hx)` is not
  available. What is true here: the orbit span is `W`-invariant because `W` sends the generator
  `(W ^ n) u` to the generator `(W ^ (n + 1)) u`; invariance plus `span ≤ K` gives the goal.
* Exact edit (replaces former lines 90–94, inside `escape_forces_noninvariance`):
  ```lean
    apply h
    have hspan : Submodule.span ℚ (Set.range fun n : ℕ => (W ^ n) u) ≤ K := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact no n
    have hinv : Submodule.span ℚ (Set.range fun n : ℕ => (W ^ n) u) ≤
        Submodule.comap W (Submodule.span ℚ (Set.range fun n : ℕ => (W ^ n) u)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      have hn : (W ^ (n + 1)) u ∈ Submodule.span ℚ (Set.range fun m : ℕ => (W ^ m) u) :=
        Submodule.subset_span ⟨n + 1, rfl⟩
      rw [pow_succ', Module.End.mul_apply] at hn
      exact Submodule.mem_comap.mpr hn
    intro x hx
    exact hspan (Submodule.mem_comap.mp (hinv hx))
  ```
* Identifiers: `Submodule.span_le.mpr` + `rintro _ ⟨n, rfl⟩` (`GSTProductRadixGraphOrbit.lean:118-120`),
  the whole `span ≤ comap f span` shape (`GSTPositiveDimensionalLawLanding.lean:274-281`, copied),
  `Submodule.mem_comap` (`.mpr` ibid. `:280`; `rw` form in `research/pin/.../RingTheory_Ideal_Operations.lean:122`),
  `pow_succ'`, `Module.End.mul_apply` (`GSTVandermondeKrylov.lean:212`; also line 84 of this same
  theorem, which already compiled). Applying a `≤`-proof as a function is the owner idiom
  (`GSTQuantaFluxClosure.lean:33`).

## 2. `GLMProposed/GLMW53.lean` (Mathlib-only) — REPAIRED, confidence MEDIUM-HIGH

* Errors (`:155:16`, `:159:25`, `:161:19`) in `finrank_past_eq`, `succ i` branch.
* Diagnosis from the goal state: the context showed `this✝ : FiniteDimensional ℚ ↥(past x (i + 1))` and
  NO instance for `↥(past x i)` (the pre-`cases` `haveI` became the `(i+1)` instance after `cases i`),
  and the goal of `lower` was `i + 1 < finrank ℚ ↥(past x (i+1))` — so `rw [prev]` (which looks for
  `finrank ↥(past x i)`) cannot match the goal. Three consequences: (a) `rw [prev]` must be done on the
  hypothesis, not the goal; (b) `Submodule.finrank_add_le_finrank_add_finrank (past x i) _` needs
  `FiniteDimensional ℚ ↥(past x i)` (error 159); (c) error 161 asks for `Module.Finite ℚ ↥(past x i ⊔ ℚ ∙ x (i+1))`.
* Exact edit (replaces the former `succ i` block up to and including `lower`): four `FiniteDimensional`
  instances, all via `Submodule.finiteDimensional_of_le` because every module sits inside `U`
  (`[FiniteDimensional ℚ U]`, `hU : past x n ≤ U`):
  ```lean
          have hi_le : i ≤ n := by omega
          have h_i : past x i ≤ U := (past_mono x hi_le).trans hU
          have hleU : past x (i+1) ≤ U := (past_mono x hi).trans hU
          have hxU : x (i+1) ∈ U := hleU (Submodule.subset_span ⟨i+1, le_rfl, rfl⟩)
          have hsingle : (ℚ ∙ x (i+1)) ≤ U :=
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxU)
          haveI : FiniteDimensional ℚ (past x i) := Submodule.finiteDimensional_of_le h_i
          haveI : FiniteDimensional ℚ (past x (i+1)) := Submodule.finiteDimensional_of_le hleU
          haveI : FiniteDimensional ℚ (ℚ ∙ x (i+1)) :=
            Submodule.finiteDimensional_of_le hsingle
          haveI : FiniteDimensional ℚ (past x i ⊔ ℚ ∙ x (i+1)) :=
            Submodule.finiteDimensional_of_le (sup_le h_i hsingle)
          have prev : ... := ih i (Nat.lt_succ_self i) (by omega)          -- unchanged
          have hlt : ... := past_lt_past x (hf i (by omega))                -- unchanged
          have hne : ... := by ...                                            -- unchanged
          have lower : i + 1 < Module.finrank ℚ (past x (i+1)) := by
            have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
            rw [prev] at hlt'
            exact hlt'
  ```
  The `upper` block is unchanged.
* Identifiers: `Submodule.finrank_lt_finrank_of_lt` with only the larger module's instance
  (`GSTQuantaFluxClosure.lean:32-35`, same `past` idiom), `finiteDimensional_of_le` (ibid. `:33`),
  `finrank_add_le_finrank_add_finrank` (`GSTChamberRankInequality.lean:275`), `finrank_mono`
  (`GLMRulingFold.lean:93`), `Set.singleton_subset_iff` (`GSTNativeActualMixedBranchBank.lean:50`),
  `sup_le` (line 125 of this file). Residual risk: the exact instance arguments of
  `finrank_add_le_finrank_add_finrank` were inferred from the error order (no Mathlib source in the
  sandbox), which is why all four instances are supplied explicitly; a redundant `haveI` is harmless.

## 3. `GLMProposed/GLMW52.lean` (repo-typed) — REPAIRED, confidence MEDIUM-HIGH

* Error 1 (`:203:16`, `introN failed`): after `intro alpha` the goal is the single-binder-free statement
  `{ cycleOperator := S, cohomologyOperator := P ∘ₗ proj, .. }.cohomologyOperator alpha ∈ Hodge (p + 1)`;
  the bullet had `intro alpha _` and the `_` had nothing to introduce. Edit: `· intro alpha`, then a
  definitional `show (P ∘ₗ (LinearMap.range (cl p)).projection Q hQ) alpha ∈ Hodge (p + 1)` so the
  following `rw [LinearMap.comp_apply, ← hZ, hPZ]` sees `LinearMap.comp` (the structure projection of an
  explicit constructor reduces by `isDefEq`, which `show` uses). Rest of the bullet unchanged.
* Error 2 (`:310:10`): `failed to synthesize Module ℚ (RationalSingularCohomology (g0A_analytification_unconditional V) 0)`
  at `Submodule.mem_top` after `rw [rationalHodgeSubspace_eq_top_of_degree_zero _]`. The instance IS
  declared globally (`GSTGeometricRealizationStage2F.lean:104-108`, for any `A : AnalytificationData V`),
  so the failure is an instance-resolution problem with the CONCRETE analytification term — exactly what
  the owner documents at `GSTDegenerateFamilyRefutation.lean:207-217` ("stated with a VARIABLE Hodge datum
  so instance resolution mirrors the green per-world idiom"). Edit: replaced the three tactic lines by the
  owner's packaged lemma, and added `import GSTDegenerateFamilyRefutation` (owner module; no GLM import
  inside it, so no cycle; `GLMProposed/GLMW62.lean` already imports it):
  ```lean
    have ha : arbitraryFundamentalClass V (g0A_analytification_unconditional V) ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf degenerateInputs V).hodgeBigrading 0) :=
      GSTDegenerateFamilyRefutation.mem_rationalHodgeSubspace_of_degree_zero
        (canonicalGenuineFamilyOf degenerateInputs V)
        (arbitraryFundamentalClass V (g0A_analytification_unconditional V))
  ```
  This needs the definitional equality
  `(canonicalGenuineFamilyOf degenerateInputs V).analytification = g0A_analytification_unconditional V`
  (`canonicalGenuineHodgeDataOf ... |>.analytification` → `degenerateInputs.analytification V`), which is
  the same defeq the original `have ha` type already required and passed.

## 4. `GLMProposed/GLMJanW11.lean`, `GLMProposed/GLMJanW16.lean` — NOT ATTEMPTED (budget)

Run 3 (same commit) still shows W11: 9 errors (incl. a syntax error `:191:17 unexpected token '·'`,
`coprime_of_jet_contrast` misapplied at `:175`, unsolved goals at `:64`, `:184`, `:296`, `:330`, `:338`,
`:366`) and W16: 23 errors (incl. 5 unknown constants `threeMark_interaction`, `silent_under_word`,
`silent_under_products`, `witness_target_true`, `Submodule.mem_bot.mp`, a parse error `:99:10`, stuck
typeclass problems at `:291`, `:300`, `:311`, `:551-552`, `:611`, `:614`). These are not smallest-edit
repairs; they need their own worker with the full error bodies. Logs: `work/ci-logs/run3/GLMProposed.GLMJanW11/full.log`,
`.../GLMProposed.GLMJanW16/full.log`.

## Summary

| module | errors in run 3 | status | confidence |
|---|---|---|---|
| GLMS37W17.lean | 1 | repaired (span ≤ comap W span, then ≤ K) | high |
| GLMW53.lean | 3 (one root cause) | repaired (4 instances + `rw [prev] at hlt'`) | medium-high |
| GLMW52.lean | 2 | repaired (`intro alpha` + `show`; owner degree-0 lemma; +1 import) | medium-high |
| GLMJanW11.lean | 9 | not attempted | — |
| GLMJanW16.lean | 23 | not attempted | — |

Files touched: `GLMProposed/GLMS37W17.lean`, `GLMProposed/GLMW53.lean`, `GLMProposed/GLMW52.lean`, this report.
