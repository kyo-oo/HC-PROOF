# R1 — Mathlib-only repairs, round 1 (GLM session 037, repair worker R1)

Scope: the six Mathlib-only GLM modules that were CI-red in run 53105773707 (commit 78c8c28f).
Status label of every file is unchanged: `ABSTRACT-LEAN-UNCHECKED`. Nothing was compiled locally
(no Lean toolchain in this sandbox, campaign law); every fix below is checked by reading the
Mathlib v4.33.0-rc2 source at the tag (fetched from raw.githubusercontent.com, grep only) and by
grep against CI-compiled owner files. CI is the only arbiter.

Base: branch `glm53/universal-gst-word`, commit 78c8c28f (the six files were byte-identical to it
before editing). No git writes were made; the edits sit in the working tree.

## Verification performed before reporting

* Prohibited tokens (`sorry|admit|native_decide|axiom`) in code lines: 0 hits in all six files
  (`#print axioms` lines are kept; they merely mention the word).
* Imports: `import Mathlib` only, in all six files.
* `#print axioms` line counts before → after: W35 19→19, W20 17→17, W23 13→13, W13 10→10,
  W11 11→11, W22 11→11. Declaration names: identical sets in all six files (21/22/14/10/11/13).
* Header comment blocks and the label `ABSTRACT-LEAN-UNCHECKED` are untouched.
* New Mathlib identifiers used, each attested either in a CI-compiled owner file or in the
  tagged Mathlib source: `Module.End.mul_apply`, `RingHom.id_apply`, `LinearMap.ext`,
  `LinearMap.smul_apply`, `LinearMap.add_apply`, `LinearMap.sub_apply`, `Pi.smul_apply`,
  `smul_eq_mul`, `mul_assoc`, `Finset.prod_nonneg` (tag source: Order/BigOperators/Group/Finset.lean,
  `prod_nonneg (h0 : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i`), `Finset.mem_range`,
  `Nat.lt_succ_of_lt`, `Int.cast_ne_zero`, `Fin.val_mk`, `Fin.val_last`, `Fin.ext`,
  `Finset.sum_range_succ`, `Finset.sum_range_succ'`, `Finset.sum_insert`, `Finset.sum_erase_add`,
  `Matrix.mulVec`, `absurd`.

## 1. GLMProposed/GLMS37W35.lean — 36 errors → all addressed

Cause of 30 of the 36: `hidem`, `horth`, `hsum` (Part A) and `hα` (Part B) were section `variable`s
never mentioned in any statement, so they were silently NOT included and every proof that used
them failed with "unknown identifier". The remaining 6 were genuine proof bugs.

Fixes (explicit-argument form, as instructed):

* `diag_mul` — new explicit arguments `(hidem : ∀ i, π i * π i = π i) (horth : ∀ i j, i ≠ j → π i * π j = 0)`.
* `diag_pow`, `diag_orbit_le` — new explicit arguments `(hidem) (horth) (hsum : ∑ i, π i = 1)`.
* `diag_cyclic_rank_le` — same three explicit arguments, placed after `[FiniteDimensional ℚ F]`.
* `shift_apply_castSucc`, `shift_apply_last`, `shift_apply_lt`, `shift_pow_apply_lt`,
  `shift_pow_apply_ge`, `dual_expansion`, `shift_mem_U`, `shift_pow_z`, `tri_step`,
  `all_basis_mem`, `cyclic_of_shift_supply` — new explicit first argument
  `(hα : ∀ i j, e i (α j) = if i = j then 1 else 0)` (after the auto-included `α e`).
  The section `variable` lines now only declare `π` / `α`, `e`; a comment records the convention.
  `shift`, `shiftWord`, `shift_apply`, `shiftWord_apply`, `pow_apply_mem_of_invariant`,
  `shift_pow_mem_span` do not need `hα` and are unchanged. All internal call sites were updated
  to the new argument lists (the order is exactly the one the file's own call sites already used).
* `shift_apply_lt` and `shift_mem_U` — `Fin.lastCases` takes the `last` case FIRST and the
  `castSucc` case second (`Fin.lastCases last cast i`, confirmed in owner files). The two
  arguments and the two bullets were swapped.
* `shift_pow_apply_ge` — the old step called `ih` with a side condition that is false when
  `j + p = k` (so `omega` was right to refuse). New step: case split on `j.val + p < k + 1`;
  if so, `j + p = k` and `S^p α_j = α_{j+p} = α_last`, finished with `shift_apply_last`;
  otherwise `ih` applies. Statement unchanged.
* `dual_expansion` (scalar case) — `rw [← hx]` looked for a sum that no longer existed. Replaced
  by `conv_lhs => rw [hx]` followed by `simp only [map_smul, Finset.smul_sum, smul_smul, smul_eq_mul]`.
* `cyclic_of_shift_supply` — `rw [hU]` searched for a term absent from the goal. Replaced by
  `hU.le.trans (Submodule.span_le.2 (Set.range_subset_iff.2 (all_basis_mem …)))`.
* `tri_step` — `shift_pow_z` is now given its exponent `i.val` explicitly instead of leaving a
  metavariable for `rw`.

Statement changes (syntax/shape only; every hypothesis is the proposition the file already
declared as a `variable`, every conclusion is byte-identical):
* Part A, old: `theorem diag_mul (c b : Fin d → ℚ) : …` — new:
  `theorem diag_mul (hidem : ∀ i, π i * π i = π i) (horth : ∀ i j, i ≠ j → π i * π j = 0) (c b : Fin d → ℚ) : …`
  (same pattern for `diag_pow`, `diag_orbit_le`, `diag_cyclic_rank_le`).
* Part B, old: `theorem shift_apply_castSucc (j : Fin k) : …` — new:
  `theorem shift_apply_castSucc (hα : ∀ i j, e i (α j) = if i = j then 1 else 0) (j : Fin k) : …`
  (same pattern for the eleven Part B theorems listed above).

Unfixed: none known. Watch in CI: `shift_pow_apply_ge` (new case split) and the `dual_expansion`
scalar case (simp normal form).

## 2. GLMProposed/GLMS37W20.lean — 12 errors → all addressed

* `pairSection.map_smul'` — goal was `c • B x w = RingHom.id ℚ c • B x w`; added `RingHom.id_apply`
  to the `simp only` list.
* `pairing_detectors_vanish` — `q` was passed positionally into the implicit `{q}`'s slot, so it
  landed on `hq`. Now `(q := q)` before the membership witness.
* `proj_zero_apply` — `LinearMap.proj (0 : Fin 2)` left the scalar ring undetermined (stuck
  instance `Module ?R ℚ`). The ascription already used in `B` is now used in the statement.
  Statement change (same proposition): old `LinearMap.proj (0 : Fin 2) z = z 0`; new
  `(LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) z = z 0`.
* `B.map_add'`, `B.map_smul'` — bare `ext z` on `(Fin 2 → ℚ) →ₗ[ℚ] ℚ` selects the `@[ext]` lemma
  `LinearMap.pi_ext'` (present at this tag), which introduces an index `z : Fin 2` and a goal the
  author's simp set cannot close. Both fields now start with `refine LinearMap.ext (fun z => ?_)`.
  `map_smul'` additionally needs `RingHom.id_apply, smul_eq_mul, mul_assoc`.
* `radical_has_pairing_blindness_but_separate_detector` — `(radical_iff_no_probe B u).mpr radical_u`
  had the direction reversed; `.mpr` → `.mp`.

Unfixed: none known. Watch in CI: the `B.map_smul'` simp list.

## 3. GLMProposed/GLMS37W23.lean — 9 errors → all addressed

* `commutator_apply`, `commutator_smulRight` — `LinearMap.mul_apply` does not exist; replaced by
  `Module.End.mul_apply` (the `LinearMap.*` names `sub_apply`, `smulRight_apply`, `smul_apply`,
  `add_apply`, `proj_apply` are correct at this tag and were kept).
* `escape_of_hit` — `Submodule.span_le.mp hs _ (Submodule.subset_span h1)` passed a
  span-membership where a range-membership was required; `h1` itself is the range-membership.
* `invariant_of_commute_of_hit` — `apply Submodule.span_le.mpr` cannot unify with a goal of the
  form `∀ z ∈ span, T z ∈ span`. `hT` is now proved by `induction … using Submodule.span_induction`
  (mem / zero / add / smul), and the three non-`mem` cases of the main induction now rewrite with
  `map_zero`, `map_add`, `map_smul` before applying the submodule closure lemmas (their goals are
  `A 0 ∈ …`, `A (a + b) ∈ …`, `A (c • a) ∈ …`, not `0 ∈ …` etc.).

No statement was changed. Unfixed: none known.

## 4. GLMProposed/GLMS37W13.lean — 8 errors → all addressed

* `binomial_sum_two_pow` — `ih : ∑ j ∈ range (p + 1), p.choose j = 2 ^ p` was chained wrongly in
  both helper facts. `hA` now chains `(Finset.sum_range_succ p.choose p).trans ih`; `hB` chains
  `(Finset.sum_range_succ' p.choose p).symm.trans ih` and is stated as `∑ … + 1 = 2 ^ p`
  (at this tag `sum_range_succ'` reads `∑ k ∈ range (n+1), f k = (∑ k ∈ range n, f (k+1)) + f 0`).
  Both are internal `have`s; the final `rw … ; omega` is unchanged.
* `range_eq_insert_Ico`, `two_pow_sub_two` (its `h0` and calc) — `Finset.insert` is not a constant
  in this toolchain; replaced by the `insert` function (root `Insert.insert`), which is what
  `Finset.sum_insert`/`mem_insert` talk about. Statement change (notation only):
  old `Finset.range (p + 1) = Finset.insert 0 (Finset.insert p (Finset.Ico 1 p))`; new
  `Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p))`.
  With `mem_insert` now applicable the `ext j; simp only […]; omega` proof goes through.
* `reading_visibility_iff` — the forward case applied `reading_of_excess_ne_zero` to a proof of
  `q v = 0`. It now derives `q ((2^p-2) • v) = 0` from `reading_of_excess q v p`, `hv`, `mul_zero`.
* `reading_of_neg_excess_ne_zero` — `hneg` had type `-↑n ≠ 0` (in ℤ) but the goal needs the
  rational cast. Now `hneg : (((-((2 ^ p - 2 : ℕ) : ℤ)) : ℚ)) ≠ 0` via
  `Int.cast_ne_zero.mpr (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr …))`.

Unfixed: none known. Pre-existing warning kept (harmless): `mul_comm` is an unused simp argument
in `reading_of_excess`.

## 5. GLMProposed/GLMS37W11.lean — 5 errors → all addressed

* `ratio_ge_seven_quarters`, `binom_ratio_mono` (3 errors) — `Nat.cast_lt.mpr (by omega)` gives
  `omega` a goal with a metavariable left side (the `0` cannot be unified with `↑?m` before the
  tactic block runs). The argument is now typed: `Nat.cast_lt.mpr (by omega : 0 < d / 2 + p)` and
  `(by omega : 0 < e' + p)`, `(by omega : 0 < e + p)`.
* `seven_quarters_pow_le_prod` — `positivity` cannot prove `0 ≤ ∏ i ∈ range p, f i`. Added
  `hnn : (0 : ℚ) ≤ ∏ i ∈ Finset.range p, f i := Finset.prod_nonneg (fun i hi => le_trans (by positivity) (h i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))`
  and used it in place of the failing `positivity` call. The induction structure (`Finset.prod_range_succ`,
  `pow_succ`, `mul_le_mul_of_nonneg_right/left`) is unchanged — no `native_decide`.
* `two_le_binom` — the two rewrite lemmas were written in a different addition order from the goal
  (`f + 1 + (q + 2) - 1` vs the goal's `1 + f + (2 + q) - 1`). `hN : 1 + f + (2 + q) - 1 = f + q + 1 + 1`
  and `hK : 2 + q - 1 = q + 1` now match the goal literally; `Nat.choose_succ_succ` and the two
  `Nat.choose_pos` facts then give `2 ≤ C(f+q+1, q) + C(f+q+1, q+1)`.

No statement was changed. Unfixed: none known.

## 6. GLMProposed/GLMS37W22.lean — 9 errors → all addressed

* `*ᵥ` is a scoped notation (`scoped[Matrix]`), and the file does not `open scoped Matrix`; the
  parser therefore split the token and reported `subscriptTerm`. I replaced the four occurrences
  by the function the notation unfolds to, `Matrix.mulVec (readingMatrix q A x y) g`
  (in `mulVec_readingMatrix`'s statement and in the two `show …`/`hsub` steps of
  `pairSignal_iff_independent`). I deliberately did not add `open scoped Matrix`, to leave the
  notation environment of the file unchanged. Statement change (notation only):
  old `readingMatrix q A x y *ᵥ g = …`; new `Matrix.mulVec (readingMatrix q A x y) g = …`.
  The dependent errors (`mulVec_readingMatrix` unknown, the unsolved `show`) are consequences.
* `pairSignal_iff_independent` (reverse direction) — after `intro hind hdet`, `hdet : det = 0`
  (the goal is `False`); the old `exact hdet (… : det ≠ 0)` applied it backwards. Now
  `exact absurd hdet (isUnit_iff_ne_zero.mp …)`.

Unfixed: none known.

## Honest status

* 79 errors across six files (36 + 12 + 9 + 8 + 5 + 9, as listed in the CI logs) were addressed;
  none is left marked UNFIXED.
* The repairs are UNCOMPILED. They rest on the CI logs, the Mathlib v4.33.0-rc2 sources at the
  tag, and lemma names attested by CI-green owner files. The places most worth watching when
  CI next runs are: W20 `B.map_smul'`, W35 `shift_pow_apply_ge` and `dual_expansion` (scalar case),
  W13 `binomial_sum_two_pow` (the final `omega`).
* The four statement changes above are notation/type-ascription/explicit-hypothesis changes only;
  no theorem was renamed, weakened, or given a different conclusion.
