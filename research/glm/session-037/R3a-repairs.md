# Session 037 — repair round 3a (worker R3a): Mathlib-only modules W35 / W34 / W31

Target: CI run 53111561950 (commit 77b6767c), logs `work/ci-logs/run7/<module>/full.log`.
Files edited (nothing else touched, no git writes):

- `GLMProposed/GLMS37W35.lean`
- `GLMProposed/GLMS37W34.lean`
- `GLMProposed/GLMS37W31.lean`

No Lean toolchain in this sandbox, so every fix is unverified by a compiler and rests on (a) the
error text, (b) idioms that already compile in owner files, (c) lemmas that already compiled elsewhere in
the same file. Every theorem name, hypothesis and conclusion is unchanged; all `#print axioms`
lines (19 / 13 / 8) and the header comments are kept. Explicit-argument form of the duality /
orthogonality hypotheses in W35 is kept as is.

## GLMS37W35.lean — 4 errors in the log (lines 38, 160, 184, 274)

| line | error | fix |
|---|---|---|
| 38 | `horth i j hj`: `hj : j ≠ i` but `i ≠ j` expected (`Finset.sum_eq_single` hands the off-diagonal condition as `b ≠ a`) | `horth i j (Ne.symm hj)` |
| 160 | `Finset.sum_eq_single_of_mem … .trans ?_`: elaboration stuck (`AddCommMonoid ?m`). Root cause: the goal is `α j = ∑ i, e i (α j) • α i`, i.e. the single-sum lemma runs the *other* way, so `.trans` could not unify | replaced the bullet by an explicit `have hsingle : ∑ i, e i (α j) • α i = e j (α j) • α j := Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun b _ hb => by rw [hα b j, if_neg hb, zero_smul]` followed by `rw [hsingle, hα j j, if_pos rfl, one_smul]` (no more `simp only [hα]`, so no instance mismatch on the `if`) |
| 184 | `Submodule.subset_span (Set.mem_range_self _)`: stuck (`Module ?m ?m`) — the goal after the rewrite is `α i.succ ∈ U`, not `∈ span ℚ (range α)` | `exact hU.ge (Submodule.subset_span (Set.mem_range_self i.succ))` (in this Mathlib `Set.mem_range_self` takes the index, the function is implicit — owner idiom `GSTClassicalHodgeGeometricCycleClassPointRigidity.lean:174`) |
| 274 | `hU.le.trans …` has type `span ℚ (range α) ≤ ?` but `hA : U ≤ …` is needed — wrong direction of `hU` (a genuine proof bug, not just elaboration) | `hU.ge.trans (…)` |

Nothing UNFIXED. `diag_mul`/`diag_pow`/`diag_orbit_le`/`diag_cyclic_rank_le` and the Part-B chain
`dual_expansion → shift_mem_U → shift_pow_z → tri_step → all_basis_mem → cyclic_of_shift_supply` were the
only `sorryAx` carriers; all four errors were at their roots.

No statement adjusted.

## GLMS37W34.lean — 9 error sites in the log (lines 40, 54, 92, 107, 125, 172, 198, 204, 206)

| line | error | fix |
|---|---|---|
| 40 | unknown constant `Module.exists_basis` | `eq_zero_of_finrank_eq_zero` reproved without a basis: `haveI : Subsingleton F := Module.finrank_zero_iff.mp hF; exact Subsingleton.elim x 0` (owner idiom `GSTNativeComplexAxisContact.lean:101`). Docstring parenthetical updated accordingly: old "(a basis is indexed by an empty set, so its expansions are empty sums)" → new "(a finite-dimensional space of rank zero is a subsingleton)" — comment text only |
| 54 | same unknown constant, plus the `Set`-indexed basis chain (`Finite s`, `Fintype s`, `e : s ≃ Fin 1`, `hs`) | `cyclic_of_rank_one` now obtains `⟨b⟩ := Module.finBasisOfFinrankEq ℚ F hF` (a `Module.Basis (Fin 1) ℚ F`; owner idiom `GSTC1FinitenessOwnerRoute.lean:331`), keeps the manual `Subsingleton (Fin 1)`, and uses `hb : ∀ i : Fin 1, b i = b 0 := fun i => by rw [Subsingleton.elim i 0]`; `key : ∀ y, ∃ c, c • b 0 = y` has the same shape as before (`Finset.sum_smul`, `Finset.sum_congr`, `b.sum_repr`). Lines from `obtain ⟨cz, hcz⟩ := key z` to the end of the proof are unchanged |
| 92, 204 | `by omega` inside `Module.nontrivial_of_finrank_pos` fails (ring / module not pinned, omega sees a stuck goal) | `(by omega : 0 < Module.finrank ℚ F)` in both places (owner idiom `GSTNativeComplexAxisContact.lean:77`) |
| 107 | unknown identifier `inv_smul` | `inv_smul_smul₀ h0` (9 owner hits) |
| 125 | the two components of the `Iff` were swapped (`cyclic_of_rank_one … : span = ⊤` fed to the `→ z ≠ 0` slot) | `exact ⟨fun _ => hz, fun _ => cyclic_of_rank_one hF hz⟩` |
| 172 | unknown constant `Submodule.mem_bot.mp` — `R` is an explicit argument of `Submodule.mem_bot` (pinned `Submodule_Lattice.lean:73-75`) | `(Submodule.mem_bot ℚ).mp hx'` (owner idiom `GSTRelativeGramTrace.lean:109`) |
| 198 | `rw [map_zero]` looks for `?f 0` but the term is `(0 : Module.End ℚ F) (orbit 0 z n)` (zero *operator* applied, not a map at zero) | `have hz0 : (0 : Module.End ℚ F) (orbit (0 : Module.End ℚ F) z n) = 0 := by simp; rw [orbit_succ, hz0]` (the owner idiom of `GSTKrylovCapacityBettiBounds.lean:483-484`, where `simp` is the documented way to discharge a `Module.End` zero application) |
| 206 | `rank_one_iff_span_singleton.mpr hF` — wrong direction of the iff | `.mp hF` |

Nothing UNFIXED. The pair order `![z, v]` (`exists_linearIndependent_pair_of_one_lt_finrank` +
`linearIndependent_fin2`) and the `rw [← hcz]` / `div_mul_cancel₀ hcz0` steps already compiled in CI
(no log entries) and were left untouched.

Statement adjusted: none. (One docstring parenthetical changed, see line 40.)

## GLMS37W31.lean — 4 errors in the log (lines 35, 38, 41, 86)

| line | error | fix |
|---|---|---|
| 35, 38, 41 | `unexpected token 'variable'; expected 'lemma'` — a doc comment `/-- … -/` was attached to a `variable` command | the three comments on the `variable (π …)`, `variable (q …)`, `variable (s …) (β …)` lines are now plain comments `/- … -/` (text unchanged) |
| 86 | `apply hzero` — `hzero : q (π (∑ …)) = 0` is not a function, and the two tactic lines were in the wrong order | one line: `exact himp {0, 1} (fun i => if i = 0 then v else -v) 1 ⟨i, hi, w, hw, hwr⟩ hzero` |

Nothing UNFIXED. The two-element Finset notation `{0, 1}`, `Finset.sum_insert (by decide)` and
`Finset.sum_singleton` already compiled inside `transport_lower_grade_source_is_false` (clean axioms in the
log); the only remaining failure was the order of the last two tactics. `push_neg` deprecation
messages are warnings only and were left alone.

No statement adjusted.

## Verification done locally

- `grep -nE "sorry|admit|native_decide|axiom|opaque|set_option maxHeartbeats"` on the three files: 0 hits
  outside `#print axioms` lines and the header comment of W34 ("no new axiom").
- Every Mathlib identifier introduced occurs in owner files that compile on CI: `Ne.symm`,
  `Finset.sum_eq_single_of_mem`, `if_neg`, `if_pos`, `Set.mem_range_self`, `Module.finrank_zero_iff`,
  `Module.finBasisOfFinrankEq`, `Subsingleton.elim`, `Finset.sum_smul`, `Finset.sum_congr`,
  `Submodule.eq_top_iff'`, `Submodule.mem_span_singleton`, `div_mul_cancel₀`,
  `Module.nontrivial_of_finrank_pos` (with the type ascription), `inv_smul_smul₀`,
  `Submodule.mem_bot ℚ`, `orbit_succ`.

Residual risk (cannot be compiled here): the two restructured proofs (`cyclic_of_rank_one` with the
`Fin 1` basis; `dual_expansion`'s `hsingle` rewrite) are new term-level text; each step is a lemma that
already compiled elsewhere in the same file or an owner idiom, but only CI can confirm.
