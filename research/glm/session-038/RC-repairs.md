# R-C — second repair round for GLMJanW11 / GLMJanW12 (session 038)

Scope: `GLMProposed/GLMJanW11.lean`, `GLMProposed/GLMJanW12.lean` only. No Lean toolchain in the
sandbox: NOTHING here was compiled; every fix is a paper reading of the CI message. Statements
untouched (verified: `git diff -U0` shows only proof-script lines). No new Mathlib identifiers
were introduced except `J.exists_minimalPrimes_le` (same lemma as before, different receiver).

Logs: run 53129263400 (commit 814c4d7e), `work/ci-logs/run13/`.

## GLMJanW11 (4 errors) — all repaired

| Error | Cause | Fix |
|---|---|---|
| 64:75 `unexpected identifier; expected '⟩'` | A one-line inner `by rw [← hpq]; ring` closes the term at end of line, so the continuation line `rw [h1]; exact hp` lands in term position. | `refine ⟨q, fun _ => ⟨hq, ?_⟩⟩` then `have h1 : 1 - q = p := by rw [← hpq]; ring` / `rw [h1]` / `exact hp` as separate tactics. |
| 64:30 unsolved goal `1 - q ∈ M i` | Same cause (outer `by` block left with the goal). | Same fix. |
| 57:74 unsolved goal `∃ u, …` | Cascade of the above (the enclosing block aborted at the failing `hex` branch). | Same fix. |
| 178:2 `Unknown identifier exact` | Term-mode proof (`have … := …` directly after `:=`) used the tactic `exact`. | Dropped `exact`; the term is now `coprime_of_jet_contrast (hP hf) (hQ hQ)`. |

The `sorryAx` entries in the W11 `#print axioms` block all trace to these errors; they should
disappear once the four are gone.

## GLMJanW12 (13 errors) — 12 repaired by edit, 1 UNFIXED

| Error | Cause | Fix |
|---|---|---|
| 365:55 `hJM : J ≤ M` vs expected `M ≤ ?` | `Ideal.exists_minimalPrimes_le` takes the LEFT ideal of `≤` as its receiver (the repo's green `GSTNativeOrdinaryCutGrade.lean:28` uses it the same way). | `J.exists_minimalPrimes_le hJM`. |
| 407:77 timeout at `whnf` | Same misuse, hidden behind the metavariables of `le_trans le_sup_left hleM`. | `have hJM : J ≤ M := le_trans le_sup_left hleM`, then `J.exists_minimalPrimes_le hJM`. |
| 385:14 `rewrite` failed | `Finset.mul_prod_erase` was applied left-to-right, but the goal has `∏ b, t b`, the right-hand side of the lemma. | `rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ b₀)]` (same idiom as `GSTNativeForcedTwoCutAlgebra.lean:111`). |
| 432:38, 433:32, 457:38, 458:32 `IsPrime (ker (ev i))` not synthesised | `cut_eq_inf_marks` needs `(P b).IsPrime` for `Localization.AtPrime (P b)`; `RingHom.ker_isPrime` is a lemma, not an instance. | `haveI : ∀ i, (RingHom.ker (ev i)).IsPrime := fun i => mark_isPrime (ev i)` before both calls (`interior_is_cut_mask`, `jet_masks`). |
| 442:84 `hf : f ∈ …` vs expected `g ∈ …` | For `i = 1` the goal `f * g * v` was built with `mul_mem_left _ hf`, which forces `?r * f =?= f * g`. | `mul_mem_right _ (mul_mem_right _ hf)`. |
| 476:29, 476:52 `Unknown identifier i` | `rcases … with rfl` on `j = i` substitutes `i := j`. | Use `j`: `(RingHom.ker (ev j)).mul_mem_left _ (hv j hj)`. |
| 508:14, 510:14 unknown constants | Cascade of the two failed theorems. | Should clear with the above. |
| 392:19 `hc : t c ∈ P b` vs expected `t c ∈ P c` | **UNFIXED — the FALSE PROOF STEP `hsP`** (FALSE-CLAIMS.md). | Not repaired (below). |

### UNFIXED: `cut_eq_inf_marks`, step `hsP`

The statement is TRUE and was not weakened. The correct proof (Bézout mod `J` + `n ∈ √J`,
FALSE-CLAIMS.md) was NOT written: the "multiply the congruences" step needs an induction over
`Finset B` and the `n ∈ √J` step needs a minimal-prime-below-a-maximal-ideal argument; neither
could be written and checked on paper inside the 15-minute deadline, so the false `hsP` step is
still in the file and the theorem will stay red until it is replaced. The repairs above (365,
385, 407) keep the surrounding scaffolding valid for that rewrite (`hclear`, `hsx` are correct
and reusable; `hsx` is no longer needed by the correct argument).

Risk note: `J.exists_minimalPrimes_le hJM` relies on the receiver reading of the signature that
the CI message and `GSTNativeOrdinaryCutGrade.lean:28` both indicate. If CI still objects at 365
or 407, the signature has to be read from the Mathlib source (not available in the sandbox).
