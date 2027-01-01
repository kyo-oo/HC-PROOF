# W39 — Repair of six CI-red Mathlib-only GLM modules (GLM session 037)

## Assignment
Boss task E.39 ("Run Lean, import registry and axiom checks") cannot be run here (no toolchain).
Instead: repair, in priority order, the six Mathlib-only GLM modules whose jobs failed in run
53084666363 (branch head `3be37040`), from the CI evidence, so the next CI run has a chance.

## Answer in one sentence
Four modules repaired (modules 2–5, `LEAN-UNCHECKED`), one repaired partially (module 6, 3 of 17
errors), and module 1 is **not repairable without a statement change** because four of its theorems
are false as stated.   Label: `LEAN-UNCHECKED` (everything repaired) / `OPEN` (the rest)

## Evidence limitation (read first)
* For the Mathlib-only jobs, `work/ci-logs/<Module>.log` contains **only** the one-line summaries
  `file:line:col: error: <headline>` (0 lines with `⊢` in all six logs); the uploaded artifacts
  are not in the tree. No goal body was available for any error below. Diagnoses come from the
  summary line (Lean columns are 0-based), the source, and signature evidence from owner files
  that compile on CI. Confidence labels reflect this.
* The six files were byte-identical between `3be37040` and HEAD `bd399daf`, so log line numbers
  matched the sources before my edits.
* Verified after editing: `git diff` touches only `GLMJanW12`, `GLMPairA`, `GLMPairB`,
  `GLMPairW3C`, `GLMW53` from me; no `theorem`/`def`/`structure` header of mine changed; no
  `sorry`/`admit`/`native_decide`/`axiom`/`opaque`/`maxHeartbeats` added; all `#print axioms`
  lines kept. (`GLMW52.lean`, `GLMW62.lean` also show as modified in the tree — that is another
  worker's concurrent work, not mine.)

## Module 1 — `GLMProposed/GLMJanW14.lean` — NOT REPAIRED (STOP: false statements)
**Error.** `174:2: ring_nf made no progress` (second `ring` of `sevenRead_coefficients`).
**Diagnosis (certain, by arithmetic).** The file defines (owner-verbatim,
`GSTNativeWaveIIExteriorBirth.lean:7-8`) `mixedRead P a b = P (a + 9*b) - P a - P (9*b)` and
`sevenRead P = 4 * mixedRead P 2 1 + 3 * mixedRead P 1 2`. Hence
`sevenRead P = 4*(P 11 - P 2 - P 9) + 3*(P 19 - P 1 - P 18) = sixRead P` — there is **no `P 0` term**.
The first `ring` normalises but cannot close the false goal (its atoms `P (2+9*1)` ≠ `P 11` and the
identity fails anyway); the second `ring` finds an already-normal goal → "made no progress".
**Counterexample.** `P ≡ 1`: LHS `= 4·(−1) + 3·(−1) = −7`, RHS `= 7 − 3 − 4 − 4 + 4 − 3 + 3 = 0`.
Generally LHS − RHS `= −7 · P 0`, so the theorem holds only for `P 0 = 0`.
**Consequences (all in the `#print axioms` list, all false as stated):**
`sevenRead_coefficients` (170), `sevenRead_plus_baseline` (183, `sevenRead P = sixRead P + 7 * P 0`),
`sevenRead_constant` (188, true value is `-7 * c`), `sevenRead_affine` (193, true value `-7 * c`).
The last three compiled only because they rewrite with the sorry'ed first lemma and then prove a
true polynomial identity between the *stated* right-hand sides.
**Why I stopped.** The rules forbid statement changes, and the def `mixedRead` is the owner's
verbatim 3-term `mixed`, so its body must not be "fixed" by adding `+ P 0` (that would stop
transcribing the owner). The `+7` baseline is the GLM author's own wrong inference from the
carrier-ring section (where `sectionAt H f g 0 0 = H` does give a `+7`), which has no analogue for
the owner's integer read. True for the owner's `W` only because `W 0 t i = 0` — which is why
`sevenRead_W_grid` / `sixRead_W_grid` (`decide`) are fine.
**For the coordinator (statement changes, not applied):**
`sevenRead P = sixRead P`; `sevenRead_coefficients : sevenRead P = -4 * P 2 - 3 * P 1 - 4 * P 9
+ 4 * P 11 - 3 * P 18 + 3 * P 19` (proof: `simp only [sevenRead, mixedRead]` evaluates `2 + 9*1`
etc., then `ring`); `sevenRead_constant (c) : sevenRead (fun _ => c) = -7 * c`;
`sevenRead_affine (c k) : sevenRead (fun e => c + k * (e : ℤ)) = -7 * c`.

## Module 2 — `GLMProposed/GLMPairB.lean` — repaired
**Error.** `137:18: unsolved goals` = the `| smul a x _ ih =>` case of `exists_combination_of_mem_span`.
**Diagnosis.** Goal `∑ s, (a * w s) • P s = a • x` with `hw : ∑ s, w s • P s = x`. None of
`simp only [← smul_smul, Finset.smul_sum, hw]` can fire: the first two need `•` applied to a sum
(the RHS is `a • x`, a variable), and `hw` is used forwards while the goal contains `x`, not the sum.
**Edit (line 140).** `simp only [← hw, Finset.smul_sum, ← smul_smul]` — turns `x` back into the
sum, pushes `a` through `Finset.smul_sum`, regroups with `smul_smul`; both sides become
`∑ s, (a * w s) • P s`.
**Confidence.** medium (goal not in log; shapes forced by the lemma statements; `Finset.smul_sum`,
`smul_smul` are core Mathlib).

## Module 3 — `GLMProposed/GLMPairA.lean` — repaired
**Errors.** `258:12: typeclass instance problem is stuck` (first `rw` rule
`MvPolynomial.totalDegree_neg`) and `255:59: unsolved goals` (consequence).
**Diagnosis.** `have h := MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (p := …) (q := …)
(by …)` has no expected type, and `MvPolynomial.X (0 : Fin 2)` fixes `σ` but never the coefficient
ring `R`. So the `by` block's goal carries an unassigned `?R`, and the rewrite rule needs
`[CommSemiring ?R]` → stuck inside `rw` (the classic symptom).
**Edit (line 257).** Ascribe both arguments to `P` (the file's `abbrev` for `MvPolynomial (Fin 2) ℚ`):
`(p := (MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 : P)) (q := (-(MvPolynomial.X 1) : P))`.
The `by` block then has goal `(X 0 ^ 2 * X 1).totalDegree < (-(X 1)).totalDegree`, which the
existing `rw [..., x2y_totalDegree]; norm_num` reduces to `1 < 3`.
**Confidence.** medium — the diagnosis of the stuck instance is certain; unverified points: the
hypothesis order of `totalDegree_add_eq_left_of_totalDegree_lt` (read as
`q.totalDegree < p.totalDegree`, which the name and the `eq_right` companion force) and the
behaviour of the ascriptions (the docs/raw URLs for `v4.33.0-rc2` returned 404/timeout).

## Module 4 — `GLMProposed/GLMPairW3C.lean` — repaired
**Errors.** `226:6: Application type mismatch` (the argument `(LinearMap.fst ℚ ℚ (ℚ × ℚ))` of the
inner `.prod` in the def `shift3`), plus `228:67`, `232:85`, `242:61` `unsolved goals` — the three
theorems about `shift3`, all consequences of the broken def.
**Diagnosis.** The def is mathematically right (`(x,y,z) ↦ (0, y, x)`) and the same `.prod` shape
compiles at line 204 (`diag`); the new ingredients are the `(0 : …)` component, nested dot
notation `.prod` on a `.comp` application, and the triple-product domain. Without the error body I
could not pin which of these Lean rejects, so I removed all three at once.
**Edit (lines 224–226).** Same map written exactly as the owner's compiling
`GSTFoldFourthOrderMemoryTower.lean:166-168` does (explicit `LinearMap.prod`, `∘ₗ`, no dot notation):
`LinearMap.prod (0 : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ) (LinearMap.prod ((LinearMap.fst ℚ ℚ ℚ) ∘ₗ
(LinearMap.snd ℚ ℚ (ℚ × ℚ))) (LinearMap.fst ℚ ℚ (ℚ × ℚ)))`. Statement of `shift3` unchanged.
**Confidence.** medium (root cause inferred, not observed).

## Module 5 — `GLMProposed/GLMW53.lean` — repaired
**Errors → causes → edits.**
1. `75:13`, `81:16` "Function expected at `Submodule.Quotient.mk`" and `82:6` "Unknown constant
   `Submodule.Quotient.mk_eq_zero.mpr`": in this Mathlib the submodule is an **implicit** argument
   of `Submodule.Quotient.mk` and an **explicit** first argument of `mk_eq_zero` (owner files:
   `Submodule.Quotient.mk v` in `GSTNativeSharedReadKernel.lean:19`; `(Submodule.Quotient.mk_eq_zero
   K).mp h` / `.mpr h` in `GSTNativeComplementDualRemoval.lean:19,23`). So `mk K α` consumed `K`
   as the vector and tried to apply the result to `α`. Lines 75–85 now use `Submodule.mkQ K`
   throughout with `(Submodule.Quotient.mk_eq_zero K).mp h` / `.mpr hz`, and drop the
   `Submodule.mkQ_apply` rewrites (no longer needed; `hz0` now matches `mkQ K z` syntactically).
   Confidence high (arity fixed by compiling owner code; the pattern `mkQ z = 0 from (mk_eq_zero
   K).mpr …` is the owner's own).
2. `148:46` "Application type mismatch": `hU : past x n ≤ U` was offered where
   `past x (i+1) ≤ ?` is needed. Edit: `Submodule.finiteDimensional_of_le ((past_mono x hi).trans hU)`
   — the same form the file already uses correctly on line 141. Confidence high.
3. `246:12` "Unknown identifier `simpa`" + `246:40` "expected command", and the two
   `unsolved goals` at `234:15` / `188:74`: line 245 read `have hsub : … := simpa only […] using …`
   — a tactic in term position (missing `by`), which derailed the whole `succ` case of `pulses`.
   Edit: `:= by`. Confidence high.
No other error sites exist in the list, so the file is either fully repaired or the remaining
issues were masked by these (notably `krylov_eq_past` lines 248–260 were never elaborated past
the parse break).

## Module 6 — `GLMProposed/GLMJanW12.lean` — PARTIALLY repaired (3 of 17 errors)
1. `146:28` "Application type mismatch" (`incoming_right_mem`): the compiled line 124 pins
   `mul_mem_left _ h : ?a * b ∈ I` (membership of the RIGHT factor) and
   `mul_mem_right _ h : a * ?b ∈ I` (membership of the LEFT factor). For the goal
   `a*f*(1 + b*g) ∈ P^m` = `(a*f) * (1+b*g)`, the author nested `mul_mem_left _ (mul_mem_right _
   hf)`, which forces `1 + b*g` to match `f * ?`. Edit: `(P ^ m).mul_mem_right _ ((P ^ m).mul_mem_left _ hf)`.
   Confidence high.
2. `245:14` "Application type mismatch" (`separation_iff_distinct`, reverse direction): after
   `by_contra h` the goal is `False`; `hne i j hij hker : False` already, but it was wrapped in
   `hij : i ≠ j`. Edit: `exact hne i j hij hker`. Confidence high.
3. `310:2` "`simp` made no progress" (`fourteen_val`): after the `rw` chain the goal is
   `ev (14 : R) = (14 : K)`, which `simp` left alone. Edit: `exact map_ofNat ev 14`
   (`map_ofNat` occurs in compiling owner files, e.g. `GSTTorsionLineConservation.lean`).
   Confidence medium (goal reconstructed, not seen).
**Still red (OPEN, not touched):** `cut_eq_inf_marks` (lines 347–420: `351:6` "Function expected at
`maximalIdeal`", `365:55`, `374:12`, `384:12` rewrite failure, `391:19`, `406:77` heartbeat
timeout), `interior_is_cut_mask` (`431:38` instance failure, `432:6`, `434:53`), `jet_masks`
(`456:38`, `457:6`, `461:73`), and the two `#print axioms` unknown-constant errors at `507`/`509`,
which are pure cascade effects of the latter two declarations failing (they are declared at 427
and 452). The `cut_eq_inf_marks` proof needs a real rework (localisation at primes, minimal
primes, product of clearing elements); the repeated "Function expected at" at `351:6`/`374:12`
suggests an unqualified `maximalIdeal` resolving to a non-function, and `431:38`/`456:38` an
instance the statement does not supply — possibly requiring hypotheses, which I must not add.

## Pre-existing item noticed (not changed)
`GLMPairB.lean:34` contains `set_option maxHeartbeats 400000` from the original author. The brief
forbids this option; I did not add it and left it, flagging it for the coordinator.

## Table
| module | repaired? | errors addressed / total | confidence |
|---|---|---|---|
| `GLMJanW14.lean` | **no — STOP, statements false** (4 theorems) | 0 / 1 (the 1 error hides 4 false theorems) | high (that it is false) |
| `GLMPairB.lean` | yes | 1 / 1 | medium |
| `GLMPairA.lean` | yes | 2 / 2 | medium |
| `GLMPairW3C.lean` | yes (def body only) | 4 / 4 | medium |
| `GLMW53.lean` | yes | 8 / 8 (3 causes) | medium (two of three causes high) |
| `GLMJanW12.lean` | partially | 3 / 17 | high ×2, medium ×1 |

All repaired files are `LEAN-UNCHECKED` until CI passes on the commit that contains them.

## What remains
1. CI on a commit containing these five edits (the only possible verification).
2. A coordinator decision on `GLMJanW14` §3: adopt the corrected statements above or drop the four
   false theorems; until then that job stays red and four theorems there carry `sorryAx`.
3. Rework of `GLMJanW12` lines 347–465 (`cut_eq_inf_marks`, `interior_is_cut_mask`, `jet_masks`).
