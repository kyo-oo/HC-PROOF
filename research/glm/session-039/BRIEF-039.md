# GLM Session 039 — ONE letter, ONE scalar, on the original X (worker brief)

Owner: BOSS. Integrator: the GLM coordinator. Branch `glm53/universal-gst-word` (fast-forward pushes only).
Astra's source: commit `cad235bd8446be167ccd9d2bf933e6ebf50b2866` on `research/gst-astra-projection`,
`GSTSUniversalRead.lean` (read with `git show cad235bd:GSTSUniversalRead.lean`; do not overwrite the branch copy).
Prior sessions stay intact: do not edit `research/glm/session-037`, `session-038`, `universal-construction`,
`GLMS37*`, `GLMS38*`, `GLMUCW*` (repairs of `GLMUCW*` only where assigned). Our files: `research/glm/session-039/`,
`GLMProposed/GLMS39*.lean`.

## The scalar test (BOSS's smaller problem, typed)

Fix on the ORIGINAL `X = V.X`: the grade `p`; the bank `z : Fin n → codimensionCycles V.X p` (native pulse cycles,
at most two points each: `Bank.physical`, `ReducedPair`); linear functionals `q : Fin n → (E →ₗ[ℚ] ℚ)` on
`E := RationalSingularCohomology H.analytification (2 * p)`; a native cycle `c` with nonzero Hodge class
`y := H.cycleClass p c`; and `B := ∑ i, q i y • z i`, whose class is assumed to lie OUTSIDE the line `ℚ • y`.

Deliver ONE `R : RealizedFiniteClosedCorrespondence V H p` (owner structure, `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67`:
fields `geometry : FiniteClosedCorrespondence V`, `cohomologyOperator`, `realizes_on_points`) with

    scalarTest z q R := ∑ i, q i (H.cycleClass p (R.geometry.nativeOperator p (z i)))   ≠  0 .

That single scalar is the entire test. `R` need not have rank one, act along `y`, preserve the Hodge fibre by
itself, or realize a chosen read. The ONLY licence `R` needs is its own correct geometric point realization
(`geometry.RealizesAmbientOnPoints cohomologyOperator`, `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231`).
Do NOT assume the scalar hit or the word you are constructing — compute it. A graph may work
(`graphCorrespondence f`, `GSTClassicalHodgeFiniteClosedCorrespondence.lean:231`, `f` a `ComplexSchemeEndomorphism V`),
as may a genuine finite-left carrier. Never insert an extra left length without a theorem giving that comparison.

## Astra's answers (binding facts about the owner's definitions)
* The pulse bank spans the native range `A := range (H.cycleClass p)`, with exactly `dim A` entries.
* `F` separates RESPONSE LISTS from the linear space of responses of realized words. Independence of bank inputs
  does not imply every response is possible.
* Agreement on native points suffices (`RealizesAmbientOnPoints` is a point identity).
* `nativePointImage` sums the RIGHT residue weights of the finite left point fibre
  (`targetAtomPresentation`, `GSTClassicalHodgeFiniteClosedCorrespondence.lean:120-148`).

## Why the scalar is the obstruction-breaker (to VERIFY, not to assume)
If a realized word's operator `T` sends every bank class into the line (`T (cl z i) ∈ span ℚ {y}` for all `i`),
Astra's `SilentLine.killed` forces `T (cl B) = 0`. With `cl (R.geometry.nativeOperator p (z i)) = T (cl z i)`
(the point realization), the scalar `∑ i, q i (T (cl z i))` is, for `q` dual to the bank, the trace of `T` on the bank;
for `T = r ⊗ y` it is `∑ i, r (cl z i) • q i y`, the coefficient of `T (cl B)`. A letter with nonzero scalar is a
realized word that does NOT kill `B`. BOSS's side derives the universal implication; we only produce the letter.

## Rules
No sub-agents; no git writes; never touch `~/.git-credentials`; no Lean toolchain (GitHub Actions only);
no `sorry`/`admit`/`native_decide`/`axiom`/`opaque`/`set_option maxHeartbeats`; never change an owner statement or
the target. Labels: PROVED-CI · LEAN-UNCHECKED · PROVED-PAPER · REDUCED (to a named input) · OBSTRUCTED (witness) · OPEN.
Never insert an extra left multiplicity: compute the right residue weights exactly as the owner's definition does.
Report template (≤ 150 lines): `# W<NN> — <title>` · `## Assignment` · `## Answer in one sentence (Label)` ·
`## Exact statements relied on (file:line, quoted)` · `## Result` (with every number written out) · `## Lean file (if any)` ·
`## What remains (exact statement, every quantifier)`.
