# GLM Session 038 — the genuine geometric return (worker brief)

Owner: BOSS. Integrator: the GLM coordinator. Branch `glm53/universal-gst-word`, head `dd622a9b`
(a parallel GLM session; its files under `research/glm/universal-construction/` and
`GLMProposed/GLMUCW3*.lean` must not be edited). Our files: `research/glm/session-038/` and
`GLMProposed/GLMS38*.lean` only.

## The exact deliverable (BOSS's words, typed)

Fix the ORIGINAL smooth projective complex `X = V.X`, a grade `p`, ACTUAL cycles
`B c : codimensionCycles V.X p` (finite ℚ-combinations of codimension-`p` points), with
`H.cycleClass p B ≠ 0`, `H.cycleClass p c ≠ 0`, and `H.cycleClass p c` Hodge
(`∈ rationalHodgeSubspace (H.hodgeBigrading p)`). Do NOT assume `B` primitive or Hodge
without proving the precise fact used.

Deliver: ONE actual complementary read `r : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ`
with `r (H.cycleClass p B) ≠ 0`, AND ONE realized word `W : RealizedCorrespondenceWord V H p`
such that for EVERY actual codimension-`p` point `x` of `V.X`:

    (realizedWordPair W).cohomologyOperator (H.cycleClass p x) = r (H.cycleClass p x) • H.cycleClass p c .

It suffices to prove the point identities (linearity extends them to all actual cycles).
Arbitrary off-range extensions give no credit. Use the owner's D-fold and S-field constructions.
Start from positive cases that can actually be built. Pin every assumption about canonical G0 data.

Division of labour: Astra owns `GSTSUniversalRead.lean` (from `c4c5875a`): from one scalar `F` on all
responses, cycles `z_i` and blocked output `c`, Astra builds `B = Σ_i F(single_i (cl c)) z_i` and proves
`cl B ≠ 0` and `r (cl B) = 0` for every `r` for which `r ⊗ cl c` is a realized word. Do not repeat that proof.

## Rules
No sub-agents; no git writes; never touch `~/.git-credentials`; no Lean toolchain (GitHub Actions only);
no `sorry`/`admit`/`native_decide`/`axiom`/`opaque`; never change an owner statement or the target.
Labels: PROVED-CI · LEAN-UNCHECKED · PROVED-PAPER · REDUCED (to a named input) · OBSTRUCTED (witness) · OPEN.
A derivation that stops shows WHERE it stops — say exactly which input is missing. Never overstate.

## Report template (≤ 150 lines)
`# W<NN> — <title>` · `## Assignment` · `## Answer in one sentence (Label)` · `## Exact statements relied on (file:line, quoted)`
· `## Result` · `## Lean file (if any)` · `## What remains (exact statement, every quantifier)`.
