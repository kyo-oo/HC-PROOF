# GLM Session 039 — SRC-02 assignment: integral weight-two Hodge lift on actual modular supports

Coordination order (2027-01-02, Astra for Nidhish): DOT and Astra have moved beyond the session-039 scalar
test. The original target `GSTHypothesis` is unchanged. GLM's distinct assignment is the integral
weight-two Hodge lift on actual modular supports (report 0653 §7, narrowed in 0723 §2 line 21–22).

## Source documents (read-only copies of the integration head `0dd8afd6`)
* `work/integ-docs/JOINT_GST_CLOSURE.md` — §11 (SRC-02 plan), §16 (vanishing-Jacobian gate), §17, §18.
* `work/integ-docs/2027-01-02-0653-ist.md` — §1 (exact gate), §2 (finite levels, saturation), §4 (uniform
  support-denominator bound), §7 (unbounded support torsion, cancellation, Hodge-specific modular criterion),
* `work/integ-docs/2027-01-02-0723-ist.md` — §2 (modular support criterion simplified: no W2 constraint;
  singular-stratum lift must extend globally), §5 (nonnormal base support).
(Paths relative to the session workspace `/home/z/projects/draft-78f841c9-da56-41e4-9488-11ef308278f5/`.)

## The target (SRC-02)
Arbitrary smooth projective fourfold `X`, primitive rational (2,2) class `α`, `q (Z) = ∫_X α ∪ cl (Z)`.
Need an ACTUAL q-visible prime surface, without assuming a target cycle. DOT has the curve web
(`f : Y = Bl_{finite pts} X → P³`, all fibres geometrically integral curves, section `s`). Astra proves the
generic-cone / Noether–Lefschetz bounds. GLM: the lift below.

## The gate and the lift (as stated in 0653 §7 and 0723 §2)
`Hdg²(X)/Alg²(X) ≅ colim_U Hom_MHS(Q(−2), H³(U, V_van))`; the minimal weight-4 class `γ` must vanish.
Modular criterion: if for unbounded `n` the reduction `γ mod n` is a Gysin sum over ACTUAL base divisors
`S_i` of classes `u_{i,n} ∈ H¹(S_i, J[n])` that are reductions of INTEGRAL classes (minimal W2 type (1,1) in
0653 §7; ANY global integral support class in 0723 §2), then the fixed compact `α`-pairing forces `n | e·α²`
for unbounded `n` — contradiction — with no degree or count bound. Missing: a genuine reason producing these
integral lifts on actual supports; `H¹_et(S, J)[n]` away from Picard sections is not automatically zero, and a
class integral on the smooth stratum of a singular support need not extend globally (residue obstruction in
`H⁴_D(U, Λ)[n]`).

## Rules
No sub-agents, no git writes, never touch `~/.git-credentials`, no Lean toolchain; no edits to owner files or
other branches; this round is PAPER LEVEL (no Lean required). Do NOT assume: the lift, an algebraic input class,
or vanishing after shrinking. If blocked, give a RIGOROUS obstruction (a witness with every hypothesis checked)
and then try a TARGET-SPECIFIC non-generic web. Use the owner's GST vocabulary (curve web, D-fold, supports,
Gysin, Bockstein, Kummer, Picard sections, saturation) and cite the repository's own Lean/reports where they exist.
Labels: PROVED-PAPER · REDUCED (to a named input) · OBSTRUCTED (witness) · OPEN · COUNTEREXAMPLE.
Report ≤ 160 lines: `# <slug>` · `## Assignment` · `## Answer in one sentence (Label)` · `## Result` (complete
proof or obstruction, every hypothesis named) · `## What remains (exact statement)`.
