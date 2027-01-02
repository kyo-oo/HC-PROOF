# Correction round brief — GLM session 039b (after Astra's audit of receipt 522ff853)

Read this fully before working. Paper level only. No Lean, no git writes, no sub-agents, never touch
`~/.git-credentials`. Write ONLY your own report file. Honest labels with a "hypotheses checked" line per claim.
Never write PROVED-PAPER unless you have checked every hypothesis of every theorem you invoke (Hodge index needs
rational/algebraic classes or primitivity; Poincaré duality needs pairing against ALL classes, not divisor classes;
Hodge–Riemann needs primitivity; purity for singular supports uses the smooth locus plus the normal bundle;
weight zero does not imply type (0,0)). If a claim fails, say so and give the counterexample.

## Pinned heads
* `integration/gst-hodge-proof-spine` at `b581f3cf` (fetched; copies in `work/integ-docs2/`):
  `JOINT-18-20.md` (closure §18–§20), `0823-ist.md` (read §7, §8, "Late verified additions"), `0753-ist.md`.
* GLM branch `glm53/universal-gst-word` at `522ff853`: the receipt under correction is
  `research/glm/session-039/RECEIPT-SRC02-W2-LIFT.md` (repo at `work/HC-PROOF`), with worker reports
  `SRC02-2-picard-w2-lift.md`, `SRC02-3-saturation-audit.md`, `SRC02-4-gysin-check.md` in the same directory.
* PR5 audit comments (copies `work/integ-docs2/pr5-<id>.md`): 8297764160, 8297782768, 8297801150 (Astra's
  corrections), 8298026513 (DOT's non-coordinate support example).
* Older sources: `work/integ-docs/2027-01-02-0653-ist.md` (§4, §5, §6, §7), `2027-01-02-0723-ist.md` §2.

## Target (unchanged)
`GSTHypothesis`; SRC-02: arbitrary smooth projective fourfold `X`, primitive rational (2,2) `α`,
`q(Z) = ∫_X α ∪ cl(Z)`; need an actual `q`-visible prime surface without assuming a target cycle.

## Context: the web and the modular criterion (0653 §7, 0823 §7)
`π : Y = Bl_{p_i} X → X`, curve web `f : Y → ℙ³` with section `s`, dense affine `U ⊂ ℙ³`, `Λ = R¹f_*ℤ`,
boundary `D = ℙ³ ∖ U`. Clemens–Kerr decomposition on `H⁴(Y)`: `P₀ = f^*s^*`, `P₂ = (s_* − f^*κ)∫_f`,
`P₁ = 1 − P₀ − P₂` (self-adjoint, integral, fixed denominators). `H³(U, Λ) ≅ P₁H⁴(Y_U)`. Minimal weight-4
class `γ` = image of `α` through the gate. Modular criterion: for unbounded `n`, `γ mod n = Σ_i G_{S_i}(u_{i,n})`
over actual base divisors, each `u_{i,n} ∈ H¹(S_i°, J[n])` reducing from an integral class (type (1,1) may be
dropped, 0723 line 21). Then silence gives `n | fixed · α²`.

## The errors found in receipt 522ff853 (all to be corrected)
1. §6.1 claimed: silence ⇒ `α` primitive ⇒ `α² > 0` for REAL (2,2) `α`. FALSE: `S = E×E` non-CM, `t` a real
   (1,1) class orthogonal to `NS(S)`, `X = S×ℙ²`, `α = t·h`: silent, but `(H_S+h)α ≠ 0`. Divisor classes do not
   span the real (1,1) classes. Correct for RATIONAL `α` via hard Lefschetz + grade 1 + Hodge index on rational `NS`.
2. §5(d) claimed every real (1,1) class is a real combination of algebraic divisors. FALSE (same `t`).
3. §5(a) claimed the constant part of `J[n]` is harmless because `H³(ℙ³) = 0`. `H³(ℙ³) = 0` does not imply
   `H³(U) = 0`. Separate the minimal-weight (2,2) piece over ℚ from arbitrary finite coefficients.
4. §6.3 treated the cone `D` (with vertex) as a line bundle retracting to `E`. Wrong: `D` is the affine cone
   (contractible); `Bl_p D = Tot O_E(−1)`; `D° = D∖{p}` is a `ℂ^*`-bundle of Euler −6; purity gives
   `H³_D(U,Λ/n) ≅ H¹(D°,Λ/n)(−1)` with `0 → H¹(E,Λ/n) → H¹(D°,Λ/n) → (Λ/n)[6] → 0`. Weight zero after
   twisting does NOT mean type (0,0). Only the genuine (1,1) graph (`E` → elliptic `C` by coordinate squares)
   is algebraic, not all of `H¹(E)⊗H¹(C)`.
5. §4(b) claimed odd `n` makes the deck group odd. FALSE: `Sp(2g, ℤ/n)` contains `−I`. The correct route is
   `2·image = 0` (zero for odd `n`) with swap-stabilizer signs, full normalization, connected pair curves,
   affine Lefschetz and factors of 2 tracked.
6. §4(d) said the global lift is automatic "exactly when" `H⁰(Z_reg, Λ_ℚ) = 0`. Vanishing is sufficient;
   necessity needs an actual nonzero obstruction map.
7. §6.2 claimed boundary `P₁`-classes are nonzero because line bundles numerically trivial on fibres exist.
   Numerically trivial on fibres does not prove the push is nonzero. And one must NOT demand compact equality of
   arbitrary lifts: use the fixed boundary Bockstein exponent `e_D = exp Tor H₃(D,ℤ)` or a compact detector `λ`.
8. Worker 1 (moving modulus) never delivered.

## Report format (your single file)
Assignment; one-sentence answer with labels; numbered results each with label, statement, proof sketch, and
"Hypotheses checked:" line naming every hypothesis of every invoked theorem and whether it holds here;
"Attempted counterexample" section with the outcome; "What remains" as exact inputs; "Handoff" section.
Labels: PROVED-PAPER (all hypotheses checked), REDUCED (to a named input), OPEN, FALSE (with counterexample),
WITHDRAWN (a claim of the earlier receipt that you confirm is wrong).
