# WAVE 4 — COMPUTE VERIFICATION BATTERY REPORT (Task 4-a, GST Universal Hypothesis farm)

Run: 2026-12-09 · weapons fired: sympy 1.14.0, PARI/GP 2.17.2 (cypari2), Z3 5.5.0, gmpy2 2.3.2, numpy 2.1.3
(`.venv` had lost z3 + cypari2 + gmpy2 to the sandbox reset — restored via pip before the battery; two-method law enforced throughout.)

## Task 1 — Reproduce the four campaign experiments
| exp | fresh vs stored | verdict |
|---|---|---|
| exp1_weil_approx.py | IDENTICAL modulo `[ t.ts]` wall-clock stamps (104 lines) | PASS |
| exp2_forcedwave.py | byte-identical | PASS |
| exp3_vandermonde.py | byte-identical | PASS |
| exp4_cm_invariant.py | **as-committed CRASHES**: `PariError: syntax error` — GP has no implicit multiplication, string `"x^3-3x-1"` (case 2) is invalid; case 1 completed, case 3 never reached. That is why `exp4_output.txt` never existed. One-line repair (`"3x"` → `"3*x"`, dead line removed) in `exp4_cm_invariant_fixed.py` → clean run, all asserts pass, all 3 cases: 0 invariant lines, 0 invariant planes | PASS after 1-line repair |

## Task 2 — Capacity thresholds (digit-span model), d = 2..6, 200 configs each
3000 implication checks (1000 configs × radices 2, 3, 6 on the same label sets; generic / coordinate-degenerate / boundary samplers).
- Antecedent `|D_q(U)| > q^(d-1)` fired **1622** times (q=2: 779, q=3: 582, q=6: 261) — non-vacuous; every fire certified span TOP (rank d).
- Stronger per-config bound `|D_q(U)| <= q^rank` also held on all 3000.
- Ranks two-method on every check (exact python-Fraction RREF = PARI matrank; sympy third method on 163 spot checks). Checker canary battery: 6/6 planted records behaved.
- **VIOLATIONS: 0. PASS.**

## Task 3 — Mixed-radix carrier w = 3a + 4b mod 6 (LOAD-BEARING)
- Full table: (0,0)→0, (0,1)→4, (0,2)→2, (1,0)→3, (1,1)→1, (1,2)→5. All w ∈ [0,6), 6 distinct values = **bijection D_2 × D_3 → D_6**; explicit inverse {0:(0,0), 1:(1,1), 2:(0,2), 3:(1,0), 4:(0,1), 5:(1,2)}; both round-trips identity.
- Z3: collision assertion **unsat**; per-w unique witnesses match the table (6/6). PARI: independent enumeration + <3>∩<4>={0}, orders 2·3 — internal direct product.
- Threshold multiplicativity 2^(d-1)·3^(d-1) = 6^(d-1) (d=1..8); coordinate-wise lift is a bijection by FULL enumeration for d = 1..6 (up to 46656 pairs).
- **PASS.**

## Task 4 — Vandermonde cyclicity (D2 dependency), 200 trials
c ∈ 2..8, random pairwise-distinct rationals (+20 near-miss adversarial, +10 planted-collision canaries).
- 220/220 distinct-tuple trials: rank = c, det = ∏_{i<j}(m_j−m_i) ≠ 0; **sympy det = PARI matdet (denominator-cleared) = closed form on every trial**.
- 10/10 planted collisions correctly detected (det = 0, rank < c).
- **VIOLATIONS: 0. PASS.**

## Task 5 — Cubic irrationality (D7 dependency), 200 trials
Random (s₀,s₁,s₂) ∈ [−6,6]³, s₀ ≠ 0, no rational root (divisor enumeration = sympy factor_list = PARI polisirreducible, 200/200 agreement); companion C of x³ − s₂x² + s₁x − s₀ (charpoly = f by sympy AND PARI).
- 300 Krylov families {v, Cv, C²v} (integer and rational v ≠ 0): rank 3, det ≠ 0, sympy = PARI throughout.
- Reducible canary (x−1)(x²+1) with eigenvector v=(1,0,1): dependence detected (det 0, rank 1).
- **VIOLATIONS: 0. PASS.**

## Verdict
ALL FIVE TASKS PASS. ZERO RED FLAGS on the campaign's computational claims. One bookkeeping repair: campaign `exp4_cm_invariant.py` needs the one-line PARI-syntax fix (promote `exp4_cm_invariant_fixed.py`) so the missing `exp4_output.txt` receipt can be regenerated.

## Artifacts (this directory)
`exp1_fresh_output.txt` `exp1_norm.txt` `ref1_norm.txt` `exp1_diff.txt` (empty diff) · `exp2_fresh_output.txt` · `exp3_fresh_output.txt` · `exp4_ascommitted_crash.txt` · `exp4_fresh_output.txt` · `exp4_cm_invariant_fixed.py` · `battery2_capacity_thresholds.py` + `battery2_output.txt` · `battery3_mixed_radix_carrier.py` + `battery3_output.txt` · `battery4_vandermonde_d2.py` + `battery4_output.txt` · `battery5_cubic_d7.py` + `battery5_output.txt`
