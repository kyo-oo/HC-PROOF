# W11 — B.11: expected codimension and nonempty support (GLM session 037)

## Assignment
Boss task B.11: prove the expected codimension of the target-bearing bank locus and the nonemptiness
of its support, from DOT's two statements (`gst-auto-runs/2027-01-01-0953-ist.md` §4,
`2027-01-01-1023-ist.md` §7); deliver a Mathlib-only Lean file and audit slice S19.

## Answer in one sentence
The two DOT passages contain exactly one provable component — the arithmetic of the bound
(`(d+p)/(e+p) >= 7/4` for `6p <= d, 2e <= d`, `(7/4)^p > p+1` for `p >= 2`,
`binom(e+p-1,p-1) >= 2`, hence `p·binom > p`) — which is now written in Lean (uncompiled); the
"expected codimension" itself is a paper-level incidence count that is not formalised, and it is only
a NECESSARY condition: it excludes generic coefficient families and says nothing about nonemptiness
of the support of q-visible banks, which on arbitrary X is the existence problem.
Labels: arithmetic core `ABSTRACT-LEAN-UNCHECKED`; incidence count `OPEN`; "nonempty support on
arbitrary X" `HODGE-STRENGTH`.

## Exact statements relied on (file:line, quoted)
* `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md:66` heading
  "Coefficient-space necessary codimension for correlated target-bearing bank"; `:68`:
  "For d, e=floor((d−1)/2), on any actual seam S dim≥p−1, finite projection to P^{p−1} and generic
  unisolvent eval allow N=binom(e+p−1,p−1) ordered actual marks independent eval of H^e. Square
  Lagrange separators multiply actual H first jets and padding ⇒ simultaneous first jets of degree d.
  At each mark singular cut p values + rank<p p×2p matrix codim p+1, total2p+1. Marked incidence dim
  parameter−N; fiber ≥N(p−1), hence reducible coefficient codim≥p binom(e+p−1,p−1)." and
  "Not every low-dimensional family excluded: special correlated families may lie entirely in
  high-codim locus; generic unstructured low-axis coefficient wave cannot."
* `research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md:132` (§7):
  "**Correction to 0923 generic obstruction:** since ALL pairs regular as complete sequence K,
  swapping a_i,b_i to smaller degree in each pair DOES preserve regularity. Thus 0923 d≥6p
  very-general no-small-factor bank actually excludes ALL positive p+1-pair decompositions. Parameter
  dim of CI ideals multidegree e is ≤Σ h_Z(e_i) ..., containing F incidence codim h_Z(d). For
  r=p+1,e_i≤d/2, Hilbert series coefficient comparison: each binomial ratio ≥(d+p)/(d/2+p)≥7/4,
  product≥(7/4)^p>p+1 for p≥2,d≥6p. Hence h_Z(d)>Σ h_Z(e_i). Finite degree tuples, generic none."
* BRIEF F1 (`research/glm/january-closure/W-A-acceptance-reduction.md`): at a chart `(V,H,p)`,
  `∀ α ∈ rationalHodgeSubspace, ∀ q, q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0`
  is equivalent to `ChartHodgeStatement V H p`.

## Result
### 1. What is pure arithmetic (now in Lean, unchecked)
All with ℕ inputs, conclusions over ℚ; `d / 2` is Euclidean division, so `e ≤ d/2` reads `2 * e ≤ d`
(the floor version of (a) is the stronger statement, since its denominator is the smaller one).
* (a) `ratio_ge_seven_quarters (d p) (hd : 6 * p ≤ d) (hp : 1 ≤ p) :
    7/4 ≤ ((d+p : ℕ) : ℚ) / ((d/2 + p : ℕ) : ℚ)`. Proof: `3p ≤ d/2` (`Nat.le_div_iff_mul_le`), the
  cross-multiplied inequality `7(d/2 + p) ≤ 4(d + p)` is `7x + 3p ≤ 4d` from `3p ≤ x`, `2x ≤ d`.
* (b) `four_pow_mul_lt_seven_pow_step`, `four_pow_mul_lt_seven_pow (hp : 2 ≤ p) : 4^p * (p+1) < 7^p`
  (induction from `p = 2`: `48 < 49`; step uses `4(n+1) ≤ 7n` for `n ≥ 2`), and
  `seven_quarters_pow_gt : ((p+1 : ℕ) : ℚ) < (7/4)^p`.
* (c) `binom_ratio_mono : e ≤ e' → (d+p)/(e'+p) ≤ (d+p)/(e+p)` and
  `binom_ratio_ge_seven_quarters (hd : 6 * p ≤ d) (he : 2 * e ≤ d) : 7/4 ≤ (d+p)/(e+p)`.
* (d) `two_le_binom (he : 1 ≤ e) (hp : 2 ≤ p) : 2 ≤ (e+p-1).choose (p-1)` and
  `support_codim_gt_p : p < p * (e+p-1).choose (p-1)`; `e_floor_ge_one : 3 ≤ d → 1 ≤ (d-1)/2`.
* product forms: `seven_quarters_pow_le_prod` (p ratios `>= 7/4` have product `>= (7/4)^p`) and
  `prod_gt_of_ratio` (that product exceeds `p+1`).
Checks performed on the statements: `(7/4)^p > p+1` is FALSE at `p = 1` (`7/4 < 2`), so DOT's
`p ≥ 2` is necessary; `two_le_binom` fails at `p = 1` (`binom(e,0) = 1`) and at `e = 0`
(`binom(p-1,p-1) = 1`), so `e ≥ 1` (i.e. `d ≥ 3`) is necessary; equality `(d+p)/(d/2+p) = 7/4`
holds exactly at `d = 6p`. The "binomial ratio" of 1023 is
`binom(d+p,p)/binom(e+p,p) = ∏_{j<p} (d+p-j)/(e+p-j)`, each factor `≥ (d+p)/(e+p) ≥ 7/4`
(the factor inequality reduces to `e ≤ d`); `prod_gt_of_ratio` is exactly the arithmetic bridge from
this to `binom(d+p,p) > (p+1) binom(e+p,p)`, hence to `h_Z(d) > Σ h_Z(e_i)` for `p+1` terms — the
product identity itself is not formalised (standard, paper level).

### 2. What is geometric incidence counting (paper level, not formalised) — `OPEN`
* 0953 §4: existence of `N = binom(e+p-1,p-1)` "unisolvent" marks on a seam `S` of dim `>= p-1`
  (this `N` is `h^0(P^{p-1}, O(e))`); "square Lagrange separators ⇒ simultaneous first jets";
  per-mark codim `2p+1` (p values + rank drop of a `p × 2p` matrix, codim `p+1`); "fibre >= N(p-1)".
  Note the per-mark count gives `(2p+1) - (p-1) = p+2` per mark, so `p·N` is a weaker consequence —
  consistent, but the stated bound is not tight. The whole count presumes an "actual seam" and an
  "actual reducible cut"; it never constructs one.
* 1023 §7: parameter dimension of complete-intersection ideals of multidegree `e` bounded by
  `Σ h_Z(e_i)`, "Hilbert series coefficient comparison" between `h_Z(k)` and `binom(k+p,p)`,
  genericity over finitely many degree tuples. These are dimension counts on Hilbert schemes /
  graded ideals, absent from Mathlib and from the repo.
* Neither passage involves `q`, `α`, `cycleClass` or `rationalHodgeSubspace`: a "target-bearing"
  bank is used only as "a coefficient family containing a reducible cut".

### 3. Meaning for B.11
The bound `codim >= p · binom(e+p-1,p-1) > p` (for `e >= 1`, `p >= 2`) is a necessary condition on
any coefficient family that contains a reducible `p`-cut with a seam: a generic (unstructured) family
of dimension `<= p` cannot. It therefore EXCLUDES generic coefficient families; it does not show
that the locus of q-visible banks is nonempty on any `X`, and DOT says so ("special correlated
families may lie entirely in high-codim locus"). The 1023 correction strengthens only the negative
side: because regularity of `K = (a,b)` is preserved when the smaller factor is swapped into each
pair, the `d >= 6p` very-generic argument excludes ALL positive `(p+1)`-pair decompositions
`F = Σ a_i b_i`, not only "no-small-factor" banks. DOT adds: "No statement HC false or general
non-Koszul MF excluded."
"Nonempty support of the locus of q-visible banks on arbitrary X" is the existence problem. By F1:
if for every rational `(p,p)` class `α` and every detector `q` with `q α ≠ 0` there is a genuine
`Z : codimensionCycles V.X p` with `q (H.cycleClass p Z) ≠ 0` (a nonempty support), then
`ChartHodgeStatement V H p` holds — so this claim is `HODGE-STRENGTH`; no codimension count can
prove it, and BRIEF F5 says nothing in the repo supplies it.

## Lean file
`GLMProposed/GLMS37W11.lean` (162 lines, `import Mathlib` only, header
"GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W11)", `#print axioms` for all 11 theorems,
no `sorry`/`admit`/`native_decide`/`axiom`/`opaque`/`set_option`). Theorems: `ratio_ge_seven_quarters`,
`four_pow_mul_lt_seven_pow_step`, `four_pow_mul_lt_seven_pow`, `seven_quarters_pow_gt`,
`seven_quarters_pow_le_prod`, `prod_gt_of_ratio`, `binom_ratio_mono`,
`binom_ratio_ge_seven_quarters`, `two_le_binom`, `support_codim_gt_p`, `e_floor_ge_one`
(namespace `GLMS37W11`). Label: `ABSTRACT-LEAN-UNCHECKED` (never compiled).
Identifier audit: every Mathlib name occurs in repo `.lean` files — in owner files for
`Nat.le_div_iff_mul_le, Nat.div_mul_le_self, Nat.mul_le_mul_left, Nat.mul_lt_mul_of_pos_left,
Nat.add_le_add_right, Nat.mul_one, Nat.choose_pos, Nat.exists_eq_add_of_le, Nat.choose_succ_succ,
Nat.lt_succ_of_lt, Nat.lt_succ_self, Finset.prod_range_succ, pow_succ, div_pow, div_le_div_iff₀,
lt_div_iff₀, mul_le_mul_of_nonneg_left, mul_le_mul_of_nonneg_right, trans_le, push_cast, refine'`;
`Nat.cast_le` and `Nat.cast_lt` occur only in the pinned Mathlib copy
(`research/pin/mathlib-51e6992/Order_KrullDimension.lean`), not in owner files. `Nat.choose_le_choose`
/ `Nat.choose_mono` / `div_le_div_of_nonneg_right` are NOT in the repo and were avoided (monotonicity
is done by cross-multiplication, `two_le_binom` by Pascal + `Nat.choose_pos`). Expected axiom list
`[propext, Classical.choice, Quot.sound]`. Residual compile risks (unverifiable here): argument
order of `div_le_div_iff₀` (handled with `refine' ?_`), `omega` on `3 * p * 2`, `push_cast`
normal forms matched by `linarith`/`exact`.

## Places that supply the wanted cycle under another name
* `GSTGeometricRealizationStage2G.lean:197` `bigradedCycleSelector` and `:215`
  `bigradedCycleSelector_spec` (`H.cycleClass p (selector …) = alpha`) — supply a cycle ONLY from
  the hypothesis `h : BigradedBettiHodgeStatement V H` (it is `Classical.choose` of the statement);
  `:338` `hodge_class_has_bigraded_cycle_compact` — from `R : Stage2GCompactRealization V H p`.
* No module of S19 produces `∃ Z, q (H.cycleClass p Z) ≠ 0` from free data (BRIEF F5 confirmed).

## Slice audit (S19, 4098 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTTowerFire | 297 | ℕ arithmetic of `c n = (4^(3^n)-1)/3^(n+1)` (mod 3/9/81 digit reads, `towerReadProfile`) | no (no Hodge/cycle content) | none; imports `GSTBladeWave`; 18 thm, 0 sorry/axiom |
| GSTClassicalHodgeAnalytificationFunctoriality | 180 | point maps of `ComplexSchemeEndomorphism`, `AnalyticEndomorphism`, `toTopCatHom_id/comp` | no (functoriality bookkeeping of the analytification data only) | never connected to `cycleClass`/`HodgeBigradedBettiData`; none |
| GSTGeometricRealizationStage2G | 429 | defines `HodgeBigrading`, `rationalHodgeSubspace` (pullback of `H^{p,p}` along `V_ℚ → ℂ⊗V_ℚ`), `HodgeBigradedBettiData`, `BigradedBettiHodgeStatement`, `Stage2GRealizationObligation`/`Stage2GCompactRealization` | it is the typed home of the `(p,p)` statement, not a source | every "cycle" is conditional (`h`, `hR`, `R`); header itself: "no cycle-class surjectivity or algebraicity statement occurs"; conjugation symmetry `H^{a,b} = H̄^{b,a}` not formalised; `set_option maxHeartbeats 10000000` (owner file) |
| GSTSmoothProjectiveNoetherian | 137 | noetherianity/compactness of smooth projective complex schemes and hyperplane sections, finite irreducible components | no (background) | none |
| GSTWorldtraceArithmetic | 3055 | 189 ℕ theorems on 3-adic digits of `4^(1+3m)` ("worldtrace arithmetic", GAP-A2) | no (pure arithmetic; 278 `decide` calls) | `set_option maxHeartbeats 2000000`, `maxRecDepth 20000` (owner file; forbidden for GLM files); imports `GSTTheActConstruction`, `GSTFourPowerDirectResidue` |

## Repair notes
None assigned.

## What remains
1. `OPEN` (paper level): for `p >= 2`, `d >= 3`, the locus of coefficient vectors of degree-`d` rows
   whose `p`-fold cut is reducible with a seam of dimension `>= p-1` has codimension
   `>= p · binom(e+p-1, p-1)`, `e = floor((d-1)/2)`, in the space of coefficient vectors — the
   marked-incidence count of 0953 §4 (marks, jets, fibre dimension), not formalised.
2. `OPEN` (paper level): `h_Z(d) > Σ_{i ≤ p+1} h_Z(e_i)` for `e_i ≤ d/2`, `p >= 2`, `d >= 6p` — the
   Hilbert-series coefficient comparison of 1023 §7; only its arithmetic core is in Lean.
3. `HODGE-STRENGTH`: "for every smooth projective `X`, Hodge data `H`, `p >= 2`, and class
   `α ∈ rationalHodgeSubspace (H.hodgeBigrading p)`, `α ≠ 0`, the locus of q-visible banks has
   nonempty support: for every `q` with `q α ≠ 0` there is `Z : codimensionCycles X p` with
   `q (H.cycleClass p Z) ≠ 0`" implies `ChartHodgeStatement X H p` (F1) and is not proved by any
   codimension bound; it remains unproved on arbitrary `X`.
4. `ABSTRACT-LEAN-UNCHECKED`: `GLMProposed/GLMS37W11.lean` awaits the CI matrix
   `verify-glm-proposed-mathlib`.
