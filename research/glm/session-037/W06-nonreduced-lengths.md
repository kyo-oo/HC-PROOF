# W06 — Track nonreduced lengths (DOT's same-support conormal rank-jump weight law)  (GLM session 037)

## Assignment
Question: what are the "nonreduced lengths" in DOT's same-support rank-jump law
(`research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md` §2), which part is elementary (weight law,
sign law), what does Lean track under that name, and does slice S14 feed the target.
Files: the DOT report; `GSTNativeNonreducedMaskSaturation.lean`; `GSTNativeActualFiniteProjection.lean`;
the five S14 modules; `/tmp/w06_check.py` (new, scratch); `GLMProposed/GLMS37W06.lean` (new).

## Answer in one sentence
The weight `w_{p,c,l} = Σ_{j<l} C(p−c+l, j)` is an exact positive integer — confirmed by a two-method exact
integer check on all 4495 triples with 0 mismatches (evidence, not proof) — its elementary laws and the sign
law are written in Mathlib-only Lean (never compiled), the geometric identity is DOT's paper-level result and is
NOT formalised, and the only genuine "nonreduced length" in the law (the factor `e(Q)`, and `m_i^{p−c}`) is
tracked by NO Lean module of the repo.   Label: REDUCED

## Exact statements relied on (file:line, quoted)
`research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md`:
* `:19` "0923 Q(I)=(-1)^p q(π_*E_I^p), full existing p-prime range, product/canonical navigation retained."
* `:23-27` "σ_*F^k=0 for k<a, else (-1)^{k−1} i_*s_{k−a}(N) … Therefore signed coefficient
  coeff_W(E_J^p−E_I^p)=(-1)^{p−1} Σ_{k=a}^p binom(p,k)[h^{k−a}](1+h)^(−r)(1−h)^(−1)
  =(-1)^{p−1}[z^{l−1}](1+z)^{p−r}/(1−z) =(-1)^{p−1} w_{p,c,l}, w=Σ_{j=0}^{l−1} binom(p−c+l,j)>0."
* `:28` "Thus Q(J)−Q(I)=−w q([W]). l=1 weight1, l=c weight Σ_{j<c}binom(p,j). Checked p=3,c=2,l=2 gives
  3 E F² + F³ push +4[W]; exact integer cross-check of identity for ALL 4495 triples 2≤p≤30,1≤c<p,1≤l≤c
  via Python (not proof substitute)."
* `:30` "residual regular immersion T=P^{l−1}_{C/(y)}, possibly nonreduced, normal same Chern and
  fundamental generic mult e(Q). Thus exact Q difference −e(Q) w q[W]."
* `:34-35` "Hilbert–Samuel m_i^{p−c} via parameter reduction y_j^{m_i} (same integral closure). … Exact
  Q(J(m))−Q(I)=−Σ_i m_i^{p−c} q([W_i])."
* `:36` "This is source extraction from ACTUAL conormal rank-jump bank, not universal acquisition of bank."

## Result
**1. Where the "lengths" sit.** Three numeric factors occur in DOT's §2, and only two are elementary:
* `w_{p,c,l}` — the weight of the same-support rank jump at a smooth centre. Closed form
  `Σ_{j=0}^{l−1} C(p−c+l, j)`; positive integer; no length of a nonreduced scheme enters.
* `m_i^{p−c}` (line 34-35) — the weights of the symbolic cardinal navigation. `m_i ≥ 1` is the symbolic
  power at the existing cycle `W_i`, `p − c ≥ 1`; a positive integer (`nav_weight_pos` below).
* `e(Q)` (line 30) — the Hilbert–Samuel multiplicity of a parameter ideal `Q` at an lci singular point.
  THIS is a nonreduced length in the strict sense. It is an invariant of the singularity, has no closed form
  in terms of `(p, c, l)`, is NOT covered by the 4495-triple integer check (which checks `w` only), and is
  NOT tracked by any Lean object (see §Lean status below). DOT reports "exact Q difference −e(Q) w q[W]".

**2. Two-method numerical check (Tier-0 evidence, not proof).** Script `/tmp/w06_check.py`, run as
`/home/z/.venv/bin/python3 -I /tmp/w06_check.py` (10 s). Method S: sympy `series`, one truncated series per
distinct exponent `n ∈ {2,…,30}`, coefficient by `.coeff`. Method P: pure-Python `int`, binomial expansion of
`(1+z)^n`, convolved with `1+z+z²+…`. Verbatim output (12 lines):
```
W06 two-method check of w_{p,c,l} = [z^(l-1)] (1+z)^(p-c+l)/(1-z) = sum_{j<l} C(p-c+l, j)
Triples 2<=p<=30, 1<=c<p, 1<=l<=c: 4495; distinct series computed: 29 (main), 29 (bonus)
[S sympy series]   vs closed form: 4495/4495 agree, 0 mismatches
[P pure-Python]    vs closed form: 4495/4495 agree, 0 mismatches
[sympy series]   vs [pure-Python]: 4495/4495 agree
[bonus first form sum_(k>=a) C(p,k)[h^(k-a)](1+h)^(-r)(1-h)^(-1), a=p-l+1] vs closed form: 4495/4495 agree, 0 mismatches
Special case l=1 -> w=1: 435 triples, all agree
Special case l=c -> w=sum_(j<c) C(p,j): 435 triples, all agree
Example p=3,c=2,l=2: w=4 = 3EF^2 term 3 + F^3 term 1 (3E^2F term 0); (-1)^(p-1)=+1 -> +4[W]
Positivity: 4495/4495 weights > 0; min 1, max 1073741793 at (p,c,l)=(30, 29, 29)
All values are exact Python ints; sympy 1.14.0, Python 3.12.16
```
Counts: 4495 triples (= DOT's count) = Σ_{p=2}^{30} (p−1)p/2; the bonus line also checks DOT's FIRST form
(the Segre-class sum `Σ_{k≥a} C(p,k)[h^{k−a}](1+h)^{−r}(1−h)^{−1}`, `a = p−l+1`, `r = c−l`), so the
coefficient identity is confirmed in two independent symbolic forms against the closed form. No mismatch.
The maximum is `2^30 − 31` as it must be. This is an integer cross-check of an algebraic identity; it says
nothing about the geometric step that identifies `coeff_W(E_J^p − E_I^p)` with that identity.

**3. Hand derivation of the elementary identity (for the record, not formalised).** Write `r = c−l`,
`a = p−l+1`, `n = p−c+l = p−r`. Since `E|_T = −h` on `T = P^{l−1}` and `σ_*F^k = (−1)^{k−1} s_{k−a}(N)`,
the `[W]`-coefficient of `(E+F)^p − E^p = Σ_{k≥1} C(p,k) E^{p−k} F^k` is
`(−1)^{p−1} Σ_{m=0}^{l−1} C(p, m+a) [h^m] s(N)` with `s(N) = (1+h)^{−r}(1−h)^{−1}` — DOT's first form.
`(1+z)^n/(1−z) = (Σ_k C(n,k) z^k)(Σ_i z^i)` gives `[z^{l−1}] = Σ_{j<l} C(n,j)` because `l−1 < n`.
The two forms agree on every checked triple (bonus line); I have no proof of their equality in general.

## Lean file
`GLMProposed/GLMS37W06.lean` (Mathlib only, `import Mathlib`, 110 lines). Label: ABSTRACT-LEAN-UNCHECKED.
`w n l := ∑ j ∈ Finset.range l, n.choose j` (so `w_{p,c,l} = w (p−c+l) l`), and:
`w_pos : 1 ≤ l → 0 < w n l` · `w_succ : w n (l+1) = w n l + n.choose l` · `w_one : w n 1 = 1` ·
`w_strict_mono_of_lt : l ≤ n → w n l < w n (l+1)` · `w_top : c ≤ p → w (p−c+c) c = ∑_{j<c} p.choose j` ·
`w_example_p3_c2_l2 : w (3−2+2) 2 = 4` · `neg_one_pow_succ : (−1:ℤ)^(p+1) = −(−1:ℤ)^p` ·
`sign_shift : 1 ≤ p → (−1:ℤ)^(p−1) = (−1:ℤ)^(p+1)` · `neg_one_pow_mul_self : (−1:ℤ)^p * (−1:ℤ)^p = 1` ·
`sign_compose : 1 ≤ p → (−1:ℤ)^p * (−1:ℤ)^(p−1) = −1` · `nav_weight_pos : 1 ≤ m → 0 < m^k`.
`#print axioms` is issued for every theorem (11). Name verification: every Mathlib identifier occurs in owner
`.lean` files (repo-usage counts): `Finset.mem_range` 41, `Finset.single_le_sum` 20 (argument order from
`GSTOwnerGradedDefectAmplification.lean:122`), `Finset.sum_range_succ` 51, `Finset.range_one` 2,
`Finset.sum_singleton` 10, `Nat.choose_zero_right` 2, `Nat.choose_pos` 7 (owner form `Nat.choose_pos (by omega) :
0 < Nat.choose (c+k-1) k`, `GSTNativeCompleteSectionLeading.lean:27`), `Nat.sub_add_cancel` 19,
`Nat.choose_one_right` 1, `pow_succ` 223, `mul_neg` 22, `one_mul` 135, `neg_neg` 13, `Nat.mul_pos` 7.
NOT used because unverified here: `neg_one_pow_mul` (0 repo uses; the sign law is derived from `pow_succ`) and
`Nat.lt_add_of_pos_right` (0 uses; replaced by `omega`). Points a compiler could object to: `rw [pow_succ]`
is relied on to rewrite both identical factors in `neg_one_pow_mul_self`; `show w (3−2+2) (1+1) = 4` relies on
the defeq `2 = 1 + 1`. NOT in the file, and NOT formalised anywhere: the coefficient identity itself and the
geometric statement `coeff_W(E_J^p − E_I^p) = (−1)^{p−1} w_{p,c,l}` (pushforward of exceptional powers on the
blow-up of a regular centre) — that is DOT's paper-level result. The two-method check is evidence only.

## Lean status of "nonreduced lengths" in the repo
`GSTNativeNonreducedMaskSaturation.lean` (73 lines) tracks NO length. Its only object is an ideal:
`:11-13` `def saturation (J : Ideal R) (m : R) : Ideal R := Ideal.comap (algebraMap R (Localization.Away m))
(Ideal.map (algebraMap R (Localization.Away m)) J)`; `:15-16` `mem_saturation : x ∈ saturation J m ↔ ∃ n : ℕ,
m^n*x ∈ J`; `:25` `J ≤ saturation J m`; `:30-35` `retained_local_ideal` — for a prime `P` with `m ∉ P`,
`(saturation J m).map (algebraMap R (Localization.AtPrime P)) = J.map (…)`, i.e. the LOCALISED IDEAL is
unchanged at retained primes; `:48-49` `nilpotent_mask_removed : (∃ n, m^n ∈ J) → saturation J m = ⊤`;
`:55-56` `unit_change`. The words appear in prose only: `:10` "This does not replace multiplicities by one."
and `:31` "every original localized ideal, quotient, and multiplicity is preserved exactly." — there is no Lean
object named `length`, `mult`, `Hilbert`, `multiplicity` or `residueDegree` in the file (grep: 2 hits, both doc
comments). `GSTNativeActualFiniteProjection.lean` (141 lines): grep for `length|mult|Hilbert|multiplicity|
residueDegree` — 0 hits. It builds `projection : X ⟶ Proj (targetGrade)` from a basepoint-free homogeneous
family (`:38-42`), proves `projection_finite : IsFinite (projection …)` (`:83-86`) and `finite_from_empty_bank`
(`:112-134`, a finite `f : X ⟶ Proj` whose coordinate-plane inverse image is a prescribed zero locus);
no fibre degree, no multiplicity, no length is recorded. Conclusion: in these two owner modules Lean tracks
only the EQUALITY of localised ideals under saturation; the "nonreduced length" (Hilbert–Samuel `e(Q)`, the
symbolic `m_i`) exists in DOT's prose only. (A repo-wide grep for that vocabulary in `GST*.lean` hits many
other files; those were not audited here.)

## Places that supply the wanted cycle under another name
None found in Lean. The cycles of DOT's §2 are the existing grade-`p` primes `W_i ⊂ C_reg` ("the bank",
lines 30, 34); the law READS them (`q([W_i])`) and does not construct them. DOT's own caveat `:36`: "source
extraction from ACTUAL conormal rank-jump bank, not universal acquisition of bank". In Lean the only cycle
supplier remains `codimensionCycles` (`GSTGeometricRealizationStage2D.lean:42`), which returns nothing with a
prescribed `q`-reading (BRIEF F5).

## Slice audit (S14, 1965 lines; none of the five modules mentions `ChartHodgeStatement`, `GSTHypothesis`,
`NativeGSTSingleFoldOrbitLaw`, `RealizedCorrespondenceKrylovCertificate`, `codimensionCycles`, `cycleClass`,
`AlgebraicCycle`, `SmoothProjectiveComplexScheme` or `HodgeBigradedBettiData` — grep count 0 in each)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTTheAct | 215 | ternary-digit number theory: `the_act : ∀ K ≥ 8, noTernaryTwo (4^K) = false`, its equivalences with `hTailF` and the Erdős statement, `front_law` | No | equivalences take `hB : erdos_even_conjecture_iff_tailF` and `hOdd : erdos_ternary_2_conjecture_odd` as explicit boundary inputs (`:58`, `:86`); `set_option maxHeartbeats 20000000` (`:9`) |
| GSTUniversalAddressBridge | 338 | `AddressRing N := Fin N → ℤ`; `worldAddressLinearEquiv : ShapeCoef S ≃ₗ[ℤ] AddressRing N`; sector projectors; `universal_address_bridge_crown` | No | none; the crown (`:262-283`) only restates four earlier theorems; pure bookkeeping on `GSTWorldShape N` |
| GSTUniversalLefschetzCosmology | 473 | "Lefschetz" endomorphism `L = H + V` on `WorldCoef A B`: `(digitEndo)^B = 0`, `(carryEndo)^A = 0`, `L^(A+B−1) = 0`, binomial law, sector/Poincaré interfaces | No | naming flag: "Lefschetz"/"Poincare" are combinatorial shift operators on a model module, with no map to `RationalSingularCohomology`; no hidden hypotheses |
| GSTDiagonalRead | 501 | window law `digit3 (4^(3^v·u)) (v+1+j) = digit3 (u·lteCoeff v) j`, fire families, `WindowCleanDust`, `hTailF_of_dust_empty` | No | `hTailF_of_dust_empty` (`:433-437`) needs `hB` AND `∀ K ≥ 8, ¬ WindowCleanDust K` — the unproved residue; number theory, unrelated to cycles |
| GSTDimensionFreeHodgeDiagonal | 438 | `isWorldHodgeClass p f : ∀ x, x.1.1 ≠ p ∨ x.2.1 ≠ p → f x = 0`; rank-one classification of such `f` over ℤ and ℚ | No | naming flag: "Hodge class" here is a support condition on `ShapeCoef (outputShape A B)` (`:59-63`), NOT `rationalHodgeSubspace (H.hodgeBigrading p)`; theorems are unconditional but carry no geometric Hodge content |

## Repair notes
None assigned.

## What remains
1. GEOMETRIC (DOT, paper-level, not formalised, not verified by me): for smooth projective `X`, a regular
   immersion `I` of codimension `c < p`, a grade-`p` prime `W` of `C_reg` with conormal corank `l`
   (`1 ≤ l ≤ c`), `J = (x_1,…,x_{c−l}) + (x_{c−l+1},…,x_c)(x_1,…,x_c,y_1,…,y_{p−c})`, `B = Bl_I X`,
   `σ : Bl_T B → B` with `T = P^{l−1}` the residual centre, `F` its exceptional divisor, `E_J = E_I + F`:
   `coeff_W(E_J^p − E_I^p) = (−1)^{p−1} Σ_{j=0}^{l−1} C(p−c+l, j)`.
2. NONREDUCED LENGTH (OPEN, the actual content of "track nonreduced lengths"): at an lci singular generic
   point the weight becomes `e(Q)·w_{p,c,l}`, `e(Q)` the Hilbert–Samuel multiplicity of the parameter ideal
   `Q = (I, y)`. Nothing in the repo defines, bounds or tracks `e(Q)` in Lean; the integer check does not
   cover it; DOT gives no formula for it.
3. NAVIGATION (DOT; cycles supplied): for an existing finite bank `W_i ⊂ C_reg` and `m_i ≥ 1`,
   `Q(J(m)) − Q(I) = −Σ_i m_i^{p−c} q([W_i])`, conditional on a coherent global parameter-supported ideal and
   rank-`(c−1)` submodule (`:34-36`). Elementary part done (`nav_weight_pos`); the decoding claim
   ("superincreasing integer weights") is DOT's and was not checked.
4. LEAN: `GLMProposed/GLMS37W06.lean` has never been compiled; it needs the `verify-glm-proposed-mathlib`
   job. A Mathlib formalisation of `[z^{l−1}] (1+z)^n/(1−z) = Σ_{j<l} C(n,j)` (power series) was not attempted.
