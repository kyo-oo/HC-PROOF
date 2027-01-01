# W12 (B.12) — Compute the actual exceptional multiplicity (GLM worker 12, 2027-01-01)

Labels: OWNER (quoted, file:line at HEAD 58c25b32; owner files cited are byte-identical at HEAD, DOT pin `c928fd72`, Astra
base `a0e6144c` and W06's HEAD `3be37040`, by blob hash) / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE (paper) / OPEN.
Pins: DOT `c928fd72` `2027-01-01-0953-ist.md` §2 (rank jump, symbolic navigation), `0923-ist.md` §2 (`Q(I) = (−1)^p q(π_*E_I^p)`).
W10 is ABSENT from the directory (not read). Mathlib names: /tmp/mathlib-src/mathlib4-4.33.0-rc2 (paths from `Mathlib/`).
Arithmetic CHECK, not a proof: `python3 -I /tmp/w12_check/check_w12.py` — 0 mismatches (CHECKS 1-8). No Lean was run.

## 0. Verdict

1. Both DOT weights are recomputed from scratch from one push lemma (§2): `coeff_W(π_*(E_J^p − E_I^p)) = (−1)^{p−1} w`
   with `w = w_{p,c,l} = Σ_{j<l} binom(p−c+l, j)` (rank jump, residual regular centre `T = P^{l−1}`) and
   `w = m^{p−c}` (symbolic, residual fat point). Hence `Q(J) − Q(I) = −w·q([W])` in both laws. DOT's two integers,
   sign and exponent are CONFIRMED; the table for `p ≤ 6` is in §3.
2. For `m ≥ 2` the symbolic residual is NOT a regular centre; the regular-centre formula must be replaced by its
   cone form `σ_*(F^p) = (−1)^{p−1} e(K)[pt]`, `e(K)` = degree of `Proj(gr_K)`. DOT's number survives; its
   "regular residual centre" phrasing does not apply to that law.
2b. The computation runs on `B' = Bl_K(B_I)`, which maps to `Bl_J X` but is NOT it in general (§7 M4). The push
   transports by the projection formula, so DOT's result is unaffected; "E_J = E + F" lives on `B'`.
3. The owner's literal record of a jump ideal at its jump prime is `stalkLength = ⊤` (`J` is `I`-primary, not
   `𝔪`-primary), so `pulseCycle` records `0` and `pulseCycle_exact` is unavailable; the residual colength (the owner's
   finite substitute) equals the multiplicity only for `l = 1`, `p−c ≤ 1` or `m = 1`. First disagreements:
   `(p,c,l,m) = (3,1,1,2)`: owner `3`, DOT `4`; `(3,2,2,1)`: owner `⊤`, DOT `4`.
4. The multiplicity lemma is proved on paper by an exact finite argument (Newton basis, Vandermonde, finite
   differences; §5), no asymptotics. Mathlib has NO Samuel multiplicity and no Hilbert–Samuel theorem; it HAS
   `Polynomial.hilbertPoly` (RingTheory/Polynomial/HilbertPoly.lean:110), `Module.length`
   (RingTheory/Length.lean:32) and `reesAlgebra` (RingTheory/ReesAlgebra.lean:39); `AddTorsor` exists and is irrelevant.
5. Sign law (§6): every component of the pushed difference cycle has coefficient of one sign `(−1)^{p−1}`, in both
   laws, although the individual mixed terms `E^{p−k}F^k` can have either sign. Consequence at the READ level:
   cancellation inside a bank needs visibilities of opposite signs — in BOTH laws. The item's sentence "cannot cancel in
   the rank-jump law but can in the symbolic law" is true only for a single jump and is refuted for a bank (§7 M1).

## 1. Target statement

Two integers for the SAME component `W` (grade `p` on a regular centre `C` of codimension `c < p`, `s := p − c ≥ 1`):

| law | DOT ideal at `η_W` | pushed difference | multiplicity of `W` |
|---|---|---|---|
| rank jump (0953 §2) | `J_l = (x_1..x_r) + (x_{r+1}..x_c)(x_1..x_c, y_1..y_s)`, `r = c−l` | `π_*(E_J^p − E_I^p) = (−1)^{p−1} w_{p,c,l}[W]` | `w_{p,c,l} = Σ_{j=0}^{l−1} binom(p−c+l, j)` |
| symbolic (0953 §2) | `J(m) = (x_1..x_{c−1}, x_c², x_c (y)^m)` | `π_*(E_J^p − E_I^p) = (−1)^{p−1} m^s [W]` | `m^{p−c}` |

with `Q(J) − Q(I) = (−1)^p q(cl π_*(E_J^p − E_I^p)) = −w·q(cl[W])`. Owner names (GSTNativeCodimensionCyclePresentation.lean):
`codimensionPointCycle X p x : codimensionCycles X p` (:37-48), `realizeFiniteCodimensionPresentation X p φ := φ.sum fun x q =>
q • codimensionPointCycle X p x` (:57-61), `linearMap_realizeFiniteCodimensionPresentation (cl) (φ) : cl (realize …) =
φ.sum (fun x q => q • cl (…))` (:135-143),
and the abstract law `proper_blowup_mixed_push … (hExceptional : push (exceptional^c) = sign*center) : push (pull source * exceptional^c) = sign * (source*center)` (GSTUniversalResolvedSupportHodge.lean:2638-2648) — the multiplicity must sit inside `center`.

## 2. One push lemma for both laws (GLM-INFERENCE)

**Local model.** `R = κ[[x_1..x_c, y_1..y_s]]`, `κ = κ(W)`, `𝔪 = (x,y)`, `I = (x_1..x_c)`, `dim R = p`. The coefficient of
`[W]` in `π_*(α)` is the degree over `κ` of the push of `α` in this model: flat base change along `Spec O_{X,η_W} → X`
localizes `π_*(α)` to `coeff_W[η_W]`, push-forward commutes with flat base change, completion (same residue field) keeps
the multiplicity of a zero-cycle, and blow-ups and `O(−E)` commute with base change. (Standard; authenticates only.)

**Charts of `B_I`.** `D_+(x_i)`, `I·O = (x_i) = O(−E)`. Both ideals satisfy `I² ⊂ J ⊂ I`, hence `√J = I` (same support).
Let `σ : B' := Bl_K(B_I) → B_I`, `F` the Cartier divisor with `O(−F) = K·O_{B'}` (`K := J·O_{B_I}·O(E)`). On `B'` the
ideal `J·O_{B'} = O(−E−F)` is invertible, so by the universal property of the blow-up there is a unique `X`-morphism
`φ : B' → Bl_J X`, with `φ^*E_J = E + F`. As `φ` is proper birational between integral schemes, the projection formula
gives `π_*(E_J^p∩[Bl_J X] − E_I^p∩[B_I]) = π_{B'*}((E+F)^p − E^p)`. `φ` need NOT be an isomorphism (§7 M4): "E_J = E + F"
is an identity on `B'`, not on `Bl_J X`.

* Rank jump, good chart (`i ≤ r`): `J_l·O = (x_i)`, `K = O`. Bad chart (pivot `x_c`): `J_l·O = x_c·I_T`,
  `I_T = (u_1, …, u_r, x_c, y_1, …, y_s)` in `S = κ[[u_1..u_{c−1}, x_c, y_1..y_s]]` (`u_j = x_j/x_c`); a regular
  sequence, so `T = P(u_{r+1}, …, u_{c−1}, x_c) = P^{l−1} ⊂ E|_{y=0} ⊂ E = P^{c−1}` is a regular centre of codimension
  `a = r + 1 + s = p − l + 1`.
* Symbolic, good chart (`i < c`): `J(m)·O = (x_i)`, `K = O`. Bad chart (pivot `x_c`): `J(m)·O = x_c·K(m)`,
  `K(m) = (u_1, …, u_{c−1}, x_c, (y)^m)`, `𝔪_S`-primary, supported at the point `{u = x_c = y = 0}`.

With `E = σ^*E_{B_I}` (a Cartier divisor on `B'`):

  `π_*(E_J^p − E_I^p) = Σ_{k=1}^p binom(p,k) E^{p−k}·σ_*(F^k)`   (projection formula).

**Residual-intersection formula** (Fulton, blow-up / excess intersection; ASSUMED, standard): with `i_T : T' ↪ B_I` the
(possibly nonreduced) centre of codimension `a`, `F = Proj(gr_K O_{B_I}) = P(C_{T'}B_I)`, `ζ = c_1(O_F(1))`, and
`s_j(T') := q_*(ζ^{a−1+j} ∩ [F])` (Segre classes of the cone, `q : F → T`), one has `σ_*(F^k) = 0` for `k < a` and
`σ_*(F^k) = (−1)^{k−1} i_{T,*} s_{k−a}(T')` for `k ≥ a`.
*Proof.* `F^k ∩ [B'] = F^{k−1} ∩ [F]`, `O(F)|_F = O(−1)|_F = −ζ`; for `k < a` the cycle has dimension `p−k > dim T`.
For a regular centre `F = P(N^∨_{T/B_I})` (Grothendieck), `s_j(T') = s_j(N) ∩ [T]` by the projective bundle formula
`q_*(ζ^{a−1+j} ∩ [P(N^∨)]) = s_j(N) ∩ [T]`. ∎ (CHECK 5 evaluates the Segre numbers three ways.)

## 3. (a) The two laws from scratch, and the table

**Rank jump.** `N = N_{T/B_I} = O_T(1)^r ⊕ O_T(−1) ⊕ O_T^s`: the `r` directions `u_1..u_r` move `T` inside `E|_{y=0} = P^{c−1}`
(each `{u_i = 0}` is a hyperplane, normal `O(1)`); the `E`-normal is `O(E)|_T = O(−1)`; the `y`-directions are free.
So `c(N) = (1+h)^r(1−h)`, `s(N) = (1+h)^{−r}(1−h)^{−1} = Σ_j σ_j h^j`, `σ_j = Σ_{i=0}^j (−1)^i binom(r−1+i, i)`
(`= 1` for `r = 0`), and `E|_T = −h`. Since `(p−k) + (k−a) = l−1 = deg` on `P^{l−1}`:

  `E^{p−k}·σ_*(F^k) = (−1)^{k−1}(−h)^{p−k} σ_{k−a} h^{k−a} ∩ [T] = (−1)^{p−1} σ_{k−a} [pt]`  (`k ≥ a`), `0` otherwise,
  `coeff_W = (−1)^{p−1} Σ_{k=a}^p binom(p,k) σ_{k−a} = (−1)^{p−1} [z^{l−1}] (1+z)^p Σ_j σ_j z^j`
  `= (−1)^{p−1} [z^{l−1}] (1+z)^{p−r}/(1−z) = (−1)^{p−1} Σ_{j=0}^{l−1} binom(p−r, j)`, and `p − r = p − c + l`. ∎

(Middle equality: `[z^{l−1−j}](1+z)^p = binom(p, l−1−j) = binom(p, a+j)`, DOT's binomial sum.) Checks: `l=1`: `a=p`,
`σ_0=1`, `w=1` (= the symbolic law at `m=1`); `l=c`: `r=0`, `σ_j=1`, `w = Σ_{j<c} binom(p,j)` (DOT); `p=3,c=2,l=2`:
`J = I·(x,y)`, `N = O(−1)⊕O`, `s(N) = 1/(1−h)`, `3EF² ↦ 3[pt]`, `F³ ↦ 1[pt]`, total `4` (DOT).

**Symbolic.** `a = p` (a point), so only `k = p` survives and `coeff_W = (−1)^{p−1} s_0(K(m))`. The centre is not
regular for `m ≥ 2`; `s_0 = deg_{O(1)} Proj(gr_{K(m)} S)·[pt]`, and `F = V(K·O) = Proj(Rees/K·Rees) = Proj(gr_K S)`
with `O(1)|_F` tautological, `Σ_n ℓ((gr_K)_n) z^n = ((1−z)/z) Σ_{n≥1} ℓ(S/K^n) z^n`, hence
`deg Proj(gr_K) = lim_{z→1}(1−z)^{p+1} Σ_n ℓ(S/K^n) z^n = e(K)` (the Samuel multiplicity, §5) `= m^s`. So
`σ_*(F^p) = (−1)^{p−1} m^s [pt]`. ∎ (CHECK 2, CHECK 6.) DOT's "parameter reduction" compares `K(m)` with the
parameter ideal `(u, y_1^m, …, y_s^m)`, whose multiplicity is the product `m^s` of the orders; §5 computes `e(K(m))`
directly from the Hilbert function of `K(m)` itself, so no invariance under integral closure is used.

Table `w_{p,c,l}` for `p ≤ 6` (CHECK 5; the value depends on `(p,c,l)` only through `p−c+l =: M`, as `Σ_{j<l} binom(M,j)`):
each entry `c: (l=1, l=2, …)`.

| `p` | weights by `c` |
|---|---|
| 2 | `1: (1)` |
| 3 | `1: (1)` · `2: (1, 4)` |
| 4 | `1: (1)` · `2: (1, 5)` · `3: (1, 4, 11)` |
| 5 | `1: (1)` · `2: (1, 6)` · `3: (1, 5, 16)` · `4: (1, 4, 11, 26)` |
| 6 | `1: (1)` · `2: (1, 7)` · `3: (1, 6, 22)` · `4: (1, 5, 16, 42)` · `5: (1, 4, 11, 26, 57)` |

Remark (unified family, GLM-INFERENCE). `J(l,m) := (x_1..x_r) + (x_{r+1}..x_c)(x, (y)^m)` has `J(l,1) = J_l`, `J(1,m) =
J(m)`, residual `(u_1..u_r, x_c, (y)^m)` on the same `T = P^{l−1}`. For `s = 1` it is `I_T` with `y ↦ y^m` (a regular
sequence), `T' = T ⊗ κ[y]/(y^m)`, `F = P(N^∨) ⊗ O_{T'}`, `s_j(T') = m·s_j(N)`, multiplicity `m·w_{p,c,l}` (`(3,2,2,2) ↦ 8`); for `s ≥ 2` OPEN.

## 4. (b) The multiplicity as the owner would record it

Owner records (GSTNativePulseCycleAssembly.lean): `localizedLength … := Module.length (Localization.AtPrime P.asIdeal)
(Localization.AtPrime P.asIdeal ⧸ (I.ideal U).map …)` (:16-20); `stalkLength (I) (x) : ℕ∞ := Module.length
(X.presheaf.stalk x) (X.presheaf.stalk x ⧸ stalkIdeal I x)` (:121-122); `pulseCycle (I) (S) := bankCycle S (fun x =>
(stalkLength I x).toNat)` (:165-166) with `bankCycle_apply : bankCycle S m x = if x ∈ S then m x else 0` (:52-53);
`pulseCycle_exact … (hfinite : ∀ x ∈ S, stalkLength I x ≠ ⊤)` (:168-174). `Module.length` is RingTheory/Length.lean:32,
`Module.length_ne_top_iff : Module.length R M ≠ ⊤ ↔ IsFiniteLength R M` (:94), `ENat.toNat_top : toNat ⊤ = 0`
(Data/ENat/Basic.lean:187).

| record | rank jump at `W` | symbolic at `W` |
|---|---|---|
| literal `stalkLength J η_W = ℓ(O_{X,W}/J)` | `⊤` (`y_1^N ∉ J_l` for all `N`: `J_l ⊂ (x)`) | `⊤` (`J(m) ⊂ (x)`) |
| literal `pulseCycle J S` coefficient at `W` | `0` (`(⊤).toNat`), `pulseCycle_exact` hypothesis fails | `0`, same |
| residual colength `Module.length S (S ⧸ K)` (chart ring, W06's finite integer) | `1` if `l=1`; `⊤` if `l ≥ 2` (`u_{r+1}` is free mod `I_T`) | `binom(m+s−1, s)` |
| DOT multiplicity | `w_{p,c,l}` | `m^s` |

GLM-INFERENCE. (i) The literal record disagrees with the multiplicity in every case: `0` versus `w ≥ 1`, `m^s ≥ 1`; first
case `(p,c,l,m) = (2,1,1,1)`: `0` vs `1`. (ii) For `l = 1` the residual colength equals the multiplicity iff `s ≤ 1` or `m = 1`:
`binom(m+s−1, s) < m^s` for `s, m ≥ 2` (CHECK 2: `Π_{i<s}(1+i/m) ≤ (s+1)!/2^s < s!`), and for
`l ≥ 2` the colength is `⊤`. First disagreements with numbers: `(3,1,1,2)`: `R = κ[[x,y_1,y_2]]`, `J(2) = (x², x(y)^2)`,
residual `K = (x, y^2)`: owner `ℓ(S/K) = 3`, DOT `e(K) = 4` (`H = 3, 13, 34, 70`, third difference `4`), pushed
coefficient `+4`; and `(3,2,2,1)`: `J = (x_1,x_2)(x_1,x_2,y)`, residual `(x_2, y) ⊂ κ[[u,x_2,y]]`: owner `⊤`
(`T = P^1`), DOT `w = 4`. (iii) Consequently the owner's cardinal step `pulseCycle_difference … (hswitch : stalkLength J x
= if x = w then 2 else 1)` (:187-194) has no instance here: the step `m → m+1` of the symbolic law is
`(m+1)^s − m^s` (`1→2`: `2^s − 1`) in the push and `binom(m+s, s) − binom(m+s−1, s) = binom(m+s−1, s−1)` in the record.

Correction to W06 §2 (its verdicts stand): `nil(R/J) = (x_c)/J ≅ R/(J : x_c)` is NOT of finite length for `c ≥ 2` nor
in its Case A (`x_1..x_{c−1}`, resp. `z`, stay free); `binom(m+s−1,s)` is the length of `κ(W)[[y]]/(y)^m` = of the residual `K(m)`.

## 5. (c) The multiplicity lemma: exact statement, paper proof, Mathlib inventory

**Lemma (GLM-INFERENCE, proved).** Let `a, s ≥ 1`, `p = a + s`, `m ≥ 1`, `S = κ[[u_1..u_a, y_1..y_s]]` (or
`κ[u,y]` localized at `(u,y)`, or `κ[u,y]` itself: the quotients below are finite-dimensional), `K = (u_1, …, u_a, (y)^m)`
with `(y)^m` spanned by the monomials `y^β`, `|β| = m`. Then for all `n ≥ 1`
`ℓ_S(S/K^n) = H(n) := Σ_{k=1}^{n} binom(n−k+a−1, a−1)·binom(mk+s−1, s)`  (W06's function; W06's `c` is `a`, W06's `r` is `s`)
is a polynomial in `n` of degree `p` with leading coefficient `m^s/p!`; hence `e(K) := p!·lim_n H(n)/n^p = m^s`.
Geometric case: `a = c` (`u_1..u_{c−1}, x_c`), `s = p−c`.

*Proof.* (1) `K^n = Σ_{i=0}^n (u)^i (y)^{m(n−i)}`, so `u^γ y^β ∉ K^n` iff `|γ| < n` and `|β| < m(n−|γ|)`; counting
monomials gives `H` (CHECK 1 re-derives it from explicit monomial powers).
(2) Newton form: `P(k) := binom(mk+s−1, s)` (degree `s` in `k`) `= Σ_{i=0}^s d_i·binom(k−1, i)`, `d_i = (Δ^iP)(1)`,
and `d_s = s!·lc(P) = s!·m^s/s! = m^s` (the `s`-th difference of a degree-`s` polynomial).
(3) Vandermonde `Σ_j binom(j,i)binom(N−j, q) = binom(N+1, i+q+1)` gives
`H(n) = Σ_i d_i Σ_{k=1}^n binom(n−k+a−1, a−1) binom(k−1, i) = Σ_{i=0}^s d_i·binom(n+a−1, a+i)` (CHECK 3).
(4) `Δ^p binom(n+a−1, a+i) = 0` for `i < s` (degree `< p`) and `Δ^p binom(n+p−1, p) = 1` (as `Δ binom(n+d−1,d) =
binom(n+d−1,d−1)`); hence `Δ^pH = d_s = m^s`, the leading term of `H` is `m^s binom(n+p−1, p)`, of leading
coefficient `m^s/p!`. ∎ (CHECK 2: `Δ^pH(1) = m^s` for `a,s ≤ 4`, `m ≤ 6`.) Alternative (CHECK 4): `Σ_{k≥1} binom(mk+s−1,s)
T^k = pnum_{m,s}(T)/(1−T)^{s+1}` with `pnum` a polynomial of degree `≤ s+1` and `pnum(1) = m^s`.

**Mathlib-only statement (GLM-PROPOSED):** §8 `hilbert`, `samuel` (= W06's `SamuelResidual` with `(c,r) := (a,s)`),
`SamuelParamPower`, `LengthParamPower`. Steps (2)-(4) are binomial identities over `ℤ`; the length identity (monomial
ideals in `MvPolynomial (Fin a ⊕ Fin s) ℚ`) is the part not proved here.

**What exists / what is missing in the pinned Mathlib.**
* Exists: `Polynomial.hilbertPoly (p : F[X]) : (d : ℕ) → F[X]` (RingTheory/Polynomial/HilbertPoly.lean:110) — the
  polynomial equal for large `n` to `[X^n]` of `p/(1−X)^d`; `coeff_mul_invOneSubPow_eq_hilbertPoly_eval (d) (hn :
  p.natDegree < n) : (p * invOneSubPow F d : F⟦X⟧).coeff n = (hilbertPoly p d).eval n` (:166-167);
  `existsUnique_hilbertPoly` (:195); `natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt` (:246-247). With
  `d := p+1` and `p := pnum_{m,s}` this is the Hilbert polynomial of `H`; the Samuel multiplicity is
  `p! • leadingCoeff (hilbertPoly pnum (p+1)) = pnum.eval 1`. Also `Module.length` (Length.lean:32),
  `Module.length_quotient` (:124), `reesAlgebra` (ReesAlgebra.lean:39, `mem_reesAlgebra_iff` :64), `MvPolynomial.basisMonomials` (Basic.lean:203).
* `multiplicity`: the only ring-theoretic notion is `emultiplicity [Monoid α] (a b : α) : ℕ∞` (RingTheory/Multiplicity.lean:45),
  the largest `n` with `a^n ∣ b` — the order along a PRINCIPAL ideal, not a Samuel multiplicity; `multiplicity a b :=
  (emultiplicity a b).untopD 1` (:50); `rootMultiplicity` (polynomials); a combinatorial constant in Besicovitch.
  `hilbertSamuel`: 0 hits. `HilbertSeries`/`hilbertSeries`: 0 hits. `samuel`: no mathematical hit.
* `AddTorsor (G) (P) [AddGroup G] extends AddAction G P, VSub G P` (Algebra/Torsor/Defs.lean:57) exists: an
  affine-space class; `IsTopologicalAddTorsor` (Topology/Algebra/Group/Torsor.lean:27), `NormedAddTorsor`
  (Analysis/Normed/Group/AddTorsor.lean:37). No relation to ideals or multiplicities.
* Missing (the NEXT definitions): (1) `samuelMultiplicity (R) [IsLocalRing R] [IsNoetherianRing R] (K : Ideal R)
  (hK : K.IsPrimary) (hrad : K.radical = maximalIdeal R) : ℕ := p! • (leading coefficient of n ↦ Module.length R (R ⧸ K^n))`
  — needs the Hilbert–Samuel theorem "n ↦ ℓ(S/K^n) is eventually a polynomial" (absent: no associated graded, no
  analytic spread, no depth/Cohen–Macaulay, `IsSystemOfParameters` 0 hits); (2) `e(K) = e(K̄)` under integral closure
  (no `integralClosure` of an ideal: only `integralClosure : Subalgebra R A`, RingTheory/IntegralClosure/Algebra/Basic.lean:216);
  (3) the blow-up as a scheme (`BlowingUp`/`IsBlowup`/`AffineBlowup`: 0 hits; "blowup" occurs only in a comment,
  ReesAlgebra.lean:17); (4) `push (F^p) = (−1)^(p−1) • e • [W]` (W06 §5 (ii)).

## 6. (d) Multiplicity-weighted read and the sign law

**Sign law (GLM-INFERENCE).** For every jump prime `W` of either law `(−1)^{p−1}·coeff_W(π_*(E_J^p − E_I^p))` is
`w_{p,c,l} > 0`, resp. `m^s > 0` (§3). So the pushed difference is `(−1)^{p−1}` times an effective cycle: at the cycle
level the components of a bank never cancel (each coefficient is `≥ 1` in absolute value), in BOTH laws. The positivity is
a property of the TOTAL only: `σ_1(N) = Σ_{i≤1}(−1)^i binom(r−1+i,i) = 1 − r < 0` for `r ≥ 2`, so the mixed terms
`E^{p−k}F^k` push with both signs (`(p,c,l) = (5,4,2)`: `σ_1 = −1`) and the identity of §3 is needed for the sign.

**Read.** For a bank `W_i` with jumps `l_i` (rank jump) or exponents `m_i` (symbolic), with `q_i := q(cl[W_i])`:
`Q(J) − Q(I) = (−1)^p·q(cl Σ_i coeff_i [W_i]) = −Σ_i w_i·q_i`, `w_i = w_{p,c,l_i}` resp. `m_i^s`. In owner types the pushed
difference is the presentation `∑ i, ((−1)^(p−1) * (w i : ℚ)) • single (x i)` and `linearMap_realizeFiniteCodimensionPresentation`
(GSTNativeCodimensionCyclePresentation.lean:135-143) gives the weighted read (W07 `read_of_pushed_cycle`).

**Cancellation (GLM-INFERENCE, §8 `weighted_read`).** With `w_i > 0`: `Σ_i w_i q_i = 0` and some `q_i ≠ 0` imply some
`q_i > 0` and some `q_j < 0`: a bank read vanishes only through opposite-sign visibilities, in both laws. The laws differ
in BREAKABILITY: symbolic weights are free and every cancellation is broken by one one-component step
`q_i = −(f(2_i) − f(1))/(2^s − 1)` (W06 L1); rank-jump weights are fixed by `(p, c, l_i)`, so a cancellation at fixed
jump orders (e.g. `l_i ≡ 1`, read `−Σ q_i`) is permanent within that law unless the jump orders change.

## 7. Paid / assumed / open; counter-models

* PAID (OWNER): the names of §1 and §4. PAID (DOT, paper): both weights, the sign and `Q(J) − Q(I) = −w q([W])`.
* GLM-INFERENCE (this item): §2 push lemma, §3 recomputation and table, §4 records, §5 lemma, §6 sign law. CHECKS are not proofs.
* ASSUMED (standard, authenticates only): flat base change of proper push-forward; residual-intersection formula;
  projective bundle formula; `deg Proj(gr_K) = e(K)`.
* OPEN: (i) a Mathlib Samuel multiplicity (§5); (ii) the monomial length identity; (iii) the pushed difference as an owner
  `FiniteCodimensionPresentation` (W07 §5 (i)); (iv) the unified family for `s ≥ 2`; (v) a visible bank component (W03 §2(c)).
* M1 (refutes the item's sentence for banks). Rank jump, `p=2, c=1, l=1`, two jump primes `W_1, W_2` with `q_1 = 1`,
  `q_2 = −1`: `J = (x², xy)`, `w = 1` each, read `−(1·1 + 1·(−1)) = 0`. Components of one bank DO cancel in the
  rank-jump law when visibilities have opposite signs. True statement: a SINGLE jump has read `−w q_W`, which is `0`
  iff `q_W = 0` (nothing to cancel); a bank cancels iff `Σ w_i q_i = 0`.
* M2 (chart pitfall, found while checking the §3 remark). In one chart of `T = P^1`, `ζ² = hζ` with `h` principal gives
  `ζ² ∩ [F] = 0` and the wrong total `6`; the point where `h` vanishes lies in the other chart. Push top powers globally.
* M3 (owner record). `pulseCycle J {η_W}` is the zero cycle for every jump ideal (§4), while the pushed cycle has
  coefficient `(−1)^{p−1} w ≠ 0`.
* M4 (failed identity: `Bl_J X ≅ Bl_K(B_I)` for `I² ⊂ J ⊂ I`). `S = κ[x_1,x_2,y]`, `I = (x_1,x_2)`,
  `J = (x_1, x_2², x_2y)` (the `c=2, m=1` law). In the chart `D_+(x_1)` of `Bl_J X` the ring is
  `κ[x_1,x_2,y,D,E]/(x_1D−x_2², x_1E−x_2y, Dy−x_2E)`, `D = x_2²/x_1`, `E = x_2y/x_1`; at its origin all relations are
  quadratic, so `m/m²` has basis `x_1,x_2,y,D,E` and `I·O = (x_1,x_2)` has a 2-dimensional image there: not principal.
  Hence `Bl_J X ↛ B_I`; `φ` contracts the locus where `I` is not principal. The push needs nothing more (`B'` and the
  projection formula); `proper_blowup_mixed_push` must receive `F` on `B'`.

## 8. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

```lean
namespace W12
/-- Segre number `σ_j = [z^j] (1+z)^(-r) (1-z)^(-1) = ∑_{i≤j} (-1)^i (r-1+i).choose i` (`= 1` when `r = 0`). -/
def segre (r j : ℕ) : ℤ := ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ i * ((r + i - 1).choose i : ℤ)
/-- DOT's weight `w_{p,c,l} = ∑_{j<l} binom (p-c+l) j` (depends on `(p,c,l)` through `p-c+l`). -/
def rankJumpWeight (p c l : ℕ) : ℕ := ∑ j ∈ Finset.range l, (p - c + l).choose j
/-- §3 residual-intersection evaluation (CHECK 5, 560 triples): `a = p-l+1`, sum over `k ∈ [a,p]` of
`binom p k • (−1)^{k−1}(−1)^{p−k} σ_{k−a}`.  Proved on paper (§3); OPEN in Lean. -/
def ResidualCoefficient (p c l : ℕ) : Prop :=
  0 < l → l ≤ c → c < p →
    ∑ k ∈ Finset.Icc (p - l + 1) p,
        (p.choose k : ℤ) * ((-1 : ℤ) ^ (k - 1) * (-1) ^ (p - k) * segre (c - l) (k - (p - l + 1)))
      = (-1 : ℤ) ^ (p - 1) * ((rankJumpWeight p c l : ℤ))

/-- Rank-jump read of a bank with jump orders `l i ∈ [1,c]`: FIXED positive weights, no parameter
(contrast W06 `pushRead d base vis m`, whose weights `(m i)^d` are free). -/
def jumpRead {ι : Type*} (p c : ℕ) (base : ℚ) (vis : ι → ℚ) (l : ι → ℕ) : ℚ :=
  base - ∑ i, vis i * ((rankJumpWeight p c (l i) : ℚ))

/-- §6: with positive weights a vanishing read with a nonzero visibility forces visibilities of opposite signs. -/
theorem weighted_read {ι : Type*} [Fintype ι] (w vis : ι → ℚ) (hw : ∀ i, 0 < w i)
    (h0 : ∑ i, w i * vis i = 0) (hne : ∃ i, vis i ≠ 0) : ∃ i j, 0 < vis i ∧ vis j < 0 := by
  classical
  by_contra h
  push_neg at h
  have hall : (∀ i, 0 ≤ vis i) ∨ (∀ i, vis i ≤ 0) := by
    by_cases hp : ∃ i, 0 < vis i
    · obtain ⟨i₀, hi₀⟩ := hp; exact Or.inl fun j => (h i₀ j).resolve_left (not_le.mpr hi₀)
    · push_neg at hp; exact Or.inr fun i => le_of_not_gt (hp i)
  obtain ⟨i₀, hi₀⟩ := hne
  refine hi₀ ?_
  obtain hall' | hall'' := hall
  · exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j).le (hall' j)) h0) i₀ (Finset.mem_univ i₀))).resolve_left (ne_of_gt (hw i₀))
  · exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos
        (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j).le (hall'' j)) h0) i₀ (Finset.mem_univ i₀)))
      .resolve_left (ne_of_gt (hw i₀))

/-- W06's Hilbert function (W06 `c := a`, W06 `r := s`) and the Samuel multiplicity as the `(a+s)`-th difference at `1`. -/
def hilbert (a s m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (n - k + a - 1).choose (a - 1) * (m * k + s - 1).choose s
def samuel (a s m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (a + s + 1), (-1 : ℤ) ^ (a + s - i) * ((a + s).choose i : ℤ) * (hilbert a s m (i + 1) : ℤ)
/-- §5 (W06 `SamuelResidual`): `e (u, (y)^m) = m ^ s`; paper proof by Newton basis, Vandermonde,
`Δ^p binom (n+p-1) p = 1`.  OPEN in Lean (a binomial identity over `ℤ`). -/
def SamuelParamPower (a s m : ℕ) : Prop := 0 < a → 0 < s → 0 < m → samuel a s m = (m ^ s : ℤ)
/-- §5 step (1): the colength IS the monomial count, for `K` the span of `X (inl i)` and the `y`-monomials of degree `m`
in `R := MvPolynomial (Fin a ⊕ Fin s) ℚ` (finite length, since `K` is `(u,y)`-primary).  OPEN in Lean. -/
def LengthParamPower (R : Type*) [CommRing R] [AddCommGroup R] [Module R R] (K : Ideal R) (a s m n : ℕ) : Prop :=
  Module.length R (R ⧸ (K ^ n)) = hilbert a s m n
/-- (b) Owner record: an infinite strict descending chain of submodules forces `Module.length = ⊤`
(route: `Module.length_eq_height`, Length.lean:39, `Order.krullDim_eq_top_iff`, Order/KrullDimension.lean:722);
applied to `stalk ⧸ stalkIdeal J w` with the chain `span {y_1 ^ n}` this gives `stalkLength J w = ⊤`, hence
`pulseCycle J S w = ((⊤ : ℕ∞).toNat : ℚ) = 0`.  OPEN in Lean. -/
def LengthTopOfChain {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (f : ℕ → Submodule R M) : Prop :=
  (∀ n, f (n + 1) < f n) → Module.length R M = ⊤
end W12
```
`weighted_read` is the only complete proof (unchecked); `ResidualCoefficient`, `SamuelParamPower`, `LengthParamPower`,
`LengthTopOfChain` are OPEN statements, never axioms. Integrator: instantiate `LengthParamPower` at the monomial ideal; feed
`proper_blowup_mixed_push` with `c := p`, `sign := (-1) ^ (p - 1)`, multiplicity inside `center := (w : A) * [W]` (W06 §5 (ii)), `F` on `B'`.
