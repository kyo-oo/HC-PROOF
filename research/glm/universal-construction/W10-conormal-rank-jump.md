# W10 (B.10) — Force the conormal rank jump at the required grade (GLM worker 10, 2027-01-01)

Labels: OWNER (quoted, file:line at HEAD 3be37040, re-verified byte-identical at HEAD 58c25b32; every owner
file cited is byte-identical to DOT's base a0e6144c by blob hash) / GLM-PROPOSED (Lean, unchecked) /
GLM-INFERENCE (paper argument) / OPEN. Pin: DOT `c928fd72`, `research/proof-assembly/gst-auto-runs/
2027-01-01-0953-ist.md` §2 (lines 21-36). Arithmetic CHECK (not a proof): `python3 -I /tmp/w10_check/check_w10.py`
(weight identity on all 286 triples 2 ≤ p ≤ 12, 1 ≤ c < p, 1 ≤ l ≤ c, three evaluations plus the sign;
expected-codimension arithmetic; c = 2 chart algebra with monomial ideals). Not repeated: W05 dictionary,
W06 lengths, W09 centre construction, W08 audit.

## 0. Verdict

1. LOCAL LAW CONFIRMED (GLM-INFERENCE, §2). In the bad pivot chart of `Bl_I X`, `J·O = O(−E)·K` with
   `K = (x_1/x_c, …, x_r/x_c, x_c, y_1, …, y_{p−c})`; in every good pivot `J·O = I·O`, i.e. `K = 1`.
   **Correction to the item:** good pivots exist only for `r ≥ 1`. For `c = 2, l = 2` (`r = 0`) BOTH pivots
   are bad, with `K = (x_c, y)` in each; "K = 1 in the good pivots" is vacuous there. `T = V(K)` is the
   `P^{l−1}` of `E` over `κ(η_W)`; `a = p − l + 1 = r + 1 + (p − c)`; the Chern roots of `N_{T/B}` are
   `h` (r times), `0` (p − c times), `−h` (once), `c(N) = (1+h)^r(1−h)`. The identity
   `w = Σ_{j<l} binom(p−c+l, j) = [z^{l−1}](1+z)^{p−r}/(1−z)` is re-derived in §2.4 and checked.
2. GLOBAL (§3, the main result). The local form at `η_W` is AUTOMATIC for every `N'` whose fibre there has
   rank `r`, with the bank ideal `K = I_{W/C}^{(m)}` (Lemma 3.1). So the whole forcing question is whether a
   grade-p prime is a component of the degeneracy locus `D_r(N' → I/I²)`. Its expected codimension in `C` is
   `(c − r)(s − r)` for `s` conormal sections (Porteous, Lemma 3.2).
3. LEMMA (§3.2, the one requested). With `s = r + 1` sections the expected codimension is `l = c − r`, so
   grade `p` forces `r = 2c − p`, an admissible rank (`0 ≤ r ≤ c − 1`) iff `⌈p/2⌉ ≤ c ≤ p − 1`.
   DOT's `r = c − 1` (`l = 1`) then forces `p = c + 1`. For `p ≥ c + 2` the corank-1 locus of `c` sections is
   a hypersurface of `C` (codim 1 ≠ p − c) or empty (a frame); DOT's literal `c − 1` sections have corank 1
   along ALL of `C` and first degenerate in corank 2 at expected codimension 2.
4. CORRECTION to the item's lemma (§3.3). The bound "c ≥ p − 1 unless r = 2c − p" is an artifact of
   `s = r + 1`. In general grade `p` requires `l·(s − c + l) = p − c`; for `l = 1` this is `s = p − 1`
   sections, expected codimension `p − c` for EVERY `c < p`, with nonzero Porteous class for high twist. The
   codimension of the centre is not the obstruction; the NUMBER of conormal sections is.
5. OWNER (§4). No rank-drop, degeneracy-locus, conormal-sheaf or Fitting object in the five files;
   `GSTNativeExcessResolution.lean` does not exist. Closest elsewhere: `GSTNativeSmoothIncidenceCenter`
   (docstring plus Chern-polynomial arithmetic), `gst_all_codimension_determinantal_chern_extraction`
   (Porteous class supplied as `hPorteous`) and `conormal_rank_drop_coefficient` (a ℚ identity).
6. FAILED IDENTITY for DOT (§5): "`c − 1` conormal sections have corank 1 exactly along `W` of codimension
   `p − c` in `C`". The expected codimension of that locus is `(c−(c−1))·((c−1)−(c−1)) = 0`.

## 1. Target statement (exact Lean types)

Owner data (W05 §1, W09 §2): rows `G : Fin c → MvPolynomial (Fin (n+1)) ℂ`, centre `supportIdeal e G`, a point
`W : CodimensionPoint V.X p`, its chart prime `chartPrime hU ⟨W.1, _⟩` of height `p`, and the stalk
`Localization.AtPrime P`, regular of dimension `p` with `p` parameters (`actual_stalk_regular`,
GSTNativeActualNormalDimension.lean:60-61; `actual_stalk_exact_normal_parameters`, :79-85).
W09 §4 left `Jump (G) (W) : Prop := True` "to be replaced by the B.10 definition". Replacement:

```lean
/-- DOT's jump at the grade-p point `W`, in the owner's chart-stalk language.  `v` = images of the c rows
(normal parameters of the centre), `y` = parameters of `W` inside the centre, `J` = the mutated ideal.
`r` = conormal rank of `J` at `W`: dim_κ of `(J/I²) ⊗ κ(W)`; the corank is `c − r`. -/
def Jump (V : SmoothProjectiveComplexScheme) (c p : ℕ) (hcp : c ≤ p) (W : CodimensionPoint V.X p) (r : ℕ) : Prop :=
  ∃ (U : V.X.Opens) (hU : IsAffineOpen U) (hW : (W : V.X) ∈ U),
    let P := chartPrime hU ⟨(W : V.X), hW⟩
    let R := Localization.AtPrime P
    ∃ (J : Ideal R) (v : Fin c → R) (y : Fin (p - c) → R),
      let I : Ideal R := Ideal.span (Set.range v)
      Ideal.span (Set.range (Fin.append v y)) = maximalIdeal R ∧
      I ^ 2 ≤ J ∧ J ≤ I ∧
      Module.finrank (R ⧸ maximalIdeal R) (J ⧸ (I ^ 2 + (maximalIdeal R) • J)) = r
```

The mutation (`I² ≤ J ≤ I`, same support, `J = I` off a bank) is the input `J`; the rank-`r` fibre is the only
invariant of `J` that enters the weight `w_{p,c,l}`.

## 2. (a) Local algebra

### 2.1 Setup (GLM-INFERENCE)
`R = O_{X,η_W} = κ[[x_1..x_c, y_1..y_{p−c}]]`, regular of dimension `p`; `I = (x_1,…,x_c)`; `W = V(x,y)`;
`E := I/I² = ⊕_j O_C·x_j`, free of rank `c` over `O_C = κ[[y]]`; `1 ≤ l ≤ c`, `r = c − l`, and
`J = (x_1,…,x_r) + (x_{r+1},…,x_c)·(x_1,…,x_c, y_1,…,y_{p−c})`.
`I² ⊂ J` (`x_i x_j ∈ (x_1..x_r)` if `i ≤ r`, else `∈ x_i·(x)`); `J ⊂ I`; `√J = I` (`x_i ∈ J` for `i ≤ r`,
`x_i² ∈ J` otherwise); `J·R[y_1^{-1}] = I·R[y_1^{-1}]`. Since `(x_{r+1}..x_c) ⊃ (x_{r+1}..x_c)·x`,
`J = (x_good) + (x_bad)·(y) + I²`, i.e. `J/I² = ⊕_{i≤r} O_C x_i ⊕ (y)·⊕_{i>r} O_C x_i`; its fibre at `η_W`
has dimension `r` (conormal rank `r`, corank `l`).

### 2.2 Charts for c = 2 (explicit)
`Bl_I R` has the charts `x_1 ≠ 0` and `x_2 ≠ 0`; chart `i` has ring `S_i = κ[[x_j/x_i (j ≠ i), x_i, y]]`,
`E = V(x_i)`, `I·O = (x_i) = O(−E)`.
* `l = 1` (`r = 1`): `J = (x_1, x_2², x_2 y_1, …, x_2 y_{p−2})`.
  * good pivot `x_1` (`v := x_2/x_1`): `J·O = (x_1, v²x_1², v x_1 y_j) = x_1·(1, v²x_1, v y_j) = (x_1) = I·O`.
    `K = 1`; the blow-up of `J` is an isomorphism over this chart.
  * bad pivot `x_2` (`u := x_1/x_2`): `J·O = (u x_2, x_2², x_2 y_j) = x_2·(u, x_2, y_1, …, y_{p−2}) = O(−E)·K`,
    `K = (u, x_2, y)`: `m`-primary with `a = p = 1 + 1 + (p − 2)` generators; `T` = a point (`P⁰`).
    `w_{p,2,1} = binom(p−1, 0) = 1` (W06 Case B).
* `l = 2` (`r = 0`): `J = (x_1, x_2)·(x_1, x_2, y) = (x_1², x_1x_2, x_2², x_1 y_j, x_2 y_j) = I·I_W`.
  Both pivots are bad: pivot `x_1`: `J·O = (x_1², v x_1², v²x_1², x_1 y_j, v x_1 y_j) = x_1·(x_1, y)`,
  `K = (x_1, y)`; pivot `x_2`: `J·O = x_2·(x_2, y)`, `K = (x_2, y)`. Both have `a = 1 + (p − 2) = p − 1`
  generators. The two points glue to `T = E_{η_W} = P¹ = P^{l−1}`. `w_{p,2,2} = 1 + p`.
CHECK (monomial ideals, script §3; `p = 3, 4, 5`, `l = 1, 2`): `I² ⊂ J ⊂ I`, `rad J = I`, `J = I` off `W`,
`J·O = O(−E)·K` in both charts, number of minimal generators of `K` equals `a` in every bad pivot.

### 2.3 General chart, the residual centre and its normal bundle
Pivot `i`: `S_i = κ[[u_j := x_j/x_i (j ≠ i), x_i, y]]`.
* `i ≤ r` (good): `(x_1..x_r) = (x_i)` and `(x_bad)(x,y) ⊂ (x)(x,y) = (x_i)·(x_i(u,1), y) ⊂ (x_i)`. So
  `J·O = (x_i)`, `K = 1`.
* `i > r`, say `c` (bad): `(x_1..x_r) = x_c·(u_1..u_r)`; `(x_{r+1}..x_c) = x_c·(u_{r+1},…,u_{c−1},1) = (x_c)`,
  so `(x_bad)(x,y) = (x_c)(x,y) = x_c·(x_c, y)`. Hence
  `J·O = x_c·(u_1,…,u_r, x_c, y_1,…,y_{p−c}) = O(−E)·K`.
`K` is generated by `a = r + 1 + (p − c) = p − l + 1` linear forms of a regular local ring of dimension
`(c−1) + 1 + (p−c) = p`: a regular immersion `T` of codimension `a`. CONFIRMED. `T ⊂ E` (`x_c ∈ K`) and
`T = {u_1 = … = u_r = 0, y = 0} ⊂ P^{c−1} × Spec κ[[y]]`, the `P^{l−1}` of directions
`[0:…:0:x_{r+1}:…:x_{c−1}:x_c]` over the point `η_W`.
Normal bundle. `0 → N_{T/E} → N_{T/B} → N_{E/B}|_T → 0`. `I·O|_E = O_E(1)`, so `E|_E = −ζ` and
`N_{E/B}|_T = O(E)|_T = O_T(−h)` with `h = ζ|_T`. `N_{T/E} = N_{T/P^{c−1}} ⊕ (tangent of the y-disc)|_T =
O_T(h)^r ⊕ O_T^{p−c}` (the ideal of `T` in `P^{c−1}` is `(x_1..x_r) = O(−1)^r`). Chern roots: `h` (r times),
`0` (p − c times), `−h` (once); `c(N_{T/B}) = (1+h)^r(1−h)`; `E|_T = −h`. CONFIRMED.

### 2.4 Blow-up of T and the weight
`Bl_J X ≅ Bl_{J·O}(Bl_I X)`: `I² ⊂ J` gives the factorisation (on a chart where `I·O = (f)`, `f² ∈ J·O` and
`h·f ∈ J·O` for all `h ∈ I·O` force `I·O ⊂ J·O`), and `Bl_J X` is final among `Bl_I X`-schemes on which
`J·O` is invertible. Over the good charts `J·O` is already invertible: `σ` is an isomorphism there. In the
bad pivot `J·O = x_c·K` with `x_c` a nonzerodivisor, and `t ↦ x_c t` identifies `Rees(K)` with `Rees(x_c K)`:
`σ` is there the blow-up of `T`. `J·O_{B'} = σ*(x_c)·σ*K = O(−σ*E − F)`, so `E_J = σ*E + F`.
With `E_J^p − E^p = Σ_k binom(p,k) E^{p−k}F^k` and `F^k ∩ [B'] = (F|_F)^{k−1} ∩ [F]`, `F|_F = −ζ_F`
(`K·O_{B'}|_F = O_F(1)`):
`σ_*(F^k ∩ [B']) = (−1)^{k−1} s_{k−a}(N_{T/B}) ∩ [T]` for `k ≥ a`, and `0` for `k < a`. (SEG1)
`E|_T = −h` and `s_j(N) = [z^j](1+hz)^{−r}(1−hz)^{−1} = h^j·[u^j](1+u)^{−r}(1−u)^{−1}`, so
`∫_T (−h)^{p−k} s_{k−a}(N) = (−1)^{p−k} [u^{k−a}](1+u)^{−r}(1−u)^{−1}` (degree `p − a = l − 1`,
`∫_T h^{l−1} = 1`). Therefore
`coeff_W(E_J^p − E^p) = (−1)^{p−1} Σ_{k=a}^{p} binom(p,k)·[u^{k−a}](1+u)^{−r}(1−u)^{−1}`. (SEG2)
Re-derivation of `w`. Put `j = k − a`, `0 ≤ j ≤ p − a = l − 1`. Since `a + l − 1 = p`,
`binom(p, a + j) = binom(p, l − 1 − j)`, so the sum is the coefficient of `u^{l−1}` in
`(Σ_i binom(p,i) u^i)·(1+u)^{−r}(1−u)^{−1} = (1+u)^{p−r}(1−u)^{−1}`:
`coeff_W(E_J^p − E^p) = (−1)^{p−1}·[z^{l−1}](1+z)^{p−r}/(1−z)` and
`w_{p,c,l} = [z^{l−1}](1+z)^{p−r}(1−z)^{−1} = Σ_{j=0}^{l−1} binom(p−r, j) = Σ_{j=0}^{l−1} binom(p−c+l, j)`. (W)
With `Q(I) = (−1)^p q(π_*E_I^p)` (0923 §2, W06 §2): `Q(J) − Q(I) = (−1)^p (−1)^{p−1} w·q([W]) = −w·q([W])`.
CHECK (script §1): `Σ_j binom` = coefficient of the generating function = `Σ_k binom(p,k)·h_{k−a}(−α)`
(complete homogeneous symmetric function of the negated Chern roots, by recursion) = `Σ_k binom(p,k)` times
the Newton inverse of `(1+h)^r(1−h)`; sign `(−1)^{p−1}`; `p − a = l − 1`; `a = r + 1 + (p − c)`: 286/286
triples, 0 mismatches. DOT's `p = 3, c = 2, l = 2`: the terms `k = 2, 3` give `3` and `1`, so
`3EF² + F³ ↦ 4[W]`. This is a check, not a proof.
Special values: `l = 1`: `w = 1` (DOT's navigation; W06's `−m^{p−c} q([W])`); `l = c`: `w = Σ_{j<c} binom(p,j)`;
`l = p − c` (the grade-forced value of §3.2): `w = Σ_{j<l} binom(2l, j) = (2^{2l} − binom(2l,l))/2`
(`1, 5, 22, …`).
Remark (GLM-INFERENCE / OPEN). (W) is the law of the REDUCED residual centre (`m = 1`, `K = I_{W/C}`).
For symbolic weights `m > 1` the residual ideal is `K(m) = (u_good, x_c, (y)^m)` with nonreduced centre
`V(K(m))`. For `l = 1` (`a = p`) no mixed term `k < p` occurs and W06's `−m^{p−c} q([W])` stands. For
`l ≥ 2` and `m > 1` the mixed terms involve the Segre classes of the nonreduced centre; only positivity is
known (DOT line 30). OPEN at paper level; it does not affect (W).

## 3. (b) The global forcing question

### 3.1 Where the rank is read
Let `C ⊂ X` be smooth of codimension `c < p`, `E := I/I²` locally free of rank `c`, `L` ample,
`σ_1, …, σ_s ∈ H⁰(C, E ⊗ L^d)` global conormal sections, `φ : O_C^s → E ⊗ L^d`,
`N' := image(φ) ⊗ L^{−d} ⊂ E`, `D_k(φ) := {x ∈ C : rank φ(x) ≤ k}`, and `J :=` preimage in `I` of
`N' + K·E` for an ideal sheaf `K` on `C` (the bank).

**Lemma 3.1 (the local form is free; GLM-INFERENCE).** Let `W ⊂ C_reg` be irreducible,
`I_{W/C,η_W} = (y_1,…,y_{p−c}) =: m`, `K_{η_W} ⊇ m` (e.g. `K = I_{W/C}^{(m')}`), and `rank_{η_W} φ = r`.
After a frame change of `E_{η_W}` lifting a basis change of the fibre,
`N'_{η_W} + m·E = ⊕_{i≤r} O_C x_i ⊕ m·⊕_{i>r} O_C x_i`. Hence `J/I² = ⊕_{i≤r} O_C x_i ⊕ K·⊕_{i>r} O_C x_i`,
`I² ⊂ J ⊂ I`, `√J = I`, and for `K = I_{W/C}` this is DOT's `J` of §2.
*Proof.* Write `σ_i = Σ_j a_ij x_j`, `a_ij ∈ O_{C,η_W}`. If `σ_i(η_W) ≠ 0` then, after the frame change,
`a_ij ∈ m` for `j > r`, so `σ_i ∈ x_i + m·E`; if `σ_i(η_W) = 0` then `σ_i ∈ m·E`. Conversely
`x_i = σ_i − Σ_j (a_ij − δ_ij) x_j ∈ N'_{η_W} + m·E`. ∎
So the TYPE of the jump at `W` (`r`, hence `l` and `w`) is read off the rank of `φ` at `η_W`; DOT's "if
transverse" (line 36) reduces to "the bank ideal is supported on `W`", which holds by construction.
Forcing the jump at grade `p` means forcing a grade-`p` prime `W` with `rank_{η_W} φ = r < c`, i.e. a
component of `D_r(φ) \ D_{r−1}(φ)` of codimension `p − c` in `C` (codimension `p` in `X`).

**Lemma 3.2 (expected codimension; GLM-INFERENCE, Porteous).** If `D_r(φ)` has the expected codimension
at `η_W`, it equals `(c − r)(s − r)` in `C`. The Porteous class of `D_r` is `Δ_{c−r, s−r}(E⊗L^d − O^s)`,
which is `c_{c−r}(E⊗L^d)` when `s = r + 1` and `c_1(E⊗L^d)^{s−r}` when `r = c − 1`. For general sections
`D_r` has at least the expected codimension, and a nonzero class then forces a component of exactly that
codimension. (Genericity is a Bertini-type input, NOT owner-native: W09 §3(ii); the owner's own incidence
remark keeps "(or is empty)", GSTUniversalResolvedSupportHodge.lean:2665.)

### 3.2 The lemma requested by the item (s = r + 1 sections)
**Lemma B (GLM-INFERENCE).** Fix `p > c ≥ 1` and let `σ_1, …, σ_{r+1}` be general sections of `E ⊗ L^d`
with `r ≤ c − 1`, so that `D_r` has expected codimension `c − r = l` in `C` (codimension `2c − r` in `X`).
Then `D_r` has a component of grade `p` only if `2c − r = p`, i.e. `r = 2c − p`, and then `l = p − c`.
The rank `r = 2c − p` is admissible (`0 ≤ r ≤ c − 1`) iff `⌈p/2⌉ ≤ c ≤ p − 1`, i.e. `c ≥ (p+1)/2`.
For `c = p − 1` this is `r = c − 1`: DOT's rank, `l = 1`, a hypersurface section of `C`.
Hence, with one more conormal section than the rank at the jump, the rank-jump route yields a grade-`p` prime
only when `c ≥ p − 1` (i.e. `c = p − 1`), unless the rank is chosen as `r = 2c − p`, which needs
`c ≥ (p+1)/2`. For `c < p/2` no rank works in this family: `r + 1 ≤ c` sections of a rank-`c` bundle cannot
degenerate to codimension more than `c` in `C`.
**DOT's `r = c − 1` for `p ≥ c + 2`, exactly.** Two readings.
(a) `r + 1 = c` sections (a framing matrix of `E ⊗ L^d`): the corank-1 locus `D_{c−1}` is the hypersurface
    `det(σ_1,…,σ_c) = 0` of `C`, of codimension `1 = p − c` only for `p = c + 1`. For `p ≥ c + 2` every
    component has grade `c + 1 ≤ p − 1 < p` (WRONG CODIMENSION), unless the determinant is nowhere zero, in
    which case the locus is EMPTY; then `σ_1..σ_c` frame `E ⊗ L^d` and `c_1(E ⊗ L^d) = c_1(E) + c·d·h = 0`
    (`h = c_1(L)|_C`), impossible for `d ≫ 0`.
(b) DOT's literal count, `c − 1` sections that are independent at the generic point (`N'` a rank-`(c−1)`
    sub-bundle): the corank-1 locus is ALL of `C` (codimension 0, grade `c`): the jump runs along the whole
    centre and selects no `W`. The first proper degeneracy locus `D_{c−2}` has expected codimension
    `(c − (c−2))·((c−1) − (c−2)) = 2` with corank at least 2 there: of the right codimension only for
    `p = c + 2` (and then the rank at `W` is `c − 2 = 2c − p`, NOT `c − 1`, with `w_{c+2,c,2} = 5`); for
    `p ≥ c + 3` it is of the WRONG CODIMENSION (`2 ≠ p − c`; a grade-`p` sublocus would have more than the
    expected codimension and is not produced by general sections), or EMPTY when `N'` is a sub-bundle
    everywhere (no degeneracy at all).

### 3.3 Correction: the number of sections, not the codimension of the centre
**Lemma C (GLM-INFERENCE).** With `s` sections and rank `r` at `W`, grade `p` requires
`(c − r)(s − r) = l·(s − c + l) = p − c`. So `l` divides `p − c`, `l ≤ c`, and `s = c − l + (p − c)/l`.
(i) `l = 1` (DOT's type, `w = 1`, the W06 navigation): `s = p − 1` sections of the rank-`c` conormal;
     `D_{c−1}` has expected codimension `p − c` in `C` for EVERY `c < p`, with Porteous class
     `c_1(E⊗L^d)^{p−c} = (c_1(E) + c·d·h)^{p−c}`, whose leading term `(c·d)^{p−c} h^{p−c}` is nonzero for
     `d ≫ 0`. The corank-1 jump at grade `p` is therefore forced by `p − 1` general high-twist conormal
     sections from a centre of ANY codimension `c < p`.
(ii) Fewest sections: `s = r + 1` forces `l = p − c`, `r = 2c − p` (Lemma B).
(iii) CHECK (script §2), `(l, s, r)` with expected codimension `p − c`: `p = 4, c = 2`: `(1,3,1), (2,1,0)`;
      `p = 5, c = 2`: `(1,4,1)`; `p = 6, c = 2`: `(1,5,1), (2,2,0)`; `p = 7, c = 3`: `(1,6,2), (2,3,1)`.
The item's bound "c ≥ p − 1 unless `r = 2c − p`" is correct for `s = r + 1` and false in general: for
`c < p/2` grade `p` is still reached with `l = 1` and `s = p − 1` (e.g. `c = 1, p = 5`: four sections of the
line bundle `I/I²`, `D_0` their common zero scheme of codimension 4 in `C`, class `c_1(E⊗L^d)^4`).
Still open, paper level: the bank must BE the degeneracy locus (`K = ∩ I_{W_i/C}^{(m_i)}` over the components
`W_i` of `D_r`; a lower-rank stratum `D_{r−1}` carries a different jump type — DOT's "no lower-codim unaccounted
jump", line 23); genericity of the sections; and `q([W]) ≠ 0` for a component `W` (W09 §4), which nothing here touches.

## 4. (c) Owner Lean names for rank-drop / degeneracy data

| file | names present (file:line) | verdict |
|---|---|---|
| GSTNativeCenteredPrimePatch.lean (211 lines) | `cutWave` :16, `cutWave_zero` :18, `cutWave_unit` :26, `genuine_prime_patch` :35, `genuine_centered_branch_birth` :84, `genuine_center_nonzero` :108, `genuine_prime_interaction` :136, `primeSeam` :179, `primeChargeContrast` :183, `genuine_prime_seam_cancel` :189; "jet" only as `import GSTNativePrimeJetBank` :1 and `open` :13 | 0 hits for rank, Fitting, conormal, matrix, determinant, minor, degeneracy, blow-up, exceptional, regular sequence. No rank-drop object. |
| GSTNativeMarkedFiniteJet.lean (63 lines) | `wave` :9, `wave_zero` :11 (`wave m u ∈ P^m`), `wave_one` :16, `exact_jets` :30-32 (`∃ F, ∀ i, F − f i ∈ (P i)^m`), `exact_evaluated_jets` :49-52 | jets of FUNCTIONS at marks modulo powers of the mark ideals; 0 hits for rank, conormal, Fitting, determinant. Not a jet of a centre's conormal. |
| GSTNativeLocalExcessBranch.lean (48 lines) | `product_dvd_iff_separated` :11-13, `branch_ideal_split` :24-27 (`(v*w) = (v) ⊓ (w)`), `branch_ideal_split_pullback` :34-38 | node splitting of ideals; 0 hits for rank, conormal, jet, determinant |
| GSTNativeExcessResolution.lean | — | ABSENT: not tracked at HEAD 3be37040 nor at a0e6144c; no tracked file mentions the name |
| GSTUniversalResolvedSupportHodge.lean (2993 lines) | `GSTNativeExceptionalInteraction.proper_blowup_mixed_push` :2638-2648 (abstract ring law; W09 §2); `GSTNativeSmoothIncidenceCenter` docstring :2655-2685: "General n-p+1 sections of V define the genuine incidence center S = {(x,[lambda]) : sum lambda_i s_i(x)=0} in X x P^(n-p). It is a smooth zero scheme of the rank-n bundle pr_X*V tensor O(1), of dimension n-p (or is empty)" :2661-2665 and "the lower-rank stratum has codimension 2p+2>n; the determinantal center is already smooth INSIDE X" :2670-2672; `incidenceTopChernPolynomial` :2691-2693; `incidence_center_projective_push_coefficient` :2697-2710; `incidenceRankOneMatrix_idempotent` :668-686 with `hMinor : ∀ i j k : ι, E i k * E k j = E i j * E k k` :672-673; "the maximal minors generate the unit ideal" :691-692 and `algebraicJacobianKernelProjector` :711; `normalNodalTopChernPolynomial` :2729-2732 | The owner's only determinantal statement: rank `n`, `n−p+1 = k+1` sections, rank `≤ k = n−p` locus of expected codimension `p` — the pattern `s = r+1` of Lemma B, and "lower-rank stratum codimension 2p+2" is `(k+1−(k−1))·(n−(k−1))`. It is a docstring plus Chern-polynomial arithmetic; no degeneracy locus is defined. 0 hits for Fitting, conormal, `Matrix.rank`, degeneracy, `RegularImmersion`. |

Pointers outside the five files (OWNER; blobs identical to a0e6144c): `GSTSpecialCutDefectBudget.conormal_rank_drop_coefficient (p d : ℚ) : ((p + 1) * p / 2 - (p + 1) * d + d^2) - (p - 1) * (p + 1 - d) + p * (p - 1) / 2 = (d - 1)^2` (GSTSpecialCutDefectBudget.lean:23-26); the file says of itself "This does not formalize its blowup, weak Lefschetz or local geometry" (:15-16): a ℚ identity NAMED for a rank drop, no locus. `GSTNativeConormalDerivations.independent_columns_left_rows` (:13), `native_conormal_derivations` (:41), `native_conormal_derivations_of_independent` (:72): "independent conormal columns after residue" in `KaehlerDifferential K R`, a FULL-rank condition (the opposite of a drop). `GSTNativeConormalUnitPulse.conormal_unit_full_jacobian` (:13). The owner's ONE "rank-drop degeneracy locus" object is an abstract ring element with the Thom–Porteous class SUPPLIED: `gst_all_codimension_determinantal_chern_extraction … (n p : ℕ) (m h : R) (chern : ℕ → R) (degeneracy : R) (hPorteous : degeneracy = ∑ i ∈ Finset.range (p+1), (Nat.choose (n-i) (p-i) : R) * (m*h)^(p-i) * chern i)` (GSTMaximalLinearHypersurfacePrimitive.lean:891-899); "The codimension-p rank-drop degeneracy locus has class D_(m,p)" (:881) and "Serre global generation, generic rank-drop existence and Thom-Porteous geometrically supply D_(m,p)" (:889-890): the class is `c_p(E(mH))`, the `s = r + 1` pattern of Lemma B with `r = n − p`, and its existence is a geometric input, not a theorem. Repo-wide `git grep` on `GST*.lean`: `Fitting` 0, `Matrix.rank` 0, `RegularImmersion|IsRegularSequence` 0 (W09 §2), `rankDrop|rank_drop` only the ℚ lemma above.

## 5. (d) The first failed identity for DOT (for the shared note)

**Statement (DOT 0953 §2, line 34 "High-twist c−1 conormal sections rank c−1 at all η_i; coherent submodule N'⊂I/I²", read with line 36 "Actual global coefficient matrix drops corank along W").** *The corank-1 jump of `c − 1` high-twist conormal sections of the rank-`c` conormal of a codimension-`c` centre is located along a grade-`p` prime `W ⊂ C`, of codimension `p − c` in `C`.*
**Blocking arithmetic.** The corank-1 locus of `φ : O_C^{c−1} → I/I²` is `D_{c−1}(φ)`, of expected codimension `(c − (c−1))·((c−1) − (c−1)) = 0`: it is the open set of `C` where the sections are independent, not `W`. For `p ≥ c + 2` the identity demands `0 = p − c`, which fails for every `c < p`. The only proper degeneracy locus of these sections is `D_{c−2}`, expected codimension `2`, where the corank is at least 2; so for `p ≥ c + 2` the rank-`c−1` jump is nowhere localised (reading (b) of §3.2), or, with `c` sections, the corank-1 locus is a hypersurface or empty (reading (a)).
**Next definition that must exist.** The number of conormal sections must be a parameter: `s` sections with rank `r` at the jump, expected codimension `(c − r)(s − r)`; for the corank-1 jump at grade `p` this is `s = p − 1` (Lemma C(i)).
**Smallest counter-model.** `X = P⁴`, `C = P² ⊂ P⁴` a plane (`c = 2`), `p = 4`, `E = I/I² = O_C(1)⊕O_C(1)`, `L = O(1)`.
* DOT's `c − 1 = 1` section `σ = (f, g) ∈ H⁰(O_C(d+1))²`. With `f = 1`: `σ` is nowhere zero, `N' = O_C·σ` is a sub-bundle of rank 1, the corank is 1 at EVERY point of `C` and the degeneracy locus is EMPTY; the jump lives on the supplied bank only.
* With `f, g` general: `D_0 = V(f) ∩ V(g)` is `(d+1)²` points, of codimension `2 = p − c`, but there the rank is 0 and the corank is 2: the weight is `w_{4,2,2} = 5`, not `w_{4,2,1} = 1`.
* Repair: `s = p − 1 = 3` general sections of `O_C(d+1)²`. `D_1` has class `c_1(O_C(d+1)²)² = (2(d+1)H)² = 4(d+1)² [pt]`, so for general sections it is `4(d+1)²` points of `C`, each of grade 4 in `X`, with rank 1 and corank 1 there, and Lemma 3.1 gives DOT's `l = 1` form with `K = I_{W/C}`.
So grade `p` is reachable from this codimension-2 centre, with `w = 1`, but by THREE conormal sections, not by DOT's one; the rank `r = c − 1` is correct and the count `c − 1` is the definition that blocks.

## 6. Paid / assumed / open

* PAID (DOT, paper; re-derived here): `J·O = O(−E)·K` in bad pivots, `K = 1` in good pivots (`r ≥ 1`),
  `T = P^{l−1}`, `a = p − l + 1`, Chern roots `h^r, 0^{p−c}, −h`, `σ_*F^k`, the sign `(−1)^{p−1}`, `w_{p,c,l}`.
* PAID (OWNER): the stalk data of §1 (`actual_stalk_regular`, `actual_stalk_exact_normal_parameters`,
  `chartPrime`, `chartPrime_height`), `proper_blowup_mixed_push` (the ring law that `σ_*F^p = sign·[W]`
  must be supplied to, as in W06 §5), `GSTNativeSmoothIncidenceCenter` and `hPorteous` arithmetic (§4).
* ASSUMED (GLM-INFERENCE): `C` smooth with locally free conormal (W09 §3(ii)); Porteous' formula and
  generic perfection; `I·O|_E = O_E(1)`.
* OPEN: the symbolic-weight law for `l ≥ 2`, `m > 1` (§2.4); nonemptiness/purity of `D_r` for general
  sections as an owner-native statement (the owner supplies the Porteous class, §4); a native degeneracy
  locus; `q([W]) ≠ 0` on the forced components; the Lean form of (W).

## 7. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

```lean
namespace W10
/-- Expected codimension (Porteous) of the rank-≤ r locus of s sections of a rank-c bundle. -/
def expectedCodim (c r s : ℕ) : ℕ := (c - r) * (s - r)
/-- Grade p from a codim-c centre with rank r at the jump and s sections: the codimensions agree. -/
def GradeForced (p c r s : ℕ) : Prop := r ≤ c ∧ r ≤ s ∧ c < p ∧ expectedCodim c r s = p - c

/-- Lemma B (arithmetic core): one more section than the rank at the jump forces r = 2c − p
(the conjunction `p ≤ 2c` is what makes the ℕ subtraction honest).  Proof is an omega sketch. -/
theorem gradeForced_succ_iff {p c r : ℕ} (hr : r ≤ c - 1) (hcp : c < p) :
    GradeForced p c r (r + 1) ↔ p ≤ 2 * c ∧ r = 2 * c - p := by
  simp only [GradeForced, expectedCodim, Nat.add_sub_cancel_left, mul_one, Nat.le_add_left, true_and]
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · intro h; omega
/-- Admissibility of r = 2c − p: a nonnegative r with r ≤ c − 1 iff (p+1)/2 ≤ c (for c < p).
The guard `p ≤ 2c` is essential in ℕ: without it `2c − p` truncates to 0 and the claim is false
(e.g. p = 3, c = 1), as the ℕ-semantics check of §7 shows. -/
theorem admissible_iff {p c : ℕ} (hcp : c < p) :
    p ≤ 2 * c ∧ 2 * c - p ≤ c - 1 ↔ (p + 1) / 2 ≤ c := by omega
/-- Lemma C(i): the corank-1 jump at grade p from ANY centre of codimension 1 ≤ c < p is forced
by p − 1 sections.  (`1 ≤ c` is needed: for c = 0 the codimension is 0 ≠ p.) -/
theorem corank_one_any_center {p c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p) :
    GradeForced p c (c - 1) (p - 1) := by
  refine ⟨Nat.le_sub_one_of_lt (by omega), by omega, hcp, ?_⟩
  simp only [expectedCodim]
  have h1 : c - (c - 1) = 1 := by omega
  have h2 : p - 1 - (c - 1) = p - c := by omega
  rw [h1, h2, one_mul]
/-- Lemma C: in general l = c − r divides p − c and s = c − l + (p − c)/l. -/
theorem sections_of_gradeForced {p c r s l : ℕ} (hl : l = c - r) (h : GradeForced p c r s) :
    (p - c) % l = 0 ∧ s = c - l + (p - c) / l := by
  have hr : r ≤ c := h.1; have hs : r ≤ s := h.2.1; have hcp : c < p := h.2.2.1
  have heq : l * (s - r) = p - c := by
    have h0 := h.2.2.2; simp only [expectedCodim] at h0; rw [← hl] at h0; exact h0
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · rw [h0, Nat.zero_mul] at heq; omega
    · exact h0
  refine ⟨Nat.mod_eq_zero_of_dvd (heq ▸ Nat.mul_dvd_left l (s - r)), ?_⟩
  have hd : (p - c) / l = s - r := Nat.div_eq_of_eq_mul_right hl0 heq
  rw [hd]; omega
end W10
```
Proofs are UNCHECKED `omega` sketches (core lemma names `Nat.le_sub_one_of_lt`, `Nat.add_sub_cancel_left`,
`Nat.mul_dvd_left`, `Nat.mod_eq_zero_of_dvd`, `Nat.div_eq_of_eq_mul_right`); the integrator must compile them.
The four arithmetic claims were CHECKED under ℕ subtraction semantics (`python3 -I`: exhaustive `p, c, r < 30`
for the first two, `2 ≤ p < 40` for the third, 20000 random tuples for the fourth): 0 counterexamples.
`Jump` of §1 replaces W09's placeholder `Jump (G) (W) := True`. The weight (W) is a binomial identity of the
same kind as W06's `SamuelResidual`: checked numerically here, OPEN in Lean.
