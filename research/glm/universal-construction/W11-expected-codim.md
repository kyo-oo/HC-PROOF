# W11 (B.11) — Expected codimension and nonempty support (GLM worker 11, 2027-01-01)

Labels: OWNER (file:line at HEAD 3be37040) / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE (paper) /
OPEN. Mathlib names read from /tmp/mathlib-src/mathlib4-4.33.0-rc2 (paths under `Mathlib/`). Arithmetic and
finite-grid checks: `python3 -I /tmp/w11_check/check_w11.py` (checks, not proofs). **W09 was read in full;
W10-conormal-rank-jump.md is ABSENT** (directory lists W01-W09), so the (b) constraint is re-derived from DOT
c928fd72, 0953-ist.md §2 directly. Convention (W09 §0): `Order.coheight x` = height of the chart prime =
codimension of `closure {x}` on the smooth projective `X`; "grade p" = codim p; `dim X = n`.

## 0. Verdict

1. (a) The rank-drop locus `{rank φ < r}` of a map `E → F` of ranks `r ≤ c` on `C` (`dim C = n − c`) is the
   zero scheme of ONE section `∧^r φ` of `∧^r F ⊗ (det E)^{-1}`, a bundle of rank `binom(c, r)`. The
   "expected codimension" `c − r + 1` is NOT the codimension of the zero scheme of a section of that bundle
   (that heuristic gives `binom(c, r)`): it is the Porteous/Eagon-Northcott codimension of a GENERIC map.
   The two agree only for `r ∈ {1, c}` (check 1); for `1 < r < c` the `∧^r` section of a generic map is
   degenerate (it vanishes to excess order along the codim-`(c − r + 1)` locus).
2. (a) Simple bound without a new theorem: Krull gives `codim ≤ #equations` for every component (OWNER
   `cut_has_low_generalization`); the reverse inequality is a hypothesis (`hlow`), and exact codimension from
   Krull alone exists for one equation (`r = c`, determinant: height exactly 1,
   `Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors`) and for a regular sequence of `c` equations
   (`r = 1`). The top Chern class gives NONEMPTINESS only, never a codimension (§2.4). A dimension count
   never gives a point (§2.4, CM0).
3. (b) **The item's two claims are false as stated and are corrected in §3.** With the Porteous codimension
   `(c − k)(r − k)`, the grade reached from a center of codim `c` by the degeneracy `{rank ≤ k}` of a rank-`r`
   map is `p = c + (c − k)(r − k)`. For DOT's `r = c − 1` the first drop forces `p = c + 2` (NOT `c + 1`);
   `p = c + 1` is the determinant jump, which needs `r = c`. The item's formula `(l+1)(r−c+l+1)` is the
   codim of `{rank ≤ c − l − 1}`; `{rank ≤ c − l}` has codim `l(r − c + l)` (check 2).
4. (b) "The route needs `c ≥ p − 1` (descent buys at most one grade)" holds for the determinant jump only.
   It fails for every `r < c` (budget `p ≤ c + c·r`; CM1: `c = 2, r = 1` reaches grade 4 in `P⁴`) and for
   DOT's own symbolic navigation, whose full generator matrix has expected codim `p − c` for EVERY `p`
   (Lemma B3, check 4). Exact lemmas B1-B4 in §3.
5. (c) The jump locus CAN be forced owner-natively: `J_m := (G_0..G_{c−2}) + G_{c−1}·(G, H^m)` has
   `V(J_m) = C` and conormal-fiber rank `c − 1` exactly on the prescribed cut `V(H) ∩ C` of codim `p − c`
   (§4, checks 5-6). It is chosen by `proper_family` with `S = ∅`: no detector, ticket or hit in the choosing
   function's type (W08 T1 passes). Forcing makes nonemptiness trivial and leaves the acquisition where
   W09 left it: `q(cl[W_i]) ≠ 0` for some forced component is OPEN (`CenterAcquisition`, W09 §7).
6. (d) Owner and Mathlib names with file:line in §5. `Ideal.coheight` and `coheight_le_length` do NOT
   exist at the pin; `Finite.length_le_coheight` is `Order.length_le_coheight`.

## 1. Target statement (exact Lean types; `V : SmoothProjectiveComplexScheme`, `e := V.projective.immersion`)

```lean
open GSTNativeHomogeneousCutGeneration GSTNativeProperCutStep GSTNativeActualMixedBranchBank
/-- Rows of the forced jump ideal (DOT symbolic navigation, l = 1): `(G_0..G_{c-2}) + G_{c-1}·(G, H^m)`. -/
def jumpRows {c d : ℕ} (hc : 1 ≤ c) (G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ)
    (H : Fin d → MvPolynomial (Fin (V.projective.n + 1)) ℂ) (m : ℕ) :
    Fin (c - 1 + c + d) → MvPolynomial (Fin (V.projective.n + 1)) ℂ :=
  Fin.append (Fin.append (fun i : Fin (c - 1) => G (i.castLE (by omega)))
      (fun i => G ⟨c - 1, Nat.sub_lt hc one_le_one⟩ * G i))
    (fun j => G ⟨c - 1, Nat.sub_lt hc one_le_one⟩ * H j ^ m)
/-- (F2) Same reduced support as the center. -/
theorem jump_support (hc : 1 ≤ c) (G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ)
    (H : Fin d → MvPolynomial (Fin (V.projective.n + 1)) ℂ) (m : ℕ) :
    globalCut e (jumpRows hc G H m) = globalCut e G
/-- (F4) Grade of the forced components on the center C (e_C := subschemeι ≫ e, W09 §4 step 1). -/
theorem forced_bank_grade (hcp : c < p) (H' : Fin (p - c) → MvPolynomial (Fin (V.projective.n + 1)) ℂ)
    (hlowC : ∀ x ∈ globalCut e_C H', (p - c : ℕ∞) ≤ Order.coheight x) :
    ∀ y ∈ mixedBank (supportIdeal e_C H'), Order.coheight y = p - c
/-- OPEN acquisition on the forced bank (never an axiom): a forced component visible to an independent q. -/
def ForcedJumpAcquisition (V) (Hd : HodgeBigradedBettiData V) (c p : ℕ) : Prop :=
  ∀ q : RationalSingularCohomology Hd.analytification (2 * p) →ₗ[ℚ] ℚ, (∃ α : ClassicalHodgeFiber V Hd p, q α.val ≠ 0) →
    ∃ (W : CodimensionPoint V.X p) (G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ), W.1 ∈ globalCut e G ∧
      q (Hd.cycleClass p (codimensionPointCycle V.X p W)) ≠ 0
```
Proof obligations are in §4 (prose). `ForcedJumpAcquisition` is W09's `CenterAcquisition` (W09 §7) with the
forced bank of §4; nothing here implies it.

## 2. (a) The dimension count

**Setup.** `C` irreducible, `dim C = n − c`; `φ : E → F` vector bundles of ranks `r ≤ c` on `C`;
`D_k(φ) := {x : rank φ_x ≤ k}`, `0 ≤ k ≤ r − 1`. In a chart where `E, F` are trivialised `φ` is a `c × r`
matrix of functions and `D_k` is the common zero locus of the `(k+1)×(k+1)` minors.

**2.1 (GLM-INFERENCE, construction).** `D_{r−1}(φ) = Z(σ_r)`, `σ_r := ∧^r φ ∈ H⁰(C, ∧^r F ⊗ (det E)^{-1})`,
a bundle `G_r` of rank `binom(c, r)` (the section is the tuple of `r × r` minors in a frame).

**2.2 (classical; may only AUTHENTICATE).** Porteous/Eagon-Northcott: for a generic `φ` (equivalently, when
the ideal of minors has the height of the generic matrix) `codim_C D_k = (c − k)(r − k)` and
`[D_k] = Δ^{c−k, r−k}(c(F)/c(E)) ∩ [C]`; the first drop has class `c_{c−r+1}(F − E)`. Specialisations:

| locus | condition | codim |
|---|---|---|
| first drop | `k = r − 1` | `c − r + 1` |
| corank ≥ l | `rank ≤ c − l` | `l (r − c + l)` (positive iff `l ≥ c − r + 1`) |
| corank ≥ l+1 | `rank ≤ c − l − 1` | `(l+1)(r − c + l + 1)` — the item's formula |
| determinant | `r = c, k = c − 1` | `1` |

For `1 < r < c` a generic map has `codim D_{r−1} = c − r + 1 < binom(c, r)`: the `∧^r` section is NOT a
generic section of `G_r`, so "zero scheme of a section of a rank-`binom(c,r)` bundle" is the wrong count.

**2.3 The simple bound (nothing beyond Krull / regular sequences, both Mathlib-pinned).**
* Upper bound: every component of `Z(σ_r)` has `codim ≤ binom(c, r)` (Krull,
  `Ideal.height_le_card_of_mem_minimalPrimes_span_finset`; OWNER form `cut_has_low_generalization` with
  `k = binom(c, r)` once the minors are rows of one degree, e.g. `E` trivial, `F = O(d)^c`): the WRONG
  direction for a grade-`p` prime.
* Exact codimension needs the hypothesis `hlow : ∀ x ∈ D, (d : ℕ∞) ≤ coheight_C x` with `d` the wanted
  codimension; then `cut_generic_grade` on `C` gives every component exactly `d`. `proper_family` supplies
  `hlow` for free ROWS (sections of line bundles), not for minors of a matrix.
* Cases where Krull alone certifies `d`: `r = c` (ONE equation `det φ` in a line bundle: on integral `C` a
  non-zero section is a non-zero-divisor, so every minimal prime over it has height exactly 1,
  `Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors`, KrullsHeightTheorem.lean:140) and `r = 1` (`c`
  rows forming a regular sequence, `ringKrullDim_add_length_eq_ringKrullDim_of_isRegular`, Regular.lean:210).
  For `1 < r < c` the exact height `c − r + 1` of the minors' ideal is Eagon-Northcott: OPEN owner-natively.
* Nonemptiness for `r = c` on an ample center (GLM-PROPOSED): `C` a complete intersection of ample divisors
  has `N_{C/X} = ⊕ O(D_i)|_C`, `det N = O(C)|_C` ample; no section of an ample line bundle is nowhere
  vanishing (`h⁰(L^{-1}) = 0`), so `det φ ≢ 0` implies `Z(det φ)` is a nonempty DIVISOR of `C`.

**2.4 Nonemptiness is not a dimension count.** For a section `s` of a rank-`e` bundle `G` on `C`:
`Z(s) = ∅` implies `c_e(G) = 0` (a nowhere-zero section splits off a trivial line). Hence
`c_e(G) ∩ [C] ≠ 0 ⟹ Z(s) ≠ ∅`: the top Chern class is a NONEMPTINESS test. It gives no codimension:
`C = P²`, `G = O(1)²`, `s = (x², xy)`: `Z(s) = {x = 0}` is a line (codim 1 < 2) while `c_2(G) = H² ≠ 0`.
For the degeneracy locus the right nonemptiness invariant is the Porteous class `c_{c−r+1}(F − E)`, not
`c_{binom(c,r)}(G_r)`; its nonvanishing is a statement about the BUNDLES, not about the map.

* CM0 (count right, locus empty): `C = P^c`, `E = O`, `F = O ⊕ O(1)^{c−1}`, `φ = (1, 0, …, 0)`:
  expected codim `c ≤ dim C`, `D_0 = ∅`: the count never produces a point.
* CM0' (wrong codim for a non-generic map): `C = P²`, `E = O²`, `F = O(1)³`, columns `(x, y, 0)ᵀ` and
  `(0, 0, z)ᵀ`: the minors are `0, xz, yz`, so `D_1 = {z = 0} ∪ {x = y = 0}` has a codim-1 component
  although the expected codim is `c − r + 1 = 2`.

## 3. (b) The grade constraint

Need: a prime `W ⊂ C` of codim `p` in `X`, i.e. codim `p − c` in `C` (W09 §4 step 5). Three matrices.

**Model P (prescribed jump = DOT symbolic navigation, `l = 1`, `r = c − 1`).** Rows `G` (`c`, `hlowG`) cut
`C`; rows `H` (`p − c`, `hlowC`) on `C` cut the bank. The generator matrix of `J_m/I²` on `C` has `c` rows and
`(c − 1) + (p − c) = p − 1` columns (`c − 1` good directions; the bad direction weighted by the `p − c` rows
of `K`). Expected codim of `{rank ≤ c − 1}`: `(c − (c−1))·((p−1) − (c−1)) = p − c` (check 4): the
prescribed jump IS of expected codimension, for every `p`. With `l ≥ 2` bad directions all carrying the same
`K` (DOT's general local model) the count is `l²(p − c) > p − c`: too large, i.e. that model is special.

**Model G (generic degeneracy of the rank-`r` submodule itself).** Bank = components of `D_k(φ)` for a
generic `φ : O_C^r → N_{C/X}`. Expected codim `(c − k)(r − k)`.

**Lemma B1 (GLM-INFERENCE).** If `W` is a component of `D_k(φ)` and `D_k(φ)` has expected codimension, then
`p − c = (c − k)(r − k)`. Hence `p ∈ {c + (c−k)(r−k) : 0 ≤ k ≤ r−1}`, i.e. `c + (c − r + 1) ≤ p ≤ c + c·r`.
`p − c = 1 ⟺ (r, k) = (c, c − 1)`; `p − c = 2 ⟺ (r, k) = (c − 1, c − 2)`.

**Lemma B2 (DOT's `r = c − 1`).** `{rank ≤ c − 1}` is all of `C` (codim 0); the first non-trivial locus is
`{rank ≤ c − 2}`, codim `2`, grade `p = c + 2`. Grade `c + 1` cannot be reached by a rank-`(c−1)` map.

**Lemma B3 (Model P; codim OWNER + W09 inputs).** With `htopC` and `RegularAt` at the components, the forced
bank has `coheight_C W_i = p − c` and `coheight_X W_i = p` for EVERY `p` with `c < p ≤ n` (§4). No grade
budget: the descent from codim `c` reaches every grade up to `n`.

**Lemma B4 (what the simple bound buys).** The only degeneracy whose exact codimension AND nonemptiness are
certified without Porteous (Krull PIT + ampleness, §2.3) is the determinant jump: `r = c`, codim 1 in `C`,
`p = c + 1`, i.e. `c = p − 1`. For `p ≥ c + 2` with `c ≤ p − 2`: Model G needs Porteous and gives
`p = c + (c−k)(r−k)`; Model P reaches every grade but prescribes the locus instead of finding it (§4).

**The item's claims.**
* "`r = c − 1` forces `p = c + 1`": false (Lemma B2: `c + 2`). The identity `p − c = c − r + 1` with
  `p = c + 1` forces `r = c`. Check 3, `c = 3`: grades `{4, 7, 12}` for `r = 3`, `{5, 9}` for `r = 2`,
  `{6}` for `r = 1`.
* "for `p ≥ c + 2` the expected codim is too large": in Model G it is RIGHT at `p = c + (c−k)(r−k)` and too
  SMALL beyond (`c − r + 1 ≤ c ≤ p − c` for `p ≥ 2c`); in Model P it is right for all `p`. "Too large" is
  true only for the naive `binom(c, r)` count (`1 < r < c`) and for DOT's `l ≥ 2` model.
* "`c ≥ p − 1`": false for `r < c` and for Model P. CM1: `X = P⁴`, `c = 2`, `C = {G_0 = G_1 = 0}` (a plane),
  one conormal section `s = (H_0, H_1)|_C` (`r = 1`): `D_0(s) = {H_0 = H_1 = 0} ∩ C` is a point, codim 2 in
  `C`, grade `4 = c + (c − r + 1)`, with Porteous class `c_2(N) = h² ≠ 0` (check 5); `2 ≥ 3` is false.
  CM2: `c = 1`, `J = g·(g, h_1, h_2)` on `P³`: jump locus `{h_1 = h_2 = 0} ∩ {g = 0}`, grade 3 from a
  grade-1 center (check 6).

## 4. (c) Nonemptiness: the forced construction

**4.1 Construction (owner rows; Lean in §1 and §8).** `c < p ≤ n`, `m ≥ 1`.
1. `G : Fin c → MvPolynomial (Fin (n+1)) ℂ`, `hG`, from `proper_family e f ∅ c (by simp)` with `F := 0`
   (W09 §3(i)): `hlowG : ∀ x ∈ globalCut e G, (c : ℕ∞) ≤ coheight x`. Nonempty by W05 `globalCut_nonempty`
   from `htop`. Let `I := Ideal.span (range G)` (chart level), `C := (supportIdeal e G).subscheme`.
2. `e_C := ι ≫ e`; `H' : Fin (p − c) → _` from `proper_family e_C ∅ (p − c)` gives `hlowC`; any homogeneous
   lifts `H j` of `H' j` to `X`. Nonempty from `htopC : ∃ x ∈ globalCut e G, (p : ℕ∞) ≤ coheight x` (W09 §4).
3. `J_m := (G_0, …, G_{c−2}) + G_{c−1}·(G_0, …, G_{c−1}, H_0^m, …, H_{p−c−1}^m)` (rows `jumpRows`).

**4.2 Properties.**
* F1: `I² ⊆ J_m ⊆ I` (each `G_i G_j` lies in `J_m`: `i ≤ c − 2` gives `G_i ∈ J_m`, `i = j = c − 1` gives
  `G_{c−1}² ∈ J_m`). This is DOT's `I² ⊂ J ⊂ I`. Chart algebra, GLM-PROPOSED.
* F2 (`jump_support`): `V(J_m) = V(I)`. `⊇`: every row of `J_m` is a multiple of some `G_i`. `⊆`: at
  `x ∈ V(J_m)` either `G_{c−1} ∈ (e x).asHomogeneousIdeal`, then the first block gives all `G_i ∈ P_x`, or
  `G_{c−1} ∉ P_x` and primality of `P_x` gives `G_i ∈ P_x` for all `i` from `G_{c−1} G_i ∈ P_x` (check 5).
* F3 (jump locus; GLM-INFERENCE, needs `I/I²`, which owner Lean lacks, W09 §2): at `x ∈ C` the conormal fiber
  `N_x := I_x/(I_x² + m_x I_x)` carries `image(J_m) = ⟨[G_0], …, [G_{c−2}], H_0^m(x)[G_{c−1}], …, H_{p−c−1}^m(x)[G_{c−1}]⟩`,
  because `G_{c−1}·H_j^m = H_j^m(x)·G_{c−1} + G_{c−1}(H_j^m − H_j^m(x))` with the second term in `m_x I`.
  If `[G_0], …, [G_{c−1}]` are a basis of `N_x` (true when `G` is a regular sequence at `x`, i.e.
  `RegularAt`, W09 §4), then `rank image(J_m) = c` off `{H^m = 0}` and `c − 1` on it. So the jump locus on
  `C_reg` EQUALS the prescribed cut `globalCut e_C H' = ⋃_i W_i`; it does not merely contain it (checks 5, 6).
* F4 (`forced_bank_grade`): `cut_generic_grade e_C … (p − c) H' hlowC` gives `coheight_C W_i = p − c`;
  `RegularAt` at `W_i` lifts it to `coheight_X W_i = p` (W09 §4 step 5). Genericity of `G`, `H` is never used.

**4.3 Not a preselected q-visible cycle (W08 T1: the choosing function carries no detector argument and
assumes no hit).** Order of choice: (i) `c, p, m`; (ii) `G` from `proper_family (f) [Smooth f] (S := ∅) (c)
(hS)`: no Hodge data, no `q`, no ticket in its type, and with `S = ∅` not even a point; (iii) `H'` likewise on
`C`; (iv) the bank `mixedBank (supportIdeal e_C H')` is a function of `(G, H')`; (v) only then is `q` built
from a residual Hodge direction (W02) and `q (cl [W_i])` is READ; `m` is then chosen superincreasing (DOT)
to separate reads, a read rather than a selection. If all reads vanish the route reports failure; no step
excludes blind components by construction. This is W08's repair ("quantify `∀ q`, choose the bank never from
`q`"), strengthened: the bank is chosen from no datum beyond `(c, p)`.

**4.4 What is still needed to turn a forced component `W_i` into a bank prime with q-read.**
1. Grade `p`: `RegularAt V a ha N G hG W_i` (W09 §4 step 5; GLM-PROPOSED glue).
2. Basis of `N_{W_i}`: `[G_0], …, [G_{c−1}]` independent; classically a consequence of 1 (a regular sequence
   generating a height-`c` ideal in a regular local ring extends to a regular system of parameters), with no
   Mathlib name located: GLM-PROPOSED via `actual_stalk_exact_normal_parameters` (GSTNativeActualNormalDimension.lean:79-85).
3. Nonemptiness of the prescribed cut: `htopC` (W09 §4; "a closed point of a nonempty closed set of a
   finite-type scheme has coheight `dim X`" is not in Mathlib).
4. q-read: `q (Hd.cycleClass p (codimensionPointCycle V.X p ⟨W_i, _⟩)) ≠ 0` for an independent `q`: OPEN
   (`ForcedJumpAcquisition`). The exponent `m` amplifies an existing read and creates none (W03 §2 Claim 2).
   Known constraint: `(G, H)` is a `p`-row cut of `X` with components `W_i`, so `Σ_i e_i [W_i]` is the ambient
   class and every detector killing the ambient class (W03 §2 Claim 1) forces `Σ_i e_i q([W_i]) = 0`: a
   one-component forced bank is blind to such detectors; visibility can only occur in opposite-signed pairs.
5. Isolated read: DOT's difference law `Q(J(m)) − Q(I) = −Σ_i m_i^{p−c} q([W_i])` with superincreasing
   `m_i^{p−c}`; the FULL push carries an uncontrolled residual outside the bank (W07 §4, E2), so the read
   must be taken on the difference or the baseline carrier must be blind (OPEN, W07 §5(i)-(iv)).

## 5. (d) Owner and Mathlib names supporting (a)-(c)

| Name | file:line | Use here |
|---|---|---|
| `chartPrime_height (x) : (chartPrime hU x).height = Order.coheight (x : X)` | GSTNativeActualPrimeBank.lean:25-30 | codim of a point = height of its chart prime (`IsLocalization.AtPrime.ringKrullDim_eq_height`, RingTheory/Ideal/Height.lean:418; `ringKrullDim_stalk_eq_coheight`, AlgebraicGeometry/Properties.lean:376) |
| `cut_has_low_generalization (f) [Smooth f] (N k) (F) (hF) (x) (hx) : ∃ y ∈ globalCut e F, x ≤ y ∧ coheight y ≤ k` | GSTNativeOrdinaryCutGrade.lean:15-18 | Krull half: every component has codim ≤ #rows (Krull at :44) |
| `cut_generic_grade … (hlow) : ∀ y ∈ mixedBank (supportIdeal e F), coheight y = r` | GSTNativeProperCutStep.lean:50-64 | exact codim of every component from `hlow` (F4) |
| `strict_extension … (havoid) : ∀ x ∈ globalCut e (Fin.cons H F), (r+1 : ℕ∞) ≤ coheight x` | GSTNativeProperCutStep.lean:66-91 | one row avoiding all components raises the grade (`Order.coheight_strictAnti`) |
| `proper_family (f) [Smooth f] (S) (p) (hS) : ∃ N₀, ∀ N ≥ N₀, ∀ r ≤ p, ∀ F, … ∃ G, … (∀ x ∈ globalCut e G, (r : ℕ∞) ≤ coheight x)` | GSTNativeProperFamily.lean:40-48 | produces `G` (`S = ∅`) and `H'` on `C` with `hlow` (§4.1) |
| `mixedBank`, `mem_mixedBank`, `actual_support_decomposes`, `actual_select (I) (T ⊆ mixedBank I) : ∃ A, (destroy I A).support = ⋃ x ∈ T, closure {x}` | GSTNativeActualMixedBranchBank.lean:21-25, 26-50, 66-70 | the forced bank and the after-the-read selection `T := {i : q (cl W_i) ≠ 0}` |
| `lower_grade_mask (A) (p) (S) (hgrade : ∀ y ∈ S, coheight y < p) (hcover) (hinside) : ∀ x ∈ A.support, coheight x = p → ∃ y ∈ A.support, x < y` | GSTNativeNonproperBranchSelector.lean:77-85 | contrapositive: a grade-`p` component of the jump locus is not covered by lower-grade closures |
| `actual_stalk_regular`, `actual_stalk_exact_normal_parameters` | GSTNativeActualNormalDimension.lean:60-61, 79-85 | DOT's regular local ring of dim `p` with parameters at `W` (§4.4 step 2); one regular equation drops the dimension by one (`ringKrullDim_quotient_regular_succ`, GSTClassicalHodgeLocalRegularCutDimension.lean:27-33) |
| `Ideal.height` | RingTheory/Ideal/Height.lean:36 | `⨅ J ∈ I.minimalPrimes, primeHeight J` |
| `Ideal.height_le_card_of_mem_minimalPrimes_span_finset`, `Ideal.height_le_spanRank_toENat`, `Ideal.exists_finset_card_eq_height_of_isNoetherianRing` | RingTheory/Ideal/KrullsHeightTheorem.lean:239, :254, :315 | Krull upper bound (§2.3) |
| `Ideal.height_span_singleton_le_one`, `Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors` | RingTheory/Ideal/KrullsHeightTheorem.lean:132, :140 | PIT: the determinant jump has codim exactly 1 (B4) |
| `ringKrullDim_le_ringKrullDim_quotient_add_card (s) (hs : s ⊆ Ring.jacobson R)` | RingTheory/Ideal/KrullsHeightTheorem.lean:408 | dimension lower bound `codim ≥ n − c` in Jacobson-radical form (on stalks) |
| `ringKrullDim_add_length_eq_ringKrullDim_of_isRegular (rs) (reg) : ringKrullDim (R ⧸ ofList rs) + rs.length = ringKrullDim R` | RingTheory/KrullDimension/Regular.lean:210-211 | exact drop for a regular sequence (`r = 1`; grade lift of W09 step 5) |
| `Order.coheight`, `coheight_eq_iSup_head_eq`, `coheight_le_iff'` | Order/KrullDimension.lean:100, :177, :188 | definition: longest chain of strict generalisations starting at `x` |
| `Order.length_le_coheight (hhead : x ≤ p.head) : p.length ≤ coheight x`, `length_le_coheight_head` | Order/KrullDimension.lean:217, :230 | an explicit chain of submodules of the conormal fiber bounds its dimension from below |
| `Order.coheight_strictAnti (hyx : y < x) (hfin) : coheight x < coheight y`, `coheight_add_one_le` | Order/KrullDimension.lean:302, :306 | strict grade gain along a generalisation |
| `Module.length_eq_coheight`, `Module.length_quotient : length (M ⧸ N) = coheight N`, `Module.length_eq_finrank` | RingTheory/Length.lean:43, :125, :295 | `Module.length` of the conormal fiber `I ⧸ (I² + P·I)` is its `finrank` over `R ⧸ P` |
| `Scheme.le_iff_specializes : a ≤ b ↔ b ⤳ a` | AlgebraicGeometry/Scheme.lean:160 | order convention |

**Not at the pin (searched by name):** `Ideal.coheight` (the only hit is `Order.coheight (I.comap f)` as a
lattice element, RingTheory/Ideal/Maps.lean:598, not the codimension of `V(I)`), `coheight_le_length`,
`Finite.length_le_coheight` (the lemma is `Order.length_le_coheight`), any `codimension` for schemes, Porteous,
Eagon-Northcott, determinantal ideals, Cohen-Macaulay.

## 6. Paid / assumed / open

* PAID (OWNER): the first eight rows of §5; `proper_family`, `mixedBank`, `actual_select`.
* PAID (DOT, paper): the local model `I² ⊂ J ⊂ I`, the weights `w_{p,c,l}` and `m_i^{p−c}`, cardinal navigation.
* GLM-INFERENCE: §2.1, §2.2 (classical, authenticates only), Lemmas B1-B4, F1-F3, CM0-CM2.
* GLM-PROPOSED: `jumpRows`, `jump_support`, `forced_bank_grade` (§1), `conormalFiber`, `jump_fiber_rank` (§8), §2.3 ampleness.
* ASSUMED (standard, authenticates only): Porteous formula; top Chern class of a zero scheme; blow-up push.
* OPEN: (i) exact codim `c − r + 1` of minors' ideals owner-natively (`1 < r < c`); (ii) `I/I²` and the conormal
  fiber as owner objects (W09 §2: `supportIdeal` is reduced); (iii) `ForcedJumpAcquisition`; (iv) `htopC` in
  Mathlib; (v) the difference read `Q(J(m)) − Q(I)` as an owner cycle (W07 §5).

## 7. Counter-models and failed identities (consolidated)

* Failed identity 1: "`Z(∧^r φ)` has expected codim `c − r + 1` because it is the zero scheme of a section of a
  rank-`binom(c, r)` bundle". Blocking number: `binom(c, r) = c − r + 1` only for `r ∈ {1, c}` (check 1).
  Smallest model: `c = 3, r = 2`: `binom = 3`, generic codim `2`.
* Failed identity 2: "`r = c − 1 ⟹ p = c + 1`". Blocking arithmetic: `c − r + 1 = 2`. Smallest model: CM1.
* Failed identity 3: "`c ≥ p − 1` for the rank-jump route". Blocking: Model P has expected codim `p − c` for
  every `p`. Smallest models: CM1 (`c = 2, p = 4`), CM2 (`c = 1, p = 3`). CM3 (forcing creates no visibility):
  `X = P³`, `c = 1`, `C = {g = 0}`, one more row `h` with `{g = h = 0}` irreducible: the forced bank is a single
  component whose class IS the ambient class `(deg g)(deg h) h²`; every detector of W03 §2 Claim 1 kills it. A
  larger forced bank is constrained by `Σ_i e_i q([W_i]) = 0` for those detectors (§4.4 step 4).

## 8. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

```lean
namespace W11
open GSTNativeHomogeneousCutGeneration GSTNativeActualPrimeBank GSTNativeSchemeLocalUnitPulse
variable {X : Scheme} [IsNoetherian X] {σ K : Type} [Field K] [Infinite K] [Finite σ]
  (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

/-- Conormal fiber of rows `F` at `x`: the row ideal modulo `I² + P·I`; its `Module.length R` is its
    dimension over `R ⧸ P` (`Module.length_eq_finrank` after restriction of scalars). -/
def conormalFiber {c : ℕ} (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (N : ℕ)
    (F : Fin c → MvPolynomial σ K) (hF : ∀ i, (F i).IsHomogeneous N) (x : embeddedU X e a) :
    Type* :=
  let hU : IsAffineOpen (embeddedU X e a) := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
  let R := Γ(X, embeddedU X e a)
  let P : Ideal R := chartPrime hU x
  let I : Ideal R := Ideal.span (Set.range (fun i => actualFrac X e a ha N (F i) (hF i)))
  ((I : Submodule R R) ⧸ Submodule.comap (Submodule.subtype (I : Submodule R R))
      ((I ^ 2 + P * I : Ideal R) : Submodule R R))

/-- (F3) Under the basis hypothesis the jump of `J_m` is exactly the prescribed cut `{H^m = 0}`. -/
theorem jump_fiber_rank {c d : ℕ} (hc : 1 ≤ c) (G : Fin c → MvPolynomial σ K)
    (H : Fin d → MvPolynomial σ K) (m : ℕ) (hm : 0 < m) (N : ℕ) (hG : ∀ i, (G i).IsHomogeneous N)
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (x : embeddedU X e a)
    (hx : (x : X) ∈ globalCut e G) (hbasis : Module.length _ (conormalFiber e a N G hG x) = c)
    (hH : ∀ j, (H j).IsHomogeneous N) :
    Module.length _ (conormalFiber e a N (jumpRows hc G H m) (jumpRows_homogeneous hc G H m hG hH) x)
      = if ∀ j, (H j) ^ m ∈ (e x).asHomogeneousIdeal then c - 1 else c
end W11
```
Integrator proof obligations (prose): `jump_support` by `cut_member` and primality of `(e x).asHomogeneousIdeal`
(§4.2 F2); `jump_fiber_rank` by the congruence of §4.2 F3 (`actualFrac` of a product plus `hbasis`);
`jumpRows_homogeneous` is degree bookkeeping (`N + N`, `N + m·N`), left unnamed. `forced_bank_grade` is
`cut_generic_grade` on `C` verbatim. `ForcedJumpAcquisition` (§1) is the exact open statement: prove it as a
theorem or keep it as the campaign target, never assume it.
