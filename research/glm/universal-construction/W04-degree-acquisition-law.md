# W04 (A.4) — Degree acquisition law from the owner recursion

Pins: Astra `d1aaaedf` (`GSTSWordFusion.lean` = WF, `GSTSOriginalWord.lean` = OW,
`GSTSPulseGlobalMax.lean` = PGM, `GSTQuantaFluxSourceLaw.lean` = QFSL, `GSTQuantaFluxClosure.lean` = QFC);
DOT `c928fd72` 0953 §1. Notation: `E := RationalSingularCohomology H.analytification (2*p)`,
`U := rationalHodgeSubspace (H.hodgeBigrading p)`, `A := range (H.cycleClass p) ∩ U` (algebraic Hodge classes),
`cl := H.cycleClass p`, `⊗` = `LinearMap.smulRight`. Checks: exact integer/rational `python3 -I` only.

## 1. Target statement

Let `z = cl a ∈ U`, `z ≠ 0` (live native seed). The owner recursion grows a train of licensed rank-one
folds `L_i = f_i ⊗ v_i` and fuses them into one word `F = ∑ k_i L_i` with positive integer weights `k_i`.
**Degree acquisition law (GLM-INFERENCE, proved in §3):** with `P := span ℚ {F^[j] z | j ∈ ℕ}`,
(1) `P = prior z v (n+1) = span {z, v_0, …, v_{n−1}} ⊆ A`, `finrank P ≥ n + 1`, hence `n + 1 ≤ finrank ℚ U`;
(2) `F^[j] z = ∑_i κ_{j,i}(k) v_i` with `κ_{j,i}` an explicit homogeneous polynomial of degree `j` in `k`;
(3) for a degree functional `δ ∈ E →ₗ[ℚ] ℚ` and δ-proportional letters `f_i = λ_i δ` (multiplier
`μ_i = λ_i δ v_i`): `δ (F^[j] z) = δ z * (∑_i k_i μ_i)^j`;
(4) dichotomy: `P = U` (certificate) or `P ⊊ U` with a stuck pivot `u ∈ P ∩ A`, `u ≠ 0`;
(5) the recursion acquires no class outside `A`; the trap is closed exactly by a word realizing the
transfer pair on points.

## 2. (a) Owner recursion in exact Lean (OWNER, quoted)

* `WF:17` `def budget (n : ℕ) := (∑ i : Fin n, i.val) + 1` — so `budget n = n(n−1)/2 + 1`.
* `PGM:11,13-15` `wave f a x = f (x+a) - f x`; `bound 0 f = ∀ x y, f x = f y`, `bound (n+1) f = ∀ a, bound n (wave f a)`
  (vanishing (n+1)-st finite difference = polynomial degree ≤ n).
* `PGM:202-203` `receipt z read A := (Matrix.of fun i j : Fin r => read i (A^[j.val] z)).det`.
* `PGM:205-206` `receipt_bound : bound (∑ j : Fin r, j.val) (receipt z read)` — via `ticks` (`PGM:161`, `A^[i] z` has
  bound `i`) and `product` (`PGM:175`). The receipt is homogeneous of degree `N_n = n(n−1)/2` in the operator.
* `PGM:42-44` `grid (b : bound n f) (S : Set G) (test : ∀ w : List G, w.length ≤ n → (∀ v ∈ w, v ∈ S) → f w.sum = 0) :
  ∀ x ∈ Submodule.span ℚ S, f x = 0`; `PGM:119-120` `shifted (b : bound n f) (v : G) : bound n (fun x => f (x+v))`.
* `WF:21-23` `positive_step (z) (q : Fin n → H →ₗ[ℚ] ℚ) (A B) (h : receipt z q A ≠ 0) :
  ∃ k, 0 < k ∧ k ≤ budget n ∧ receipt z q (A + (k : ℚ) • B) ≠ 0` — proof `WF:24-44`: `receipt (A + k•B)` has
  bound `N_n` in `k`, is nonzero at `k = 0`, so it cannot vanish on the `N_n + 1 = budget n` grid points `k = 1,…`.
* `WF:48-56` `letter i = (f i).smulRight (v i)`, `fuse w n = ∑ i : Fin n, (w i.val : ℚ) • letter i`, `raw 0 = z`, `raw (j+1) = v j`.
* `WF:113-114` `weights n w := ∀ i < n, 0 < w i ∧ w i ≤ budget (i+1)`; `WF:124-126` `construct (n) (live) :
  ∃ w, weights n w ∧ receipt z (probes f n) (fuse v f w n) ≠ 0` (induction, `WF:131-150`, uses `positive_step` at `WF:136`).
* `WF:101-103` `transfer : receipt z q (fuse v f w n) = (table z v q).det * ((∏ i : Fin n, w i) * receipt z (probes f n) (fuse …))`.
* `OW:19-22` `licensed H p A := (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧
  ∀ y ∈ U, A y ∈ U`; `OW:24` `licensed_zero`, `OW:25-26` `licensed_join : licensed A → licensed B → licensed (A + q • B)`.
* `WF:221-230` `recover_on_X (a) (ha : cl a ∈ U) (v f n) (auth : ∀ i < n, licensed (letter i))
  (live : ∀ m, 0 < m → m ≤ n → (table (cl a) v (probes f m)).det ≠ 0) : ∃ C w, C.seedCycle = a ∧ weights n w ∧
  (realizedWordPair C.word).cohomologyOperator = fuse v f w n ∧ ∀ i ≤ n, raw i ∈ span ℚ (range (fun j : Fin (n+1) => (C.hodgeOrbit j).val))`.
* `WF:260-266` `prior n = span ℚ {y | ∃ i < n, raw i = y}`, `prior_mono : n ≤ m → prior n ≤ prior m`; `WF:268` `member`.
* `WF:271-291` `controls n := ∀ b : Fin n → ℚ, ∃ y ∈ prior n, ∀ i, f i y = b i`; `incoming : controls n → (table z v (probes f n)).det ≠ 0`.
* `WF:295-304` `pivot (controls n) (fresh : raw n ∉ prior n) : ∃ u ∈ prior (n+1), u ≠ 0 ∧ ∀ i < n, f i u = 0`.
* `WF:342-345` `structure Train (n) : Prop where letters : ∀ i < n, L (letter i); ready : ∀ m ≤ n, controls m; fresh : ∀ i ≤ n, raw i ∉ prior i`.
* `WF:347-351` `append_fold (t : Train n) (u) (hu : u ∈ prior (n+1)) (silent : ∀ i < n, f i u = 0) (g b) (auth : L (g ⊗ b))
  (hit : g ⊗ b u ∉ prior (n+1)) : Train (update v n b) (update f n g) L (n+1)`.
* `WF:410-415` `grow_train (hz : z ≠ 0) (budget) : ∃ n v f, Train z v f L n ∧ (n = budget ∨ ∃ u ∈ prior (n+1), u ≠ 0 ∧
  ∀ g b, L (g ⊗ b) → g ⊗ b u ∈ prior (n+1))`.
* `WF:480-488` `word_or_native_trap [FiniteDimensional ℚ U] (a) (ha) (hz) : (∃ C, C.seedCycle = a ∧ C.IsKrylovCyclic) ∨
  ∃ α q b, q α.val ≠ 0 ∧ cl b ∈ U ∧ cl b ≠ 0 ∧ q (cl b) = 0 ∧ ∀ g y, licensed (g ⊗ y) → q (g ⊗ y (cl b)) = 0`;
  fuel `Module.finrank ℚ U + 1` at `WF:491`; `cap`/`bound` `WF:508-523`; `P ≤ range cl` `WF:526-529`.
* `WF:557-560` `transferPair g c` (`cycleOperator = (g ∘ cl).smulRight c`, `cohomologyOperator = g.smulRight (cl c)`);
  `WF:572-580` `point_adjust`; `WF:599-606` `point_gap`; `WF:626-643` `failure_split` (`g (cl b) = 1`, `g (cl c) = 0` at `WF:657-662`).
* `QFSL:86-89` `source_iff_span : SourceLaw H P ↔ ∀ p, U ≤ span ℚ ((cl) '' P p)`; `QFSL:105-120` `rangeCover_iff_atom_span`.
* `QFC:17-20` `past_bound (hin : past x n ≤ U) (fresh) : n ≤ finrank ℚ U`; `QFC:141-145` `FinalPush` (the one missing licensed
  push); `QFC:153-155` `close_weight : Start → FinalPush → ∃ C, C.IsKrylovCyclic`.
* Location note: `GSTPermanentDivision.S.Global` lives in `GSTSPulseGlobalMax.lean`, not in `GSTPermanentDivision.lean`.

**Quantitative content.** (i) *Budget*: the receipt of `n + 1` probes is a degree-`n(n−1)/2` polynomial in the operator, so
`budget n = n(n−1)/2 + 1` positive multiplicities force a nonzero value. (ii) *Grid repetition bound* `PGM:217-220`
`global_test`: a nonzero receipt on `span S` is witnessed by a list of ≤ `∑ j` letters of `S` (repetition allowed);
the fused word has total weight `∑ k_i ≤ ∑_{i<n} (i(i+1)/2 + 1)`. (iii) *Finite-dimensional stop*: `finrank ℚ U + 1` folds,
capped by `cap : m ≤ finrank (prior m)` (`WF:508-520`, strict growth from `fresh`) and `prior m ≤ P ≤ U`.

## 3. (b) Degree acquisition law — derivation (GLM-INFERENCE)

**Lemma 1 (span identity).** `F (E) ⊆ span {v_i} ⊆ prior (n+1)` because `F x = ∑ k_i f_i (x) v_i`; also `z ∈ prior (n+1)`.
So `P ≤ prior (n+1)`. Conversely `recovery` (`WF:170-191`, needs `weights`, `ok` from `construct`) says a functional killing
the orbit kills every `raw i`, `i ≤ n`; separating functionals (`GSTClassicalHodgeAtomicAnnihilator.lean:36`) give
`prior (n+1) ≤ P`. Hence `P = prior (n+1)`.

**Lemma 2 (chain formula).** For a word `(i_1,…,i_j)` (letter `L_{i_1}` applied first):
`(L_{i_j} ⋯ L_{i_1}) z = f_{i_1}(z) · ∏_{t=1}^{j−1} f_{i_{t+1}}(v_{i_t}) · v_{i_j}` (induction on `j`; each fold rescales by a
functional and lands on its fixed native vector). Therefore
`F^[j] z = ∑_{i<n} κ_{j,i}(k) · v_i`, `κ_{j,i}(k) = ∑_{i_1,…,i_{j−1} < n} k_{i_1} ⋯ k_{i_j} · f_{i_1}(z) ∏_{t=1}^{j−1} f_{i_{t+1}}(v_{i_t})`,
homogeneous of degree `j` in `k` (`κ_{0,i}` absent, `F^[0] z = z`). The receipt `receipt z q F` is homogeneous of degree
`n(n−1)/2` in `k`, and `transfer` (`WF:101`) factors it as `(det table) · (∏ k_i) · receipt z (probes f n) F`.

**Lemma 3 (degree law).** Let `δ ∈ E →ₗ[ℚ] ℚ` and `f_i = λ_i δ`. Then `δ (L_i x) = μ_i δ (x)` with `μ_i = λ_i δ (v_i)`, so
`δ (F^[j] z) = δ z · (∑_i k_i μ_i)^j`. For DOT's product-phase letter `a_* b^* = d_g^p · f_H ⊗ cl V` (`f_H x = ∫_X x H^p`)
the multiplier is `μ = d_g^p · deg_H V`, `deg_H V := f_H (cl V) = ∫_X cl V · H^p`.

**Lemma 4 (stop).** `fresh` gives `prior m < prior (m+1)` for `m ≤ n` (`raw m ∈ prior (m+1) ∖ prior m`, `member`), so
`finrank (prior (m+1)) ≥ finrank (prior m) + 1` and `m + 1 ≤ finrank (prior (m+1))` — this is `cap` (`WF:508-520`) shifted by one.
With Lemma 1 and `pin : P ≤ U` (`WF:504-507`): `n + 1 ≤ finrank ℚ U`. In `grow_train` with fuel `finrank U + 1` the
alternative `n = budget` is impossible (`WF:521-525`), so the stuck pivot `u` always exists. Sharper: fuel `finrank U − 1`
already forces the dichotomy (if `n = finrank U − 1` then `finrank P ≥ finrank U`, so `P = U`); the owner's fuel is loose by 2.

**Lemma 5 (rank-one grid).** If `B = g ⊗ b` is rank-one, `receipt z q (A + k • B)` has `k`-degree ≤ `n − 1`, so `k ≤ n`
suffices in `positive_step`. Proof: expand `(A + kB)^i z` into words. A word whose first-applied letters contain a `B` ends as
`c · A^{a}(b)` with `a` = number of `A`'s applied after the last `B`; its `k`-degree is ≤ `i − a` (maximal word `A^a B^{i−a}`);
a word with no `B` is `A^i z` (degree 0). In a nonzero determinant term the columns `i ≥ 1` must use pairwise different `a`
(same `a` gives proportional columns), so the degree is ≤ `∑_{i=1}^{n−1} (i − (i−1)) = n − 1`. The owner's example
`WF:445-460` (`testVolume t = t(1−t)`, unit repetition stalls, `k = 2` works at `n = 3`) is the case `n − 1 = 2`.

**Law.** After `n` licensed folds of a live train: `P = prior (n+1) ⊆ A`, `finrank P ≥ n + 1`, `n + 1 ≤ finrank U`;
either `P = U` or a trap `u ∈ P`, `u ≠ 0` is produced by the time `n = finrank U − 1`. The orbit outputs are the degree-`j`
polynomials `∑_i κ_{j,i}(k) v_i` with `1 ≤ k_i ≤ budget (i+1)` (owner) and `k_i ≤ i + 1` (Lemma 5).

## 4. (c) What the law says about acquisition

**Non-extension (GLM-INFERENCE).** `recover_on_X` puts every `raw i` (`i ≤ n`) in `span {(C.hodgeOrbit j).val}` and
`hodgeOrbit j = cl (nativeOrbit j)` (`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:99-111`,
`nativeOrbit_cycleClass`), so `P ≤ range cl` (`WF:526-529`, `native`). With `pin`, `P ⊆ A`. Hence every raw output, every
orbit vector and the stuck pivot lie in `A`: **the recursion never creates a Hodge class outside `range cl`**; it only
reorganises algebraic classes. (Directly: `live` makes some `f_i (raw j) ≠ 0`, and `licensed` + `cycleClass_natural` give
`v_i = f_i (raw j)⁻¹ · cl (W_i.cycleOperator …) ∈ range cl`.)

**Dichotomy in terms of `A = range cl ∩ U`.** With a live seed, exactly one holds:
(I) `P = U` — certificate; then `U = P ⊆ range cl`, i.e. `ChartHodgeStatement V H p` at this `p`.
(II) `P ⊊ U`; there are `α ∈ U ∖ P`, `q` with `q|_P = 0`, `q α ≠ 0`, and a native `b` with `u = cl b ∈ P ∩ A`, `u ≠ 0`,
`q u = 0`, such that every licensed rank-one fold keeps `u` in `P` (`WF:513-515`, `WF:546-549`). Then (`failure_split`):
(IIa) `α ∉ range cl` — source failure (the Hodge statement fails at `α`); or
(IIb) `α = cl c` for a native `c`; the transfer pair `T = transferPair g c` with `g (cl b) = 1`, `g (cl c) = 0` is
square-zero, `T.cycleOperator b = c`, `T u = α ∉ P`, and **no word realises `T`, and no word agrees with `T` on all actual
points** (`WF:634-643`).

**Trap-closing statement (GLM-INFERENCE).** *The trap is closed exactly by a word realising the transfer pair on points.*
If some `W` agrees with `T.cohomologyOperator` on every `cl (codimensionPointCycle x)`, then `point_adjust` (`WF:572`) builds a
signed word `W'` with `cohomologyOperator = T.cohomologyOperator`, so `T` is licensed (it preserves `U`), and `stuck` fails
because `T u = α ∉ prior (n+1) = P`. Conversely a trap exists only if every word differs from `T` on some actual point
(`WF:639-643`). Under the compiler interface of §5 (every `(∫ · θ) ⊗ cl y`, `θ, y ∈ A`, is licensed) the stuck condition
forces `∫ u θ = 0` for all `θ ∈ A` or `A ⊆ P`; since `∫` is nondegenerate on `U` (Hodge–Riemann on each Lefschetz piece),
both imply `A ⊊ U`. So: **compiler + live seed ⇒ certificate iff `A = U`.**

## 5. (d) Trap escape via the product-phase letter — degree cost

Setup (DOT 0953 §1): `B = Bl_I X`, `π : B → X`, `M = d π* H − E` ample, `g : X → P^{2p}` finite with `g* O(1) = d_g H`,
`C = B ×_{P^{2p}} X`. Since `[C] = ∑_{i} M^i (d_g H)^{2p−i}` and only `i = p` integrates against `x ∈ H^{2p}`,
`a_* b^* (x) = d_g^p (∫_X x H^p) · cl V`, `V := π_* M^p` (actual weighted p-cycle; GLM-INFERENCE, agrees with DOT).

**Degree polynomial (GLM-INFERENCE).** For a regular centre `Z` of codimension `c` with normal bundle `N = N_{Z/X}`:
`π_* E^j = 0` (`0 < j < c`) and `π_* E^{c+k} = (−1)^{c+k−1} s_k(N) ∩ [Z]` (from `ξ = −E|_E` and `∑_j c_j(N) ξ^{c−j} = 0` on
`E = P(N^∨)`; the case `k = 0` is `π_* E^c = (−1)^{c−1}[Z]`, the identity used in `proper_blowup_mixed_push`,
`GSTUniversalResolvedSupportHodge.lean:2638-2647`). By the projection formula, with `h := ∫_X H^{2p}`:

    deg_H V = ∑_{j=0}^{p} binom(p,j) d^{p−j} (−1)^j ∫_X H^{2p−j} · π_* E^j
            = d^p · h − ∑_{k=0}^{p−c} binom(p, c+k) · d^{p−c−k} · ∫_Z s_k(N_{Z/X}) · H^{2p−c−k}|_Z      (empty sum if c > p).

Monic of degree `p` in `d` with integer coefficients; `> 0` once `M` is ample (Nakai–Moishezon on `π* H^p ∩ [B]`).
Checks: `X = P^4`, `Z = P^2` gives `5d^2 − 1` (direct: `5d² − 0 − 1`); divisorial centre `c = 1` gives `(dH − Z)^p · H^p`.

**Primitive read is `d`-independent.** For a detector `q = ∫ α (·)` with `α` primitive (`deg α = 0`), only `j = p` survives:
`q (cl V) = (−1)^p q (π_* E^p) = −∫_Z α|_Z · s_{p−c}(N_{Z/X}) =: Q(I)` (DOT 0923 §1). So raising `d` raises the cost but
never the signal.

**Cost of one escaping fold on a pivot `u` (class of a native cycle).** Output class `d_g^p · deg(u) · cl V`, where
`deg(u) = f_H u = ∫_X u H^p`; output degree `d_g^p · deg(u) · deg_H V`; detector read `d_g^p · deg(u) · Q(I)`.
The escape works iff `deg u ≠ 0` (else `f_H ⊗ cl V` kills `u`) and `cl V ∉ P` (sufficient: `Q(I) ≠ 0`). Minimal cost is at
the least `d` making `M` ample. If `deg u = 0`, `u` is primitive and `θ = u` is a probe (`∫ u² ≠ 0`, Hodge–Riemann) — a
different letter, not the product-phase one. No `d` repairs a vanishing `Q(I)`: the centre `I`, not the degree, carries the source.

## 6. Paid / assumed / open

* OWNER (CI green per Astra): `positive_step`, `construct`, `transfer`, `recovery`, `recover_on_X`, `pivot`, `append_fold`,
  `grow_train`, `word_or_native_trap`, `transferPair`, `point_adjust`, `point_gap`, `failure_split`, `grid`, `receipt_bound`,
  `source_iff_span`, `past_bound`, `close_weight`.
* GLM-INFERENCE (paper): Lemmas 1–5, the dichotomy in terms of `A`, the trap-closing statement, the degree polynomial.
* Assumed: the finite-left compiler (universal-strict-converse §2–3, paper) as the interface "every `(∫ · θ) ⊗ cl y` with
  `θ, y ∈ A` is licensed"; it needs `cl y ∈ U` for native `y` (in the repo `seed_hodge` is a hypothesis, not a lemma).
* Open: existence of a centre with `Q(I) ≠ 0` for the trap detector (source acquisition); the radical case
  `∫ u θ = 0 ∀ θ ∈ A` (BRIEF 20); wiring `cl(native) ∈ U`.

## 7. Failed identities / counter-models

* "Degree of the `n`-th raw output as a polynomial in `k`" is false as stated: `raw (n+1) = v_n` does not depend on `k`.
  The polynomial dependence lives in the orbit outputs `F^[j] z` (Lemma 2–3); the raw degrees `δ v_i` are the coefficients.
* `θ = H^p` does not always see the pivot. Smallest model: `X = E × E`, `p = 1`, `H = F_1 + F_2`, `u = F_1 − F_2`;
  `deg u = ∫ (F_1 − F_2)(F_1 + F_2) = 0` while `u ≠ 0`, `∫ u² = −2`. The product-phase letter kills `u`; `θ = u` is needed.
* Degree cannot buy signal: `q (cl V) = Q(I)` is independent of `d` (§5), so a blind centre stays blind at every degree.
* Owner fuel `finrank U + 1` and budget `n(n−1)/2 + 1` are both loose (Lemmas 4, 5); neither is a defect.

## 8. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; Mathlib-only unless marked repo)

```lean
-- Degree law in the owner vocabulary (WF:50 `fuse`). Pure linear algebra.
theorem degree_acquisition_orbit {H : Type*} [AddCommGroup H] [Module ℚ H]
    (z : H) (v : ℕ → H) (f : ℕ → H →ₗ[ℚ] ℚ) (w : ℕ → ℕ) (n : ℕ)
    (δ : H →ₗ[ℚ] ℚ) (λ : ℕ → ℚ) (hprop : ∀ i < n, f i = λ i • δ) (j : ℕ) :
    δ ((fuse z v f w n)^[j] z) =
      δ z * (∑ i : Fin n, (w i.val : ℚ) * (λ i.val * δ (v i.val))) ^ j

-- Sharp grid for the rank-one letters used by `construct` (WF:136).
theorem positive_step_rank_one {n : ℕ} (z : H) (q : Fin n → H →ₗ[ℚ] ℚ)
    (A : Module.End ℚ H) (g : H →ₗ[ℚ] ℚ) (b : H) (h : receipt z q A ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ receipt z q (A + (k : ℚ) • g.smulRight b) ≠ 0

-- Span identity (corollary of OWNER `recovery`).
theorem orbit_eq_prior {n : ℕ} {w : ℕ → ℕ} (hw : weights z v n w)
    (ok : receipt z (probes f n) (fuse z v f w n) ≠ 0) :
    Submodule.span ℚ (Set.range (fun j : ℕ => (fuse z v f w n)^[j] z)) = prior z v (n+1)

-- Repo-typed: the compiler letter for θ = H^p (functional `fH`) and the FULL actual cycle `Vcyc`.
theorem product_phase_letter_licensed {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
    (Vcyc : codimensionCycles V.X p) (fH : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (hV : H.cycleClass p Vcyc ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (compiler : ∀ y : codimensionCycles V.X p, ∃ W : RealizedCorrespondenceWord V H p,
        (realizedWordPair W).cohomologyOperator = fH.smulRight (H.cycleClass p y)) :
    licensed H p (fH.smulRight (H.cycleClass p Vcyc)) := by
  exact ⟨compiler Vcyc, fun y _ => by
    simpa only [LinearMap.smulRight_apply, smul_eq_mul] using
      (rationalHodgeSubspace (H.hodgeBigrading p)).smul_mem _ (fH y) hV⟩
```

The degree polynomial is an identity in `Polynomial ℚ` over an abstract Chow ring with `pull`/`push` as in
`proper_blowup_mixed_push` (`GSTUniversalResolvedSupportHodge.lean:2638-2647`), hypotheses
`push (E^j) = 0` (`0 < j < c`), `push (E^(c+k)) = (-1)^(c+k-1) • s_k`, and a linear `deg : A → ℚ` with `deg (pull a * b) = ...`.

## 9. Exact checks run (`python3 -I`, not proofs)
rank-one `k`-degree `= n − 1` for `n = 2..6`; first nonzero `k ≤ n` in 299/299 live trials; chain formula; orbit expansion;
`span orbit = span prior`; `deg (x_j) = d_0 (Σ k_i μ_i)^j`; `5d² − 1` for `Bl_{P²} P⁴`.
