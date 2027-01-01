# W28 cross-audit — orientation signs on every sheet (GLM worker 28, independent, 2027-01-01)

Item D.28 (as issued to this worker): the exceptional push sign (−1)^{p−1}, the mixed law −(2^p−2)·q[Z],
the double-cover sign Δ² = 2(−1)^p deg_H(Y)∏d_i(2b−d_i), and the "every sheet is positive" claim.
Branch `glm53/universal-gst-word`. Read-only; no lake/lean; `python3 -I` arithmetic only.

## Verdict (details in §e)

**AGREED** with DOT 0953 §2 / 0923 §2 / 0823 §6 and with W07/W12/W13 on all three sign laws, by independent
re-derivation plus one exact model per law. **AGREED** with the parallel session-037 note on what it states
(contact signs of DOT 1023 §4 are a gauge; transfer is sign-free); its Lean file is clean and faithful.
**PARTIAL** as coverage: the session-037 note treats a different sign locus (dual-complex edge orientation)
and does not touch laws (i)–(iii); those remain GLM-INFERENCE (paper) — no owner Lean statement fixes them,
the owner's abstract law takes the sign as a supplied hypothesis (`hExceptional`, §c).

## a. What the parallel session claims, and verification

Source: `research/glm/session-037/W28-orientation-transfer.md`; Lean `GLMProposed/GLMS37W28.lean`.

| note line | claim (quoted) | working-tree check |
|---|---|---|
| :11-12 | "the transfer conclusion … forces one genuine `A_i` to be read — is sign-free and follows from ℚ-linearity alone" | matches Lean `blind_components_blind_cycle` :69-73 (only `Finset.sum_eq_zero`) |
| :16 | quotes `2027-01-01-1023-ist.md:77` "No triple intersections ⇒ dual multigraph forest (tree if connected)." | see §f |
| :17-20 | quotes `:79` "orient tree toward root, A_e union on child side, its class unit contact at e and zero other edges … q(B)=Σ_e c_e(B)q(A_e) … if all blind, all signed W blind regardless coefficients" | see §f |
| :21-25 | quotes `:81` "c_ij=v_i−v_j … H¹=0 ⇒ coboundaries of component potentials … ANY independently detector-visible signed p-cycle in such W forces one genuine A_i q≠0" | see §f |
| :32-36 | sign rule: "Exactly two places, both gauge choices" — edge orientation fixing `A_e`/`δ_e`; contact coefficients `c_e(B)` | paper; consistent (flip sends `c_e ↦ −c_e`, `A_e ↦ Y₀ − A_e`) |
| :39-42 | "The transfer law is orientation-covariant, not termwise invariant" | paper; the identity `q(B) = Σ_e c_e(B) q(A_e)` is invariant under the flip because both factors change sign |
| :49-51 | cancellation witness `n = 2`, `c = ![1, −1]`, both read ⇒ `q (cl B) = 0` | Lean :100-124, concrete model `cl = id`, `q = proj 0 + proj 1` |
| :73 | "162 lines, `import Mathlib` only, no repo imports" | verified: 162 lines, single `import Mathlib` (:35) |
| :79-81 | identifier list; "`Finset.sum_range_sub` and `abs_ne_zero` … NOT used" | verified: neither occurs in the file; all used names occur in owner `.lean` files (`abs_eq_zero` 2 files, `Finset.sum_eq_zero` 89, `Fin.sum_univ_two` 14, `LinearMap.proj` 11, `Pi.single` 67, `fin_cases` 63, `sum_range_succ` 51) |

Owner names the note relies on (`exists_native_cycle` GSTClassicalHodgeWeightedCyclicCriterion.lean:145;
`every_hodge_class_has_native_cycle` GSTClassicalHodgeGlobalArsenalPropagationCrown.lean:93) — spot check in §f.

## b. Independent paper re-derivation of the three sign laws

### (i) Exceptional push sign — AGREED

**Lemma (exceptional push).** `π : Bl_C X → X`, `C` smooth of codimension `c` in smooth `X`, `N = N_{C/X}`,
`E` the exceptional divisor. For `k < c`: `π_*(E^k ∩ [Bl]) = 0`. For `k ≥ c`:

    π_*(E^k ∩ [Bl_C X]) = (−1)^{k−1} · s_{k−c}(N) ∩ [C].                                   (EP)

*Proof.* `E^k ∩ [Bl] = (E|_E)^{k−1} ∩ [E]` for `k ≥ 1`. Put `τ := c_1(O(E)|_E)`. The identification is
`E ≅ Proj(Sym N^∨)` (lines in `N`), on which `O(E)|_E` is the **tautological sub-line** of `π|_E^* N`
(`0 → O(E)|_E → π|_E^* N → Q → 0`, `rank Q = c − 1`). Comparing `c`-th Chern classes gives

    τ^c − c_1(N) τ^{c−1} + c_2(N) τ^{c−2} − ⋯ + (−1)^c c_c(N) = 0,                        (REL)

and `(π|_E)_*(τ^{c−1} ∩ [E]) = (−1)^{c−1}[C]` (top power of an anti-ample line), `(π|_E)_*(τ^j ∩ [E]) = 0`
for `j < c − 1`. Iterating (REL): `ψ_{c−1+m} = Σ_{i=1}^m (−1)^{i−1} c_i(N) ψ_{c−1+m−i}` for
`ψ_j := (π|_E)_*(τ^j ∩ [E])`, which is the Segre recursion twisted by `(−1)^m`, hence
`ψ_{c−1+m} = (−1)^{c−1+m} s_m(N) ∩ [C]`. ∎ (Label: GLM-INFERENCE; standard, authenticating.)

**Convention trap (recorded for the integrator).** If one instead uses `E ≅ Proj(Sym N)` with
`O(E)|_E = O(−1)`, one derives the false law `(−1)^{c−1} s_{k−c}(N)` (sign independent of `k`). It is ruled
out by the model `Bl_L P³`, `L` a line (`c = 2`, `N = O(1)⊕O(1)`): directly `F|_F = −f + π^*h` on
`F ≅ P¹×P¹`, so `F³ ∩ [F] = τ² = −2 f π^*h`, `σ_*F³ = −2[pt]`; (EP) gives `(−1)^2 s_1(N)∩[L] = −2h∩[L]`,
the false law gives `+2`. The same trap would change the rank-jump weight at `(p,c,l) = (3,2,2)` from `4`
to `2`; §f recomputes `4` from (EP).

**The three checks requested.**
* `E² = −1`, point on a surface: `c = 2, k = 2`: (EP) `= (−1)^1 s_0 [pt] = −[pt]`. ✔
* `π_*E² = −[C]`, curve in a threefold: `c = 2, k = 2`: `= −[C]`. ✔ Bonus `k = 3`: `π_*E³ = +s_1(N)∩[C] =
  −c_1(N)∩[C] = (K_X|_C − K_C)∩[C]`; for `L ⊂ P³`: `−2[pt]` (matches the direct model above).
* `π_*E³ = +s_2(N)∩[C]` (W13:117, centre `C = V(f)` a Cartier divisor with `O(C) = O(2h₁)`, so `c = 1`, the
  blow-up is the identity): `k = 3`: (EP) `= (−1)^2 s_2(N)∩[C] = c_1(N)²∩[C] = (2h₁)²·2h₁ = 8h₁³`. ✔ positive.

**Campaign instances.** Complete cut `c = p`: `π_*E_I^p = (−1)^{p−1}[C]`; with `Q(I) = (−1)^p q(π_*E_I^p)`
(0923/0953:19) this reads `Q(I) = −q([C])`, consistent with W13:117 `Q(I) = −q'(8h₁³) = 8`.
Residual centre `T ⊂ B = Bl_I X` of codimension `a` (0953:23 "σ_*F^k = 0 for k<a, else (−1)^{k−1} i_*s_{k−a}(N)"):
this is (EP) verbatim. Each mixed term then pushes with a `k`-independent sign:
`binom(p,k) E^{p−k}F^k ↦ binom(p,k)(−1)^{k−1}(−h)^{p−k}[h^{k−a}](1+h)^{−r}(1−h)^{−1} = (−1)^{p−1} binom(p,k) g_{k−a}`,
`g_j := [z^j](1+z)^{−r}/(1−z)`, so `coeff_W(π_*(E_J^p − E_I^p)) = (−1)^{p−1} w_{p,c,l}` (0953:24-26) and
`Q(J) − Q(I) = (−1)^p(−1)^{p−1} w q([W]) = −w q([W])` (0953:28). ✔ The sign `(−1)^{p−1}` is right;
W12 §6's "positivity is a property of the TOTAL only" is also right (`g_1 = 1 − r` can be negative).

### (ii) Mixed law — AGREED in the reduced case (hypothesis flagged)

`J = J₁J₂` principalized on `ρ : W → X` with `J_iO_W = O_W(−E_i)`, `E = E₁ + E₂` (W07:76). Then

    (E₁+E₂)^p − E₁^p − E₂^p = Σ_{k=1}^{p−1} binom(p,k) E₁^k E₂^{p−k}.

Reduced case (shared prime `Z`, each of the `2^p` binomial words in `E₁, E₂` pushes to `(−1)^{p−1}[Z]`,
i.e. `e₁₂(W) = 2^p`, `e₁ = e₂ = 1` in W07:111-112): the sum is `(2^p − 2)(−1)^{p−1}[Z]`, hence the mixed part

    Q(J₁J₂) − Q(J₁) − Q(J₂) = (−1)^p · (2^p − 2)(−1)^{p−1} q([Z]) = −(2^p − 2) q([Z]),              (ML)

`p = 2`: `−2 q[Z]`; `p = 3`: `−6 q[Z]` (`Σ_{k=1}^{p−1} binom(p,k) = 2^p − 2`). ✔ DOT 0923:40.
Cross-check with `J₁ = J₂ = I`: `E_J = 2E`, `Q(I²) = 2^p Q(I)` (0953:30) and `Q(I²) − 2Q(I) = (2^p−2)Q(I) =
(2^p − 2)(−q[C])`, the same number. ✔ The sign is carried entirely by the `(−1)^p` of `Q`, i.e. by the
`(−1)^{p−1}` of the exceptional push; the binomial coefficients are positive.

*Flag.* "Each word pushes to `(−1)^{p−1}[Z]`" is a hypothesis on the pair, not a theorem about all complete
cuts with `V(J₁) = V(J₂) = Z`. Model `p = 2`, `Z = {x₁ = x₂ = 0} ⊂ A⁴`: `J₂ = (x₁, x₂ + x₁x₃)` is
principalized by the same `E` as `J₁ = (x₁, x₂)` (in the `x₁`-chart `J₂O = x₁(1+ux₃, u) = (x₁)`), so the
reduced case holds; `J₂ = (x₁, x₂²)` (regular sequence, same support, non-reduced scheme) is NOT principalized by `E` on the
`x₂`-chart (`J₂O = x₂(v, x₂)`), so an extra exceptional `F'` over the origin is needed; there
`E₂ = E + F'`, yet `E F'` and `F'²` push to cycles of the wrong dimension (0 on `Z`), so the `[Z]`-coefficient
of every word is still `(−1)^{p−1}` and the reduced case survives in this model too. A pair that fails it must
differ at the generic point of the exceptional over `η_Z`; no such complete-cut pair was found, and none is
excluded — W07:111's general form `−Σ_W (e₁₂ − e₁ − e₂)(W) q_W` remains the safe statement.
OPEN here: a clean geometric characterization of the pairs for which the reduced case holds.

### (iii) Double-cover sign Δ² = 2(−1)^p deg_H(Y)∏d_i(2b−d_i) — AGREED at p = 1 (exact); p ≥ 2 partly

Setup (0823:111-115): `X: z² = a² + Σ_{i=1}^p f_i g_i` over `Y^{2p}`, `deg a = b`, `deg f_i = d_i`,
`deg g_i = 2b − d_i`; `W = {f_i = 0}`, `Z_± = {f_i = 0, z = ±a}`, `Δ = [Z₊] − [Z₋]`.

*Normal bundle.* On `Z₊` (`z = a`, `f = 0`) the branch equation differentiates to `Σ g_i df_i − 2a\,d(z−a) = 0`,
so `N_{Z₊/X} = ker(⊕O(d_i) ⊕ O(b) → O(2b))`, map `(g_i, 2a)`, surjective off `{a = g = 0}` (empty). ✔ 0823:115.
  `c_p(N) = [t^p](1+bt)∏(1+d_i t)/(1+2bt)`; using `(1+bt)/(1+2bt) = ½ + ½/(1+2bt)`:
  `[t^p] = ½∏d_i + ½∏(d_i − 2b)`. ✔ (numeric check §f.) Hence `Z₊² = Z₋² = deg_H(Y)∏d_i·(½∏d_i + ½∏(d_i−2b))`.

*Exact model p = 1.* `Y = P²`, `b = 1`, `d₁ = 1`: branch `a² + fg` a smooth conic, `X ≅ P¹×P¹ → P²`,
`π^*[line] = (1,1) = Z₊ + Z₋` with `Z_±` the two rulings, `Δ = (1,−1)`, `Δ² = −2`. Formula:
`2(−1)^1·1·1·(2−1) = −2`. ✔

*General p = 1 by adjunction.* `K_X = π^*(K_Y + bH)`, `Z₊ ≅ W` of genus `g_W`, so
`Z₊² = (2g_W − 2) − (K_Y·W + b deg W) = deg W·(deg W − b)` (plane: `2g_W−2 = d₁²−3d₁`, `K_Y·W = −3d₁`):
`Z₊² = d₁(d₁ − b)`, equal to `[t](1+bt)(1+d₁t)/(1+2bt) = d₁ − b` times `deg W = d₁`. ✔
`Z₊·Z₋`: `Z₊ ∩ Z₋ = {f = a = z = 0}`, `d₁b` points, multiplicity 1 (locally `f = (z−a)(z+a)/g₀`), so
`Z₊Z₋ = d₁ b`. Then `Δ² = 2d₁(d₁−b) − 2d₁b = 2d₁(d₁ − 2b) = −2d₁(2b − d₁)`. ✔

*Where `(−1)^p` comes from.* `Δ² = (π^*W)² − 4Z₊Z₋` with `(π^*W)² = 2 deg_H(Y)(∏d_i)²`; DOT's value is
equivalent to `Z₊·Z₋ = ½ deg_H(Y)∏d_i·(∏d_i − ∏(d_i − 2b))` (at `p = 1` this is `½ d₁·2b = d₁b` ✔). Then
`Δ² = 2 deg_H(Y) ∏d_i ∏(d_i − 2b)`, and `(−1)^p` is simply `sign ∏(d_i − 2b)/∏(2b − d_i)`: each of the `p`
normal directions of a sheet contributes `d_i − 2b < 0` instead of `d_i`. It is the sign of the *excess* term,
not an orientation choice. For `0 < d_i < 2b`: `Δ² < 0` for odd `p`, `> 0` for even `p`.

*Note on the item's hint.* A difference of two sections of a ruled surface over a curve is a multiple of the
fibre class (square `0`), so "Δ² = −2(g−1)" does not arise that way; `2 − 2g` is the self-intersection of the
diagonal on `C_g × C_g` (`c_1(T_C)`, adjunction), a different object. OPEN here: the `p ≥ 2` excess value of
`Z₊·Z₋` over `{f = a = 0}` (dimension `p − 1`) was not re-derived; DOT's "q=Δ read verified" (0823:115) stands.

## c. "On every sheet": positivity of the push along a finite map — GLM-INFERENCE (standard, authenticating)

**Claim.** `f : X → Y` finite holomorphic of degree `d`, `Z ⊂ X` irreducible of dimension `k`. If
`dim f(Z) < k` then `f_*[Z] = 0`; otherwise `f_*[Z] = [κ(Z):κ(f(Z))]·[f(Z)]` with a positive integer coefficient.
Hence `f_*` of a cycle with nonnegative coefficients has nonnegative coefficients ("all sheets contribute +").

*Proof.* Algebraic: Fulton 1.4 / 4.1 — the coefficient is the generic degree, a sum over the sheets lying over
the generic point of `f(Z)` of the local degrees, each `≥ 1`. Complex-analytic: a holomorphic map between
complex manifolds is orientation preserving for the complex orientations (real Jacobian `det_R J = |det_C J|² ≥ 0`),
so the local topological degree at every point is `≥ 0` and equals the analytic multiplicity `e_x ≥ 1`
(`z ↦ z^m`: `e = m`). Ramification (`det_C J = 0`) changes `e_x`, never the sign. ∎

**The only places a sign can enter.**
(S1) The exceptional divisor of a blow-up: `N_{E/Bl} = O(E)|_E` is the tautological sub-line (anti-ample
     relative to `E → C`), so `E^k` pushes with `(−1)^{k−1}` (law (EP)). A finite map has no such divisor.
(S2) Formal differences of effective cycles: `Δ = [Z₊] − [Z₋]`, `Q(J) − Q(I)`, the mixed
     `(E₁+E₂)^p − E₁^p − E₂^p`, and the `(−1)^{p−k}` of `M = π*D − E`.
(S3) The gauge orientation of a dual-complex edge (session-037 note): flips `c_e` and `A_e` together; cancels.

**Lean-level statement (owner names).** With `γ = realizeFiniteCodimensionPresentation B p (∑ i, w i • single (x i))`
and owner `actual_return_eval` (GSTNativePhaseReturnCore.lean:54-59, quoted W07:40):

    π_*γ (W) = ∑ i, if π (x i) = W then w i * π.residueDegree (x i) else 0      (contracted points: 0).

Statement: `(∀ i, 0 ≤ w i) → ∀ W, 0 ≤ π_*γ W`, given the geometric positivity `∀ x, 0 ≤ π.residueDegree x`
(the Claim). This is the exact Lean form of "push-forward of an effective cycle along a finite map is effective".
The campaign's signed pushes are *not* of this form: the `w i` there are the `(−1)^{k−1}` of (S1)/(S2).

**Candidate Mathlib-only lemma** (abstract form; Mathlib rc2 has no cycle push-forward for finite maps):

```lean
theorem push_nonneg_of_sheets {ι W : Type*} [DecidableEq W] (π : ι → W) (r : ι → ℚ) (hr : ∀ i, 0 ≤ r i)
    (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (y : W) :
    0 ≤ ∑ i ∈ s, if π i = y then w i * r i else 0 :=
  Finset.sum_nonneg fun i _ => by split <;> simp [hw i, hr i] -- mul_nonneg
```

## d. Audit of `GLMProposed/GLMS37W28.lean`

* Forbidden tokens: none (`sorry`, `admit`, `native_decide`, `axiom`, `partial`, `unsafe`, `set_option`,
  `native` all absent). Single import `Mathlib` (:35); no repo imports.
* Mathlib names (checked against `/tmp/mathlib-src/mathlib4-4.33.0-rc2` and owner usage): `map_sum`,
  `map_smul`, `smul_eq_mul`, `Finset.sum_eq_zero`, `abs_eq_zero`, `Fin.sum_univ_two`, `LinearMap.proj`,
  `LinearMap.id`, `Pi.single`, `fin_cases`, `Finset.sum_range_succ`, `push_neg`, `by_contra` — all standard;
  details in §f.
* Statement fidelity: (a) `signed_reading` :49-53 = `q(cl B) = ∑ i, c i * q(cl (A i))` ✔; (b)
  `read_signed_forces_read_component` :56-65, `blind_components_blind_cycle` :69-73,
  `read_expansion_forces_read_component` :76-80 ✔; (c) `contact_signs_irrelevant_for_visibility` :84-90
  (`|c i| ≠ 0 ↔ c i ≠ 0`) ✔, `cancellation_witness` :100-108 ✔, `cancellation_witness_inhabited` :112-124
  (hand-checked: `q(Pi.single 0 1) = 1`, `q(Pi.single 1 1) = 1`, `q(![1,−1]) = 0`, coordinates `1, −1`) ✔;
  (d) `contact_cocycle_identity` :128-129, `telescopes_to_zero` :132-136, `closed_path_contacts_sum_zero`
  :139-141, `path_contacts_telescope` :145-147 ✔ (`path_contacts_telescope` is `telescopes_to_zero` composed
  with `pot ∘ v`).
* Not in the file: any statement of laws (i)–(iii). The owner's only abstract blow-up law,
  `GSTNativeExceptionalInteraction.proper_blowup_mixed_push` (GSTUniversalResolvedSupportHodge.lean:2638-2648),
  takes the sign as a hypothesis: `(hExceptional : push (exceptional^c) = sign*center)`. So the value
  `sign = (−1)^{c−1}` is nowhere fixed in owner Lean; it is supplied. (GLM-PROPOSED target in §e.)

## e. Verdict and candidate Lean statement for the integrator

* (i) **AGREED.** (EP) re-derived; three requested checks ✔; model `Bl_L P³` excludes the alternative law.
* (ii) **AGREED** in the reduced case; the per-word hypothesis is flagged (OPEN characterization).
* (iii) **AGREED** at `p = 1` (exact model `P¹×P¹`, adjunction, cross term); Chern identity ✔; `p ≥ 2` excess
  term is DOT's input (OPEN here).
* Session-037 note and Lean: **AGREED** on content; **PARTIAL** coverage of D.28 as issued here.
* Owner Lean: the exceptional sign is a supplied field `sign` of `proper_blowup_mixed_push`.
Candidate Lean statement for the integrator (GLM-PROPOSED, abstract, no geometry; fixes the sign at the
ring level once `sign` is instantiated — the instantiation `sign = (−1)^{c−1}` is GLM-INFERENCE by (EP)):

```lean
/-- Mixed part of a product of two exceptional divisors over a shared prime (law (ii)): if every
    word `E^k * F^(p−k)`, `1 ≤ k ≤ p−1`, pushes to one and the same `sign`, the mixed part is
    `(2^p − 2) * sign`.  Mathlib-only; unchecked. -/
theorem mixed_push_sign {p : ℕ} (hp : 0 < p) (E F : ℚ) (push : ℚ →ₗ[ℚ] ℚ) (sign : ℚ)
    (hword : ∀ k, 1 ≤ k → k ≤ p - 1 → push (E ^ k * F ^ (p - k)) = sign) :
    push ((E + F) ^ p - E ^ p - F ^ p) = (2 ^ p - 2) * sign
```

Proof plan (for the integrator; not compiled here): `add_pow E F p` expands `(E + F)^p`; `Finset.sum_range_succ`
and `Finset.sum_range_succ'` peel the words `k = p` (`E^p`) and `k = 0` (`F^p`), which cancel against the
subtraction; each remaining word reads `sign` by `hword`; `Finset.sum_choose` gives `∑ choose p k = 2^p`.
`hp` is needed (`p = 0` would read `−push 1 = −sign`). Owner-level use: instantiate `sign` of
`proper_blowup_mixed_push` (`hExceptional : push (exceptional^c) = sign*center`) with `(−1)^(c−1)`.
The finished, low-risk candidate is the §c lemma `push_nonneg_of_sheets` (`Finset.sum_nonneg`, `mul_nonneg`).

## f. Verification log

*Arithmetic (`python3 -I`, exact rationals; checks, not proofs).*
1. Chern identity `[t^p](1+bt)∏(1+d_i t)/(1+2bt) = ½∏d_i + ½∏(d_i−2b)`: 0 violations in 300 random
   instances, `1 ≤ p ≤ 6`.
2. Rank-jump `(p,c,l) = (3,2,2)` under (EP): per-term `(k=2: +3, k=3: +1)`, total `4 = w_{3,2,2}` (0953:28);
   the false convention gives `3 − 1 = 2`.
3. (EP) ⇒ `coeff_W = (−1)^{p−1} w_{p,c,l}` for all 286 triples `2 ≤ p ≤ 12, 1 ≤ c < p, 1 ≤ l ≤ c`:
   0 violations; the false convention differs in 175 of them.
4. Mixed law: `Σ_{k=1}^{p−1} binom(p,k) = 2, 6, 14` for `p = 2, 3, 4`; `(−1)^p(−1)^{p−1} = −1`.
5. Double cover `p = 1`: `Z₊² = d(d−b)`, `Z₊Z₋ = db`, `Δ² = 2d(d−2b) = −2d(2b−d)` for all `1 ≤ b ≤ 6`,
   `1 ≤ d < 2b`.
6. Given DOT's `Z₊·Z₋ = ½ deg∏d_i(∏d_i − ∏(d_i−2b))`, `Δ² = (π^*W)² − 4Z₊Z₋ = 2 deg∏d_i∏(d_i−2b)
   = 2(−1)^p deg∏d_i∏(2b−d_i)`: 0 violations in 300 random instances, `p ≤ 5`.

*Quotes and owner names (working tree).*
* `2027-01-01-1023-ist.md`: "No triple intersections ⇒ dual multigraph forest" is on :77; "orient tree toward
  root" and "if all blind, all signed W blind" on :79; "c_ij=v_i−v_j", "coboundaries of component potentials",
  "forces one genuine A_i q≠0", "not an assertion such target-visible W exists" on :81. The session-037 note's
  line numbers are exact.
* `GSTClassicalHodgeWeightedCyclicCriterion.lean:145 theorem exists_native_cycle`;
  `GSTClassicalHodgeGlobalArsenalPropagationCrown.lean:93 theorem every_hodge_class_has_native_cycle`.
* `GSTUniversalResolvedSupportHodge.lean:2638-2648 theorem proper_blowup_mixed_push … (source center sign : A)
  … (hExceptional : push (exceptional^c) = sign*center) : push (pull source * exceptional^c) = sign * (source*center)`.
* `GSTNativePhaseReturnCore.lean:54-59 theorem actual_return_eval (f) (hf : IsSpectralMap f) (ω : X → ℚ) …
  (w : I × G → ℚ) (y : Y) : … = ∑ t, if f (x t) = y then w t * ω (x t) else 0` — the weight `ω` is
  `X → ℚ`, so "every sheet is positive" is the hypothesis `∀ x, 0 ≤ ω x` (the Claim of §c supplies it for
  `ω = residueDegree`); the integrator should confirm the type of `residueDegree` (ℕ-valued would make it
  definitional).

*Mathlib rc2 (`/tmp/mathlib-src/mathlib4-4.33.0-rc2`, substring file counts).* `map_sum`, `map_smul`,
`smul_eq_mul`, `sum_eq_zero` (183), `abs_eq_zero` (16), `sum_univ_two` (18), `LinearMap.proj` (47), `Pi.single`
(173), `fin_cases` (123), `sum_range_succ` (113), `push_neg` (4), `add_pow` (18), `sum_choose` (5),
`mul_nonneg`, `sum_nonneg`: all present. `AlgebraicCycle` occurs in one Mathlib file; no finite-morphism
cycle push-forward was found, hence the abstract form of the §c lemma.

*Corrections made during this audit (own text).* An earlier draft of the convention trap and of the (ii) flag
used the wrong projective-bundle identification and a wrong counter-model; both were re-derived (model
`Bl_L P³`, re-check of `(x₁, x₂²)`) and the file records only the corrected statements.
