# C4 — Charged nonmovable supports and the Milnor radical (correction round 039b)

**Assignment.** (1) Prove the 0823 §7 movable-phase elimination. (2) Charged nonmovable support: the Milnor
radical of an exceptional fibre `D₀ = F⁻¹(0)` with isolated singularities; explicit computation on the
weighted sextic cone. (3) Period of the charged rows against the compact detector `λ`; genuine acquisition or
restatement. (4) If (2) fails, DOT's non-coordinate support. Paper level only; no Lean, no git.

Sources read in full: `BRIEF-039b-CORRECTION.md`; `integ-docs2/0823-ist.md` (§7, Late verified additions);
`integ-docs/2027-01-02-0653-ist.md` (§4–§7); `pr5-8298026513.md`, `pr5-8297801150.md`;
`RECEIPT-SRC02-W2-LIFT.md` (the receipt under correction).

**One-sentence answer.** (1) PROVED-PAPER: under the proper-isotopy hypothesis every Gysin row of a generic
fibre pairs to zero with every compact detector. (2) PROVED-PAPER as a *localization*: the detector-visible
part of an exceptional fibre with isolated singularities is a quotient of `⊕ᵢ ker(Qᵢ ⊗ id mod N) ⊗ V/N`
(the Milnor radical); `e = lcm|det Qᵢ|` kills it, ADE fibres carry nothing; and every support class on such a
fibre reduces from an integral class (the Bockstein vanishes). (3) REDUCED / restatement: the mechanism is
target-independent, produces no integral lift of `γ mod n`, and the sextic cone's genuine charge is the
algebraic graph class with *fixed* period `c·α²` (zero under silence). (4) DOT's hyperplane is a non-movable
*smooth* exceptional fibre (the singularity is in the boundary), outside this mechanism; its row also has
fixed period. Nothing below is Hodge-strength; no silent-class conclusion is drawn.

Notation. `U` smooth affine threefold; `V` a local system on `U` extending over all of `U` (for the web,
`V = Λ` on the open where the fibres are smooth); `N` the modulus; `V/N := V ⊗ ℤ/N`. Tate twists are
suppressed in pairings; the Gysin map of a Cartier divisor `D ⊂ U` is `H¹(D, V/N(1)) → H³(U, V/N(2))`
(twist +1, SRC02-4 §a). A compact detector `λ ∈ H_c³(U, V/N)` is represented by a cochain with compact
support `K ⊂ U`. The row of a support class `r` on `D` is `⟨G_D(r), λ⟩ = ∫_D r ∪ i^*λ` (compact projection
formula, 0823 §7). Twists are not tracked below; every argument is natural in the twists.

---

## Result 1 — Movable supports are useless (PROVED-PAPER)

**Hypothesis (MOV).** `F : U → 𝔸¹` is a regular function, `T ⊂ 𝔸¹` is a connected cofinite stratum, and
for every compact subarc `γ ⊂ T` the family of pairs `(D̄_s, D̄_s ∩ B)` (`D̄_s` = closure of `D_s = F⁻¹(s)` in a
projective compactification `Ū`, `B = Ū ∖ U`) is a stratified locally trivial family over `γ` (Thom isotopy:
there is a stratification of `Ū` such that the closure of the graph restricted over `γ` is a proper stratified
submersion preserving the boundary strata). Equivalently: the family of divisors-with-boundary-intersection
over `γ` is trivializable by an isotopy that is proper, i.e. compact sets are transported to compact sets.

**Statement.** Under (MOV), for every `t ∈ T`, every `r ∈ H¹(D_t, V/N(1))` and every compact detector `λ`:
`⟨G_{D_t}(r), λ⟩ = 0`. So the Gysin image of a movable support is invisible to every compact detector.

**Proof.**
1. `F` is bounded on the compact `K`; choose `t_* ∈ T` with `|t_*| > sup_K |F|`. Then `D_{t_*} ∩ K = ∅`, hence
   `i_{t_*}^*λ = 0` and every row of `D_{t_*}` is zero.
2. Let `t ∈ T` and a smooth path `γ : [0,1] → T` from `t` to `t_*`. By (MOV), `W_γ := F⁻¹(γ([0,1])) → [0,1]` is
   trivializable: there is a diffeomorphism `Φ : [0,1] × D_t → W_γ` over `[0,1]` carrying the local system.
   (Transport of the local system is automatic: `[0,1]` is contractible, so any local system on
   `[0,1] × D_t` is canonically `pr₂⁻¹Λ₀` by parallel transport along the segments; no extra hypothesis on
   `V` is needed.)
3. Define `r_s := (Φ_s)_* r ∈ H¹(D_{γ(s)}, V/N)`, the push-forward by the diffeomorphism
   `Φ_s : D_t → D_{γ(s)}`. By construction `r_s` is constant in `s` under the identification `Φ`.
4. The compactly supported class `λ|_{W_γ}` restricts to `λ_s := i_{γ(s)}^*λ ∈ H_c³(D_{γ(s)})`, which under `Φ`
   becomes `j_s^*(λ|_{W_γ})` for the proper maps `j_s = Φ|_{\{s\}×D_t} : D_t → W_γ`. The maps `j_s`, `j_{s'}`
   are properly homotopic through `H(x,u) = Φ((1−u)s + us', x)` (proper because `Φ` is a homeomorphism and
   `[s,s']×D_t` is closed). Properly homotopic maps agree on `H_c^*`, so `λ_s` is independent of `s`.
5. Both `H¹(D_t, V/N)` and `H_c³(D_t, V/N)` are finite groups (finite coefficients, finite-type homology of
   an affine surface), so the pairing `∫_{D_t} r_s ∪ λ_s` is a locally constant, hence constant, function of
   `s`. Its value at `s = 1` is zero by step 1. Hence the row of `(D_t, r)` is zero. ∎

**Hypotheses checked.** (a) `F` regular on `U`: used for `D_t` closed in `U` and for boundedness on `K` —
holds by assumption. (b) `T` cofinite in `𝔸¹`: used to find `t_*` beyond `F(K)` — holds; the "including
infinity" clause of 0823 is *this* clause (see Attempted counterexample (d)). (c) Proper isotopy of the
family over a compact arc: used in steps 2 and 4 — this is exactly (MOV); it is NOT implied by "all values in
`T` are regular" (Attempted counterexample (a)). (d) `U` a threefold, so `D_t` is a surface and degrees pair
`H¹ × H_c³ → H_c⁴ → ℤ/N` — holds. (e) Finite groups in step 5 — holds. No Hodge-theoretic input is used.

**Corollary 1.1.** In the modular criterion the sum `Σ_i ⟨G_{S_i}(u_{i,n}), λ⟩` may omit every movable support.
A detector-visible component of `γ mod n` must sit on a non-movable support: an exceptional (singular or
critical-value) fibre, a divisor at infinity, or a cone. This is consistent with 0653 §5/§6 ("moving support
false"), which concerns the restriction of `γ` to complements, not the `λ`-row.

**Corollary 1.2 (no transport hypothesis on the class).** Step 3 transports `r` ourselves; (MOV) only needs to
transport the local system. This is slightly stronger than the 0823 sentence, which also assumes transport of
`r`. (If `r` itself is not transported, the row is still constant because we transport it.)

---

## Result 2 — Support groups of an exceptional fibre with isolated singularities (PROVED-PAPER)

**Hypotheses (EXC).** `F : U → Δ` (a disc) has `D₀ = F⁻¹(0)` with finitely many isolated singular points
`p₁,…,p_k`, no other critical points on `D₀`; balls `B_i ∋ p_i` with Milnor fibre `M_i = D_t ∩ B_i` (t ≠ 0
small) and link `L_i = D₀ ∩ ∂B_i`; `V` extends over `U` (so `V` is constant on each `B_i`). (EXC-inf) No
topology change outside the balls: `F : U ∖ ⨆ int B_i → Δ` is a C^∞ fibre bundle (this is the 0823 clause "no
additional topology change at infinity"; it is needed because `F` is not proper).

Notation: `D₀' := D₀ ∖ ⨆ int B_i` (surface with boundary `L = ⨆L_i`), `D_t' := D_t ∖ ⨆ int B_i ≅ D₀'` by
(EXC-inf), `D_t = D_t' ∪_L ⨆M_i`, `D₀ = D₀' ∪_L ⨆C(L_i)` (cones, Milnor's conical structure).

**Statement 2.1 (support groups).**
1. `H³_{D₀}(U, V/N) ≅ H¹(D₀', V/N)(−1)` and `H³_{D_t}(U, V/N) ≅ H¹(D_t, V/N)(−1)`.
2. `H¹(D_t, V/N) = ker(j^* : H¹(D_t', V/N) → H¹(L, V/N))`, and under `D_t' ≅ D₀'` this is a subgroup of
   `H¹(D₀', V/N)`. The quotient injects into `H¹(L, V/N) = ⊕ᵢ H¹(L_i, V/N)`:
   `0 → H³_{D_t}(U, V/N) → H³_{D₀}(U, V/N) → ⊕ᵢ H¹(L_i, V/N)`.
3. With `Q_i` the (symmetric) intersection form on `H₂(M_i) ≅ ℤ^{μᵢ}`: `H₁(L_i) ≅ coker Qᵢ`, and
   `H¹(L_i, ℤ/N) ≅ Hom(coker Qᵢ, ℤ/N) ≅ ker(Qᵢ ⊗ id : (ℤ/N)^{μᵢ} → (ℤ/N)^{μᵢ})`, so
   `H¹(L_i, V/N) ≅ ker(Qᵢ ⊗ id mod N) ⊗ V/N`.

So the classes on the singular fibre that do **not** come from the movable generic fibre are exactly the
"link classes", and they are a quotient of the Milnor radical `⊕ ker(Qᵢ ⊗ id mod N) ⊗ V/N`.

**Proof sketch.** (1) Purity: for the finite set `Σ = {p_i}` in the smooth real 6-manifold `U`,
`H^m_Σ(U, V/N) ≅ ⊕ H̃^{m−1}(S⁵) = 0` for `m ≤ 4`, so `H³_{D₀}(U) ≅ H³_{D₀^sm}(U ∖ Σ)` (LES of
`Σ ⊂ D₀^sm ⊂ U ∖ Σ`); then the Thom isomorphism for the smooth divisor `D₀^sm` with normal bundle trivialized
by `dF` gives `H³_{D₀^sm}(U∖Σ) ≅ H¹(D₀^sm)(−1)`. Finally `D₀^sm ≃ D₀'` (the cone pieces `C(L_i)° ≅ L_i × (0,1]`
retract onto the collar). Same for the smooth `D_t`. (2) Mayer–Vietoris of `D_t = D_t' ∪_L M`, `M = ⨆M_i`:
`H⁰(D_t') ⊕ H⁰(M) → H⁰(D_t) → H⁰(L) → H¹(D_t') ⊕ H¹(M) → H¹(D_t) → H¹(L)`. The first map is surjective
(global sections are determined by restrictions), so `H⁰(L)` maps to zero; `H¹(M) = 0` because a Milnor
fibre of an isolated surface singularity is 1-connected (standard input: Milnor's theorem, `M_i` is a
bouquet of `μᵢ` 2-spheres). Hence `H¹(D_t) ↪ H¹(D_t')` with image `ker j^*`. (3) From the LES of `(M_i, L_i)`
and Poincaré duality `H₂(M_i,L_i) ≅ H²(M_i) ≅ ℤ^{μᵢ}`, `H₃(M_i,L_i) = H₁(M_i,L_i) = 0`:
`0 → H₂(L_i) → ℤ^{μᵢ} →^{Qᵢ} ℤ^{μᵢ} → H₁(L_i) → 0`. Then the universal coefficient theorem and
`Hom(coker Qᵢ, ℤ/N) = ker(Qᵢᵀ ⊗ ℤ/N)` (standard inputs). ∎

**Hypotheses checked.** Isolated singularities and no other critical points — used in (1), (2); holds by
(EXC). `V` constant near `p_i` — used for the Milnor computations with coefficients; holds because `V`
extends over `U`. `M_i` simply connected — standard theorem, applies to isolated hypersurface surface
germs. (EXC-inf) — used to identify `D_t' ≅ D₀'`; without it the identification can fail (as in Result 1(a)).
Local system coefficients: all steps (purity, Thom, MV, PD, UCT) are natural for local systems constant on the
relevant pieces; checked.

**Remark (relation to the 0823 sequence).** The 0823 "Milnor collapse BM H₃(D_t) → H₃(D₀) → ⊕H₂(Mᵢ) → H₂(D_t)"
is not the right sequence for *support* classes: for the collapse map `c : D_t → D₀` (identity on `D₀'`,
`M_i → C(L_i)`) one computes `H₃(Cone c) = 0`, so `c_* : H₃^{BM}(D_t) → H₃^{BM}(D₀)` is surjective, and
`H³_{D₀}(U) ≠ H³_{D_t}(U)` is not visible in the BM homology of the fibres. The correct statement is 2.1(2),
where the extra classes of the singular support live on the smooth locus `D₀^sm ≃ D₀'` and are measured by
`H¹(L)`. The kernel the brief asks about ("contained in `ker(Qᵢ ⊗ id mod N)`") is the cokernel of
`H³_{D_t}(U) → H³_{D₀}(U)`, and 2.1 places it inside `⊕ ker(Qᵢ ⊗ id mod N) ⊗ V/N`. This is a precision,
not a contradiction: the 0823 conclusion is recovered in Result 3.

---

## Result 3 — The detector-visible part of an exceptional fibre is the Milnor radical (PROVED-PAPER)

**Statement 3.1 (compatibility).** Under (EXC), (EXC-inf) and (MOV) for the stratum `T = Δ ∖ {0}`, the
diagram
`H³_{D_t}(U, V/N) ↪ H³_{D₀}(U, V/N)`
`↓ G_t` `` `↓ G_0` `` `H³(U, V/N) = H³(U, V/N)`
commutes: a class `β ∈ ker j^* ⊂ H¹(D₀', V/N)` has the same Gysin image whether extended over the Milnor
fibres (`D_t`) or over the cones (`D₀`).

**Proof.** Outside the balls `F` is a submersion without critical points and `D₀' = D₀ ∖ ⨆B_i` is a common
compact-core piece of both fibres; `β` extends over the product family `F⁻¹([0,t]) ∖ ⨆B_i`, so the isotopy
argument of Result 1 (steps 2–5, with `λ` replaced by an arbitrary compactly supported test class on
`U ∖ ⨆B_i`) gives `G_0(β) = G_t(β)` in `H³(U ∖ ⨆B_i, V/N)`. The difference in `H³(U)` is therefore supported
in `⨆B_i`, and `H³_{B_i}(U, V/N) ≅ H³(B_i, ∂B_i; V/N) ≅ H₃(B_i) = 0` (excision, PD on the 6-ball, `V`
constant on `B_i`). ∎

**Statement 3.2 (factorization and killing).** Under the hypotheses of 3.1, for every compact detector `λ`
the row `β ↦ ⟨G_0(β), λ⟩` of the singular fibre vanishes on `H³_{D_t}(U, V/N)` (Results 1 + 3.1), hence
factors through `⊕ᵢ ker(Qᵢ ⊗ id mod N) ⊗ V/N`. Consequently:
* if `det Qᵢ` is coprime to `N` for every `i`, every row of `D₀` against every compact detector is zero;
* for rational-homology-sphere links, `e := lcmᵢ |det Qᵢ|` kills every row: `⟨G_0(eβ), λ⟩ = 0` for all `β`,
  independently of the number of singularities;
* for ADE singularities (`Qᵢ` = ± Cartan matrix, `det = ±1`) all rows vanish for every `N`.

**Hypotheses checked.** (EXC), (EXC-inf): as in Result 2. (MOV) for `T`: needed for Result 1 applied to
`D_t`; for a general `F` this is a genuine hypothesis (properness of the family at infinity), and it is the
hypothesis under which the brief states the mechanism. Compact projection formula `⟨G_D r, λ⟩ = ∫_D r ∪ i^*λ`:
0823 §7, used as stated. `H³_{B_i}(U) = 0`: uses only that `V` is constant on the ball. Nothing about the
target `α` is used: 3.2 is target-independent.

**Statement 3.3 (integral lifts up to a fixed factor).** Under (EXC), the Bockstein
`β_N : H¹(D₀', V/N) → H²(D₀', V)` of `0 → V →^N V → V/N → 0` has image in the `N`-torsion of `H²(D₀', V)`.
Hence, with `τ := exp Tor H²(D₀', V)` (a fixed integer, independent of `N`), every class of
`τ·H¹(D₀', V/N) ≅ τ·H³_{D₀}(U, V/N)` is the reduction of an integral class in `H³_{D₀}(U, V)`.

**Proof.** The exact sequence `H¹(D₀', V) →^N H¹(D₀', V) → H¹(D₀', V/N) →^{β_N} H²(D₀', V)[N] → 0` shows
`ker β_N = im(H¹(D₀', V) → H¹(D₀', V/N))`, and `H²(D₀', V)[N]` is killed by `τ`. ∎

**Hypotheses checked.** Only (EXC) (through `H³_{D₀}(U, V/N) ≅ H¹(D₀', V/N)(−1)`, Result 2) and the
coefficient sequence; checked.

**Precision (the strong form is FALSE).** "Every support class reduces from an integral class" is false in
general: for the quadric cone (`A₁`) `D₀' ≃ RP³`, `H¹(RP³, ℤ/N) ≅ ℤ/2` for even `N` and the Bockstein
`H¹(RP³, ℤ/2) → H²(RP³, ℤ) = ℤ/2` is an isomorphism. So `τ = 2` there, and the non-liftable class is killed
by `τ = 2 = |det Q| = e`. For the sextic cone `τ = 1` (Result 4). In both examples `τ` divides `e·(fixed)`;
whether `τ | e` holds for every rational-homology-sphere link is OPEN (not needed below).

---

## Result 4 — The weighted sextic cone: local type, Seifert form, and the Gysin map on the original web

**Setup (0653 §6 web).** Base `ℙ³_y`, `U = {G ≠ 0}`, `G = y₀⁶+y₁⁶+y₂⁶+y₃⁶`, web with elliptic fibres
`z² = u³ + G`, `j = 0`. The singular support is `D = {y₀⁶+y₁⁶+y₂⁶ = 0} ∩ U`, the projective cone over the
smooth Fermat sextic plane curve `E` (genus 10) with vertex `v = [0:0:0:1] ∈ U`. `F = G₃/y₃⁶` is regular on
`U' = U ∖ {y₃ = 0}`, `D = F⁻¹(0)`, the only critical point of `F` on `U'` is `v` (critical value 0), and
`F⁻¹(t) = S_t ∖ E` with `S_t = {G₃ = t y₃⁶}` a smooth sextic surface (a K3) for `t ≠ 0`. (EXC) holds;
(EXC-inf) holds because `{(S_t, E)}` is a smooth proper family over `𝔸¹ ∖ {0}` with `E = {y₃ = 0} ∩ S_t`
fixed; (MOV) holds for `T = 𝔸¹ ∖ {0}`.

**4.1 Local type (PROVED-PAPER, computation).** The germ `{y₀⁶+y₁⁶+y₂⁶ = 0}` at `0` is **not of A-type**.
A-type surface germs are `x²+y²+z^{k+1}`: rational double points, `p_g = 0`, `μ = k`, link a lens space.
The sextic cone is the cone over a curve of genus 10: a quasihomogeneous isolated hypersurface singularity with
* Milnor number `μ = dim ℂ[y]/(∂G) = 5³ = 125`; spectrum `α = (i+j+k−3)/6`, `0 ≤ i,j,k ≤ 4`, so
  `α = 0` and `α = 1` occur with multiplicity 10 each and `p_g = 10`;
* monodromy `T` semisimple of order 6 (quasihomogeneous), `dim ker(T − 1) = 20 = 2p_g`;
* link `L = {G₃ = 0} ∩ S⁵`, the circle bundle of Euler −6 over `E`; from the central extension
  `0 → ℤ → π₁(L) → π₁(E) → 1` with Euler class −6: `H₁(L) ≅ ℤ^{20} ⊕ ℤ/6`, `H₂(L) ≅ ℤ^{20}`;
* intersection form `Q` on `ℤ^{125}`: `rad Q = ker(T − 1)` has rank 20 (because `I = ±S(T−1)` with `S` the
  Seifert matrix invertible), `coker Q ≅ H₁(L) ≅ ℤ^{20} ⊕ ℤ/6`, so the nondegenerate quotient (rank 105) has
  `|det| = 6`;
* signature (Brieskorn's formula, `s = (i+j+k)/6`, `i,j,k ∈ [1,5]`; counts of `i+j+k = m` are
  1,3,6,10,15,18,19,18,15,10,6,3,1 for `m = 3..15`): `n₀ = #{s<1} = 10`, `n₁ = #{1<s<2} = 95`,
  `n₂ = #{2<s} = 20`, `σ = n₀ − n₁ + n₂ = −65`; on the nondegenerate quotient `(b⁺, b⁻) = (20, 85)`;
* Smith exponents of `Q`: twenty zeros, then invariant factors whose product is 6. The discriminant exponent
  is `e = 6`, but the radical has "infinite exponent": **the Smith exponents exceed the discriminant bound**,
  as the brief anticipated for a degenerate (non-ADE) singularity.

The Seifert form is determined by these data (quasihomogeneous: `S` is invertible, `T = ∓S⁻¹Sᵀ`, `I = ±(S+Sᵀ)`);
I did not write the 125 × 125 matrix; the invariants above (radical, coker, signature, spectrum) determine
`ker(Q ⊗ id mod N)` completely, which is all that Result 3 uses.

**4.2 The support group and the Gysin map on the original web (PROVED-PAPER modulo 0653 §6).**
By Results 2 and 3, `H³_D(U, Λ/n) ≅ H¹(D°, Λ/n)(−1)` with `D° = D ∖ {v} ≃ L`, and the Gysin sequence of
`S¹ → L → E` gives `0 → H¹(E, Λ/n) → H¹(D°, Λ/n) → (Λ/n)[6] → 0` — this is exactly the sequence in error 4
of the brief (the receipt's `H¹(D, Λ(1)) = H¹(E) ⊗ Λ₀(1)` was wrong: `D` is contractible; the group is the
one on the smooth locus, and it has an extra `(Λ/n)[6]`). Here `Λ` is constant on `D°` (the receipt's
trivialization `w/y₃ ∈ μ₆`, not disputed by the brief) and the monodromy of the web around the circle fibre is
`σ⁶ = 1` (the circle winds `G` six times; the elliptic monodromy `σ : (a,b) ↦ (ζ₃a, −b)` has order 6).
So for `n` coprime to 6: `H³_D(U, Λ/n) ≅ (Λ/n)^{20}`, size `n^{40}`; this is the Milnor radical
`ker(Q ⊗ id mod n) ⊗ Λ/n` in full. The Gysin map `H³_D(U, Λ/n) → H³(U, Λ/n)` is **nonzero**: by 0653 §6 the
six cones in the cover `S = {w⁶ = G}` have Gysin images in `H³(Bl_v S)` with Gram matrix `J − 6I`
(eigenvalue −6 on the five nontrivial Fourier characters), the μ₆-average of (nontrivial character on `S`) ⊗
(ζ⁻¹-eigenvector on `C`) is the nonzero minimal-weight (2,2) class γ, and it is supported on `D`. Hence
`γ mod n` lies in the Gysin image of the radical for every `n` with `γ mod n ≠ 0`. The `(Λ/n)[6]`-piece has
row killed by `e = 6` (Result 3.2); the radical piece carries the target.

**4.3 The charged row and its period (PROVED-PAPER modulo the integer c).** The charged class is the graph
class: the (1,1) class in `H¹(E) ⊗ H¹(C)` given by the map `E → C`, `[y₀:y₁:y₂] ↦ [y₀²:y₁²:y₂²]` onto the
Fermat cubic (0653 §6: "Hodge₁ E ↔ C tensor from graph and diagonal"; error 4 of the brief: only this graph
is algebraic, not all of `H¹(E) ⊗ H¹(C)`). Its row is `⟨v, λ⟩ = ⟨γ, λ⟩ = c · α²` with
`c = (fixed CK denominator) · deg(f₀) · (nonzero fixed factor from the Gram eigenvalue −6)`, a fixed nonzero
integer that I did not evaluate. **Period = |c·α²|, independent of n.** The row is genuine (a single support,
no cancellation) but of *bounded* period; it is the row of an actual algebraic cycle (the pushed graph
surface), so under silence it would be `c · q(Z) = 0`. On this web `α` is algebraic (0653 §6, DOT), so no
silent class is tested.

**Hypotheses checked.** Smoothness of `E` and of `S_t` (`t ≠ 0`): by direct derivative computation. Isolated
critical point: `∂F = 0` forces `y₀=y₁=y₂=0`, i.e. `v`. (EXC), (EXC-inf), (MOV): checked above. Milnor
fibre facts (`μ`, spectrum, signature formula, `H₁(M) = 0`): standard theorems for isolated hypersurface
surface germs, applied to the Brieskorn–Pham germ `x⁶+y⁶+z⁶` — the formulae are quoted, not re-derived.
Gysin image nonzero: quoted from 0653 §6, not recomputed. Constant `c`: OPEN (not evaluated).

---

## Result 5 — Verdict on the Milnor-radical mechanism: localization, not acquisition (REDUCED)

**Statement.** Results 2–3 compute, for an exceptional fibre with isolated singularities, the group
`⊕ ker(Qᵢ ⊗ id mod N) ⊗ V/N` through which every detector-visible row factors, and Result 3.3 says that up to
a fixed factor `τ` all support classes reduce from integral classes. Neither step uses the target class
`α`, the web, or the Hodge type of `γ`; the input is the local singularity type `(Qᵢ, V|_{Bᵢ})` only. Therefore:

* the mechanism *excludes* a class of supports (ADE and rational-homology-sphere exceptional fibres: rows
  killed by `e`, Result 3.2) — a genuine but target-independent narrowing, agreeing with the 0823 remark
  "for ADE all Gysin zero";
* it does **not** produce the integral lifts of the *target* class `γ mod n` from the geometry: the
  presentation of `γ mod n` as a Gysin sum on actual divisors (0653 §7, "the lift itself") is assumed, not
  derived. It restates that input as: *the λ-visible component of `γ mod n` on each singular support must be
  a class in the Milnor radical that is Bockstein-zero up to τ*;
* it cannot create unbounded period: by 3.3, `τ` times every support class reduces from an integral class
  `u ∈ H³_{D₀}(U, V)`, and the row of `u mod n` is the reduction of the fixed integral row
  `⟨G₀(u), λ⟩_ℤ`. So the set of rows of integrally lifted classes is `(dℤ)/(nℤ) ⊂ ℤ/n` for a fixed `d`
  (the gcd of the integral rows), and classes outside it (Bockstein-nonzero) are of order dividing `τ`.
  Unbounded divisibility `n | c·α²` therefore cannot be manufactured from a singular support; it can only
  come from the *global* statement that `γ mod n` admits such a presentation.

**Under silence** (compact projection formula + SRC02-4 §d, both quoted): the row of a type-(1,1) integral
lift is `c'·q(Z)` for an actual pushed cycle `Z` (algebraicity of integral (1,1) classes on the affine smooth
locus up to a fixed multiple: pr5-8297801150), hence 0; the row of a (2,0)+(0,2) lift is 0 by Hodge
orthogonality. So under silence every row on an isolated-singularity exceptional fibre that reduces from an
integral class vanishes. Combined with Result 1 this gives: **if** for unbounded `n` the modular criterion
holds with supports that are movable or isolated-singularity exceptional fibres, **then** `n | c·α²` for
unbounded `n`. The "if" is exactly input (2) of the receipt (§8), unchanged.

**Hypotheses checked.** Compact projection formula (0823 §7) and SRC02-4 §d: quoted as inputs; they concern
the pairing on compact `Y` and I did not re-derive them. Algebraicity of (1,1) classes on affine surfaces:
quoted (pr5-8297801150). The conclusion is conditional on the support-presentation input, which is why the
label is REDUCED, not PROVED-PAPER.

---

## Result 6 — DOT's non-coordinate support (REDUCED to DOT's computation, not redone)

**Where DOT's support sits.** On the weighted sextic web (n = 6) the function `y₂/y₃` is regular on
`{y₃ ≠ 0}` and its fibres are the hyperplanes `{y₂ = v·y₃}` of the pencil through the line `{y₂ = y₃ = 0}`;
a pencil of hyperplanes in ℙ³ is a proper family, so (MOV) holds on the cofinite stratum of generic `v`, and
Result 1 applies to the generic hyperplanes. DOT's support is the fibre `v⁶ = −1`, "where the branch lines
concur": the hyperplane itself is smooth, but the pair (hyperplane, boundary) is not isotopic to a generic
one there, so `v⁶ = −1` is an exceptional value. Hence (i) Result 1 does **not** eliminate DOT's support
(it is non-movable), and (ii) Results 2–3 do **not** apply to it: it has no singular point inside `U`; its
exceptional behaviour is at the boundary. This is the "infinity / non-movable geometry" case of the 0823
remark, and it is disjoint from the Milnor-radical case.

**Row and period.** DOT (pr5-8298026513) constructs a class on this hyperplane whose Gram self-pairing is
`−n = −6` (nontrivial Fourier eigenvalue of `J − nI`) and whose Gysin image is a nonzero primitive (2,2)
class returned by an actual graph correspondence. The pushed support is therefore an actual surface with
nonzero reading, and the row against the detector built from α is the reduction of a fixed integral row
`c·deg(f₀)·(pairing of α with DOT's class)`: **fixed period, not growing with n; zero under silence.** I did
not evaluate the integer (DOT's enumeration is cited, not recomputed, as instructed). Label REDUCED.

**Consequence for the brief's question (4).** The first attempt (Result 2–3) does not fail — it correctly
identifies the sextic cone as a charged radical support — but it covers neither DOT's hyperplane nor any
support whose exceptional nature is at infinity. On the weighted sextic web there are now two distinct
non-movable charged supports (coordinate cone: Result 4; exceptional hyperplane: DOT), both of bounded period
and both algebraic. Neither tests a silent class.

---

## Attempted counterexamples

**(a) Isotopy without properness.** `U = ℂ² ∖ {|x| ≤ 1, u = 0}`, `F = u`. Every value is regular, the
stratum is cofinite, yet the fibre over 0 is an annulus and the other fibres are discs: the family is not
locally trivial and Result 1 cannot be applied. Outcome: (MOV) is necessary. For algebraic `U ⊂ ℙ³` the
rôle of properness is played by the compactified-graph clause.

**(b) Artificial cancelling high-period rows (the 0823 construction).** Take two copies of the sextic cone
in `U` (the cone and a generic translate) and classes `r`, `−r` with equal Gysin images: the global class is
unchanged while each support carries the row `±⟨G(r), λ⟩`. Outcome: the Milnor-radical mechanism does
**not** exclude the pair — it lives in the radical `(Λ/n)^{20}`, which is exactly where the mechanism says
the target lives. What neutralizes it is the integral-lift input: on the sextic cone `τ = 1`, so `r` and `−r`
both reduce from integral classes and both rows are reductions of fixed integral rows — there is no
unbounded period in the λ-row. On the 0823 elliptic web the nonscalar class `r` has `κ_N(r) ≠ 0` (SRC02-2:
not a reduction of a type-(1,1) class); with arbitrary type allowed it reduces from a (2,0)+(0,2) class
(sketch: the Bockstein lands in `H²(B₀, L ⊗ Λ)`, torsion-free by Poincaré duality on the curve with
coinvariants `= Λ`), and by SRC02-4 §d plus the compact projection formula its λ-row is zero. So the
artificial rows are invisible to the detector; the mechanism neither creates nor excludes them.

**(c) Degenerate singularity: Smith exponents beyond the discriminant bound.** The sextic cone itself:
`Q` has radical of rank 20, `e = 6`, and `e` does not kill the radical. Outcome: the bound of Result 3.2
genuinely fails for degenerate singularities, as anticipated; the radical carries the real charge (the
graph class), of fixed period `c·α²`. No example of an unbounded-period charged row was found.

**(d) "Including infinity".** If ∞ were a good value of the isotopy, `D̄_t ≅ D̄_∞` with `D̄_∞ ⊂ B` would
force `D_t ≅ ∅`, impossible for nonempty `D_t`. CORRECTION (wording of 0823 §7): the clause must mean that
the isotopy is proper at infinity (valid for arbitrarily large `|t|` in the stratum), which is what (MOV)
says; ∞ is never a good value of a nonempty movable support.

**(e) "Every support class reduces integrally."** FALSE for the `A₁` cone (`τ = 2`); corrected in 3.3.

---

## What remains (exact inputs)

1. **Support presentation of `γ mod n`** (receipt §8, input 2): for unbounded `n`, a Gysin presentation over
   actual divisors whose classes reduce from integral classes. Unchanged by this report; Results 2–5 only
   localize where a counterexample to it could live (Milnor radical of non-rational exceptional fibres, or
   exceptional smooth fibres with singular boundary).
2. **Relation `τ | e`** for rational-homology-sphere links (OPEN; true for `A₁`, irrelevant for the cone).
3. **Constants**: `c` for the sextic cone (Result 4.3) and DOT's row integer (Result 6) — not evaluated.
4. **Non-isolated singularities** on an exceptional fibre, and exceptional smooth fibres with singular
   boundary intersection (DOT type): no analogue of Results 2–3 computed here — OPEN.
5. **Re-derivations not done** (quoted as inputs): 0653 §6 Gysin nonvanishing on the cone; compact
   projection formula and SRC02-4 §d; algebraicity of integral (1,1) classes on affine surfaces.

---

## Handoff

* File: `research/glm/session-039/C4-charged-support.md` (this file). No other file written, no Lean, no git.
* Labels: Result 1 PROVED-PAPER; Results 2, 3.1, 3.2 PROVED-PAPER (target-independent); 3.3 PROVED-PAPER in
  the weakened form (fixed factor `τ`), strong form FALSE; Result 4.1 PROVED-PAPER (quoted Milnor
  formulae), 4.2–4.3 PROVED-PAPER modulo 0653 §6 and the unevaluated `c`; Result 5 REDUCED; Result 6 REDUCED.
* FOR THE INTEGRATOR TO RE-CHECK, in order of fragility: (i) Result 1 step 4 (proper homotopy invariance of
  `H_c^*` for the family `j_s`); (ii) Result 3.1 (isotopy of the Gysin classes outside the balls, then
  `H³_{B}(U) = 0`); (iii) Result 2.1(2) (the Mayer–Vietoris injectivity `H¹(D_t) ↪ H¹(D_t')`, which uses
  surjectivity of `H⁰(D_t') ⊕ H⁰(M) → H⁰(D_t)`); (iv) the claim that `Λ` is constant on `D°` with trivial
  monodromy around the circle fibre (`σ⁶ = 1`); (v) the Brieskorn signature count `σ = −65`.
* Corrections to earlier documents: receipt §6.3 (`H¹(D, Λ(1))`) is wrong as the brief states; the correct
  group is `H¹(D°, Λ/n) ≅ H¹(E, Λ/n) ⊕ (Λ/n)[6]` (Result 4.2). The 0823 "Milnor collapse" sequence is not
  the sequence of support classes; the support-theoretic version is Result 2.1(2).
* No claim about a silent class is made. The weight-two-lift input of 0653 §7 remains the Hodge-strength gap.
