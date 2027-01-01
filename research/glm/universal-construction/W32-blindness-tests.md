# W32 (D.32) — Strongest construction versus DOT's blindness examples (GLM worker 32, 2027-01-01)

Pins: repo `glm53/universal-gst-word` (read-only; W11 at HEAD 3be37040, W14/W16/W25 at 58c25b32 as they state);
DOT `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md` (cited `:line`). CHECK, not a proof:
`python3 -I /tmp/w32_check/check_w32.py` (exact integers/rationals; lattice, enumeration, §7 algebra).
Labels: OWNER / GLM-PROVED / GLM-PROPOSED / GLM-INFERENCE / OPEN. No Lean was run, no file but this one written.
Read: BRIEF, W11 §4, W14 §6/§8, W16 §4.2, W25 §5, session-037 W30 (D.30 REDUCED: a decision procedure on
SUPPLIED hypersurface data, no construction on arbitrary `X`, W30:60-72).

## 0. Verdict

1. The strongest construction (owner-native forced rank-jump bank, W11 §4) is CORRECT as a rank-jump construction and
   is NOT an acquisition theorem on arbitrary `X`. On DOT's family its bank is a complete-cut bank of bounded degree
   with `Σ_i v_i = 0` (balanced), so it sees exactly what the complete-cut components of that degree see, and DOT's
   degree obstruction bounds that from below by the actual arithmetic mark (`ℓ`), not by any fixed data (§3).
2. (a) On `S_ℓ` at `p = 1` the centre has `c = 0`: W11's `J_m` needs `1 ≤ c` (W11:46 `hc : 1 ≤ c`), so the forced
   construction DEGENERATES to the one-row complete cut `D = (s) ∈ |d H_s|`. Every component of every divisor of
   `H_s`-degree `< 6√ℓ` is blind: `q_s = 0` on all of them (§1, CHECK 2). Sharp numbers: first visible effective
   class has `H_s`-degree `15, 21, 30` for `ℓ = 5, 11, 23` (`= 3⌈2√ℓ⌉`); DOT's `D_a` has degree `18, 24, 30`
   (`a = 3, 4, 5`), `D_a² = 8, 10, 4`, `q_s(D_a) = 1` — re-checked. DOT's `D_a` is NOT a cut by a power of `H_s`.
3. Inside a cut `(s) ∈ |dH_s|` a visible component needs `18d ≥ 12√ℓ` (two visible components, opposite reads), which
   is TWICE DOT's cutoff `18d ≥ 6√ℓ` (DOT:62). So all cuts with `d < 2√ℓ/3` are blind (`d = 1` for `ℓ = 5`,
   `d ≤ 2` for `ℓ = 11`, `d ≤ 3` for `ℓ = 23`); the first cuts with a visible component have `d = 2, 3, 4`, and
   they are special reducible sections, never the generic one (§1.3). On `X_ℓ` (`p ≥ 2`) the same balance doubles
   DOT's bound to `9(2p)! d^p < 12 p! √ℓ` (GLM-INFERENCE on DOT:60-62).
4. (b) DOT §7's robust-approximation counterexample blinds the SPECTRAL route (irreducible monodromy forced by an
   Eisenstein characteristic polynomial, zero all-sheet trace). It has no `ℓ` and no degree bound. The forced jump
   does not approximate projectors, so it is NOT APPLICABLE there; on its projective model `P¹×P¹` at `p = 1` the
   forced cut has a visible pair at `d = 1` for the special section `x₀y₀` and a single blind component generically (§2).
5. (c) Proof (§3): for `D = (s)` on `S_ℓ`, `Σ_i v_i = q_s(D) = d·q_s(H_s) = 0` because `α_s·H_s = 0`; W14's single
   exponent reads `base − m^d Σ v_i = base` for every `m` (W14:290-292 `diagonal_genuine_iff`, W16 §4.2); with
   independent weights the read moves iff some `v_i ≠ 0` (W14:82-84 `genuine_iff`), i.e. iff a visible component
   exists — forbidden below degree `6√ℓ` per component (DOT:58) and `12√ℓ` per balanced cut (§1.3).
6. (d) Catalogue and table in §4. (e) The exact remaining statement is MARK-DEPENDENT (§5): rows whose degrees are
   not bounded by Hilbert polynomial / Hodge rank / comass (DOT:62), or line bundles built from the integral mark
   (DOT:64), produced owner-natively. Neither exists today: OPEN.

## 1. (a) DOT's example 1 at `p = 1`: the computation

### 1.1 The lattice (DOT:58; GLM-INFERENCE, CHECK 1)
`S_ℓ = E × E_ℓ`, `φ : E → E_ℓ` of degree `ℓ`, `B₁ = E × {pt}` (horizontal), `B₂ = {pt} × E_ℓ` (vertical), `Γ` = graph
of `φ`. `End(E) = End(E_ℓ) = ℤ` (τ transcendental, no CM), so `NS(S_ℓ) = ℤB₁ ⊕ ℤB₂ ⊕ ℤφ̂` and, since the dual graph
is `Γ_φ̂ = (ℓ−1)B₁ + (1−ℓ)B₂ + Γ` (CHECK 1: `Γ·Γ_φ̂ = (ℓ−1)²`), `(B₁, B₂, Γ)` is a ℤ-basis. Gram matrix and reads:
```
        B1   B2   Γ                α_s = Γ − B1 − ℓB2 = (−1, −ℓ, 1)      q_s(x) := (x·α_s)/(α_s²)
  B1  [  0    1    ℓ ]             α_s·B1 = α_s·B2 = 0,  α_s² = −2ℓ     q_s(a,b,g) = g  (Γ-coefficient)
  B2  [  1    0    1 ]             H_s = 3(B1+B2),  H_s² = 18           q_s(H_s) = 0,  q_s(Γ) = 1
  Γ   [  ℓ    1    0 ]             det = 2ℓ
```
For `x = (a, b, g)`: `d_f := x·B₂ = a + g` and `d_g := x·B₁ = b + ℓg` are the projection degrees of any effective
curve in the class (fibre degrees when `g = 0`), `deg_Hs x = 3(d_f + d_g)`, and the self-intersection is
`(a,b,g)² = 2(d_f d_g − ℓ g²)` (CHECK 1: all `(a,b,g)` with `|a|,|b|,|g| ≤ 6`, six primes).

### 1.2 Blindness below `6√ℓ` (DOT:58; GLM-INFERENCE)
**Lemma T2.** An effective curve `W` on `S_ℓ` with `g := q_s(W) ≠ 0` satisfies `ℓ g² ≤ d_f(W) d_g(W)`.
*Proof (DOT's trace argument, restated).* `W` is not a fibre, so both projections `f, g̃` of its normalisation are
finite of degrees `d_f, d_g ≥ 1`. For `x ∈ E` the sum `u(x) := Σ_{y ∈ f⁻¹(x)} g̃(y)` (group law of `E_ℓ`) is a
holomorphic map `E → E_ℓ`, a homomorphism after translation, hence `u = cφ` with `c ∈ ℤ`, and `c = g` (the mixed
`H¹⊗H¹` pairing of `[W]` is `g` times that of `Γ`: CHECK 1 `q_s = g`, and the Künneth-orthogonal classes `B₁, B₂`
contribute `0`). With unit-area invariant forms, `|∫_W f*ω ∧ g̃*ω̄'| = |c|√ℓ` while Cauchy–Schwarz and the projection
formula give `≤ √(d_f d_g)`. ∎ (Interpretation: by §1.1 the inequality IS `W² ≥ 0`, nefness of an effective divisor
on the abelian surface; DOT:58 "ℓ ≤ d_f d_g, deg_Hs W = 3(d_f+d_g) ≥ 6√ℓ".)

**Enumeration (CHECK 2, box `|a|,|b|,|g| ≤ 40`).** A class passes the effectivity tests when `d_f, d_g ≥ 0`, a class
with `d_f = 0` (resp. `d_g = 0`) is a sum of `B₂`- (resp. `B₁`-) fibres, and `ℓg² ≤ d_f d_g` (T2). Every class of
`H_s`-degree `< 6√ℓ` that passes has `g = 0`; every class with `g ≠ 0` that passes the fibre tests fails T2 (90, 93, 78 such classes for `ℓ = 5, 11, 23`). Hence
the components of ANY divisor of `H_s`-degree `< 6√ℓ` are exactly sums of fibres `aB₁ + bB₂` (`a, b ≥ 0`,
`3(a+b) < 6√ℓ`), and `q_s` reads `0` on each of them and on their sum.

| `ℓ` | `6√ℓ` | fibre classes `a+b ≤` (count) | first visible class `(d_f−1, d_g−ℓ, 1)`, `(d_f,d_g)` | degree `3⌈2√ℓ⌉` | `W²` | DOT `a=⌊√ℓ⌋+1`, `D_a=(a−1,a−ℓ,1)` | `D_a²`, deg, `q_s(D_a)` |
|---|---|---|---|---|---|---|---|
| 5 | 13.42 | 4 (15) | `(1,−2,1)`, `(2,3)` | 15 | 2 | 3, `(2,−2,1)` | 8, 18, 1 |
| 11 | 19.90 | 6 (28) | `(2,−7,1)`, `(3,4)` | 21 | 2 | 4, `(3,−7,1)` | 10, 24, 1 |
| 23 | 28.77 | 9 (55) | `(4,−18,1)`, `(5,5)` | 30 | 4 | 5, `(4,−18,1)` | 4, 30, 1 |
Effectivity of the two columns: `W² = 2(d_f d_g − ℓ) > 0` or `W² ≥ 0` with `D² = 2(a²−ℓ) > 0`; `K_S = 0`,
`χ(O(W)) = W²/2 > 0`, `h⁰(−W) = 0` (negative `H_s`-degree) give `h⁰(W) > 0` (RR + duality, authenticates). Then
`1 = q_s(D_a) = Σ q_s(W_i)` over the primes of `D_a`, so some prime of degree `≤ 6a` is visible (DOT:64) — checked.
`3⌈2√ℓ⌉` is the least multiple of `3` above `6√ℓ` and `3(⌈2√ℓ⌉−1) < 6√ℓ` (CHECK 2), so no visible class is smaller.
Note: `D_a` lies in `|a(B₁+B₂) + α_s|`, NOT in any `|dH_s|` (`g = 1 ≠ 0`); it is a mark-built divisor, §5.

### 1.3 Cuts by one row: the balanced bank (GLM-INFERENCE, CHECK 5)
`D = (s) ∈ |dH_s|` reduced, primes `W_i`: `Σ_i [W_i] = (3d, 3d, 0)`, so `Σ g_i = 0` and the degree budget is
`Σ(d_f + d_g) = 6d`. A visible `W_i` (T2) costs `d_f + d_g ≥ ⌈2√ℓ⌉ =: s`; a second one with opposite `g` costs the
same. Hence `6d ≥ 2s`, i.e. `18d ≥ 12√ℓ`, is NECESSARY for any visible component of any cut (DOT:62 gives `18d ≥ 6√ℓ`
per component; balance doubles it). It is sufficient: for `3d ≥ s` the classes `W₁ = (f₁−1, g₁−ℓ, 1)` and
`W₂ = (f₂+1, g₂+ℓ, −1)` with `(f₁,g₁) = (⌊s/2⌋, ⌈s/2⌉)`, `(f₂,g₂) = (⌈s/2⌋, ⌊s/2⌋)` are effective (`W_i² ≥ 0`), sum to
`(s, s, 0)`, and `(3d−s)(B₁+B₂)` is effective. CHECK 5 (box `≤ 40`): a visible pair inside `(3d,3d,0)` exists in the
lattice iff `6d ≥ 2s`, for `d ≤ 6` and all three primes.

| `ℓ` | `s=⌈2√ℓ⌉` | cut `d` with a visible component | example (`ℓ=5, d=2`) | DOT cutoff `d<√ℓ/3` | balanced cutoff `d<2√ℓ/3` |
|---|---|---|---|---|---|
| 5 | 5 | `d ≥ 2` | `(1,−2,1)+(3,8,−1)+2B₁ = 2H_s`, reads `1, −1, 0` | `d < 0.75` (vacuous) | `d < 1.49` (`d=1` blind) |
| 11 | 7 | `d ≥ 3` | `(2,−7,1)+(5,14,−1)+2B₁+2B₂ = 3H_s` | `d < 1.11` | `d < 2.21` (`d ≤ 2` blind) |
| 23 | 10 | `d ≥ 4` | `(4,−18,1)+(6,28,−1)+2B₁+2B₂ = 4H_s` | `d < 1.60` | `d < 3.20` (`d ≤ 3` blind) |
Such a `D` has class `dH_s`, so `O(D − dH_s) ∈ Pic⁰(S_ℓ)`, and a translate of `D` IS a section cut `(s)` (theorem
of the square, authenticates). But the translate is a REDUCIBLE divisor: a special point of `|dH_s|`. Cleanest instance: `Γ + Γ_{−φ̂}` (graph of
`φ` plus graph of `−φ̂`, class `(ℓ+1, ℓ+1, −1)`) has class `(ℓ+1)(B₁+B₂) = ((ℓ+1)/3)·H_s` whenever `ℓ ≡ 2 (mod 3)`,
with reads `+1, −1` (CHECK 8): `d = (ℓ+1)/3 = 2, 4, 8` for `ℓ = 5, 11, 23`, and CHECK 5 returns exactly this pair at
`d = 2` (`ℓ = 5`) and `d = 4` (`ℓ = 11`). The generic
section of the very ample `dH_s` is a smooth connected curve (Bertini; Enriques–Severi–Zariski), one component of
class `(3d,3d,0)`, read `0`. So for every `d` the forced bank of a generic row is blind; a visible forced bank exists
only for rows in a proper closed subset, and finding it uses the Hodge data (W08 T1).

### 1.4 `X_ℓ`, `p ≥ 2` (DOT:60-62; CHECK 6)
`X_ℓ = S_ℓ × (P¹)^{2p−2}`, `H = H_s + Σh_i`, `H^{2p} = 9(2p)!`, `β = α_s∏(h_{2j−1}−h_{2j})` primitive, `q` kills
every `H`-factor. DOT: a visible `p`-prime `Z` has `deg_H Z ≥ 6p!√ℓ`, hence `9(2p)!d^p < 6p!√ℓ` blinds every
degree-`d` cut (DOT:62). The forced cut `(G, H')` (`c` rows of degree `d` and `p−c` rows, W11 §4.4 step 4) has class
`d^p H^{2p}` with `q(d^pH^{2p}) = 0`, so again `Σ v_i = 0` and visible primes come in pairs: `9(2p)!d^p < 12p!√ℓ`
blinds it (GLM-INFERENCE). Numbers: `p=2`: `216 d² < 24√ℓ` (bites only for `ℓ > 81d⁴`); `p=3`: `6480 d³ < 36√ℓ`.

## 2. (b) DOT §7: the robust Hodge approximation counterexample (DOT:120-130)

**Restatement (DOT:120-128).** (i) Forced-two core gate: on smooth affine `U` with regular `A ∈ Mₙ(O_U)` of
generically simple spectrum, root ordering `W → V` over the discriminant-free `V` with monodromy `G`, a cluster `I`
of eigenlines has `Tr_{Y→V} ch_p(E_I) = Σ_{J∈G·I} Σ_{i∈J} ch_p(L_i)`; for transitive `G` every label occurs `|G·I|r/n`
times, so the trace is `0` for `p > 0`; a further root refinement rescales and never isolates a sheet (DOT:122-124).
(ii) Counterexample: `X = P¹×P¹`, `U = X \ Δ`, `P = [[x₀y₁, −x₀y₀],[x₁y₁, −x₁y₀]]/(x₀y₁−x₁y₀)` is regular on `U`,
`P² = P`, `tr P = 1` (CHECK 7: `P = uvᵀ/vᵀu`, `u = (x₀,x₁)ᵀ`, `v = (y₁,−y₀)ᵀ`), image the tautological line
`O(−1,0)` with `c₁ ≠ 0` on the compact core `K ≅ S²` (`U ≅ T*P¹`, zero section), primitive `α = h₁−h₂`,
`⟨c₁, α⟩ = 1`. With `f = P₁₁`, `c = 2`, `t = f − c`, `A₀ = [[0,t],[1,0]]` and
`s_m = (f/c)^m(1 − m(f−c)/c)` the matrices `A_m = P + s_m(A₀ − P)` converge to `P` on `K` (`s_m ≡ 1 mod t²`, namely `s_m = 1 + (binom(m,2) − m²)t²/c² + O(t³)`, CHECK 7, `|s_m| ≤ 2^{-m}(1+3m/2)` for `|f| ≤ 1`), yet `char(A_m) ≡ T² − t mod t²` is
Eisenstein at the prime divisor `t`, so the monodromy around `t` is irreducible, the cluster near `1` is not
`G`-invariant on `V`, and its all-sheet trace vanishes for `p > 0` although the source `O(−1,0)` exists. The direct
perturbation `P + ε·diag(1,−1)` has discriminant `Δ_ε = [(1+2ε)² − (1−2ε)²zw]/(1−zw)` with a simple zero (CHECK 7),
not a square, so the eigenlines live only on a double cover ramified along a divisor and the root trace cancels.
Conclusion (DOT:128): local approximation fidelity does not ensure a global spectral factor source; (DOT:130) the
conditional acquisition needs the cluster preserved by monodromy on `V ⊃ K`.

**Forced jump against it.** The forced jump builds no projector, takes no trace over sheets and works on a projective
`X`; the monodromy obstruction never enters. There is no `ℓ`, so DOT's degree bound (`6√ℓ`, `6p!√ℓ`) does not apply;
the question "visible below DOT's bound" has no content here. On the projective model at `p = 1` with
`q(x) = ⟨x, α⟩/α²`, `α² = −2`: `q(a h₁ + b h₂) = (a−b)/2`, `q(H) = 0` for `H = h₁+h₂` (CHECK 7). Forced cut at
`d = 1`: generic `s` gives a smooth irreducible `(1,1)`-curve, one blind component; `s = x₀y₀` gives `D = F₁ + F₂`
with reads `q(F₁) = 1/2`, `q(F₂) = −1/2`: a visible, balanced pair (Σ `= 0`). Verdict: PASSES, trivially and without
acquisition content — `α = h₁ − h₂` is itself a divisor class on `P¹×P¹` and the visible components are ruling fibres
`h₁ = (H+α)/2`. The example blinds the spectral route only.

## 3. (c) Verdict on the strongest construction (proof)

Setting: `X` smooth projective, `H` ample, `α` rational `(p,p)` with `α·H = 0`, detector `q`, `q α ≠ 0`, that kills
the ambient class (`q(H^p) = 0`; e.g. `q = ⟨·,α⟩/α²`), forced bank `𝔅 = {W_i}` = components of the `p`-row cut
`(G, H')` of W11 §4 (at `p = 1` the one-row cut `(s)`), `v_i := q(cl [W_i])`, multiplicities `e_i`.

* **T1 (balance; GLM-INFERENCE from W03 §2 Claim 1, W11 §4.4 step 4, W14 §6).** `Σ_i e_i [W_i] = (∏ deg G_i)(∏ deg H'_j) H^{2p}`
  in `A^p(X)_ℚ` (the cut is a complete intersection of `H`-multiples), so `Σ_i e_i v_i = q(cl D) = c·q(H^p) = 0`.
  On `S_ℓ`: `Σ_i g_i = 0`, the `Γ`-coefficients of the components of `(s) ∈ |dH_s|` sum to zero (§1.3).
* **T3 (weights; W14:82-84, :290-292; W16 §4.2 CHECK 5).** Single exponent (W11 `jumpRows`, one `m` for all rows
  and components): read `= base − (−1)^{p−1}`-free `m^{p−c} Σ_i v_i = base` for every `m` whenever `Σ v_i = 0`.
  Independent weights: `read(m) − base = −Σ_i v_i m_i^{p−c}`, nonzero for some `m ∈ ℕ^𝔅` iff some `v_i ≠ 0`
  (`genuine_iff`); the fixed `N+1` schedule `1, 2₀, …, 2_{N−1}` returns `v ≡ 0 ∧ b = 0` as a theorem when all reads
  vanish (W16 S5). Neither creates a nonzero `v_i`.
* **T4 (degree; DOT:58, :62, §1.2-1.3).** A visible component costs `deg_H ≥ 6√ℓ` (`p=1`) resp. `6p!√ℓ` (`p≥2`);
  balance makes the cut pay twice. Below that EVERY forced bank of every row is blind, for every weight pattern.
* **T5 (push; W16 §0.8, Proposition D).** `q(cl Z_J) = b + (−1)^{p−1} Σ_W κ_W v_W` with `κ_W > 0` independent of `q`;
  `∃m, q(cl Z_{J(m)}) ≠ 0 ⟺ b ≠ 0 ∨ ∃W ∈ 𝔅, v_W ≠ 0`. The push is a carrier of an existing atom hit, never a source.

**Conclusion (exact).** The forced-jump construction is correct (W11 F1–F4: `V(J_m) = C`, conormal rank `c−1`
exactly on the prescribed cut, GLM-INFERENCE/PROPOSED) and it is NOT an acquisition theorem on arbitrary `X`: it
produces a bank whose visibility is EXACTLY the visibility of complete-cut components of the cut's bounded degree,
summing to zero under every detector that kills the ambient class; its single exponent is blind on such banks, and
with independent weights it sees iff a component is already visible. `ForcedJumpAcquisition` (W11:61-64) is OPEN and,
with rows of `H`-degree bounded by a function of the fixed data, FALSE on `(S_ℓ, X_ℓ)`: for `ℓ > (9/4)d²` (`p=1`,
balance; DOT's own `ℓ > 9d²`) no degree-`≤ d` forced bank is visible for `q_s`, although Hilbert polynomial, Hodge rank,
detector comass are independent of `ℓ` (DOT:62).

## 4. (d) Catalogue of DOT's blindness examples and the pass/fail table

E1 `S_ℓ` (DOT:58-59: trace inequality, `6√ℓ`). E2 `X_ℓ` (DOT:60-62: `6p!√ℓ`, "EVERY first degree-d cut component
blind regardless later symbolic/cardinal navigation", fixed Hilbert data, unbounded first source). E3 polyroot
exceptional-geometry firewall (DOT:98-110: full-symmetric / `(p+1)`-transitive products blind, only the orbital
contrast `Av_H − Av_full` can signal and needs a nonambient intermediate `Z`, :104-106; no source from adjoining roots
:104; deck group of a finite map from `Bir(X)=1` is trivial :108). E4 horizontal-to-edge barrier (DOT:84-96: universal
incidence barrier :86, Leray split with zero edge :90, universal proper-degeneration barrier :96, SNC non-factorial
total space needed :80). E5 N-cohomology gluing trap (DOT:112-118: `δc = −a∪b` has no correction :116, corrected
bundles have the same blind graded pieces :116, formal-vs-global `V ⊂ A³` :118). E6 spectral forced-two gate and
robust-approximation counterexample (DOT:120-128).

| construction \ example | E1 `S_ℓ` | E2 `X_ℓ` | E3 polyroot §6 | E4 horizontal §5 | E5 N-cohom §7 | E6 spectral §7 |
|---|---|---|---|---|---|---|
| forced jump (W11 §4) | FAILS: balanced, blind `d<2√ℓ/3` (§1.3) | FAILS: DOT:62 every cut component blind | N/A: on `X`, not on root covers; a jump on `W` meets :104 | FAILS: edge needs a visible prime :90; generic row irreducible (W03 Cl.1) | N/A: no filtered gluing | N/A: no approximation; `P¹×P¹` visible pair at `d=1` (§2) |
| symbolic navigation (W14, DOT:32-36) | FAILS: DOT:62; single exponent reads `base` (W14:290) | FAILS: DOT:62 | FAILS: refinement scales, `q` unchanged :104 | FAILS: amplifies existing visibility only (W03 Cl.2) | N/A | N/A |
| conductor letter (W25 §5.5) | FAILS: licence of `g_D⊗cl c` OPEN (E); `α_s` algebraic so the detector's conductor is blind on the pivot (W25:182-183) | FAILS: same | N/A | FAILS: needs a visible output class `C` | N/A | N/A |
| moving conductor (W25 §2-4) | FAILS: one conductor, constant letter (W25:75-88) | FAILS: incidence obstruction Lemma 3 (W25:123-135) | N/A | FAILS: pencils have base locus (W25:90-94); integral fibres blind :96 | N/A | N/A |
| nonsplit incidence (W29) | FAILS: no `q`-visible prime (W29:5-7) | FAILS: "no guarantee on a general X" (W29:8) | FAILS (conditional): only `Av_H−Av_full` signals, needs nonambient `Z` :104-106 | N/A | N/A | FAILS: Eisenstein monodromy, zero trace :122-128 |
| double cover (W27 §3, W28, W29 §3.3) | FAILS: bank on a CONSTRUCTED cover, prescribed `X` OPEN (W27:120-124, :172) | FAILS: same | FAILS: `Bir(X)=1` no deck group :108; equal sheet classes cancel (W29:16) | N/A | N/A | FAILS: `Δ_ε` simple zero, sheets only on a ramified cover, trace cancels :128 |

No construction in the campaign passes E1/E2 as a universal acquisition; the two that pass anywhere (forced jump and
symbolic navigation on a bank with a visible component) presuppose the hit they are meant to produce (W16 §4.1).

## 5. (e) The exact remaining statement (OPEN)

For every `V` smooth projective complex, every `Hd : HodgeBigradedBettiData V`, `p ≥ 1`, and every detector
`q` with `∃ α ∈ rationalHodgeSubspace (Hd.hodgeBigrading p), q α.val ≠ 0`: produce an actual `Z : codimensionCycles V.X p`
with `q (Hd.cycleClass p Z) ≠ 0` by a choosing function of `(V, Hd, p)` whose type carries no detector argument (W08
T1), and which moreover satisfies one of the two exits that the examples leave open:
* (mark) the rows are sections of line bundles whose classes are explicit combinations of `H` and the INTEGRAL MARK
  `α` (DOT:64: `D_a = a(B₁+B₂)+α_s`, `a = ⌊√ℓ⌋+1`, visible prime of `H`-degree `≤ 6a`; lower bound `3⌈2√ℓ⌉`,
  §1.2), realized owner-natively — at `p = 1` this is a Lefschetz `(1,1)` operation on `X` that the owner Lean does
  not have (the classical theorem may only authenticate, BRIEF rule 2);
* (degree) the row degrees are bounded by a function of the mark, not of the fixed data: on `(S_ℓ, X_ℓ)` any
  `H`-power cut needs `18d ≥ 12√ℓ` (resp. `9(2p)!d^p ≥ 12p!√ℓ`) for a visible component, and `√ℓ = |α_s²|^{1/2}/√2`
  (resp. `|β²|^{1/2}/2^{p/2}`): the bound must grow like `|α²|^{1/2}`, while Hilbert polynomial, Hodge ranks and
  comass stay fixed (DOT:62-64). DOT's conditional cutoffs (:64, Hodge-locus theorem) are excluded by BRIEF rule 2.
Until one of the two exists, the January target `ChartHodgeStatement V H p` (BRIEF: GLM-PROPOSED equivalence) is
unproved on arbitrary `V`; the forced-jump bank is its carrier once an atom is supplied (W16 Proposition D).

## 6. Paid / assumed / open, counter-model, candidate Lean

* PAID (OWNER): `proper_family` (GSTNativeProperFamily.lean:40-48), `mixedBank`, `mixed_antichain`
  (GSTNativeActualMixedBranchBank.lean:21-62), `cut_generic_grade` (GSTNativeProperCutStep.lean:50-64),
  `native_bank_hit_atom` (GSTNativeBankSearch.lean:42-58) — as quoted in W11 §5, W16 §6.
* PAID (DOT, paper): :58-64 (lattice, trace inequality, sharpness), :62 (degree obstruction), :86-:96, :100-:130.
* GLM-INFERENCE (here): T1–T5, §1.1 basis and identity, §1.2 enumeration, §1.3 balance (factor 2), §1.4, §2 restatement.
  GLM-PROPOSED: the Lean below. ASSUMED (authenticates only): RR on a surface with `K = 0`; theorem of the square;
  Bertini/Enriques–Severi–Zariski; projection formula; `NS(E×E') ≅ ℤ²⊕Hom`.
* OPEN: `ForcedJumpAcquisition` (W11:61-64) and its mark-dependent form (§5); an owner-native `(1,1)` operation.
* Counter-model (smallest): `(S₅, H_s, p = 1, q_s)`, `d = 1`: every `(s) ∈ |H_s|` has all components blind
  (`6 < 2·5`), while `Hilbert polynomial 9t²`, Hodge rank, comass are the same as for `ℓ = 5·10^{12}`, where the first
  visible cut has `d ≥ ⌈2√ℓ/3⌉`. Failed identity: "a forced bank of degree bounded by the fixed data is `q`-visible".

```lean
/-- T1/T3 (abstract; W14 `pushRead`, W16 S5 instances). A bank whose reads sum to zero is read as `base` by every
    single-exponent pattern and is seen by independent weights iff some component is visible. -/
theorem W32_balanced_bank {N : ℕ} (d : ℕ) (hd : 0 < d) (base : ℚ) (v : Fin N → ℚ) (hbal : ∑ i, v i = 0) (m : ℕ) :
    base - ∑ i, v i * (m : ℚ) ^ d = base
theorem W32_independent_iff {N : ℕ} (d : ℕ) (hd : 0 < d) (base : ℚ) (v : Fin N → ℚ) :
    (∃ m : Fin N → ℕ, base - ∑ i, v i * (m i : ℚ) ^ d ≠ base) ↔ ∃ i, v i ≠ 0
/-- T2 lattice identity on NS(S_ℓ) ⊗ ℚ in the basis (B1,B2,Γ). -/
theorem W32_s_lattice (l a b g : ℤ) :
    (a * 1 * b + b * 1 * a + l * (a * g + g * a) + (b * g + g * b) : ℤ) = 2 * ((a + g) * (b + l * g) - l * g * g)
/-- OPEN (never an axiom): mark-dependent acquisition on arbitrary V; the forced bank is a carrier of it. -/
def MarkDependentAcquisition (V : SmoothProjectiveComplexScheme) (Hd : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ q : RationalSingularCohomology Hd.analytification (2 * p) →ₗ[ℚ] ℚ, ∀ α : ClassicalHodgeFiber V Hd p,
    q α.val ≠ 0 → ∃ Z : codimensionCycles V.X p, q (Hd.cycleClass p Z) ≠ 0
```
Integrator notes: `W32_balanced_bank` by `Finset.sum_congr` and `hbal` (`Finset.sum_mul`); `W32_independent_iff`
is W14 `genuine_iff` with `Function.update`; `W32_s_lattice` by `ring`. `MarkDependentAcquisition` is W30's
surviving statement (session-037 W30:124-127) with the two exits of §5 as proof obligations, not hypotheses.
