# GLM receipt — the integral weight-two Hodge lift on actual modular supports (SRC-02, 0653 §7)

**CORRECTED VERSION (session 039b, 2027-01-02).** This file replaces the receipt of commit `522ff853`, which
labelled claims PROVED-PAPER without checking their hypotheses. Astra's audit (PR #5 comments 8297764160,
8297782768, 8297801150) and DOT's note (8298026513) are incorporated. The list of withdrawn claims is in §0.
Branch `glm53/universal-gst-word`. Source heads read: `integration/gst-hodge-proof-spine` at `b581f3cf`
(`JOINT_GST_CLOSURE.md` §18–§20, `gst-auto-runs/2027-01-02-0823-ist.md` §7–§8 and late additions,
`2027-01-02-0753-ist.md`, `2027-01-02-0653-ist.md` §4–§7, `2027-01-02-0723-ist.md` §2). During the round the
heads moved to `1c8fdd7f` (integration) and `18e79e3d` (Astra); PR5 comments up to 8298910015 were read.
Original target
`GSTHypothesis` unchanged. SRC-02 unchanged: arbitrary smooth projective fourfold `X`, primitive rational (2,2)
`α`, `q(Z) = ∫_X α ∪ cl(Z)`; one needs an actual `q`-visible prime surface without assuming a target cycle.

**Assignment:** the integral weight-two Hodge lift on actual modular supports (0653 §7). Workers in this
correction round: C1 (rational silence), C2 (sextic cone), C3 (saturation and boundary), C4 (charged support).
**C1 and C4 delivered reports** (`research/glm/session-039/C1-rational-silence.md`,
`C4-charged-support.md`). **C2 and C3 did not deliver**: each stalled with no progress for more than 15 minutes,
did not write when asked, and was stopped; sections 3 and 6 stand on the integrator's own derivations and on
Astra's cited results. Brief: `BRIEF-039b-CORRECTION.md`. Every inference below was re-derived by the
integrator; where a worker's proof step failed, that is stated.

**Labels.** `PROVED-PAPER` — a complete paper argument is written here or in the cited report, and every
hypothesis of every invoked theorem has been checked (named in the text). `REDUCED` — proved once a named
input is supplied. `OBSTRUCTED (witness)` — a checked example shows a hypothesis can fail. `OPEN`.
`WITHDRAWN` — a claim of the earlier receipt that is false or unproved.

**Not done, by order.** No Lean file added or changed; no CI dispatched; no other branch touched. Nothing here
is kernel-checked.

## 0. Withdrawn and corrected claims

| earlier claim (522ff853) | status | why |
|---|---|---|
| §6.1: silence ⇒ `α` primitive ⇒ `α² > 0` for real (2,2) `α` | **WITHDRAWN (false)** | Astra's example: `S = E×E` non-CM, `t` real (1,1) orthogonal to `NS(S)`, `X = S×ℙ²`, `α = t·h`. Silent, but `(H_S+h)α = t·h² ≠ 0`. Divisor classes do not span the real (1,1) classes. Correct for rational `α` (§5.1). |
| §5(d): every real (1,1) class is a real combination of line-bundle Chern classes | **WITHDRAWN (false)** | Same `t`. Correct for rational classes (§4(d)). |
| §5(a): the constant part is harmless because `H³(ℙ³) = 0` | **WITHDRAWN (wrong reason)** | `H³(U) ≠ 0` in general (`U = ℙ³` minus a smooth cubic surface: `H³(U) ≅ ℤ⁶`). Conclusion survives over ℚ for a different reason (§4(a)). |
| §6.3: `H¹(D, Λ(1)) = H¹(E)⊗Λ₀(1)`, torsion-free, every class reduces from a type-(1,1) class | **WITHDRAWN (false)** | `D` is the affine cone with vertex (contractible). Purity uses `D°`, a circle bundle of Euler −6: `0 → H¹(E,Λ/n) → H¹(D°,Λ/n) → (Λ/n)[6] → 0`. Weight zero after twisting has types (1,−1),(0,0),(−1,1); only the graph part is algebraic (§6). |
| §4(b): odd `n` makes the deck group odd | **WITHDRAWN (false)** | `Sp(2g,ℤ/n)` contains `−I`. The correct statement is `2·image = 0` (§3). |
| §4(d): global lift automatic "exactly when" `H⁰(Z_reg,Λ_ℚ) = 0` | **corrected** | Vanishing is sufficient; necessity needs a nonzero obstruction map (§3). |
| §6.2: the boundary divisor carries nonzero `P₁`-classes | **WITHDRAWN (unproved)** | Numerically trivial on fibres does not prove the push is nonzero. The boundary term is instead avoided entirely (§5.4). |
| §8(1): the modular relation must hold globally on compact `Y` | **eliminated** | Pairing the relation on `U` with the compact detector never meets a boundary term (§5.4). |
| §2(3): the non-(1,1)-reducible classes are reached only by type (2,0)+(0,2) lifts | **corrected** | Nonzero `κ_n` can also come from mixed weight-3 integral lifts, or from having no integral lift at all. |
| §7: supports with moving modulus | **replaced** | Movable supports are invisible to every compact detector (§7); only non-movable supports can carry the target. |

## 1. The lift, stated precisely (SRC02-2, corrected)

For an actual divisor `S ⊂ ℙ³`, `S°` the smooth part of `S ∩ U`, and the restricted family
`f_S : Y_S → S°`: `τ_n : H²(Y_S,ℤ) → H¹(S°, J[n])` is the Leray edge map after `c₁ mod n`; `u` *reduces from
an integral minimal-weight-two type-(1,1) class* iff `u = τ_n(β)` with `β` integral and `τ(β)` of weight 2 and
type (1,1); `κ_n : H¹(S°,J[n]) → H¹(S°,J)[n]` is the Kummer map of `0 → J[n] → J →^n J → 0`.

**Theorem (SRC02-2 §b, PROVED-PAPER).** For every line bundle `A` on `Y_S`: `κ_n(τ_n(c₁A)) = 0`, and
`τ_n(c₁A)` is the Kummer class of the normalized Picard section of `A`. With grade 1 on a smooth projective
total space, the type-(1,1)-reducible classes are exactly the Kummer classes of normalized Picard sections
extending to a line bundle. The classes with `κ_n(u) ≠ 0` are never reductions of a type-(1,1) class; they form
`H¹(S°,J)[n]`. **Correction (Astra):** such a class may still be the reduction of an integral class of another
Hodge type, including a mixed weight-3 class, not only of type (2,0)+(0,2).

Obstruction witness (OBSTRUCTED, not a web): constant family of genus ≥ 3 over `ℙ² ∖ C_d`; for `n | d` no
nonzero class reduces from any integral class. Scope: for a web with **constant** Jacobian over
`U = ℙ³ ∖ D` (`D` smooth), the minimal weight-4 type-(2,2) class is zero, because `H³(U,Λ₀(2))` is pure of
weight 1; so the witness does not obstruct a non-vacuous constant case. It does not cover isotrivial webs with
nontrivial finite monodromy (§6).

## 2. Setup for the original-`X` chain

`π : Y = Bl_{p_i} X → X`, web `f : Y → ℙ³` with section `s`, dense affine `U`, `Λ = R¹f_*ℤ`, boundary
`V = f⁻¹(ℙ³∖U)`, `β := π*α`. Clemens–Kerr projectors `P₀ = f^*s^*`, `P₂ = (s_* − f^*κ)∫_f`, `P₁ = 1 − P₀ − P₂`,
self-adjoint, `P₁ ⊥ P₀, P₂` (SRC02-4 §b). Leray: `P₁H⁴(Y_U,ℚ) ≅ H³(U,Λ_ℚ)`; `γ` is the class of `(P₁β)|_{Y_U}`.
Taken as given (Astra, PR5 8297782768, not re-verified here): the projectors are integral with fixed
denominators.

## 3. Saturation (corrected)

* **Quotient formula** `Sat L′/L′ ≅ C′_tors/δ(T_B)` — PROVED-PAPER (SRC02-3 §a).
* **Levels.** The deck group of the level-`n` cover is the image of `π₁(U)` in `Sp(2g,ℤ/n)`, which contains `−I`
  for every `n`; odd `n` does not remove order-2 elements. The residue argument must go through the
  swap-stabilized strata. Correct target (Astra, PR5 8297801150): `2 · image(H³_D(U,Λ/n) → H³(U,Λ/n)) = 0` at
  the constructed level, hence zero for odd `n`, provided the branch-nerve spectral sequence, connected pair
  curves (two-point incidence for high-jet generic sections), oriented normalized pair curves, full
  normalization, and affine Lefschetz are all paid. Each is a hypothesis; the integrator has not verified
  them. Label: **REDUCED** to those hypotheses. The modular criterion needs only odd `n`, so even levels are
  not needed. Worker C3, assigned to audit these hypotheses, did not deliver; they remain unpaid here.
* **Denominators** — PROVED-PAPER (SRC02-3 §c): for fixed `U`, `Δ`, `deg S` all denominators are fixed except
  the cover degree.
* **Singular strata** — PROVED-PAPER (SRC02-3 §d, quantifiers corrected): `H⁰(Z_reg,Λ_ℚ) = 0` is **sufficient**
  for the global lift across `Z` to be automatic. Necessity is **OPEN**: it requires an actual nonzero
  obstruction map `∂`; no witness was constructed this round.

## 4. Original-`X` Gysin check (SRC02-4, corrected)

* **(a) Twist.** The composite is `H¹(S°,J[n]) = H¹(S°,Λ/n(1)) → H³(U,Λ/n(2))`: Gysin twists by +1. The reason
  "the constant part lands in a zero group" is withdrawn. Over ℚ: `H³(U,Λ₀(2))` is pure of weight 1 (`H³(U)` is
  pure of weight 4 because `W₃H³(U) = im H³(ℙ³) = 0`, and `Λ₀` is pure of weight 1), so it has no weight-0 part
  and the minimal class lies entirely in the vanishing part — PROVED-PAPER. With finite coefficients no weight
  argument exists: `H³(U,Λ₀/n) ≠ 0` in general, and the constant component of `γ mod n` is only **torsion killed
  by the fixed index `e = [Λ : Λ₀ ⊕ Λ_van]`** (PROVED-PAPER, C1 R6). So `J[n]` need not be replaced by
  `J_van[n]` up to a fixed factor.
* **(b) Descent to `X`** — PROVED-PAPER (SRC02-4 §b): the pushed cycle is an actual codimension-two cycle on `X`;
  `N·q(Z) = ⟨A,c_{P₀}⟩ + ⟨A,c_{P₁}⟩ + ⟨A,c_{P₂}⟩`; without silence the fixed integer is `N²α² − 2λμ(1 − deg κ)`.
* **(d) The 0723 weakening** — PROVED-PAPER for **rational** classes only: the (1,1) component of a rational
  class is rational, hence a rational combination of Chern classes by grade 1. For real classes the claim is
  withdrawn.

## 5. Integrator results (rational `α`; every hypothesis checked)

### 5.1 Silence forces primitivity and a positive square — PROVED-PAPER (corrects §6.1; C1 R1, re-derived)

*Lemma.* `X` smooth projective fourfold, `α ∈ H⁴(X,ℚ)` of type (2,2), `⟨α,[W]⟩ = 0` for every prime surface
`W ⊂ X`. Then for every ample class `L`: `L·α = 0`, and `∫_X α² > 0` if `α ≠ 0`.

*Proof.* Hard Lefschetz: `L² : H²(X,ℚ) → H⁶(X,ℚ)` is an isomorphism of Hodge structures (`n = 4`, `k = 2`).
So `b := (L²)⁻¹(Lα)` is a rational (1,1) class. Grade 1 (paid): `b ∈ NS(X)_ℚ`. A general member of `|L|` and
one of `|D+kL|` (`k ≫ 0`) cut out a smooth surface of class `L(D+kL)`; silence and linearity give
`∫ b·D·L² = 0` for every divisor class `D` (the `k`-term vanishes by the same argument with two members of
`|L|`). The Hodge index form `(x,y) ↦ ∫ x·y·L²` on `NS(X)_ℚ` is nondegenerate: `NS_ℚ = ℚL ⊕ (NS_ℚ ∩ L^⊥)`,
positive on `ℚL` and negative definite on the primitive part. With `D = L`, `b` is primitive; with `D = b`,
`∫b²L² = 0`; so `b = 0` and `Lα = 0`. Hodge–Riemann for `k = n = 4`: `∫x·ȳ` is positive definite on primitive
(2,2) classes, so `∫α² > 0` unless `α = 0`. ∎

*Hypotheses checked:* hard Lefschetz (`X` smooth projective, `L` ample, `k ≤ n`); Lefschetz (1,1) (integral
(1,1) class on smooth projective `X`); Bertini (basepoint-free systems on smooth `X`); Hodge index (polarized by
ample `L`, rational classes); Hodge–Riemann (primitive real (2,2) class). *Where rationality is used:* only to
make `b` a rational (1,1) class, so that grade 1 puts it in `NS_ℚ`. For real `α`, `b` lands in the
transcendental (1,1) space of dimension `h^{1,1} − ρ`, which silence does not control. *Scope:* ample divisor
classes, not general Kähler classes.

*Corollary.* A nonzero silent rational (2,2) class is never algebraic (`α = Σm_i[W_i]` would give
`∫α² = Σm_i⟨α,[W_i]⟩ = 0`). So "no nonzero silent rational (2,2) class" is equivalent to the Hodge conjecture
for (2,2) classes on fourfolds: Hodge-strength.

### 5.2 Silence forces vanishing on every proper support — PROVED-PAPER (C1 R2, re-derived)

*Lemma.* Under the hypotheses of 5.1, for every morphism `g : Y′ → X` from a smooth quasi-projective `Y′` of
dimension ≤ 3: `g*α = 0` in `H⁴(Y′,ℚ)`. In particular `β = π*α` restricts to zero rationally on every smooth
component of a log resolution of the boundary divisor of `Y`, and `β` is itself silent on `Y`.

*Proof.* `dim ≤ 1`: `H⁴ = 0`. `dim = 2`: `∫_{Y′} g*α = ⟨α, g_*[Y′]⟩ = 0`. `dim = 3`, `Y′` projective: hard
Lefschetz `L′ : H²(Y′) → H⁴(Y′)` on the threefold; `b = (L′)⁻¹(g*α)` is rational (1,1), so `b ∈ NS(Y′)_ℚ` by
grade 1; for every divisor `D` on `Y′`, `∫_{Y′} b·D·L′ = ∫_{Y′}(g*α)c₁(D) = ⟨α, g_*[D]⟩ = 0` because `g_*[D]` is a
surface cycle on `X`; the Hodge index form on divisors of a threefold is nondegenerate, so `b = 0`. The
quasi-projective case follows by compactifying and resolving the indeterminacy inside the boundary. For `β` on
`Y`: `⟨β,[W]⟩ = ⟨α, π_*[W]⟩ = 0` for every surface `W ⊂ Y` (or `π_*[W] = 0`). ∎

### 5.3 `β` kills every boundary-supported class — PROVED-PAPER (C1 R3, integrator's proof)

*Lemma.* `Ỹ` smooth projective fourfold, `Ṽ ⊂ Ỹ` a closed subset, `a ∈ H⁴(Ỹ,ℚ)` restricting to zero rationally on
every smooth component of a log resolution of `Ṽ`. Then `⟨d, a⟩ = 0` for every `d ∈ H⁴(Ỹ,ℚ)` vanishing on
`Ỹ ∖ Ṽ`. The same holds with coefficients `ℤ/n` for the reduction of `N·a`.

*Proof (integrator).* By Poincaré–Lefschetz duality `H⁴_Ṽ(Ỹ) ≅ H₄(Ṽ)`, and `⟨d,a⟩` is the evaluation of `a|_Ṽ` on
the corresponding `δ ∈ H₄(Ṽ)`. Replace `Ṽ` by its log resolution: a simple normal-crossing union of smooth
threefolds `Ṽ_j` meeting along surfaces. The group `H₄(Ṽ)` is generated by component classes and by "jump"
classes: a 3-cycle `γ` on a double surface `Σ = Ṽ_i ∩ Ṽ_j`, thickened by the normal circle inside `Ṽ_i` and,
with the opposite sign, inside `Ṽ_j`. Component classes pair to zero with `a` by hypothesis (5.2). A jump class
pushes to zero in `H₄(Ỹ)`: each thickening is `γ × ∂D`, the boundary of the 5-chain `γ × D` in the normal disc
inside `Ỹ`. Hence every `δ` pairs to zero. With `ℤ/n` coefficients: `N·a|_{Ṽ_j}` is torsion, and a torsion class
in `H⁴(Ṽ_j,ℤ)` pairs to zero with every class in `H²(Ṽ_j,ℤ/n(1))` (both universal-coefficient parts). ∎

*Note.* C1's own proof of this lemma used an "equalizer" description of `H⁴` of a normal-crossing union; that
description is wrong (the union has jump classes from `H¹` of the double surfaces). The statement stands with the
proof above.

### 5.4 Consequence: the criterion with the compact detector — REDUCED to one input (C1 R4–R5, re-derived)

Under silence: `P₀β = P₂β = 0` (restrict `α` to `ℙ³` via `π∘s` and to the fibres, 5.2), so `β = P₁β` and
`⟨β,β⟩_Y = ∫_X α²`. Every class on `Y` pushed from an integral class of **any** Hodge type on a resolution of
some `Y_S` (`S` an actual divisor of `ℙ³`) pairs to zero with `β`, by 5.2 on the threefold. Hence a compact
detector `λ ∈ H³_c(U,Λ_ℚ)` exists with `⟨γ,λ⟩ = α²` and with `⟨G_S(v),λ⟩ = 0` for every such support class
(Poincaré duality on the smooth `U`; `M·λ` integral for a fixed `M`).

**Input A (the only remaining input; Hodge-strength).** For unbounded `n`, `N·γ mod n = Σ_i G_{S_i}(u_{i,n})` in
`H³(U,Λ/n)`, over actual divisors, with every `u_{i,n}` the reduction of an integral class on a resolution of
`Y_{S_i}`, of any Hodge type.

Given Input A: pairing with `Mλ` gives `n | N·M·α²` for unbounded `n`, hence `α² = 0`, hence `α = 0` by 5.1.

The relation is used **only on `U`**. No boundary term appears: the earlier demands (injectivity on compact `Y`,
compact equality of lifts, a boundary Bockstein exponent) are not needed for this route. Inputs not verified
here: the Leray isomorphism, the integrality of the Clemens–Kerr projectors, and that the base Gysin image of a
lifted class is the `P₁`-part of its compact pushforward (SRC02-4 §a).

## 6. The weighted sextic web: corrected computation (integrator; worker C2)

Web of 0653 §6: `X = {z² = u³ + G₆(y)} ⊂ ℙ(1,1,1,1,2,3)`, `G = Σ_{i=0}^{3} y_i⁶`, isotrivial `j = 0` fibres,
`Λ` of rank 2 with monodromy of order 6. `B = {y₀⁶+y₁⁶+y₂⁶ = 0}`; `D = B ∩ U` is the affine cone **with its
vertex** `p = [0:0:0:1] ∈ U`; it is contractible. `Bl_p D = Tot O_E(−1)`, `E` the smooth Fermat sextic plane curve
(genus 10); `D° = D∖{p}` is a circle bundle over `E` of Euler −6.

* **PROVED-PAPER (integrator).** On `D`, `G = y₃⁶`, so `w/y₃ ∈ μ₆` trivializes the monodromy torsor and `Λ|_D` is
  constant. Purity at the Cartier divisor `D` (singular at `p`) uses the smooth locus:
  `H³_D(U,Λ/n) ≅ H¹(D°,Λ/n)(−1)`, and the Gysin sequence of the circle bundle gives
  `0 → H¹(E,Λ/n) → H¹(D°,Λ/n) → (Λ/n)[6] → 0`. Integrally `H¹(D°,Λ) ≅ H¹(E,Λ)` and `H²(D°,Λ) ≅ Λ²⁰ ⊕ Λ/6Λ`.
  So every class reduces from an integral class when `n` is coprime to 6; the extra `(Λ/n)[6]` has nonzero
  Bockstein and is killed by 6.
* **Hodge types.** `H¹(E,Λ₀(1))` has weight 0 and types (1,−1), (0,0), (−1,1). Weight zero does not mean type
  (0,0). The type-(0,0) part is `H^{1,0}(E)⊗H^{0,1}(C) ⊕ H^{0,1}(E)⊗H^{1,0}(C)`.
* **Algebraic part.** For the constant family, the reductions of integral type-(1,1) classes are the Kummer
  classes of normalized Picard sections extending to a line bundle, i.e. the image of the graph lattice
  `Hom(J(E), J(C))`. It contains the graph of the coordinate-squares map `E → C`, `[x:y:z] ↦ [x²:y²:z²]`
  (degree 4 onto the Fermat cubic). Not all of `H¹(E)⊗H¹(C)` is algebraic; the (2,0) and (0,2) parts are not.
  **Rank (Astra, PR5 8298445741, cited, not re-verified):** for the Fermat sextic the integral Hodge graph
  lattice has rank 20, not 40.
* **Kummer map, checked separately.** `κ_n` vanishes exactly on the Kummer image; the `(Λ/n)[6]` summand has
  `κ_n ≠ 0`. Nonzero `κ_n` can come from a mixed weight-3 integral lift or from no integral lift.
* **Supported image.** By 0653 §6 (quoted, not recomputed) the Gysin image of the cone contains the campaign's
  `γ`. **Astra (PR5 8298410895, 8298445741, cited, not re-verified):** the Gysin map `H³_D(U,Λ/n) → H³(U,Λ/n)`
  is injective for **every** modulus, including multiples of 6 (argument: `V = U ∖ D` fibres over
  `ℙ² ∖ E` with fibre an affine line minus six points; the fibre `H⁰` vanishes and `{F₆ = 1}` is simply
  connected, so `H²(V,Λ/n) = 0`); the supported image is exactly `ker(h−1)`; the extra `(Λ/n)[6]` classes
  survive globally but are not integral supported reductions. This supersedes the integrator's weaker
  "prime to 6" statement and is recorded as Astra's.
* **Scope.** On this web `α` is algebraic and `γ` is supported on actual cycles. Nothing here tests a silent class.

**DOT's non-coordinate support** (PR5 8298026513, cited, not redone): for the weighted `C = {u^m + z² + t^n = 0}`,
`n = 2m`, the exceptional hyperplane cone `y₂ = v·y₃` (`vⁿ = −1`) over the Fermat link, with Gram `J − nI`;
for `n = 6` it carries charge on the hyperplane where the branch lines concur. It is a non-movable *smooth*
fibre whose exception is at the boundary; it is disjoint from the Milnor-radical case of §7.

## 7. Charged supports and moving modulus (worker C4, re-derived)

* **PROVED-PAPER: movable supports are invisible.** If `D_t = F⁻¹(t)` is a generic fibre of a regular `F : U → 𝔸¹`
  and the compactified family is properly stratified-isotopic over a cofinite stratum, then every Gysin row of
  `D_t` pairs to zero with every compact detector: transport the class along a path to a value beyond `F(K)`
  (`K` the support of the detector); the row is locally constant because properly homotopic maps agree on `H_c^*`
  and the pairing groups are finite. Hence a detector-visible component of `γ mod n` can only sit on a
  non-movable support: an exceptional fibre, a fibre exceptional at the boundary, or a cone.
* **PROVED-PAPER (target-independent): exceptional fibres with isolated singularities.** For `D₀ = F⁻¹(0)` with
  isolated singular points, Milnor fibres `M_i`, Seifert forms `Q_i`, and no topology change at infinity:
  `H³_{D₀}(U,V/n) ≅ H¹(D₀′,V/n)(−1)`; the classes coming from the generic fibre are `ker j^*`; the quotient
  injects into `⊕ H¹(L_i, V/n) ≅ ⊕ ker(Q_i ⊗ id mod n) ⊗ V/n` (the Milnor radical). Every detector-visible row
  factors through the radical; `e = lcm|det Q_i|` kills it; ADE fibres carry nothing for every `n`. Up to the
  fixed torsion exponent `τ = exp Tor H²(D₀′,V)`, every class reduces from an integral class.
* **The sextic cone** (C4, quoted Milnor formulae): the germ `x⁶+y⁶+z⁶` has `μ = 125`, `p_g = 10`, intersection
  form with radical of rank 20 and `|det| = 6` on the nondegenerate quotient. The support group is
  `(Λ/n)²⁰ ⊕ (Λ/n)[6]` (agreeing with §6). **Integrator correction:** `τ = 6`, not 1 — `H²(D°,Λ)` contains
  `Λ/6Λ` from the Euler class. The charged class is the algebraic graph class; its period is `c·α²` with `c`
  a fixed integer not evaluated. It is fixed, independent of `n`.
* **Verdict (REDUCED).** The Milnor-radical mechanism is a localization, not an acquisition: it uses only the
  local singularity type, not the target; it restates Input A as "the detector-visible component of `γ mod n`
  on each singular support lies in the radical and is Bockstein-zero up to `τ`"; and it cannot create unbounded
  period, because `τ` times every support class reduces from an integral class whose row is a fixed integer.
  On the weighted sextic web there are two non-movable charged supports (the coordinate cone; DOT's hyperplane),
  both algebraic, both of bounded period. Neither tests a silent class.
* **Best detector-visible construction this round.** None that reaches a silent class. The strongest positive
  statement is §5: the original-`X` chain closes from Input A alone.

## 8. Exact remaining inputs

1. **Input A** (§5.4): the modular presentation of `γ mod n` on actual divisors with integral lifts of any
   Hodge type, for unbounded `n`. Hodge-strength. Movable supports and ADE fibres contribute nothing (§7), so
   the presentation, if it exists, lives on non-movable, non-ADE supports.
2. **Residue argument at odd levels** (§3): pay the branch-nerve, connectedness, normalization and affine
   Lefschetz hypotheses, or replace the step.
3. **Singular supports with `H⁰(Z_reg,Λ_ℚ) ≠ 0`**: an actual nonzero obstruction map, or saturation.
4. Not needed for the criterion: even levels; the global form of the modular relation on compact `Y`.

## 9. Ledger (corrected)

| item | label | who | where |
|---|---|---|---|
| lift stated; `κ_n(τ_n c₁A) = 0`; (1,1)-reducible = Picard-section Kummer classes | PROVED-PAPER | SRC02-2 | §1 |
| complement = classes with `κ_n ≠ 0`; reached only by (2,0)+(0,2) lifts | first part PROVED; second part **corrected** | SRC02-2 / Astra | §1 |
| constant-family witness | OBSTRUCTED (not a web) | SRC02-2 | §1 |
| `Sat L′/L′ ≅ C′_tors/δ(T_B)`; fixed denominators | PROVED-PAPER | SRC02-3 | §3 |
| odd `n` ⇒ deck group odd | **WITHDRAWN** | SRC02-3 | §0 |
| `2·image = 0` at the constructed level | REDUCED to named hypotheses | Astra / C3 | §3 |
| `H⁰(Z_reg,Λ_ℚ) = 0` automatic lift: sufficient; "exactly when" | sufficient PROVED; necessity OPEN | SRC02-3 | §3 |
| Gysin twist +1; constant part harmless because `H³(ℙ³)=0` | twist PROVED; reason **WITHDRAWN**, replaced | SRC02-4 / C1 | §4(a) |
| pushed cycle actual on `X`; pairing identity | PROVED-PAPER | SRC02-4 | §4(b) |
| 0723 weakening for real classes | **WITHDRAWN** for real; PROVED for rational | SRC02-4 / C1 | §4(d) |
| silence ⇒ primitive ⇒ `α²>0`, real `α` | **WITHDRAWN (false)** | integrator 039 | §0 |
| silence ⇒ primitive ⇒ `α²>0`, rational `α` | PROVED-PAPER | C1 / integrator | §5.1 |
| silence ⇒ zero on every proper support (dim ≤ 3) | PROVED-PAPER | C1 / integrator | §5.2 |
| `β` kills boundary-supported classes (also mod `n`) | PROVED-PAPER (integrator's proof) | C1 / integrator | §5.3 |
| compact detector; criterion reduced to Input A | REDUCED | C1 / integrator | §5.4 |
| boundary term / global relation on compact `Y` | **eliminated** | — | §5.4 |
| boundary divisor carries nonzero `P₁`-classes | **WITHDRAWN (unproved)** | integrator 039 | §0 |
| sextic cone: every class reduces from a (1,1) class | **WITHDRAWN (false)**; corrected computation | integrator / C2 | §6 |
| rank of the graph lattice `Hom(J(E),C)` = 20; Gysin injective for every modulus | Astra's result, cited, not re-verified | Astra | §6 |
| movable supports invisible to compact detectors | PROVED-PAPER | C4 | §7 |
| exceptional-fibre rows factor through the Milnor radical; ADE carry nothing | PROVED-PAPER | C4 | §7 |
| Milnor-radical mechanism produces the lifts | **no**: localization only | C4 | §7 |
| a detector-visible construction reaching a silent class | OPEN | — | §7 |
