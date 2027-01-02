# SRC02-4 — independent original-X Gysin check (GLM worker SRC02-4, session 039)

Labels: PROVED-PAPER · REDUCED (to a named input) · OBSTRUCTED (witness) · OPEN · COUNTEREXAMPLE.
Read: `BRIEF-SRC02.md`; `work/integ-docs/2027-01-02-0653-ist.md` §1, §7; `…0723-ist.md` §2 (lines 20–22); `JOINT_GST_CLOSURE.md` §11, §16, §17.
Paper level only. No Lean, no git writes, no sub-agents. Written inside the deadline; (c) is partial by design (it is where the chain breaks).

## Assignment
Independently on the ORIGINAL fourfold X: (a) the base-divisor Gysin composite, its twists, signs, Hodge weight and the role of `J_van`;
(b) the descent `Y = Bl X → X` of the actual relative divisor, its class, and the pairing identity behind "n | e·α²";
(c) "source silence ⇒ all q read 0" and the contradiction; (d) the 0723 weakening (arbitrary Hodge type, no W2 constraint).

## Answer in one sentence (PROVED-PAPER for (a), (b), (d); REDUCED for (c))
The Gysin composite is twist-correct only as `H¹(S°, J[n]) = H¹(S°, Λ/n(1)) → H³(U, Λ/n(2))` (Gysin twists by **+1**, not −1), it
lands in the minimal weight-4 piece exactly when the lift is minimal-weight, and the pushed cycle is an actual surface cycle with
`q(Z) = ⟨A, P₁ c⟩ + q(divisor products)`; under silence every pushed term reads 0 and the relation yields `n | N²·α²` **only if**
(i) the modular relation holds on the compact `Y` (no boundary-supported `P₁` class) and (ii) `α² ≠ 0` — neither is automatic,
so "n | fixed e·α² ⇒ contradiction" is REDUCED to those two named inputs, not proved.

## Result

### Notation and conventions (used throughout)
`π : Y = Bl_{p₁..p_k} X → X`, `f : Y → P³`, section `s`, `U ⊂ P³` dense affine, `Λ := R¹f_*ℤ/n|_U` (weight-1 VHS over ℚ), `D := P³∖U`.
Deligne twists (so Gysin maps are MHS morphisms); over ℂ every twist is canonically trivial, which is the only place ℤ/n(1) ≅ ℤ/n is used.
CK on `H^k(Y)`: `P₀ = f^*s^*`, `P₂ = s_*′∘∫_f` with `∫_f := (R²-part) f_* : H^k(Y) → H^{k−2}(P³, ℚ(−1))`, `s_*′ = s_* − f^*(κ∪)`, `κ = s^*[s(P³)]`,
`P₁ = id − P₀ − P₂ = ker s^* ∩ ker ∫_f`. Leray for `f`: `H^k(Y) = f^*H^k(P³) ⊕ H^{k−1}(P³, R¹f_*) ⊕ s_*H^{k−2}(P³)(−1)`; the `(3,1)` term for `k=4` is
`H³(U, Λ)` (no differential hits `E₂^{3,1}`: `E₂^{1,3}=0`, `q≤2`), so `P₁H⁴(Y_U, ℤ/n(2)) ≅ H³(U, Λ/n(2))`.

### (a) Gysin from an actual base divisor — PROVED-PAPER (twist corrected)
Let `S ⊂ P³` be an actual divisor, `S° := S∩U` smooth, `Y_S := f^{-1}(S) ⊂ Y`, `Y_{S°} = f^{-1}(S°)` (smooth threefold, `f_S : Y_{S°} → S°`).
The precise composite is **three** maps, and the one written in the order (`H¹(S, J[n]) → H¹(S, R¹f_*ℤ/n) → H³(U, Λ/n)`) hides a twist:
1. `H¹(S°, J[n]) = H¹(S°, Λ/n(1))` (Kummer: `J[n] = R¹f_*μ_n = Λ/n(1)`; `J[n] ≠ Λ/n` as sheaves — they differ by μ_n).
2. Leray edge for `f_S` (inverse direction): `H²(Y_{S°}, ℤ/n(1)) → H¹(S°, Λ/n(1))` is the `P₁`-projection of the CK/Künneth splitting of the
   family with section; it is surjective onto `ker(d₂ : E₂^{1,1}→E₂^{3,0})`. For the **vanishing** part and `π₁(S°)→π₁(U)` surjective
   (general `S`: affine Lefschetz) one has `H⁰(S°, J_van[n]) = 0`, so `d₂` out of `(0,1)` is the only caveat and the edge is onto the `(1,1)` summand.
3. Gysin for the smooth divisor `Y_{S°} ↪ Y_U`: `i_! : H²(Y_{S°}, ℤ/n(1)) → H⁴(Y_U, ℤ/n(2))` — shift **+2**, Tate twist **+1**.
4. `P₁` + Leray edge for `f` (step "Leray edge of `Y_S → S`" in the brief is this step, read on the base): `H⁴(Y_U, ℤ/n(2)) → H³(U, Λ/n(2))`.
By functoriality of the Leray spectral sequences in the Cartesian square `(Y_{S°} → S°; Y_U → U)`, the composite equals the **base Gysin**
`G_S : H¹(S°, Λ/n(1)) → H³(U, Λ/n(2))`, `u ↦ PD_U(i_{S*}PD_S(u))` = "cup with `[S°] ∈ H²(U, ℤ/n(1))` after the Thom isomorphism of `N_{S°/U}`".
It is **not** "cup with the vanishing local system"; the local system is just carried along (`i^*Λ = Λ|_{S°}`), and the twist is **+1**
(pushforward of a codimension-1 immersion). The "−1" in the brief belongs to `∫_f : H^k(Y) → H^{k−2}(P³, ℚ(−1))` (curve fibres) and is
cancelled by the `+1` of `s_*` inside `P₂`; no sign appears anywhere (complex orientations; all shifts are even).
Over ℂ the final detwist `H³(U, Λ/n(2)) ≅ H³(U, Λ/n)` is canonical (`÷(2πi)²`) and is the sense in which "γ mod n = Σ G_S(u)" is an equation.
**Weight.** Gysin is a MHS morphism, so `G_S` preserves the twisted weight. `H¹(S°, Λ(1))` has weights in `[0,1]` (`S°` smooth of dim 2, `Λ(1)` weight −1);
`H³(U, Λ(2))` has weights in `[0,3]`. A class `u` that is the reduction of an **integral minimal-W2 type-(1,1)** class on `Y_{S°}`, i.e. of
`β ∈ H²(Y_{S°}, ℤ(1))` of twisted weight 0 (type (0,0)), has `P₁β =: v ∈ W₀H¹(S°, Λ(1))`, and `G_S(u)` is the reduction of `G_S(v) ∈ W₀H³(U, Λ(2))`,
i.e. of a **weight-4, type-(2,2)** class in `H³(U, Λ)` — precisely the minimal piece `Gr₄^W H³(U,Λ) ∩ F²` where `γ` lives (weights of `H³(U,Λ)` are `[4,7]`).
If `u` has a weight-1 component, that component maps to weight 5 and cannot contribute to the weight-4 class `γ mod n` over ℚ (strictness).
**Vanishing part.** The image of the *full* `J[n]` lands in `H³(U, Λ_full/n)`; replacing `J[n]` by `J_van[n]` is **not required for the image to be
defined**, but the constant part `Λ₀` is invisible to `γ`: `Gr₄H³(U, Λ₀) = Gr₃H³(U,ℚ)⊗Λ₀ = im[H³(P³)→H³(U)]⊗Λ₀ = 0` (P³ has `H³ = 0`).
By functoriality of `G_S` for the canonical orthogonal splitting `Λ = Λ₀ ⊕ Λ_van`, `G_S(u) = G_S(u_van) + G_S(u₀)` with `G_S(u₀) ∈ H³(U,Λ₀/n)`, `W₄ = 0`.
So for the weight-4 criterion one may project to `J_van[n]` (and this also removes the `d₂`-transgression caveat above). Constant part ≠ 0 is harmless.

### (b) Descent to X — PROVED-PAPER (pushforward and pairing identity)
Let `β ∈ H²(Y_{S°}, ℤ(1))` be the integral lift of `u` (minimal weight 0, type (0,0) in (a); arbitrary type in (d)). Because `Y_{S°}` is smooth and
`W₀H²(Y_{S°},ℚ(1)) = im[H²(Ȳ,ℚ(1)) → H²(Y_{S°},ℚ(1))]` for a smooth projective compactification `Ȳ → Y_S` (resolution of `Y_S = f^{-1}(S)`,
which is projective), strictness + semisimplicity of the pure polarizable `H²(Ȳ,ℚ(1))` give a lift `β̃ ∈ H²(Ȳ, ℤ(1))` of the same weight and type
(`P₁β̃|_{Y_{S°}} = P₁β` because the CK projectors are algebraic correspondences and commute with restriction to opens).
Grade 1 (Lefschetz (1,1) on the projective threefold `Ȳ`) gives an actual line bundle `Ã` with `c₁(Ã) = β̃` **when β̃ is of type (1,1)**
(in (d) only its (1,1)-part is; see there). Twist by an ample line bundle to make it effective: an actual divisor `D ⊂ Ȳ`, and
`Z := π_* ρ_* i_* [D] ∈ CH²(X)_ℚ` — an **actual codimension-2 cycle on the original X** (a ℚ-combination of actual prime surfaces).
Its class, with `c := ρ_*i_*[D] ∈ H⁴(Y, ℤ(2))` (an actual cycle class on Y supported on `Y_S`):
* CK decomposition of `c₁(Ã)` on the family `Ȳ → S̃` (`S̃` the resolution of `S`): `c₁(Ã) = f̃^*M₀ + (P₁-part) + s̃_*′(m·[S̃]) + (ρ-exceptional)`.
* `cl(Z) = π_*( (f̃^*M₀)·f^*[S] ) + π_*( (P₁-part)·f^*[S] ) + π_*( [s(P³)]·f^*(m[S]) ) + π_*( (ρ-exceptional)·f^*[S] )`.
  The 1st and 3rd terms are **divisor products** on `Y` (`f^*M₀`, `f^*[S]`, `[s(P³)]` are divisors on `Y`); the 4th term is **0**
  (supported on the `E_i`, which are contracted by `π`; a 2-dimensional cycle on `E_i ≅ P³` pushes to a 0-cycle-or-nothing, in fact to `0`).
  The 2nd term is the genuine "relative Jacobian" part; it is the only term that is not visibly a divisor product.
* Exceptional divisors pair to zero with a pullback class: `π^*α|_{E_i} = π|_{E_i}^*(α|_{p_i}) = 0` since `H⁴(pt) = 0`; likewise
  `⟨π^*α, [E_i²]⟩ = ⟨π^*α, ℓ_i⟩ = 0`. Blow-up formula: `H⁴(Y) = π^*H⁴(X) ⊕ ⊕_i ℚ[E_i²]`, `π_*π^* = id` (deg π = 1), `π_*[E_i²] = 0`.
* **Pairing identity** (Poincaré duality on the compact fourfolds, projection formula for `π`, `ρ`, `i`):
  `q(Z) = ∫_X α∪cl(Z) = ⟨π^*α, c⟩_Y = ⟨π^*α|_Ȳ, c₁(Ã) + ample⟩_Ȳ`.
  Writing `A := N·π^*α ∈ H⁴(Y, ℤ(2))` (N = denominator of α, fixed), `N q(Z) = ⟨A, c⟩ = ⟨A, c_{P₀}⟩ + ⟨A, c_{P₁}⟩ + ⟨A, c_{P₂}⟩`.
  Orthogonality (PROVED-PAPER, direct computation in `H^*(P³)`): `P₁H⁴(Y) ⊥ P₀H⁴(Y)` and `⊥ P₂H⁴(Y)`; `P₀H⁴(Y) = ℝ f^*h²` and `P₂H⁴(Y) = ℝ(s_*h − f^*κh)`
  are each **isotropic** (`∫h⁴ = 0`; `⟨s_*′x, s_*′y⟩ = ∫xyκ² − 2∫xyκ² + ∫xyκ² = 0`) but **not orthogonal to each other**:
  `⟨f^*h², s_*h⟩ = 1`, `⟨f^*h², f^*κh⟩ = deg κ`, so the pairing on `P₀⊕P₂` is the hyperbolic matrix with `⟨P₀A, P₂A⟩ = λμ(1 − deg κ)` where
  `s^*A = λh²`, `∫_fA = μh`. Hence `⟨P₁A, P₁A⟩ = ⟨A,A⟩ − 2⟨P₀A,P₂A⟩ = N²α² − 2λμ(1−deg κ)` (NOT simply `e·α²`).
* Under **source silence** (`q(W) = 0` for every prime surface `W ⊂ X`, hence for every algebraic codim-2 cycle): the numbers `λ` and `μ` vanish,
  because `λ·N = ∫_Y A∪[s(P³)]∪f^*h = N·q(π_*([s]·f^*h))` and `μ·N = ∫_Y A∪f^*h² = N·q(π_*f^*h²)` with `π_*([s]f^*h)` and `π_*f^*h²` actual surfaces.
  So under silence `P₀A = P₂A = 0` automatically and `⟨P₁A, P₁A⟩ = N²·α²`.

### (c) "Under source silence all actual q read 0" — the derivation and where it stops
Silence ⇒ `q(Z) = 0` for every pushed cycle: PROVED-PAPER, trivial by linearity (Z is an actual cycle). Decomposed: `0 = N q(Z_i) = ⟨A, c_i⟩ =
⟨A, c_{i,P₁}⟩ + ⟨A, c_{i,P₀}⟩ + ⟨A, c_{i,P₂}⟩`, and the `P₀`/`P₂` terms are reductions of **integral** divisor products
(`P₀c_i = ν_i f^*h²`, `P₂c_i = s_*′(∫_fc̃_i)` with `∫_fc̃_i ∈ H²(P³,ℤ(1)) = ℤh`), so each is `N·q(actual surface)` = 0. Hence `⟨A, P₁c_i⟩ = 0` exactly.
The pushed cycle being "divisor product + exceptional" is therefore **harmless**: silence kills those terms anyway; the relation is not vacuous for that reason.
What the modular relation gives. `Nγ mod n = Σ_i G_{S_i}(u_i)` in `H³(U, Λ/n)` ⇔ `P₁A − Σ_i P₁c_i =: b_n` is supported on `f^{-1}(D)` (it dies on `Y_U`).
Pairing with `A`: `⟨P₁A, P₁A⟩ ≡ Σ⟨A, P₁c_i⟩ + ⟨A, b_n⟩ ≡ ⟨A, b_n⟩ (mod n)`. **Gap 1 (boundary term).** The relation lives on `U`/`Y_U`, the pairing lives on
compact `Y`; `b_n ∈ P₁H⁴(Y, ℤ/n(2)) ∩ ker[H⁴(Y)→H⁴(Y_U)] = P₁ ∩ Gysin_{f^{-1}(D)}H²(f^{-1}(D))`. Its pairing with `A` is a linking-type pairing on the
boundary threefold `f^{-1}(D)` that is **not** a q-reading of any cycle on `X` unless `b_n` lifts to an algebraic class on the boundary. Equivalently one needs
injectivity of `P₁H⁴(Y, ℤ/n(2)) → H³(U, Λ/n(2))` (no `P₁`-class on `Y` supported on the boundary divisor). In the product toy `Y = C×P³` the boundary kernel
`ℝ[C]⊗h ⊕ ℝ 1⊗h²` misses `P₁` (both vectors pair nontrivially with `P₀` or `P₂`), but I have no general proof; it is a property of the actual web.
**If `b_n = 0`** (relation holds on the compact `Y`): `n | ⟨P₁A, P₁A⟩ = N²α²` for every `n` in the unbounded set, hence `α² = 0`.
**Gap 2 (nonvanishing).** The contradiction needs `α² ≠ 0`. This is not automatic and cannot be arranged by adding algebraic classes: silence for `α + D`
fails unless `D² = 0`, and `α²` is a free parameter for a silent class (`α ⊥ Alg²(X)` does not constrain `α²`). For the "generic restriction-zero" class of the
0653 §1 text (`s^*π^*α = 0`, `∫_fπ^*α = 0`) the fixed integer is exactly `N²α²`, and for `α² = 0` the criterion is **vacuous**.
Stronger form: if `α₁, α₂` are both silent, the same computation gives `⟨P₁A₁, P₁A₂⟩ = 0`; so `P₁A` is orthogonal to the lift of the whole silent subspace
`𝒮 ⊂ Hdg²(X)`, and `γ = 0` follows whenever the pairing on `𝒮` is nondegenerate at `α` (in particular if `α² ≠ 0`). If the pairing on `𝒮` is degenerate at `α`,
no contradiction is derivable from silence alone.
Also the "0723 divisibility route" (`Nγ ∈ K + nB` for unbounded `n` in a f.g. `B` ⇒ `Nγ ∈ K`) lands on the same boundary term: `P₁A − ΣP₁c_i` is then
exactly supported on `f^{-1}(D)`, and "grade-1 support extraction" needs that class to be algebraic on the boundary.

### (d) The 0723 weakening — PROVED-PAPER (silence is insensitive to Hodge type), with one integrality caveat
Let `v ∈ H¹(S°, V(1))` be a **rational class of arbitrary Hodge type** that is **global integral**: it extends to `β̃ ∈ H²(Ȳ, ℤ(1))`, and `u = β̃ mod n`
defines `c = ρ_*i_*β̃ ∈ H⁴(Y, ℤ(2))` (an integral class, not a cycle class unless `β̃` has type (0,0)). Pairing with `A`:
`⟨A, c⟩ = ⟨A|_Ȳ, β̃⟩`. `Ȳ` is a smooth projective threefold, so the pairing `H⁴×H² → H⁶` is of type (0,0) and `A|_Ȳ` is of type (0,0);
therefore `⟨A|_Ȳ, β̃⟩ = ⟨A|_Ȳ, β̃^{1,1}⟩` (Hodge decomposition; here `β̃^{1,1}` denotes the (0,0)-component in the twisted grading).
`H²(Ȳ, ℚ(1))` is pure, polarizable, hence semisimple; its (0,0)-part `Hdg²(Ȳ,ℚ(1))` is a rational sub-Hodge structure and every **real** (0,0)-class lies in
`Hdg²(Ȳ,ℚ(1)) ⊗ ℝ` (the conjugate-stable component `β̃^{1,1}` of a real class is real). By Lefschetz (1,1) (grade 1 on `Ȳ`) `Hdg²(Ȳ,ℚ) = c₁(Pic(Ȳ))_ℚ`.
So `β̃^{1,1} = Σ_j r_j c₁(L_j)` with `r_j ∈ ℝ`, `L_j` actual line bundles, and `⟨A, c⟩ = Σ_j r_j ⟨A, ρ_*i_*(c₁(L_j)∩[Ȳ])⟩ = N·Σ_j r_j q(Z_{L_j}) = 0` under silence.
The `P₀`/`P₂` terms of `c` are reductions of integral divisor products as in (c). Hence `⟨A, P₁c⟩ = 0`: **q-silence on grade 1 silences every global
integral support class, of arbitrary Hodge type** — the 0723 claim is verified.
Minimal weight. `G_S(v)` has the twisted weight of `v`; it meets the minimal piece only through the weight-0 component of `v`, which is automatically of
type (0,0) (a weight-0 Hodge structure has only type (0,0)), so "no W2 constraint" is consistent: type is forced once the weight is minimal.
Caveat (integrality): the weight-0 projection of `v` is defined over ℚ but not over ℤ; its denominator is bounded by the lattice index on the fixed support
(independent of `n`), so one may replace `v` by a fixed multiple — this only changes the fixed factor `e`, not the argument.
The weakening inherits Gap 1 and Gap 2 of (c) unchanged.

## What remains (exact statement)
1. **Boundary injectivity (Gap 1).** For the actual web `f : Bl X → P³` and the fixed `U`: prove that `P₁H⁴(Y, ℤ/n(2)) → H³(U, Λ/n(2))` is injective for
   all `n`, equivalently that no class of `P₁H⁴(Y) = ker s^* ∩ ker ∫_f` is supported on the boundary divisor `f^{-1}(P³∖U)`; or restate the criterion with
   the Gysin sum equal to the **global** class `P₁A` on `Y` (not its restriction to `Y_U`). Without this the pairing `⟨A, b_n⟩` is uncontrolled.
2. **Nonvanishing (Gap 2).** The criterion yields `n | N²·α²`, hence the contradiction only if `α² ≠ 0`; more generally one needs the Poincaré pairing to be
   nondegenerate at `α` on the subspace `𝒮` of silent (2,2)-classes. For a silent `α` with `α² = 0` the criterion is vacuous; whether such a non-algebraic
   silent `α` exists is exactly the unpaid target, so no contradiction can be closed from silence alone in that case.
3. **Corrected statement of 0653 §7.** Replace "n | fixed e·α²" by: under silence and assuming (1), `n | N²·α²`; without silence the fixed integer is
   `N²α² − 2λμ(1 − deg κ)`, `λ = s^*A/h²`, `μ = ∫_fA/h`. The Gysin composite carries Tate twist **+1** (`H¹(S°,J[n]) → H³(U, Λ/n(2)) ≅ H³(U,Λ/n)` over ℂ),
   and `J[n]` need not be replaced by `J_van[n]` for the image to exist — only for the weight-4 piece, where the constant part contributes `Gr₃H³(U)⊗Λ₀ = 0`.
4. The genuine missing input of 0653/0723 is unchanged: a reason producing **global integral lifts** (of any Hodge type, by (d)) of `γ mod n` on actual
   divisors for unbounded `n`.
