# picard-w2-lift — SRC02-2 (session 039, 2027-01-02)

## Assignment
Make precise, prove or refute the 0653 §7 claim: a modular support class `u ∈ H¹(S, J[n])` that is the
reduction of an INTEGRAL minimal-weight-2 type-(1,1) class (relative `H²` via Clemens–Kerr) is algebraic
(Picard-section data); decide sufficiency for `n | e·α²`; give a rigorous obstruction witness.
Paper level. Vocabulary per BRIEF-SRC02. No Lean, no git writes.

## Answer in one sentence (PROVED-PAPER, reduced to the paid grade-1 theorem; sufficiency REDUCED to one named input; witness OBSTRUCTED)
The implication is TRUE and sharp: `u` reduces from an integral (1,1) class on the total space `Y_S` iff
`u` is the Kummer class of an actual normalized Picard section that extends to a line bundle on `Y_S`
(`κ_n(u) = 0` is NECESSARY, proved without grade-1); the non-Picard-section part `H¹(S,J)[n]` is hit
only by reductions of integral classes of type (2,0)+(0,2), never by (1,1) ones, and it is nonzero in a
constant-family witness, so the lift is a genuine Hodge hypothesis that can fail.

## Result

### (a) The maps (PROVED-PAPER, standard)
Notation: `k = C`, `n` prime to char. `S` an actual divisor in `P³`, `S° := (S ∩ U)_sm` smooth part of the
base support inside the open web locus, `f_S : Y_S := Y ×_{P³} S° → S°` smooth projective family of genus-`g`
curves with section `s`. `J → U` Jacobian, `J[n] := R¹f_* μ_n` (restricted to `S°`), `Λ = R¹ f_* Z` (the
campaign's `V_van`; no constant part for an irreducible-monodromy web). Fix a primitive `ζ ∈ μ_n(k)`.
* **Kummer.** `0 → J[n] → J \xrightarrow{n} J → 0` on `S°` gives
  `0 → J(S°)/nJ(S°) \xrightarrow{∂} H¹(S°,J[n]) \xrightarrow{κ_n} H¹(S°,J)[n] → 0` (exact).
  So `κ_n` is onto with kernel the Kummer image of actual sections; it is an isomorphism iff `J(S°)=nJ(S°)`.
  `H⁰(S°,J[n])` is irrelevant to this (it is nonzero: n-torsion sections), so the hypothesis
  "`H⁰(S,J[n])=0 ⇒ iso`" in the task is wrong as stated; the right hypothesis is n-divisibility of `J(S°)`.
  Via `0 → J → Pic_{Y/S°} → Z → 0` and `H¹(S°,Z)` torsion-free: `H¹(S°,J)[n] ≅ H¹(S°,Pic_{Y/S°})[n]`.
* **Jacobian = `R¹f_*`.** `R¹f_* μ_n = J[n]` fibrewise (`H¹(C,μ_n) = Pic(C)[n] = J[n]`), and
  `J[n] ≅ (Λ/n)(1)` via `1 ↦ ζ`; so `H¹(S°,J[n]) ≅ H¹(S°, Λ/n)(1)`. Bockstein
  `β_n : H¹(S°,J[n]) → H²(S°,Λ)(1)` (from `0 → Λ \xrightarrow{n} Λ → Λ/n → 0`): `β_n(u)=0` iff `u` reduces
  from an integral class of `H¹(S°,Λ)(1)` (no Hodge condition).
* **Leray / edge (transgression).** For `F ∈ {Z, Z/n, μ_n, G_m}` on `Y_S`: `E₂^{p,q}=H^p(S°,R^q f_*F)`,
  `R⁰=Z`, `R¹=Λ`, `R²=Z(-1)` (resp. `μ_n, J[n], μ_n`). Edge map `τ_F : H²(Y_S,F) → E∞^{1,1} ↪ H¹(S°,R¹f_*F)`,
  with `ker τ = E∞^{2,0}` (base classes `f^*H²(S°)`) and the fibre class in `H²/F² = E∞^{0,2}=μ_n(k)`.
  Define `τ_n := τ_{μ_n} ∘ (c₁ mod n, 1↦ζ) : H²(Y_S,Z) → H¹(S°,J[n])`; its image is independent of `ζ`.
  Rationally Deligne degeneration gives `d₂=0`, so `τ_Q ⊗ Q` is onto `H¹(S°,Λ)_Q` and `P¹H²(Y_S)_Q ≅ H¹(S°,Λ)`.
* **"compact `P¹H²` / minimal W2 (1,1)".** CK: `H²(Y_S)_Q = f^*H²(S°) ⊕ P¹ ⊕ Q[F]`, `τ` kills `P⁰,P²` and is
  an isomorphism `P¹ ≅ H¹(S°,Λ)_Q`. Hodge: `H¹(S°,Λ)` has weights in `[2,3]`, `W₂ = im(H¹_c → H¹)`;
  a Gysin `i_* : H¹(S°,Λ)(-1) → H³(U,Λ)` raises weight by 2, `W₂ ↦ W₄`, and `Hom(Q(-1),W₂H¹(S°,Λ))` is the
  type-(1,1) part, matching `Hom(Q(-2),W₄H³(U,Λ)) ∋ γ`. **Definition.** `u` *reduces from an integral minimal-W2
  (1,1) class* iff there is `β ∈ H²(Y_S,Z)` with `τ_n(β)=u` and `τ(β) ∈ W₂H¹(S°,Λ)` of type (1,1)
  (equivalently `β ∈ P¹H²(Y_S,Z)` with (1,1) transcendental projection). By strictness of `τ`, `τ(β)^{2,0}`
  lies in `τ(β^{2,0})`; the (2,0)+(0,2) part of `β` is a base class, so after a fixed denominator `m` the
  (1,1) projection `m·β^{1,1}` is integral with the same `τ`-image: this is 0653's "rational lowest-weight lift,
  grade 1 gives `c₁(A)=m·u`". Hence the definition is equivalent to: `u = τ_n(c₁(A))` for an actual line bundle
  `A` on `Y_S` when `Y_S` is smooth projective (then every integral (1,1) class is algebraic by grade-1).

### (b) The implication — PROVED-PAPER (necessity needs no grade-1; sufficiency uses grade-1 only)
**Grade-1 (repository, paid):** JOINT_GST_CLOSURE.md line 80 (2027-01-02-0353 round): on an actual smooth
projective variety an integral Hodge class of type (1,1) (degree 2) is `c₁` of an actual line bundle
(hyperplane-wave recurrence + analytic carrier polynomialization; divisor polynomialized, subtract `mH`).
Hypothesis: smooth PROJECTIVE total space. (For non-proper `Y_S` one needs the line bundle to be algebraic.)
**Key Fact.** For every line bundle `A` on `Y_S` (any `Y_S`, no properness): `κ_n(τ_n(c₁ A)) = 0`.
*Proof.* `c₁(A) mod n = ∂(A)` in `H²(Y_S,μ_n)` (Kummer on `Y_S`). The edge map is natural in the coefficient
map `μ_n ↪ G_m`, and `R¹f_*μ_n = J[n] ↪ R¹f_*G_m = Pic_{Y/S°}`; so `κ_n(τ_n(∂A))` equals the edge of the image of
`∂(A)` in `H²(Y_S,G_m)`, which is `0` by exactness of `0→μ_n→G_m→G_m→0`. Using `H¹(S°,J)[n]≅H¹(S°,Pic_{Y/S°})[n]`
this is exactly `κ_n`. ∎
**Theorem.** (i) If `u` reduces from an integral (1,1) class in the sense of (a) then `κ_n(u)=0` and
`u = ∂(σ_A)` where `σ_A := [A|_{fibres}]_{deg 0} ∈ J(S°)` is the normalized relative Pic⁰ section of the actual
line bundle `A` (an actual Picard section, algebraic in the base). So the implication holds and the set of
obtained `u` is exactly
`∂(Σ_n)`, `Σ_n := im( Pic(Y_S) → Pic⁰_{Y/S°}(S°) ) mod n ⊂ J(S°)/nJ(S°)`.
(ii) Not every Picard-section Kummer class is obtained: a section `σ ∈ J(S°)` whose relative Brauer class
`d₂^{G_m}(σ) ∈ Br(S°)` is nonzero does not come from `Pic(Y_S)`; if it does, `∂(σ)=τ_n(c₁A)` automatically.
(iii) **The complement** (campaign: "non-Picard-section part") is precisely `H¹(S°,J)[n] ≅ H¹(S°,J[n])/∂(J(S°)/n)`:
the classes with `κ_n(u) ≠ 0`. By the Key Fact these are NEVER reductions of an integral (1,1) class. They are
exactly where the lift fails, and the failure is Hodge-theoretic: if `u = τ_n(β)` for integral `β` with
`κ_n(τ_n β) ≠ 0`, then `β^{1,1}` has `τ(β^{1,1})=0`, i.e. `u` comes from the (2,0)+(0,2) part of `β`
(a class of `H¹(S°, f_*Ω¹_{Y/S})` / `H¹(S°,R¹f_*O)` type via `0 → Λ(1) → R¹f_*O → J → 0`), which is not (1,1).
This confirms 0653's parenthetical "sufficient if ... no (2,0) there": the (1,1) hypothesis is not cosmetic, it is
the exact kernel of `κ_n`. The non-Picard part is not automatically zero (see (d)).

### (c) Sufficiency direction — REDUCED (proved given the named input)
Input I(n): the modular relation `γ mod n = Σ_i i_* u_{i,n}` holds with EVERY `u_{i,n}` reducing from an integral
minimal-W2 (1,1) class on `S_i°`. Given I(n) for an unbounded set of `n` (coprime to the fixed denominators `m`,
`e` below), the 0653 §7 chain is valid:
1. By (b), `u_{i,n} = ∂(σ_{i,n}) = τ_n(c₁ A_{i,n})` for an actual line bundle `A_{i,n}` on `Y_{S_i°}` (after inverting
   `m` mod `n`). So there is an actual relative divisor `D_{i,n}` with class `c₁(A_{i,n})` on `Y_{S_i°}`.
2. Push: `D_{i,n}` extends to a Cartier divisor on `Y` over `S_i` (regular model) and `π_*` gives an actual
   codim-2 cycle `Z_{i,n}` on `X`. Under source silence `q(Z_{i,n}) = 0`. The campaign's "fixed compact α lift"
   (0653 §7: α pulls zero rationally on boundary strata of dim ≤ 3, by grade-1 there) makes the pairing of α with
   `i_* u_{i,n}` equal to `q(Z_{i,n})` up to boundary torsion of exponent dividing a FIXED `e` (torsion of `H⁴_D`,
   boundary strata, singular-fibre corrections). Hence `⟨α, γ mod n⟩ ≡ 0 mod n` up to `e`, i.e. `n | e·⟨α,γ⟩`.
3. `⟨α,γ⟩ = e₀·α²` for a fixed integer `e₀` (fixed compact α lift), so `n | e·e₀·α²` for unbounded `n`, hence
   `α² = 0`, contradicting the true `q`-detector. No degree or count bound.
Quantifier: "every occurring `u_{i,n}`" is needed in this form — the relation is a sum and each term must be
converted into an actual cycle. Per 0723 §2 line 21 the (1,1) requirement itself can be dropped: since α is
(2,2), `⟨α, i_* γ_S⟩ = ⟨α, i_* γ_S^{1,1}⟩` (Hodge orthogonality), and `m·γ_S^{1,1}` is grade-1 algebraic, so any
GLOBAL integral support class (any Hodge type) gives `q`-silence. What is NOT available is a class that is only
integral on the smooth stratum and does not extend (residue obstruction in `H⁴_D(U,Λ)[n]`, 0723 §2).
So: sufficiency is proved modulo the input; the input is a genuine Hodge/global-extension hypothesis, not a
formality — see (d).

### (d) Rigorous obstruction — OBSTRUCTED (witness; every hypothesis checked)
**Witness.** `g ≥ 3`, `C_g` a genus-`g` curve, `C ⊂ P²` a smooth plane curve of degree `d`, `S° := P² \ C`
(smooth affine surface), constant family `Y_S := C_g × S° → S°`, `J = J(C_g)` constant.
1. `H¹(S°,Z) = Hom(H₁,Z) = 0` and `H²(S°,Z) ≅ Z/d` (Gysin for `(P²,C)`: `Z \xrightarrow{d} Z → H³_c → 0`;
   `Pic(S°)=Z/d`, generator `O(1)|_{S°}` with torsion `c₁`). So `H¹(S°,Λ) = H¹(S°,Z)⊗Λ = 0`: there is NO
   integral class in `H¹(S°,Λ)` at all, in particular no minimal-W2 (1,1) class.
2. Exponential sequence `0 → Λ(1) → (O_{S°})^{2g} → J → 0`: `H¹(O)^{2g} ↪ H¹(S°,J) → (Z/d)^{2g} → 0`, and the
   extension splits (divisible kernel). Hence `H¹(S°,J)[n] ≅ (Z/n)^{2g}` for every `n | d`.
3. Every morphism `S° → J` extends to `P²` (J proper without rational curves), so `J(S°)=J(C)`, which is
   divisible; hence `κ_n` is injective and `H¹(S°,J[n]) ≅ H¹(S°,J)[n] ≅ (Z/n)^{2g}` for `n | d`.
4. `H²(Y_S,Z) = H²(C_g) ⊕ (H¹(C_g)⊗H¹(S°)=0) ⊕ H²(S°) = Z ⊕ Z/d`; both generators are `c₁` of actual algebraic
   line bundles (`O(pt×S°)`, `O(1)|_{S°}`). By the Key Fact their images under `τ_n` lie in `ker κ_n = 0`.
   So `τ_n(H²(Y_S,Z)) = 0`, while `H¹(S°,J[n]) ≅ (Z/n)^{2g} ≠ 0`.
Therefore every nonzero `u ∈ H¹(S°,J[n])` is NOT the reduction of any integral (1,1) W2 class (nor of any
integral class whatsoever). This is exactly the "non-Picard-section part" of (b)(iii), here the whole group.
Caveat (honest label): the constant family is not the restriction of a web to a divisor, so the witness shows the
(1,1)-lift hypothesis can fail in general; it does not show it fails for the campaign's webs.
**Non-isotrivial variant (sketch, PROVED-PAPER modulo the lattice-discreteness step).** `B` a smooth complete
curve carrying a non-isotrivial smooth genus-`g ≥ 4` family (complete curves exist in `M_g`, g ≥ 4; take a level
cover), `S = B × P¹`, `Y_S = Y_B × P¹`. Then `H¹(S,J) ≅ H¹(B,J_B)` and from `0 → Λ_B(1) → R¹f_*O → J_B → 0`,
`H²(B,Λ_B(1))=0`: `H¹(B,J_B) ≅ H¹(B,R¹f_*O)/im H¹(B,Λ_B(1)) ≅ H¹(B,Λ_B)^{1,2}/Λ'`, a complex torus of dimension
`h⁰(K_B⊗f_*Ω¹) > 0` once the period projection `Λ'` is discrete (standard Griffiths torus argument — the
unverified step). Its `n`-torsion `(Z/n)^{2h}` consists of non-(1,1)-reducible classes by the Key Fact; here
they ARE reductions of integral classes of type (2,1)+(1,2)/(2,0)+(0,2) on the total space (Deligne degeneration
makes `τ_Q` onto), so this is the "integral lift exists but is not (1,1)" failure mode that 0653 anticipated.

## What remains (exact statement)
* Proved (paper): `τ_n(c₁ Pic(Y_S)) = ∂(Σ_n) ⊂ ker κ_n`; `(1,1)`-reducible `⇔` Kummer class of a normalized
  Picard section extending to a line bundle on `Y_S`; `H¹(S,J)[n]` is the exact obstruction group.
* Remaining input for `n | e·α²` (exactly one): for unbounded `n`, the modular decomposition of `γ mod n` over
  ACTUAL base divisors has every `u_{i,n}` (a) global on the support `S_i` (extends across `S_i ∩ Δ`) and
  (b) the reduction of an integral class; (1,1) may be dropped per 0723 line 21 because α is (2,2).
* Open: whether the campaign's webs force `H¹(S°,J)[n]`-contributions to vanish or to be Hodge-orthogonal to α
  (a Hodge/Higgs test on the actual web, as 0653 says: "not automatic"); the witness shows this is a real condition.
