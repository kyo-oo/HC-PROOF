# C1 — rational silence (correction round 039b)

Worker C1. Paper level only. No Lean, no git, no sub-agents. Corrects receipt 522ff853 §5(a), §5(d), §6.1 and builds the
restriction statement and the compact detector of 0823 §7.

Labels: PROVED-PAPER (every hypothesis of every invoked theorem checked below) · REDUCED (to a named input) · OPEN ·
FALSE (with counterexample) · WITHDRAWN (a claim of the earlier receipt that I confirm is wrong).

## Assignment

(1) Correct §6.1 for RATIONAL `α`: silence ⟹ `L·α = 0` for every ample `L` ⟹ `∫α² > 0` if `α ≠ 0`; say where rationality is used.
(2) Under silence `α` restricts rationally to zero on every proper support resolution.
(3) The consequence used by 0823 §7: a compact detector `λ ∈ H_c³(U,Λ)` with `⟨γ,λ⟩ = (fixed multiple)·α²`, without assuming the
modular relation on compact `Y`.
(4) Review §5(a) (constant part of `Λ`).

## Answer in one sentence

For a RATIONAL type-(2,2) class `α` on a smooth projective fourfold, source silence implies `L·α = 0` for every ample class `L` and
`∫α² > 0` unless `α = 0` (R1, PROVED-PAPER: hard Lefschetz + grade 1 + Hodge index on rational `NS`), and implies `g*α = 0` for
every morphism `g : Y′ → X` from a smooth quasi-projective `Y′` of dimension `≤ 3` (R2, PROVED-PAPER); these give a compact detector
`λ ∈ H_c³(U,Λ_ℚ)` with `⟨γ,λ⟩ = α²` (over `ℚ`) that annihilates every actual-support class reducing from an integral class of ANY Hodge
type (R4, PROVED-PAPER), so that the modular relation alone yields `n | NM·α²` (R5, REDUCED to the modular relation with integral lifts,
which is the only remaining input); the REAL statements of §6.1 and §5(d) are FALSE (Astra's example re-verified below), and the §5(a)
reasoning "the group is zero because `H³(ℙ³) = 0`" is WITHDRAWN and replaced by R6.

## Notation

`X` smooth projective fourfold over `ℂ`; `α ∈ H⁴(X,ℚ)`, type (2,2). **Source silence**: `⟨α,[W]⟩ := ∫_X α ∪ cl(W) = 0` for every
prime surface `W ⊂ X`. By `ℚ`-linearity silence holds for every codimension-2 cycle on `X` (in particular for every *effective* one).
A surface has class in `H⁴(X)` (codimension 2), a divisor class in `H²(X)`; the pairing `H⁴ × H⁴ → H⁸ ≅ ℚ` is what silence reads.
"Ample class" = ample `ℝ`-divisor class (a positive real combination of ample integral classes). Divisor = `NS(X)_ℚ`-class.
HL = hard Lefschetz; HR = Hodge–Riemann bilinear relations; grade 1 = Lefschetz (1,1) (a PAID result of this campaign; I use it
as a black box and flag it). `π : Y = Bl_{p_i} X → X`, `f : Y → ℙ³`, `U ⊂ ℙ³`, `Y_U = f⁻¹(U)`, `V = Y ∖ Y_U`, `Λ = R¹f_*ℤ`,
`β := π*α ∈ H⁴(Y,ℚ)`, CK projectors `P₀,P₁,P₂` on `H⁴(Y)` and on `H⁴(Y_U)` (algebraic correspondences, so they commute with
restriction to `Y_U`; `P₁` self-adjoint, `P₁ ⊥ P₀, P₂` for the cup pairing — receipt §5(b), taken as given).

---

## R1. Rational silence ⟹ primitive ⟹ positive square — PROVED-PAPER (corrects §6.1; grade 1 and HL are paid inputs)

**Statement.** `X` smooth projective fourfold, `α ∈ H⁴(X,ℚ)` of type (2,2), silent. Then for every ample class `L`:
`L·α = 0` in `H⁶(X,ℚ)`. Hence `α` is `L`-primitive, and `∫_X α² > 0` whenever `α ≠ 0`.

**Proof.**
1. *Reduce to very ample integral `L`.* Every ample `ℝ`-class is `Σ r_j H_j` with `r_j > 0` and `H_j` very ample integral
   (write `L = Σ r_j A_j` with `A_j` ample integral, then `A_j = (1/m_j)(m_j A_j)`, `m_j A_j` very ample by Serre vanishing). The map
   `H²(X,ℝ) → H⁶(X,ℚ)`, `x ↦ x·α`, is linear, so it suffices to prove `H_j·α = 0` for very ample integral `H_j`. Fix such `H` (call it `L`).
2. *The class `Lα`.* `Lα ∈ H⁶(X,ℚ)` (product of rational classes) and it is of type (3,3).
3. *Hard Lefschetz.* `L² : H²(X,ℚ) → H⁶(X,ℚ)` is an isomorphism (`n = 4`, `k = 2 ≤ n`). It is a morphism of rational Hodge structures
   shifting type `(p,q) ↦ (p+2,q+2)`, so it maps `H^{1,1}(X,ℚ)` isomorphically onto `H^{3,3}(X,ℚ)`. Hence
   `b := (L²)^{-1}(Lα) ∈ H²(X,ℚ) ∩ H^{1,1}(X)`, and `Lα = L²b`.
4. *Grade 1.* `N·b ∈ H²(X,ℤ) ∩ H^{1,1}` for the denominator `N`; by Lefschetz (1,1) on the smooth projective `X`, `N·b = c₁(M)` for a
   line bundle `M`, so `b ∈ NS(X)_ℚ` is a rational divisor class.
5. *Silence against cut-out surfaces.* Let `D` be any divisor class and `k ≫ 0` so that `D + kL` is basepoint free. A general member of
   `|L|` and a general member of `|D+kL|` meet in a smooth surface `W` (Bertini, twice), of class `[W] = L·(D+kL)`; if `W` is
   disconnected each component is a prime surface, so `⟨α,[W]⟩ = 0` by silence and linearity. Two general members of `|L|` likewise give
   `⟨α, L²⟩ = 0`. Therefore, for all such `k`,
   `0 = ⟨α, L(D+kL)⟩ = ∫_X (Lα)(D+kL) = ∫_X b·D·L² + k ∫_X b·L³`, and `0 = ⟨α,L²⟩ = ∫_X (Lα)L = ∫_X b·L³`.
   Subtracting: `∫_X b·D·L² = 0` for every divisor class `D` (first for `D` with `D+kL` basepoint free, hence for all `D`).
6. *Hodge index on `NS(X)_ℚ`.* The form `Q_L(x,y) := ∫_X x·y·L²` on `H²(X,ℝ)` is nondegenerate and, by HR for degree 2, negative
   definite on the primitive `(1,1)` part `H^{1,1}_prim(X,ℝ) = ker(L³: H^{1,1} → H⁵)`; also `Q_L(L, x) = ∫ x·L³ = 0` for primitive `x`
   and `Q_L(L,L) = ∫L⁴ > 0`. Hence `NS(X)_ℚ = ℚL ⊕ (NS(X)_ℚ ∩ L^⊥)` is an orthogonal sum on which `Q_L` is nondegenerate (positive on
   `ℚL`, negative definite on the second summand). Step 5 with `D = L` gives `Q_L(b,L) = 0`, so `b` is primitive; step 5 for all `D`
   gives `Q_L(b, D) = 0` for `D ∈ NS ∩ L^⊥`; taking `D = b` (step 4: `b ∈ NS(X)_ℚ`, step 5: `b` primitive) gives `Q_L(b,b) = 0`, and
   negative definiteness on `NS ∩ L^⊥ ⊂ H^{1,1}_prim` forces `b = 0`.
7. Hence `Lα = L²b = 0` for every ample class `L` (step 1): `α` is `L`-primitive (for `H⁴` on a fourfold primitivity is `L·α = 0`).
8. *Positive square.* `α` is real, of type (2,2), and `L`-primitive. HR for `k = n = 4`: the form `∫_X x·ȳ` (no power of `L`) is positive
   definite on the primitive part of `H⁴(X,ℝ)` of type (2,2) (sign `(−1)^{k(k−1)/2} i^{p−q} = +1`). So `∫_X α² = ∫_X α·ᾱ > 0` unless `α = 0`. ∎

**Hypotheses checked.** Hard Lefschetz: `X` smooth projective (holds), `L` the class of an ample line bundle (holds: very ample, step 1),
`k = 2 ≤ n = 4` (holds); defined over `ℚ` and a Hodge-structure morphism (standard). Lefschetz (1,1) (grade 1, PAID): `X` smooth
projective (holds), the class is integral and of type (1,1) (`N·b`, step 4, holds). Bertini: basepoint-free linear systems on a smooth
variety, general members and their intersection smooth (holds for `|L|` very ample and `|D+kL|`, `k ≫ 0`); connectedness is NOT needed
(silence extends to all effective cycles by linearity). Hodge–Riemann / Hodge index: `X` smooth projective, `L` polarizing (ample,
holds), degree `k = 2` with the form `∫xyL^{n−k}` on real primitive classes of type (1,1) — negative definite (holds: `b` and `D` are real
(1,1) and `L`-primitive); degree `k = 4 = n` on real primitive (2,2) classes — positive definite (holds: `α` real, (2,2), `L`-primitive
by step 7). Poincaré duality is used ONLY through `H⁸(X) ≅ ℚ` (integration), never against divisor classes alone. Nothing about
`α² ≠ 0` is assumed.

**Corollary (R1′).** A nonzero silent rational `(2,2)` class is never algebraic. Indeed if `α = Σ m_i [W_i]` were algebraic then
`0 = Σ_i m_i ⟨α,[W_i]⟩ = ∫α²`, contradicting R1. So "no nonzero silent rational class" is equivalent to the Hodge conjecture for
`(2,2)` classes on fourfolds (a nonzero silent class would be a non-algebraic Hodge class). Hodge-strength, as the campaign states.

### R1-Real. Where rationality is used; the real statement is FALSE

The proof of R1 runs verbatim for REAL `α` through step 5, giving a class `b ∈ H^{1,1}(X,ℝ)` with `Lα = L²b` and
`Q_L(b,D) = 0` for all divisor classes `D`. Rationality enters exactly twice:
* **Step 4** needs `b` rational to apply grade 1; a real `(1,1)` class need not be a real combination of divisor classes;
* **Step 6** needs `b ∈ NS(X)_ℚ`; the Hodge index form is nondegenerate on `NS(X)_ℚ` but silence only gives `b ⊥ NS(X)_ℚ`.

For real `b` the conclusion of step 5 is only `b ∈ T^{1,1}(X) := NS(X)_ℝ^⊥ ∩ H^{1,1}(X,ℝ)`, a space of dimension `h^{1,1}(X) − ρ(X)`
on which `Q_L` is negative definite but which need not be zero. Hard Lefschetz is not the obstruction; the obstruction is that divisor
classes do not span the real `(1,1)` classes. The real statement of §6.1 is FALSE (counterexample (a) below); §5(d)'s claim that every real
`(1,1)` class is a real combination of Chern classes of line bundles is FALSE for the same reason. Both are WITHDRAWN.

**Corrected §5(d).** For a rational class `v ∈ H¹(S°, V(1))` of arbitrary Hodge type extending to `β̃ ∈ H²(Ȳ,ℤ(1))` on a smooth projective
compactification: `⟨A, β̃⟩ = ⟨A|_Ȳ, β̃^{1,1}⟩`, and `β̃^{1,1}` is a RATIONAL `(1,1)` class (the `(1,1)` component of a rational class of a
pure Hodge structure is rational), hence a rational combination of `c₁` of line bundles by grade 1. So the 0723 weakening survives for
rational classes. For real classes it fails, and the statement "every real (1,1) class is a real combination of line-bundle Chern classes"
must be deleted. (With R2 below even the Hodge-type discussion becomes unnecessary: see R4.)

---

## R2. Restriction to zero on every proper support — PROVED-PAPER (grade 1 and HL paid inputs)

**Statement.** `X` smooth projective fourfold, `α ∈ H⁴(X,ℚ)` of type (2,2), silent. Let `Y′` be a smooth quasi-projective variety of
dimension `≤ 3` and `g : Y′ → X` a morphism. Then `g*α = 0` in `H⁴(Y′,ℚ)`. (Type (2,2) is needed in dimension 3, where it makes the
HL-inverse a `(1,1)` class; it is not needed in dimensions `≤ 2`.)

In particular, for every closed `Z ⊊ X` of dimension `≤ 3` and every resolution `π′ : Y′ → Z`, `π′*(α|_Z) = (j∘π′)*α = 0`
(`j : Z ↪ X`); ordinary pullback of cohomology classes, no transversality needed.

**Proof.**
* `dim Y′ ≤ 1`: `H⁴(Y′) = 0`.
* `dim Y′ = 2` (connected): `g*α ∈ H⁴(Y′,ℚ) = ℚ·[pt]`, and `∫_{Y′} g*α = ∫_X α ∪ g_*[Y′] = ⟨α, cl(g_*[Y′])⟩`, where `g_*[Y′]` is a
  surface cycle on `X` (`CH²(X)_ℚ`): zero by silence. (For compact `Y′`; the general case follows from the compactification below.)
* `dim Y′ = 3`, `Y′` projective: `g*α` is of type (2,2). HL on the threefold: `L′ : H²(Y′,ℚ) → H⁴(Y′,ℚ)` is an isomorphism for an ample
  `L′` (`n = 3`, `k = 2`, `L^{n−k} = L¹`), of type `(p,q) ↦ (p+1,q+1)`; so `b := (L′)^{-1}(g*α)` is a rational `(1,1)` class and
  grade 1 gives `b ∈ NS(Y′)_ℚ`. For every divisor `D` on `Y′`, by the projection formula for the proper `g` and functoriality of cycle
  classes,
  `∫_{Y′} b·D·L′ = ∫_{Y′} (g*α)·c₁(D) = ∫_X α ∪ g_*c₁(D) = ⟨α, cl(g_*[D])⟩_X = 0`,
  because `g_*[D] ∈ CH²(X)_ℚ` is a surface cycle (`D` has dimension 2 in `Y′`, `dim X − dim Y′ = 1`). So `Q_{L′}(b,D) = 0` for all `D`,
  where `Q_{L′}(x,y) = ∫_{Y′} x·y·L′`. The Hodge index theorem on the threefold (HR, degree 2, `n = 3`): `Q_{L′}` is negative
  definite on the primitive `(1,1)` classes (`ker L′²`), and `NS(Y′)_ℚ = ℚL′ ⊕ (NS ∩ L′^⊥)`. As in R1 step 6, `D = L′` shows `b` is
  primitive and `D = b` shows `Q_{L′}(b,b) = 0`, so `b = 0`, hence `g*α = L′b = 0`.
* `dim Y′ = 3`, `Y′` quasi-projective: take a smooth projective compactification `Ȳ′ ⊃ Y′` (Nagata + Hironaka) and resolve the
  indeterminacy of the rational map `Ȳ′ ⇢ X` (target projective) by blowing up smooth centres inside `Ȳ′ ∖ Y′`, obtaining
  `σ : Ỹ′ → Ȳ′` and a morphism `g̃ : Ỹ′ → X` with `g̃ ∘ σ = g` on `σ⁻¹(Y′)`. The projective case gives `g̃*α = 0`; restricting to
  `σ⁻¹(Y′)` (where `σ` is an isomorphism) gives `g*α = 0`. The dimension-2 quasi-projective case is the same. ∎

**Hypotheses checked.** Hard Lefschetz on `Y′`: `Y′` smooth projective threefold (holds after compactification), `L′` ample (chosen),
`k = 2 ≤ n = 3` (holds). Lefschetz (1,1) (grade 1, PAID): `Y′` smooth projective, `N·b` integral of type (1,1) (holds). Hodge index /
HR on the threefold: `Y′` smooth projective, `L′` polarizing, real primitive (1,1) classes (holds: `b`, `D` are rational (1,1) and
`L′²b = L′·g*α` is killed by `D = L′`; `D − (…)L′` primitive). Projection formula and functoriality of cycle classes for the proper
morphism `g` (holds: `Y′` projective in the main case; `X` smooth so `cl` is defined). Silence is used ONLY against surface cycles
`g_*[D]`, `g_*[Y′]` on `X` — integral effective cycles, so silence for prime surfaces suffices. Resolution of singularities and
compactification: characteristic zero (holds). Purity and strictness are NOT needed for R2 itself; they enter for unions of supports in
R3.

**What is paid and what is assumed.** Paid: grade 1 (on `X`, on `Y′`, and in R1 on `X`), hard Lefschetz (on `X` and `Y′`), HR/Hodge
index (on `X` and `Y′`). Assumed: source silence (prime surfaces), `X` smooth projective, rational `α`. Not used: Hodge type of `α` in
R2 (only for the bookkeeping that `b` is `(1,1)`, which is automatic from HL), the Hodge conjecture, any statement about `X` beyond
smooth projectivity.

---

## R3. Unions of supports: `β` kills every class supported on the boundary — PROVED-PAPER

**Statement.** `Y` smooth projective fourfold, `V ⊂ Y` a closed subset (for the application `V = f⁻¹(ℙ³∖U)`, a Cartier divisor),
`Y_U := Y ∖ V`. Let `α` be a silent rational class on a smooth projective fourfold `X` and `π : Y → X` a morphism. Put `β := π*α`.
Then for every `d ∈ H⁴(Y,ℚ)` with `d|_{Y_U} = 0`: `⟨d, β⟩_Y := ∫_Y d ∪ β = 0`.
The same holds with coefficients `ℤ/n`: for `d ∈ H⁴(Y,ℤ/n)` vanishing on `Y_U`, `⟨d, Nβ⟩ ≡ 0 (mod n)` for the denominator `N` of `β`.

**Proof.** (i) *Log resolution.* By Hironaka there is a proper birational `σ : Ỹ → Y` with `Ỹ` smooth projective, `σ` an isomorphism over
`Y ∖ Sing(V) ⊇ Y_U`, and `Ṽ := σ⁻¹(V)` a simple normal-crossing divisor with smooth components `Ṽ_j` (smooth projective threefolds).
By the projection formula, `⟨d,β⟩_Y = ∫_Y d·β = ∫_Ỹ σ*d·σ*β` (as `σ_*σ* = id`). Replace `Y, V, d, β` by `Ỹ, Ṽ, σ*d, σ*β`; now `σ*d`
vanishes on `Ỹ ∖ Ṽ = Y_U`.
(ii) *`σ*β` vanishes on `Ṽ`.* By R2 applied to the morphism `πσ|_{Ṽ_j} : Ṽ_j → X` (smooth projective threefold), `σ*β|_{Ṽ_j} = 0` in
`H⁴(Ṽ_j,ℚ)` for every `j`. The Mayer–Vietoris spectral sequence of the closed cover `Ṽ = ⋃Ṽ_j` (terms `H^q(Ṽ_{[p]})(−p)`) gives
`H⁴(Ṽ,ℚ) = ker(⊕_j H⁴(Ṽ_j) → ⊕_{i<j} H⁴(Ṽ_i ∩ Ṽ_j))` because `H⁵(Ṽ_i∩Ṽ_j) = 0` (surfaces) and all deeper terms vanish (curves, points).
Hence `σ*β|_Ṽ = 0` in `H⁴(Ṽ,ℚ)`: a class on `Ṽ` is a tuple of classes on the components agreeing on overlaps.
(iii) *Purity for supports (Poincaré–Lefschetz duality with supports).* `Ỹ` is a compact oriented 8-manifold and `Ṽ ⊂ Ỹ` closed, so
`H⁴_Ṽ(Ỹ,ℚ) ≅ H₄(Ṽ,ℚ)` (`Ṽ` compact). The sequence `H⁴_Ṽ(Ỹ) → H⁴(Ỹ) → H⁴(Ỹ∖Ṽ)` shows `σ*d = Gysin(δ)` for some `δ ∈ H₄(Ṽ)`, and the
Gysin map is adjoint to restriction: `⟨Gysin(δ), a⟩_Ỹ = ⟨δ, a|_Ṽ⟩_Ṽ` for every `a ∈ H⁴(Ỹ)`. Therefore
`⟨σ*d, σ*β⟩_Ỹ = ⟨δ, σ*β|_Ṽ⟩_Ṽ = 0`.
(iv) Finite coefficients: identical, with `H⁴(Ṽ,ℤ/n)` the same equalizer (`H⁵(surface, ℤ/n) = 0`) and `N·σ*β|_Ṽ = 0` in
`H⁴(Ṽ,ℤ)` modulo torsion; torsion classes evaluate to zero on integral homology, hence also modulo `n`. ∎

**Hypotheses checked.** Hironaka (characteristic zero; `Y` smooth projective; `V` closed): holds. Projection formula for the proper
birational `σ` (`deg σ = 1`): holds. R2 on each `Ṽ_j`: `Ṽ_j` smooth projective threefold with a morphism to `X`: holds. Vanishing of
`H⁵` on surfaces and of higher cohomology on curves: dimension reason, holds. Poincaré–Lefschetz duality with supports (`Ỹ` compact
oriented, `Ṽ` closed): holds. This replaces the "purity and strictness on the union" step of 0823 §7 by an argument that does not use
weight structures at all; the weight statement "the image of a mixed class in a pure one of different weight is zero" is not needed.

**Remark (why the naive route fails).** One cannot argue "`β|_V = 0` on the resolution, hence `β` pairs to zero with everything supported
on `V`" directly on the singular `V`: the map `H⁴_V(Y) → H⁴(Y)` is not a pairing with `H⁴(V)` via a resolution in a way that makes the
resolution pullback injective; the log resolution + equalizer argument above is what is needed.

---

## R4. The compact detector — PROVED-PAPER (given R1–R3)

**Setup.** Campaign web: `π : Y = Bl_{p_i}X → X`, `f : Y → ℙ³` with section `s`, dense affine `U ⊂ ℙ³`, `Y_U = f⁻¹(U)`, `V = f⁻¹(ℙ³∖U)`,
`β = π*α`, `α` silent rational (2,2). Leray: `P₁H⁴(Y_U,ℚ) ≅ H³(U,Λ_ℚ)` (receipt, taken as given). `γ :=` the class in `H³(U,Λ_ℚ)`
corresponding to `P₁(β|_{Y_U}) = (P₁β)|_{Y_U}` (the CK projectors commute with restriction).

**Statement.**
(a) *Compact side.* `P₀β = 0`, `P₂β = 0`, hence `β = P₁β` on compact `Y`, and `⟨β,β⟩_Y = deg(π)·∫_Xα² = ∫_Xα²` (`deg π = 1`).
(b) *Detector.* Let `I := im(H⁴(Y,ℚ) → H⁴(Y_U,ℚ))` and `I₁ := I ∩ P₁H⁴(Y_U,ℚ) ⊂ H³(U,Λ_ℚ)`. The functional
`ℓ(x) := ⟨c_x, β⟩_Y`, for any lift `c_x ∈ H⁴(Y,ℚ)` of `x ∈ I₁`, is well defined (R3), and `ℓ(γ) = ⟨β,β⟩_Y = α²`. Extending `ℓ`
linearly to `H³(U,Λ_ℚ)` and using Poincaré duality on the smooth quasi-projective threefold `U` (`H_c³(U,Λ_ℚ) ≅ H³(U,Λ_ℚ)^∨`,
via the Weil pairing `Λ ≅ Λ^∨(−1)`) gives `λ ∈ H_c³(U,Λ_ℚ)` with
`⟨x,λ⟩ = ℓ(x)` for `x ∈ I₁`; in particular `⟨γ,λ⟩ = α²`, which is `> 0` if `α ≠ 0` (R1).
(c) *Support classes.* Let `S ⊂ ℙ³` be an actual divisor, `S° = S∩U`, `Ȳ → Y_S := f⁻¹(S)` a resolution, `i : Y_S ↪ Y`,
`β̃ ∈ H²(Ȳ,ℤ(1))` ANY integral class (no Hodge type assumed), `v ∈ H¹(S°,Λ(1))` its Leray image and `G_S(v) ∈ H³(U,Λ(2))` its base
Gysin image (receipt §5(a)). Then `G_S(v) ∈ I₁` with compact lift `c := ρ_*i_*β̃`, and
`⟨G_S(v), λ⟩ = ℓ(G_S(v)) = ⟨c,β⟩_Y = ∫_{Ȳ} β̃ ∪ (πρi)*α = 0`,
by R2 applied to the smooth projective threefold `Ȳ` (its image in `X` has dimension `≤ 3`). The same holds mod `n` for the reduction
of `v`: `⟨G_S(v mod n), Mλ⟩ = 0` in `ℤ/n` for every integer `M`.
(d) *Boundary discrepancy.* For every `b ∈ P₁H⁴(Y,ℤ/n)` supported on `V` (the class `b_n` of receipt §6.2), `⟨b, Nβ⟩ ≡ 0 (mod n)`
(R3 with finite coefficients). So the "boundary term" of receipt §6.2 is zero for this pairing, and no injectivity of
`P₁H⁴(Y,ℤ/n) → H³(U,Λ/n)` is needed.

**Hypotheses checked.** R2 for `g = π∘s : ℙ³ → X` (gives `P₀β = f*s*β = f*(πs)*α = 0`; `ℙ³` smooth projective threefold: holds). For
`P₂β`: `∫_f β ∈ H²(ℙ³,ℚ)` pairs with a general line `ℓ` as `∫_{f⁻¹(ℓ)}β = ⟨α, cl(π_* f*[ℓ])⟩_X = 0` by silence, since
`f*[ℓ] ∈ CH²(Y)` and `π_*f*[ℓ] ∈ CH²(X)_ℚ` are surface classes; hence `∫_fβ = 0` and `P₂β = (s_* − f*κ)∫_fβ = 0` (pullback of cycles
of codimension 2 under a morphism of smooth varieties with relative dimension 1, and functoriality: hold). Alternatively this is the
receipt's `λ = μ = 0`, which also follows from silence alone. R3 for the well-definedness of `ℓ`: holds (`V` closed in the smooth
projective `Y`). Poincaré duality on `U`: `U` smooth (open in `ℙ³`), quasi-projective, `Λ` a local system there (`f` smooth over `U`):
holds; `H_c³(U,Λ)` finitely generated (constructible), so some fixed `M` makes `Mλ` integral. Receipt §5(a) (base Gysin = composite of
Leray edges and Gysin on `Y_U`, functoriality in the Cartesian square): taken as given; it only needs `f` smooth over `U`. R2 on `Ȳ`:
holds. Self-adjointness of `P₁` and orthogonality `P₁ ⊥ P₀,P₂` are used only to write `ℓ(x) = ⟨P₁c_x, P₁β⟩_Y` (the pairing depends only on
the `P₁`-parts) — receipt §5(b), taken as given.

**The exact constant.** Over `ℚ`, `⟨γ,λ⟩ = deg(π)·α² = α²` (`deg π = 1` for the blow-up; the brief's `deg(f₀)` is this degree — if `f₀`
denotes the web map `Y_U → U` it has curve fibres and no degree). The only fixed multiples are `N` (denominator of `α`, making `Nγ`
integral — the CK projectors are integral with fixed denominators) and `M` (denominator of `λ`).

---

## R5. Consequence: the criterion with the compact detector — REDUCED (to INPUT A)

**Statement.** Assume R1–R4 and:
**INPUT A (modular relation with integral lifts, on the open `U` only).** There is an unbounded set of integers `n` such that in
`H³(U,Λ/n)` `N·γ mod n = Σ_i G_{S_i}(u_{i,n})` over actual divisors `S_i ⊂ ℙ³`, where each `u_{i,n} ∈ H¹(S_i°,Λ/n(1))` is the
reduction of an integral class `v_{i,n} ∈ H¹(S_i°,Λ(1))` arising from an integral class `β̃_{i,n} ∈ H²(Ȳ_i,ℤ(1))` on a resolution of
`Y_{S_i}` (ANY Hodge type).

Then `n | N·M·α²` for every such `n`, hence `α² = 0`, hence `α = 0` by R1. So no nonzero silent rational `(2,2)` class exists on `X`.

**Proof.** Pair the relation in `H³(U,Λ/n)` with the integral class `Mλ ∈ H_c³(U,Λ)`: `NM·α² ≡ Σ_i ⟨G_{S_i}(u_{i,n}), Mλ⟩ ≡ 0 (mod n)`
by R4(c); the left side is `⟨Nγ, Mλ⟩ = NM·α²`. Unbounded `n` in a f.g. group force `NM·α² = 0`. ∎

The modular relation is used only as an equality on `U`; it is NOT assumed on compact `Y`. The receipt's inputs (1) (global form of the
modular relation / boundary term) is eliminated by R4(d); its input (2) (integral lifts) remains, in the weaker form where the type-(1,1)
condition is dropped (automatic now, R4(c)).

---

## R6. Review of §5(a): the constant part of `Λ` — over `ℚ` PROVED-PAPER; the receipt's reason WITHDRAWN; finite coefficients corrected

**(i) WITHDRAWN.** Receipt §5(a) / SRC02-4(a): "the constant part lands in a group that is zero because `H³(ℙ³) = 0`" and "`H³(ℙ³) = 0`
… so `J[n]` need not be replaced by `J_van[n]` … harmless". `H³(ℙ³) = 0` does not imply `H³(U) = 0`.

**(ii) Counterexample to the reason.** Let `S ⊂ ℙ³` be a smooth surface of degree `d ≥ 3` and `U = ℙ³ ∖ S`. The Gysin sequence of
the codimension-1 immersion `S ↪ ℙ³` gives `H³(ℙ³) → H³(U) → H²(S)(±1) → H⁴(ℙ³)` with `H¹(S) = 0`, hence
`H³(U) ≅ ker(H²(S) → ℤ)` up to a Tate twist of weight 2 (written `(1)` in the campaign's convention, where `(k)` lowers weight by `2k`;
`(−1)` in Deligne's), i.e. the primitive classes `H²_prim(S)`; nonzero for `d ≥ 3`
(`b₂(S) > 1`: cubic surface `b₂ = 7`, quartic `22`, …). Here `H³(U)` is pure of weight 4 with types (3,1),(2,2),(1,3) and has no
(2,1)/(1,2) part, because `W₃H³(U) = im(H³(ℙ³) → H³(U)) = 0`.

**(iii) Over `ℚ` (PROVED-PAPER).** Let `Λ₀ ⊂ Λ|_U` be the constant sub-local system (trivial monodromy) with fibre a weight-1 Hodge
structure, and `Λ_van,ℚ := Λ₀^⊥` for the Weil pairing, so `Λ_ℚ = Λ₀,ℚ ⊕ Λ_van,ℚ` (orthogonal, monodromy invariant). For a smooth
`U` of dimension 3 and a VHS `V` of weight `w`, `H³(U,V)` has weights in `[3+w, 6+w]`; the minimal-weight piece of `H³(U,Λ₀)` is
`Gr₄H³(U,Λ₀) = Gr₃H³(U,ℚ) ⊗ Λ₀ = im(H³(ℙ³) → H³(U)) ⊗ Λ₀ = 0`.
Hence `Gr₄H³(U,Λ) = Gr₄H³(U,Λ_van)`: over `ℚ` the constant part contributes nothing to the minimal weight-4 piece, in particular
nothing to its type-(2,2) part. (`Λ₀(1)` has types `(0,−1),(−1,0)` and no `(0,0)` part; a weight-4 class in `H³(U)⊗Λ₀` would need
`H³(U)` of weight 3.) The receipt's conclusion survives over `ℚ`; only its reason was wrong.

**(iv) Finite coefficients.** No weight argument is available: `H³(U,ℤ/n)` has no weight filtration, and `H³(U,Λ₀/n) = H³(U,ℤ/n) ⊗ Λ₀/n`
is nonzero in general (example (ii)), so `γ mod n` can have a nonzero constant component.

**Correct finite statement (PROVED-PAPER).** Let `Λ₀,ℤ` be the integral invariant lattice and `Λ_van,ℤ := {v ∈ Λ : ⟨v,Λ₀,ℤ⟩ = 0}`;
both are primitive and `e := [Λ : Λ₀,ℤ ⊕ Λ_van,ℤ]` is finite (the Weil pairing is perfect). Let `γ ∈ H³(U,Λ)` be an integral class
whose rationalization has weight 4. Then its constant component is `e`-torsion: `e·γ` lies in the image of
`H³(U,Λ_van,ℤ) → H³(U,Λ)`. For `n` prime to `e`, `γ mod n` has zero constant component.
*Proof.* The orthogonal projection `π₀ : Λ → Λ₀,ℚ` is defined over `ℤ[1/e]`. By strictness (weights) `π₀(γ_ℚ) ∈ Gr₄H³(U,Λ₀,ℚ) = 0`
(iii), so `π₀(γ) = 0` in `H³(U,Λ₀) ⊗ ℤ[1/e]`, i.e. `e·π₀(γ) = 0`, which says exactly that `eγ` comes from `Λ_van,ℤ`. ∎
**Hypotheses checked.** Weil pairing perfect and monodromy invariant on the fibres (`Λ = H¹` of smooth curves): holds over `U`.
Primitivity of `Λ₀,ℤ` (invariant vectors): holds (`v = nw` invariant forces `w` invariant). Weight range of `H³(U,V)` for smooth `U`
(Deligne): holds; strictness of morphisms of MHS: used only in (iv). Example (ii): Gysin sequence for a smooth divisor (holds),
`b₂(S) > 1` for `d ≥ 3` (Lefschetz: `H²(S) → H⁴(ℙ³)` is surjective with kernel of rank `b₂(S) − 1 ≥ 6`). For the compact detector
the constant part needs no treatment at all: `λ` pairs with all of `H³(U,Λ_ℚ)` and R4(c) kills every lifted support class.

---

## Attempted counterexamples

**(a) Astra's real example — CONFIRMED as a counterexample to the REAL statements; the rational lemma is not contradicted.**
`E` non-CM, `S = E×E`, `t ∈ H^{1,1}(S,ℝ)` with `∫_S t·c = 0` for all `c ∈ NS(S)_ℚ`, `t ≠ 0` (exists: `h^{1,1}(S) = 4`, `ρ(S) = 3` for non-CM `E` by Shioda–Mitani, the intersection form on `H^{1,1}(S,ℝ)` has signature `(1,3)`, so `T^{1,1}(S)` is a line). `X = S×ℙ²`, `h` = hyperplane,
`α = t·h`. Type (2,2): yes. *Silent:* for any surface `W ⊂ X`, write `[W] = a·h² + c_W·h + d` in `H⁴(X) = H⁰(S)h² ⊕ H²(S)h ⊕ H⁴(S)`;
then `c_W = π_{S*}([W]·h) ∈ NS(S)_ℚ` (push-forward of the algebraic 1-cycle `W·(S×H)`), and
`⟨α,[W]⟩ = ∫_X t·h·(a h² + c_W h + d) = ∫_S t·c_W · ∫_{ℙ²}h² = 0` (the other two terms carry `∫h³ = 0`, `∫h = 0`). *Not primitive:*
`(H_S + h)·α = t·h² ≠ 0` because `H_S·t = 0` in `H⁴(S)`. Also `∫_Xα² = ∫_S t² < 0` (`t` primitive, negative definite), so even the
sign claim fails for real classes. *Rational version:* if `t` were rational `(1,1)`, grade 1 on `S` makes `t = c₁(D)`, silence
`∫_S t·c = 0 ∀c ∈ NS(S)` gives `∫D·H_S = 0` (primitive) and `∫D² = 0`, and the Hodge index theorem on the surface kills `D`
numerically, hence `t = 0`. The rational lemma stands.

**(b) Attempts to break R2.**
* Singular `Z`: no effect. R2 is proved for the composite `g = j∘π′ : Y′ → X` from a smooth `Y′`; the singularities of `Z` never
enter, because the only cycles used are `g_*[D]`, which are surface cycles on the smooth `X`.
* `Z` of dimension 3 a divisor: no effect. On a smooth `X` such `Z` is Cartier; if `Z` is smooth then `α|_Z = L′·b` with `b` a rational
divisor class on `Z` and the divisors `D` of `Z` are surfaces of `X`, so silence gives `Q_{L′}(b,D) = 0` directly. Consequence worth
recording: a silent rational `α` restricts to zero on every smooth prime divisor and every smooth prime surface of `X` (R2 with
`g = j`). Weak Lefschetz gives no contradiction: `H⁴(X) → H⁴(Z)` is injective only for hyperplane `Z` of dimension 3 in the degree-3 range,
not in degree 4 (e.g. `H⁴(ℙ⁴) → H⁴(ℙ³) = 0`).
* Silence for prime surfaces only: no effect. Every cycle used (`L·(D+kL)`, `L²`, `g_*[D]`, `g_*[Y′]`) is an effective integral
surface cycle, a non-negative integral combination of prime surfaces.

**(c) A rational silent nonzero `α` on a product fourfold — NONE FOUND; what blocks it.**
On `X = S×ℙ²` a rational `(2,2)` class is `a·h² + s·h + d` with `a,d ∈ ℚ` and `s ∈ NS(S)_ℚ` (grade 1 on `S`). The fibre surfaces
`{pt}×ℙ²` (class `[pt_S]`) read `a`; `S×{pt}` (class `h²`) reads `d`; the surfaces `C×ℓ` (`C ⊂ S` a curve, `ℓ` a line, class `[C]·h`)
read `∫_S s·[C]`, and the Hodge index theorem on `S` kills `s`. Same on `S₁×S₂`: fibres kill `a,d`; `C×C′` and nondegeneracy of the
intersection forms on both surfaces kill the mixed term. On an abelian fourfold any silent class is a non-algebraic Hodge class (R1′).
What blocks a counterexample is exactly R1: a nonzero silent rational class would be `L`-primitive with `α² > 0`, hence non-algebraic
(R1′), i.e. a counterexample to the Hodge conjecture for (2,2) classes on fourfolds. Nothing cheaper can produce one.

---

## What remains (exact inputs)

* **INPUT A (sole remaining input, Hodge-strength, unchanged in nature from receipt §8(2), weakened in form).** For the actual web and
  unbounded `n`: `N·γ mod n = Σ_i G_{S_i}(u_{i,n})` in `H³(U,Λ/n)`, over actual divisors of `ℙ³`, with every `u_{i,n}` the reduction of
  an integral class on a resolution of `Y_{S_i}` — of ANY Hodge type (the type-(1,1) requirement is no longer needed, R4(c)).
* **Paid results used as black boxes:** grade 1 (Lefschetz (1,1)) on `X`, on `Y′`, on `Ȳ`; hard Lefschetz on `X` and on threefolds;
  Hodge index / Hodge–Riemann on `X` and on threefolds; Hironaka; Poincaré–Lefschetz duality with supports; Poincaré duality on `U`.
* **Taken from the receipt as given (not re-verified here):** Leray isomorphism `P₁H⁴(Y_U) ≅ H³(U,Λ)`; the CK projectors are integral
  algebraic correspondences commuting with restriction, self-adjoint, with `P₁ ⊥ P₀,P₂`; base Gysin = composite of Leray edges and
  Gysin on `Y_U` (receipt §5(a)).
* **Eliminated by this report:** receipt §8(1) (boundary term / global modular relation on compact `Y`) — replaced by R4(d).

## Handoff — what the integrator must re-verify

1. R1 steps 5–6: the Bertini cut-out argument and the signature argument that `Q_L` is nondegenerate on `NS(X)_ℚ` (it is NOT a
   restriction of a nondegenerate form argument in general — it uses `L ∈ NS(X)_ℚ` and negative definiteness on the primitive part).
2. R1 step 1 (ample `ℝ`-classes reduce to very ample integral ones) and the claim that the statement is only for ample divisor classes,
   not for general Kähler classes (for which it can fail, e.g. in example (a) with a Kähler class on `S` not in `NS(S)_ℝ`).
3. R2: the projection-formula identity `∫_{Y′}(g*α)c₁(D) = ⟨α, cl(g_*[D])⟩_X` and the degree bookkeeping (`g_*[D] ∈ CH²(X)`); the
   quasi-projective compactification step (indeterminacy locus inside the boundary).
4. R3(ii): the equalizer description of `H⁴(Ṽ)` from the Mayer–Vietoris spectral sequence (`H⁵` of a surface vanishes) — this is the
   step that replaces "purity and strictness"; R3(iii): the adjunction `⟨Gysin δ, a⟩ = ⟨δ, a|_Ṽ⟩` and `H⁴_Ṽ(Ỹ) ≅ H₄(Ṽ)`.
5. R4: the identification of `γ` with `(P₁β)|_{Y_U}` under Leray; that `G_S(v)` has the compact lift `ρ_*i_*β̃` (receipt §5(a)); the
   well-definedness of `ℓ` (R3) and the extension/PD step producing `λ` (non-unique; only its values on `I₁` matter).
6. R6(iv): the primitivity of `Λ₀,ℤ`, the finiteness of `e`, and the strictness step.
7. The degree conventions: surface classes in `H⁴`, divisor classes in `H²`, `g_*` shifts by `2(4 − dim Y′)`.
8. Not proved here and not claimed: INPUT A; anything about real classes beyond the counterexample.
