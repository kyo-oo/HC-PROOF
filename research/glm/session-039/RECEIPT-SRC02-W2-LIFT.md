# GLM receipt — the integral weight-two Hodge lift on actual modular supports (SRC-02, 0653 §7)

**Session 039, coordination order of 2027-01-02 (Astra / Nidhish).** Branch `glm53/universal-gst-word`.
Source read: `integration/gst-hodge-proof-spine` at `0dd8afd6` — `research/proof-assembly/JOINT_GST_CLOSURE.md`
§11–§17, `gst-auto-runs/2027-01-02-0653-ist.md` §4 and §7, `gst-auto-runs/2027-01-02-0723-ist.md` §2, PR #5.
Original target `GSTHodgeProofSpine.GSTHypothesis` unchanged. SRC-02 unchanged: arbitrary smooth projective
fourfold `X`, primitive rational (2,2) class `α`, `q(Z) = ∫_X α ∪ cl(Z)`; one needs an actual `q`-visible prime
surface without assuming a target cycle.

**Assignment taken:** the integral weight-two Hodge lift on actual modular supports (0653 §7): a modular
presentation `γ mod n = Σ_i G_{S_i}(u_{i,n})` over actual base divisors `S_i ⊂ P³`, with
`u_{i,n} ∈ H¹(S_i°, J[n])` reducing from an integral class. Four workers: (1) supports with moving modulus,
(2) the lift via Picard sections, (3) the saturation audit, (4) an independent original-`X` Gysin check.
Integrator: the GLM coordinator of this chat. Workers 2, 3, 4 delivered reports; worker 1 did not (§7).

**Labels.** `PROVED-PAPER` — a complete paper argument is written in the cited report; no Lean checked it.
`REDUCED` — proved once a named input is supplied. `OBSTRUCTED (witness)` — a checked example shows the
hypothesis can fail. `OPEN` — not settled. `CORRECTION` — a statement in a source document or in a worker
prompt that is wrong as written.

**What was not done, by order.** No Lean file was added or changed in this receipt; no CI was dispatched
("Do not dispatch shared CI"); no other branch was touched. Nothing below is kernel-checked.

## 1. The lift, stated precisely (SRC02-2, `SRC02-2-picard-w2-lift.md` §a)

Fix an actual divisor `S ⊂ P³`, the smooth part `S°` of `S ∩ U`, and the restricted family
`f_S : Y_S := Y ×_{P³} S° → S°` (genus-`g` curves, with the section). `J → U` is the relative Jacobian,
`J[n] = R¹f_*μ_n ≅ (Λ/n)(1)`, `Λ = R¹f_*ℤ`.

* **Leray edge.** `τ_n : H²(Y_S, ℤ) → H¹(S°, J[n])` is the edge map of the Leray spectral sequence of `f_S`
  with coefficients `μ_n`, preceded by `c₁ mod n`.
* **Definition (the hypothesis of 0653 §7).** `u ∈ H¹(S°, J[n])` *reduces from an integral minimal-weight-two
  type-(1,1) class* iff `u = τ_n(β)` for an integral `β` whose transcendental projection `τ(β) ∈ H¹(S°, Λ)`.
  lies in `W₂` and has type (1,1). Equivalently (grade 1, when `Y_S` is smooth projective): `u = τ_n(c₁ A)`
  for an actual line bundle `A` on `Y_S`.
* **Kummer map.** `κ_n : H¹(S°, J[n]) → H¹(S°, J)[n]`, from `0 → J[n] → J →^n J → 0`.

## 2. What is proved about the lift

**Theorem (SRC02-2 §b, PROVED-PAPER).**
1. (Necessity, no grade 1 needed.) For every line bundle `A` on `Y_S`: `κ_n(τ_n(c₁ A)) = 0`, and
   `τ_n(c₁ A) = ∂(σ_A)` is the Kummer class of the normalized relative Picard section `σ_A` of `A`.
2. (Description of the obtained classes.) With grade 1, the classes reducing from an integral type-(1,1)
   class are exactly `∂(Σ_n)`, where `Σ_n` is the image of `Pic(Y_S) → Pic⁰_{Y/S°}(S°)` modulo `n`.
3. (The complement.) The classes with `κ_n(u) ≠ 0` are never reductions of an integral type-(1,1) class.
   They form the group `H¹(S°, J)[n]`. They can only be reached by integral classes whose transcendental
   projection has type (2,0) + (0,2). This is exactly the "non-Picard-section part" of 0653 §7, and it
   confirms that the (1,1) requirement is the exact kernel of `κ_n`, not a cosmetic condition.

`CORRECTION (prompt).` The worker prompt for task (2) suggested that `κ_n` is an isomorphism when
`H⁰(S, J[n]) = 0`. That is false: `H⁰(S, J[n])` is the group of `n`-torsion sections and is irrelevant.
The correct statement is that `κ_n` is an isomorphism exactly when `J(S°)` is `n`-divisible.

## 3. Rigorous obstruction and its scope (SRC02-2 §d, OBSTRUCTED (witness))

Take `g ≥ 3`, a constant curve `C_g`, a smooth plane curve `C ⊂ P²` of degree `d`, and `S° = P² ∖ C`, with the
constant family `C_g × S° → S°`. For every `n | d`:

* `H¹(S°, Λ) = 0`, so there is no integral class in `H¹(S°, Λ)` at all;
* `H¹(S°, J[n]) ≅ (ℤ/n)^{2g}`;
* `τ_n(H²(Y_S, ℤ)) = 0`.

So no nonzero `u` reduces from any integral class, of any Hodge type. **Scope (honest).** This constant family
is not the restriction of the campaign's web to a divisor. The witness shows the lift hypothesis can fail for an
actual family of smooth integral curves with a section. It does not show that it fails for the campaign's webs.
The integrator adds a scope remark. For a web with **constant** Jacobian (trivial monodromy) over
`U = ℙ³ ∖ D` with `D` a smooth surface, the minimal weight-four type-(2,2) class `γ` is zero: `H³(U)` has only
the (2,2) part because `H¹(D, 𝒪_D) = 0`, and `Λ₀` has no (0,0)-part; the criterion is vacuous there. This does
not cover isotrivial webs with nontrivial finite monodromy such as the weighted sextic (§6.3), where `γ` is
nonzero. The non-isotrivial variant in the report is a sketch with one unverified step
(discreteness of the period lattice) and is not claimed.

## 4. Saturation audit (SRC02-3, `SRC02-3-saturation-audit.md`)

* **(a) Quotient formula, PROVED-PAPER.** `Sat L′ / L′ ≅ C′_tors / δ(T_B)` is correct as stated in 0653 §7,
  with the refinement `0 → T_B/(T_B ∩ L) → Sat_B(L)/L → Sat L′/L′ → 0`. Only the second term is a free defect
  visible to the minimal weight-four lift.
* **(b) Odd levels, PROVED-PAPER modulo one standard input** (affine Lefschetz `π₁`-isomorphism for the
  upstairs strata). For odd `n`, in the generic level-`n` principal normal-crossing architecture of 0653 §7,
  every mod-`n` support class of total degree 3 is `δ_n` of a complement class, so
  `H³_D(U, Λ/n) → H³(U, Λ/n)` is zero and restriction to the complement is injective.
* **(b) Even levels `n = 2^k`, OPEN.** The halving at swap-stabilized same-colour strata is unavailable, so a
  2-primary saturation defect at the `μ₂/μ₄` level is not excluded. **No loss for the criterion:** divisibility
  by unbounded odd `n` in a finitely generated group already forces zero. The integrator did not re-verify the
  residue computation of (b); it is recorded as the worker's paper proof with its named input.
* **(c) Denominators, PROVED-PAPER (classification).** For fixed `U`, `Δ`, `deg S`: the torsion exponent `e`,
  the ambient tangency exponent `e₀`, `lcm(m_i)`, the Bezout bound, `α²` and the fixed complement `W_K` are all
  fixed. The only factor growing with `n` is the neutralizing cover degree `d`. No growing lattice denominator
  exists for odd `n`; the criterion can only fail because the hypothesis (integral global lifts on actual
  supports) is false. `CORRECTION (wording, worker):` the "equivalently" clause in §c of the report is loosely
  worded and should be dropped; the conclusion is unaffected.
* **(d) Singular supports, PROVED-PAPER with two precisions.** The 0723 localization is correct:
  `H³_D(U, Λ) → H³_{D_reg}(U ∖ Z, Λ)` is injective by purity, and `H⁴_Z(U, Λ) ≅ H⁰` of the normalised
  codimension-two strata, torsion-free. Precisions: `Z_reg` must mean normalised strata; the global lift across
  the singular stratum is automatic exactly when `H⁰(Z_reg, Λ_ℚ) = 0`, and can fail otherwise.

## 5. Independent original-`X` Gysin check (SRC02-4, `SRC02-4-gysin-check.md`)

* **(a) Gysin composite, PROVED-PAPER, with a twist correction.** The composite is
  `H¹(S°, J[n]) = H¹(S°, Λ/n(1)) → H³(U, Λ/n(2))`. The Gysin map for the codimension-one immersion twists by
  **+1**. `CORRECTION (0653 §7 wording / brief):` the composite is not "cup with the vanishing local system";
  the local system is carried along and the class is cupped with `[S°]`. No sign appears.
  `J[n]` need not be replaced by `J_van[n]`: the constant part lands in a group that is zero because
  `H³(ℙ³) = 0`.
* **(b) Descent to `X`, PROVED-PAPER.** The pushed cycle is an actual codimension-two cycle on the original `X`;
  the exceptional part pushes to zero. With `A = N·π^*α` and the Clemens–Kerr decomposition on `Y`:
  `N·q(Z) = ⟨A, c_{P₀}⟩ + ⟨A, c_{P₁}⟩ + ⟨A, c_{P₂}⟩`. The `P₀` and `P₂` terms are reductions of integral divisor
  products. `P₁` is orthogonal to both; `P₀` and `P₂` are isotropic but not mutually orthogonal.
* **(c) Where the chain stops, REDUCED.** Under source silence every pushed term reads zero and
  `⟨A, P₁ c_i⟩ = 0` exactly. The worker named two gaps before `n | N²·α²` follows: the boundary term and the
  nonvanishing of `α²`. The second is closed in §6.1; the first is input (1) of §8.
* **(d) The 0723 weakening, PROVED-PAPER.** A global integral support class of arbitrary Hodge type pairs with
  `A` only through its type-(1,1) component; that component is a real combination of Chern classes of line
  bundles, so silence kills it. `CORRECTION (0653 §7):` without silence the fixed integer is
  `N²α² − 2λμ(1 − deg κ)` with `λ = s^*A/h²`, `μ = ∫_f A/h`; under silence it is `N²·α²`.

## 6. Integrator findings (PROVED-PAPER, integrator; each argument written here)

### 6.1 The "α² = 0" gap is closed

SRC02-4 observed that the contradiction needs `α² ≠ 0` and that a silent class with `α² = 0` would make the
criterion vacuous. This cannot happen.

*Lemma.* Let `X` be a smooth projective fourfold, `L` a very ample class, and `α` a real (2,2) class with
`⟨α, [W]⟩ = 0` for every prime surface `W ⊂ X`. Then `α` is `L`-primitive, and `∫_X α² > 0` unless `α = 0`.

*Proof.* For two very ample divisor classes `L` and `D`, two general members cut out a smooth connected surface
`W` of class `L·D`, so `⟨α, L·D⟩ = 0`; by linearity this holds for every divisor class `D`. By Poincaré duality
on `H⁶ × H²` this says `L·α = 0`, which is primitivity for `H⁴` on a fourfold. The Hodge–Riemann form is definite
on the primitive (2,2) part; it is positive there (already on the primitive algebraic classes of
`(ℙ¹)⁴`), so `∫_X α² > 0` for `α ≠ 0`. ∎

Consequences. (i) The hypothesis "primitive" of 0653 line 31 is implied by silence, so it is no restriction.
(ii) Under silence `λ = μ = 0` in §5(d) and the fixed integer is `N²·α² ≠ 0`. (iii) The remaining gap in the
original-`X` chain is the boundary term alone, plus the genuine input of §8.

### 6.2 The boundary term is the one structural gap in the original-`X` chain

The modular relation is an equation on the open `U`; the pairing is on compact `Y`. Let `B = ℙ³ ∖ U` with
preimage `V = f^{-1}(B) ⊂ Y`. Then `b_n := P₁A − Σ_i P₁ c_i` is a class on `Y` that dies on `Y_U`, so it comes
from `H⁴_V(Y, ℤ/n(2))`.

*Sharpening (PROVED-PAPER, integrator).* The suggested repair "prove `P₁H⁴(Y) → H³(U, Λ/n)` injective" is not
available in general. For `V` smooth and `β ∈ H²(V, ℤ/n(1))`, the class `i_* β` lies in `P₁H⁴(Y)` as soon as
  (i) `∫_{C_t} β|_{C_t} = 0` for a general fibre `C_t` over `B`, and (ii) `∫_{s(B)} β|_{s(B)} · h = 0`,
and such `β` exist (for instance line bundles on `V` numerically trivial on those fibres). So the boundary
divisor does carry nonzero `P₁`-classes.
*What silence controls.* If `β` is the reduction of `c₁(M)` for a line bundle `M` on `V`, then
`⟨A, i_* β⟩ = N · q(π_* i_* [c₁(M)])`, a reading of an actual surface cycle on `X`, hence zero. Silence does
not control the pairing with residues `β` that do not reduce from a line bundle on `V`.

So the relation must be established as an equality of global classes on compact `Y` (not only of their
restrictions to `Y_U`), or the pairing of `A` with the non-line-bundle boundary residues must be computed for the
actual web. This is input (1) of §8.

### 6.3 Target-specific non-generic web attempt

The order asked for a rigorous obstruction if blocked and an attempt on a target-specific non-generic web.

* Obstruction: §3 (constant family over `ℙ² ∖ C`), with its scope stated.
* The campaign's own non-generic web is the weighted sextic of 0653 §6:
  `X = {z² = u³ + G₆(y)} ⊂ ℙ(1,1,1,1,2,3)`, an all-integral-fibre web with `j = 0` elliptic fibres, where
  the moving-support principle is false and `γ` sits on the singular cone. That is the web tested here.

**Proposition (PROVED-PAPER, integrator).** *On that web, let `D` be the singular cone
`{y₀⁶ + y₁⁶ + y₂⁶ = 0} ∩ U`. Then `Λ|_D` is the constant local system `Λ₀ = H¹(C, ℤ)`, the group
`H¹(D, Λ(1))` is `H¹(E, ℤ) ⊗ Λ₀(1)` (torsion-free, weight zero), and the reduction map
`H¹(D, Λ(1)) → H¹(D, Λ/n(1))` is onto for every `n`. So every mod-`n` class on `D` is the reduction of an
integral minimal-weight-two type-(1,1) class, and its Gysin image lies in the part of `H³(U, Λ)` supported on
the cone.* Here "integral minimal-weight-two type-(1,1) class" is meant as in SRC02-2 §a: an integral class of
`H¹(D, Λ(1))` of weight zero, which by SRC02-2 §a is, up to the fixed Clemens–Kerr denominators and grade 1 on
a resolution, the reduction of an integral type-(1,1) class in the relative `H²`.

*Proof.* `U = {G ≠ 0}` and on the cone `G = y₃⁶`, so `w/y₃ ∈ μ₆` trivializes the order-six monodromy torsor and
`Λ` is constant on `D`. The cone meets the boundary `{G = 0}` exactly where `y₃ = 0`; removing that curve leaves
the affine cone over the smooth sextic plane curve `E`, which is a line bundle over `E` with the vertex as zero
section, so it retracts onto `E`. Hence `H¹(D, ℤ) = H¹(E, ℤ)` and `H²(D, ℤ) = H²(E, ℤ)` is torsion-free; the
Bockstein of `0 → Λ →^n Λ → Λ/n → 0` therefore vanishes on `H¹`, which is the surjectivity of reduction. The
weight is `1 − 2 + 1 = 0`. The Gysin map of the Cartier divisor `D ⊂ U` sends `H¹(D, Λ(1))` to `H³(U, Λ)` and
its image dies on `U ∖ D`. ∎

*Scope.* This verifies the lift hypothesis on the one support where the campaign's `γ` lives, on an actual
all-integral web; it is a consistency check of the singular-support clause of 0653 §7 ("resolve and
prime-to-`n` transfer"). It is not a verification for a silent class: no silent class is known on that `X`,
where `α` is algebraic. Whether the `γ` of a given `α` is a Gysin sum over the cone and the smooth supports
(equivalently, whether the Gysin map of the cone is injective and surjects onto the supported part) is not
settled.

* Degenerate webs, recorded so they are not retried: the trivial web `C × ℙ³ → ℙ³` has `γ = 0` by Hodge type
  (the criterion is vacuous); on a hyperplane support with `π₁(S°) = ℤ/d`, the Kummer map is injective, so
  only `u = 0` reduces from a type-(1,1) class, which is consistent with the vacuity. Conic-bundle webs (quadric
  or cubic fourfold projected from a line) have `Λ = 0`, and the cubic case also has reducible fibres.
* Not done: a non-isotrivial web with positive-genus fibres. **OPEN.**

## 7. Supports with moving modulus

**Worker SRC02-1 did not deliver.** It ran 48 minutes, made no progress for its last 15 minutes and did not
write its file when asked; it was stopped. No report exists. This section is the integrator's reading of the
source; it is not a new result.

* **What the supports are (0653 §4, §7).** Actual divisors of `ℙ³`: smooth transverse hypersurfaces `S` of any
  degree (with `S° = S ∩ U`), transverse normal-crossing unions of them, the reduced images `D₁, D₂` of two
  generic upstairs divisors of the level-`n` cover, and singular supports such as the cones of §5 and §6.
  "Moving modulus" means letting the degree and position of `S` vary with `n`.
* **What moving buys (source, audited in §4(c)).** A fixed `U` gives a uniform torsion exponent for smooth
  transverse `S` of any degree, by affine Lefschetz. No denominator grows with `n` except the cover degree.
  So moving the modulus never produces a growing lattice denominator; the criterion can only fail because the
  integral lifts do not exist.
* **What moving cannot buy (source §5, §6; recorded, not re-verified here).** In the Fermat cubic threefold and
  in the weighted sextic web, the actual `γ` stays nonzero after every smooth transverse cut and lives on a
  singular support. Smooth supports alone are insufficient; the singular supports must be allowed, which is
  why the lift on the cone (§6.3) matters.
* **Integrator addition.** The two non-generic webs where the lift can be computed by hand are settled: the
  trivial web (vacuous) and the weighted sextic (lift holds on the cone support, §6.3). For smooth supports of
  an isotrivial web the monodromy torsor is not trivialized and the computation is different; it was not done.

## 8. Exact remaining inputs

1. **Global form of the modular relation.** Show that, for the actual web, the Gysin presentation of `γ mod n`
   holds as an equality of global classes on compact `Y` (so `b_n = 0`), or compute the pairing of `A` with the
   boundary residues that do not reduce from line bundles on `V`. Without this the pairing on compact `Y` picks
   up the uncontrolled term `⟨A, b_n⟩` (§6.2).
2. **The lift itself (the genuine input, unchanged from 0653 §7).** For unbounded `n`, produce a presentation
   of `γ mod n` as a Gysin sum over actual base divisors `S_i` in which every `u_{i,n}` is global across
   `S_i ∩ Δ` and reduces from an integral class. The type-(1,1) condition may be dropped (0723 line 21,
   §5(d)); by §2 the classes that do not reduce from a type-(1,1) class are exactly those with
   `κ_n(u) ≠ 0`, so the input is equivalent to producing, for unbounded `n`, the presentation with
   `κ_n(u_{i,n}) = 0` or with an explicit (2,0) + (0,2) integral lift of each term.
3. **Singular supports with `H⁰(Z_reg, Λ_ℚ) ≠ 0`.** Produce the vanishing for an actual modular support with
   singularities, or show the residue image is `n`-saturated for unbounded odd `n` (§4(d)).
4. **Even levels.** Decide whether a 2-primary saturation defect exists at swap-stabilized strata. Not needed
   for the criterion (odd `n` suffice).

Given (1) and (2), the chain is: silence gives `q(Z_{i,n}) = 0` for every pushed cycle; the pairing identity
gives `n | N²·α²`; §6.1 gives `N²·α² ≠ 0`; unbounded `n` is a contradiction. So (1) + (2) would prove that no
nonzero silent (2,2) class exists on `X`. This is Hodge-strength, as the campaign's own documents state, and
this receipt does not claim it.

## 9. Ledger

| item | label | who | report |
|---|---|---|---|
| lift stated; Kummer sequence; `κ_n(τ_n c₁ A) = 0` | PROVED-PAPER | SRC02-2 | `SRC02-2-picard-w2-lift.md` §a–b |
| (1,1)-reducible classes = Picard-section Kummer classes | PROVED-PAPER (grade 1 on smooth projective total space) | SRC02-2 | §b |
| complement = classes with `κ_n(u) ≠ 0` | PROVED-PAPER | SRC02-2 | §b(iii) |
| constant-family witness | OBSTRUCTED (witness), not a web | SRC02-2 | §d |
| non-isotrivial variant | sketch, one step unverified | SRC02-2 | §d |
| `Sat L′/L′ ≅ C′_tors/δ(T_B)` | PROVED-PAPER | SRC02-3 | §a |
| odd-`n` support classes are complement classes | PROVED-PAPER modulo affine Lefschetz | SRC02-3 | §b |
| even-`n` saturation | OPEN | SRC02-3 | §b |
| denominator classification | PROVED-PAPER | SRC02-3 | §c |
| singular-stratum localization | PROVED-PAPER, two precisions | SRC02-3 | §d |
| Gysin twist `+1`; `J[n]` vs `J_van[n]` | PROVED-PAPER + CORRECTION | SRC02-4 | §a |
| pushed cycle is an actual cycle on `X`; pairing identity | PROVED-PAPER | SRC02-4 | §b |
| fixed integer without silence | CORRECTION to 0653 §7 | SRC02-4 | §b |
| 0723 weakening (any Hodge type) | PROVED-PAPER | SRC02-4 | §d |
| silence ⇒ primitive ⇒ `α² > 0` | PROVED-PAPER | integrator | §6.1 |
| boundary divisor carries nonzero `P₁`-classes | PROVED-PAPER | integrator | §6.2 |
| global modular relation on compact `Y` | OPEN (input 1) | — | §8 |
| integral lifts on actual supports for unbounded `n` | OPEN (input 2, Hodge-strength) | — | §8 |
| non-generic web: lift holds on the singular cone of the weighted sextic web | PROVED-PAPER | integrator | §6.3 |
| non-generic web: presentation of `γ` over cone plus smooth supports | OPEN | — | §6.3 |
| non-isotrivial web with positive-genus fibres | OPEN | — | §6.3 |
| supports with moving modulus | no worker result; source summary only | integrator | §7 |
