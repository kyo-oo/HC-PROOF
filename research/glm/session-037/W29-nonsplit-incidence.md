# W29 — Nonsplit incidence versus the ambient split-form cancellation (GLM session 037)

## Assignment
Task D.29: "Construct nonsplit incidence avoiding the ambient split-form cancellation." Sources: DOT
`research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md` §4 (:63-:81) and `2027-01-01-0953-ist.md` §7 (:112-:130);
deliverable Mathlib-only `GLMProposed/GLMS37W29.lean`; slice audit S29 (`research/glm/session-037/SLICES.md:281`).

## Answer in one sentence
The nonsplit route defeats itself: the Galois symmetry that makes a node nonsplit (it swaps the two rulings) negates the
contact of every base-defined line, while base-definedness fixes that contact, so the contact is zero
(`nonsplit_contact_zero`) — the node is factorial and has no nonfactoriality signal left to "uncancel" — whereas the
split orientation is precisely the case in which the two base-rational contacts cancel in the total class
(`split_cancellation`), and DOT's only split carrier on arbitrary `X` (the determinant node) is ample-carrier blind.
Labels: **OBSTRUCTED** (nonsplit route; witness = the nonsplit law (b), universal over base-defined lines) ·
**OBSTRUCTED** (split route on an ample carrier; witness = DOT 1023:71, confirmed by W09/W27) ·
**OPEN** + **HODGE-STRENGTH** (a q-visible component bank on arbitrary `X`).

## Exact statements relied on (file:line, quoted)
- `2027-01-01-1023-ist.md:67` — "Over splitting field L|E=O(a,b); contact=a−b. [...] Thus genuine Cl(R)↪Z via a−b,
  torsionfree, Q-Cartier iff zero. No formal/GAGA assumption. If nonsplit Galois orientation swaps rulings any
  κ-defined line has a=b ⇒ factorial at generic ordinary node. Split orientation does not imply nonzero Cl."
- `1023:69` — "If ANY independently actual signed carrier detects α, genuine local nonfactorial prime W maps nonzero to
  unique line ⇒ q(W)≠0 [...] This is rigorous intrinsic local acquisition once signed detector and nonfactoriality paid."
- `1023:71` — "Warning exact apparent breakthrough failure for arbitrary X: [...] Actual W=(p−2 rows,a=c=0) local
  opposite ruling contact ±1, genuine nonfactorial seam. But W full p-row complete cut, scalar H^p, q0. [...] So merely
  constructing determinant/nodal nonfactorial source geometry cannot solve arbitrary-X detector."
- `1023:73` — "Nonsplit ruling interchange forces zero rational contact."
- `2027-01-01-0953-ist.md:80` — "Thus a singular fiber split alone not enough; target component forces genuine
  non-Q-factorial total space."
- `0953:126` — "**Arbitrarily accurate approximation to genuine target-bearing algebraic projector can force
  irreducible monodromy.**"
- `0953:128` — "Thus local approximation fidelity does NOT ensure global spectral factor source even on genuine Hodge
  core with source already existing. Independently audited. This is a specific obstruction not impossibility of all
  approximations."
- `0953:130` — "Actual target-sensitive GLOBAL factor preserving cluster is missing new acquisition, not local
  approximation accuracy."

## Result
**Setup (DOT 1023:67).** `R` = the local ring of an ordinary 3-fold node at the generic point `η_S` of a seam, `κ` its
residue field, `B = Bl_m Spec R`, exceptional `E = Q²` over `κ`. Over a splitting field `L`, line bundles on `E_L` are
`O(a,b)`; the *contact* of a strict transform is `a − b` and `Cl(R) ↪ ℤ` by it (a κ-defined line with `a = b` is
trivial by DOT's H⁰-base-change argument, so its Weil divisor is principal).

**Lemma (b), the nonsplit law.** Let `σ` be the nontrivial element of `Gal(L/κ)` in the nonsplit case. Nonsplit means
`σ` interchanges the rulings, so `σ·O(a,b) = O(b,a)` and the contact `c = a − b` satisfies `σ(c) = b − a = −c`.
A κ-defined line has Galois-fixed class, so `σ(c) = c`. Hence `c = −c`, i.e. `c = 0` and `a = b`.
This is DOT's "factorial at generic ordinary node": every κ-defined Weil divisor has contact zero, so the injection
`Cl(R) ↪ ℤ` has image zero — `Cl(R) = 0`. The same law holds for the higher odd nodes (1023:73).
Lean: `fixed_and_negated_eq_zero`, `nonsplit_contact_zero`, `contact_negated_of_swap`, `nonsplit_rulings_equal`.

**Lemma (d), the split-form cancellation.** When `Q²` is split (has a κ-point) both rulings are κ-defined, with
contacts `+1` and `−1` (more generally `a − b` and `b − a`); their sum in the total class is
`(a − b) + (b − a) = 0`. The two ruling contacts are base-rational and *always* available to cancel.
Lean: `split_cancellation`; the model forms are `split_form` `(X−1)(X+1) = X² − 1` with its two rational points
`1, −1` (split), and `nonsplit_form_no_root` / `nonsplit_form_no_linear_factor`: `X² + 1` has no rational point and no
rational linear factor, so its two rulings (`X ∓ i`) are conjugate and neither is base-defined (nonsplit).

**Consequence for D.29 (OBSTRUCTED).** The "ambient split-form cancellation" is not an accident of the ample carrier;
it is the identity (d) that holds *because* both rulings are base-defined. A nonsplit incidence removes (d) only by
removing the base-defined rulings: by (b) every base-defined contact is then zero, so there is no local Weil prime with
nonzero contact to read. A divisor supported on one ruling of a nonsplit node exists only over `L` (equivalently on the
quadratic cover of the carrier's node), and there the node is split and (d) applies again; its trace down to the base
is a hyperplane class, contact zero. Hence, at a generic node, for every base-defined Weil divisor `D`:
split ⇒ contacts come in cancelling pairs `(c, −c)`; nonsplit ⇒ contact `= 0`. Neither orientation yields a
base-defined, nonzero, uncancelled contact. The split orientation *can* give a nonzero contact (`Cl(R) ≅ ℤ`), but
DOT's only construction on arbitrary `X` with that property — the determinant node `ab − cd = 0` with
`W = (p−2 rows, a = c = 0)`, contact `±1` — has total class a scalar multiple of the ample power and is q-blind
(1023:71); W09 and W27 confirm an ample (split) carrier is blind to every detector killing the ample power. So the two
orientations fail in complementary ways: nonsplit kills the signal *before* cancellation (by (b)), split cancels it
*in* the ambient class (by (d)). No construction of a nonsplit incidence can avoid this, because (b) is a statement
about all base-defined lines, not about a particular carrier.

**HODGE-STRENGTH.** A "q-visible component bank on arbitrary `X`" — for every detector `q` with `q α ≠ 0` a genuine
component `A` with `q([A]) ≠ 0` — is exactly the acceptance target of BRIEF F1 (with `Z := A`, `A ∈ codimensionCycles V.X p`),
which is equivalent to `ChartHodgeStatement V H p`. Success of D.29's underlying goal on arbitrary `X` is therefore the
rational Hodge statement at `(X, p)`; it is not reachable from the node/contact mechanism alone.

**The Eisenstein family (0953:126-128) as an obstruction to "approximate projector" constructions.** DOT's conclusion:
"Arbitrarily accurate approximation to genuine target-bearing algebraic projector can force irreducible monodromy" —
on a smooth affine `U` with compact core `K`, the regular matrices `A_m = P + s_m(A_0 − P)` with `A_0` of characteristic
polynomial `T^n − t` (`t = f − c` a reduced divisor) converge uniformly to the genuine target-bearing projector `P` on
`K`, yet are Eisenstein at a prime divisor, hence irreducible with full monodromy, so every monodromy-invariant — hence
every algebraic — cluster is the whole bundle and its positive-grade trace is zero.
One sentence: an approximation controls only the sup-norm distance on `K`, and that distance is blind to the new divisorial
meridians the Eisenstein construction introduces, so the approximating matrix is free to make the spectral cluster
monodromy-irreducible, in which case the only global algebraic factor is the whole (q-blind) bundle; therefore a
projector-approximation construction must *separately* prove that the target cluster is preserved by monodromy on a
discriminant-free open containing `K` (DOT's "precise conditional acquisition", 0953:130), and that is exactly the
unpaid input. The structural parallel with (b) is exact: in both cases the non-invariant part of a conjugate pair
(the single ruling, the single spectral sheet) carries the signal but is not defined over the base, while the invariant
part (the hyperplane class, the whole bundle) is base-defined but carries zero signal.

## Lean file
`GLMProposed/GLMS37W29.lean` (103 lines, `import Mathlib` only). Label: ABSTRACT-LEAN-UNCHECKED (never compiled).
Theorems: `fixed_and_negated_eq_zero` (a), `nonsplit_contact_zero` (b), `sub_action_of_add`,
`contact_negated_of_swap`, `nonsplit_rulings_equal` (b in ruling form, using additivity of `σ`),
`split_form` (c), `split_form_has_rational_points`, `nonsplit_form_no_root` (c, the sanctioned fallback:
no verified Mathlib route to `Irreducible (X^2+1)` is attested in owner files), `nonsplit_form_no_linear_factor`,
`split_cancellation` (d). Each ends with `#print axioms`. Every tactic/lemma name used (`linarith`, `ring`, `norm_num`,
`rintro`, `simpa`, `congrArg`, `sq_nonneg`, `sub_add_cancel`, `Polynomial.eval_mul/add/X/C/pow/one`) occurs in owner
`.lean` files. No `sorry`/`admit`/`native_decide`/`axiom`/`opaque`/`maxHeartbeats`.

## Places that supply the wanted cycle under another name
- `1023:69` — supplies a genuine local nonfactorial prime `W` with `q(W) ≠ 0` **only under** "any independently actual
  signed carrier detects α" and "signed detector and nonfactoriality paid" (both unpaid; and a nonsplit node never pays
  the second, by (b)).
- `1023:79` — SNC no-triple law `q(B) = Σ_e c_e(B) q(A_e)`: supplies a read component **only under** an independently
  q-visible signed cycle `B` on `W` (unpaid).
- `0953:130` — supplies a coherent extension `Ē` with class agreeing with the target on `K` **only under** a holomorphic
  projector near `K` *and* the target cluster being monodromy-preserved on a discriminant-free `V ⊃ K` (unpaid).
- S29 `GSTClassicalHodgePolynomialTransitionClosure:83` — `∃ Z, cl Z = P(T) (cl [x])`, **only under** a
  `PointClassTransitionKernel`, which already assumes `T` maps every point class into the atomic span.
- Unconditional supplier on arbitrary `X`: none found.

## Slice audit (S29, 8 modules, 1804 lines, `SLICES.md:281`)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTClassicalHodgeLimitlessTwoSlotFailureDichotomy | 305 | embeds finite pure-Hodge windows into the "limitless cosmos" `ℕ →₀ ℚ`; restates the two-slot escape dichotomy (`proper_algebraicFiber_zero_or_limitlessCosmicEscape`); seed + cosmic stability ⇒ `AlgebraicFiber = ⊤` (:275) | No: abstract `AlgebraicFiber` and matrix-unit words; no `codimensionCycles`, no genuine cycle | `hseed : AlgebraicFiber ≠ ⊥` and `hstable` in every two-sheet chart (:276-:282) are unpaid; inherits `proper_algebraicFiber_zero_or_twoSlotEscape`; `maxHeartbeats 50000000` |
| GSTClassicalHodgeTotalSheetMatrixUnit | 187 | forward/backward/total sheet matrix units on integral and rational coefficient squares via Poincaré duality (`totalSheetMatrixUnit_exact` :146) | No: combinatorics of `WorldCoef` arrays | `hf : isWorldPureHodge f`; the "GST word" is a word on coefficient squares — its identification with an operator on genuine cohomology is imported, not proved |
| GSTClassicalHodgeConcreteArsenalConjugation | 217 | identifies `hodgeMatrixUnit i j` on the classical Hodge fiber with the projector/Lefschetz/Poincaré word (`concreteHodgeMatrixUnit_eq` :180) | Fold-supply side only (operators on the Hodge fiber); no cycle | relies on upstream `rankFreeMatrixUnit_eq_lifted_GST_word`, `integralHodgeSquare`; no statement that these words are `RealizedCorrespondenceWord` certificates |
| GSTClassicalHodgeSpectralSeparatorCollision | 208 | no-go engine: a W-stable observable with a cyclic seed in W admits no W-annihilating detector of an eigenvector (:53, :149, :178) | No (contrapositive only) | `hseed` (a point-cycle-class combination touching every sheet) and `hstable` are hypotheses, unpaid |
| GSTClassicalHodgeAugmentedTargetWindow | 267 | adjoins an arbitrary target basis index to the support of `α`; integral square of the augmented window; exact readback (:228) | No | uses upstream `canonicalIntegralPureSquareModel`, `support_coefficient_ne_zero`; the "GST square" is a coefficient array |
| GSTClassicalHodgeGeneratorwiseAtomicStability | 253 | atomic-span stability ⇔ generatorwise ⇔ finite point transitions (:69, :111); kernel ⇒ stability (:148); raw-observable specialisation (:182, :209) | Conditional only | `PointClassTransitionKernel K` assumes `finitePointCycleClassMap p cl φ = T (cl [x])` for every point — i.e. assumes the conclusion; no kernel is constructed for any GST/Lefschetz `T` |
| GSTClassicalHodgeConcreteRankFreeGeneration | 226 | from one nonzero `α` and target `j`, a finite word returns exactly the `j`-th basis vector (:151); every `β` is a rational sum (:177, :199) | No cycle; operator side only | `halpha : alpha ≠ 0` lives on the Hodge fiber, not on cycle classes; the word depends on `j` and includes a rational normalisation `c⁻¹ •` (:145) — "cyclic" here is one word per target, not a single cyclic certificate (BRIEF F3) |
| GSTClassicalHodgePolynomialTransitionClosure | 141 | stability propagates to `P(T)` (:48); isolator kernels (:102); `exists_native_cycle_for_polynomial_point_image` (:83) | Conditional only | requires `K : PointClassTransitionKernel T` (unpaid) and upstream `realizeFiniteCodimensionPresentation`; the `Z` produced is the image of a point class *assumed* already atomic |
All eight set `maxHeartbeats` (10M–50M) and `maxRecDepth 1000000` (owner style; forbidden in GLM files, none used in mine). No `sorry`/`axiom`/`opaque` in the slice.

## What remains
For every `V : SmoothProjectiveComplexScheme`, `H : HodgeBigradedBettiData V`, `p : ℕ`, every
`α ∈ rationalHodgeSubspace (H.hodgeBigrading p)` and every `q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ`
with `q α ≠ 0`, exhibit `Z ∈ codimensionCycles V.X p` with `q (H.cycleClass p Z) ≠ 0`.
By BRIEF F1 this is equivalent to `ChartHodgeStatement V H p` (HODGE-STRENGTH); it is OPEN. Neither orientation of a node
helps: nonsplit ⇒ the base-defined contact is `0` by (b); split on an ample carrier ⇒ q-blind (1023:71). A possible
residual outside D.29 is a *non-ample* split carrier with an independently q-visible signed cycle (DOT 1023:69/79) — the
"independently detected signed carrier" is the surviving unpaid input. The Lean file is uncompiled; its two `simpa`/
`rintro` proofs (`nonsplit_form_no_linear_factor`) are the places most likely to need a CI repair.
