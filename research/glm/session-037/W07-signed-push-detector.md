# W07 — Check q of the full signed push and all residual components  (GLM session 037)

## Assignment
A.7: what does a detector `q` read on the FULL signed push of DOT's canonical whole-product
correspondence, and on each residual diagonal component? Files: DOT
`research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md` §1, owner
`GSTUniversalResolvedSupportHodge.lean:2638`, new `GLMProposed/GLMS37W07.lean`.

## Answer in one sentence
If `q` kills every residual component `i ≠ p`, the reading of the full signed push is ONE
product, `c p x * q (π (v p))` — the period factor times the reading of ONE pushed cycle — so
the residual components are invisible to `q` (a zero total reading says nothing about their
classes), and when they do push to zero as classes the action is rank one and cyclic only on
fibres of rank ≤ 2.   Labels: model `ABSTRACT-LEAN-UNCHECKED`; A.7 `REDUCED` (to DOT's
statements below, paper-level, not Lean-checked).

## Exact statements relied on (file:line, quoted)
* DOT `2027-01-01-0953-ist.md:11-13` (§1 "**NEW exact canonical whole product phase action**"):
  "Actual cycle class of full C in B×X is cap (f×g)^[Δ_{P^n}], actual projective cell diagonal
  Σ h^i⊗h^{n−i}. All multiplicities included, works even singular B. Push after b*x, degree2p;
  only i=p term integrates, hence ALL actual rational middle cohom
  a_*b^*(x)=d_g^p (∫_X xH^p) · π_*M^p." (:12) and "This is canonical rank-one action, not
  point-compatible phantom; individual selected phase need not have this full operator.
  V=π_*M^p is actual weighted p-cycle, primitive read equals 0923 Q(I)." (:13)
* DOT `2027-01-01-0923-ist.md:19-20,23`: "normalized charge d_g^p/deg(h) q(a_*b*H^p)=q(π_*M^p)
  EXACTLY"; "Q(I)=(-1)^p q(π_* E^p)"; "π_*E^p=(-1)^{p−1}i_*s_{p−c}(N) ... Q(I)=−m^p
  q(i_*s_{p−c}(N))".
* Owner `GSTUniversalResolvedSupportHodge.lean:2638-2648` (namespace
  `GSTNativeExceptionalInteraction`), verbatim signature:
  `theorem proper_blowup_mixed_push {A B : Type*} [CommRing A] [CommRing B] (pull : A →+* B)
  (push : B →+ A) (hProjection : ∀ (a : A) (b : B), push (pull a * b) = a * push b)
  (source center sign : A) (exceptional : B) (c : ℕ) (hExceptional : push (exceptional^c) =
  sign*center) : push (pull source * exceptional^c) = sign * (source*center)`.
* CI-green proof shapes copied: `GLMSingleWord.lean:372-383` (`smulRight_span_le`),
  `:386-399` (`finrank_le_two_of_cyclic_smulRight`).

## What the owner's push pushes
`proper_blowup_mixed_push` pushes a **ring element** (a cycle CLASS) of the source ring `B`
(the blow-up side) — namely the product `pull source * exceptional^c` — along an
**additive** map `push : B →+ A` to the target ring `A`. It is not a cohomology class and not a
correspondence: `pull` is a ring map, `push` is only additive (the file's own comment `:2618`
"A proper blowup pushforward is ADDITIVE, not a ring map"), and the two hypotheses are the
projection formula and the exceptional-power identity `push (exceptional^c) = sign*center`.
It is the mixed exceptional push `ρ_*(ρ*Z · F^c) = (−1)^{c−1} Z·[S]`; it says nothing about a
detector `q`, about the diagonal sum, or about existence of any cycle.

## Result
**Model** (`GLMS37W07.lean`, ℚ-vector spaces): fibre `F`, cycle space `C`, push
`π : C →ₗ[ℚ] F`, components `v : Fin (n+1) → C`, linear coefficients
`c : Fin (n+1) → F →ₗ[ℚ] ℚ` (DOT: `c p = d_g^p • θ`, `θ x = ∫_X x H^p`), full signed push
`pushMap π v c x = ∑ i, c i x • π (v i)` — a sum of rank-one maps `(c i).smulRight (π (v i))`.

(a) `push_apply`: `pushMap π v c x = ∑ i, c i x • π (v i)`; the push is a linear map `F →ₗ[ℚ] F`.
(b) `only_one_component_survives`: `q (π (v i)) = 0` for all `i ≠ p` ⟹
    `q (pushMap π v c x) = c p x * q (π (v p))` (proof: `map_sum`, `Finset.sum_eq_single p`).
(c) `read_needs_both_factors`: under (b), `q (pushMap π v c x) ≠ 0 ↔ c p x ≠ 0 ∧ q (π (v p)) ≠ 0`
    (`mul_ne_zero`). The reading needs the period factor AND a nonzero reading of the one
    pushed cycle; neither is furnished by the construction.
(d) `push_eq_rank_one`: if the residual components push to zero **as classes**
    (`π (v i) = 0`, `i ≠ p`) then `pushMap π v c = (c p).smulRight (π (v p))`.
    `rank_one_span`: then `span ℚ (range (fun k => (push ^ k) z)) ≤ span ℚ (range ![z, π (v p)])`
    for every `z` (self-contained reproof, 14 lines: `smulRight_pow_beta` `W^k β = (f β)^k • β`,
    then `W^(k+1) z = f z • W^k β`). `finrank_le_two_of_cyclic`: cyclic ⟹ `finrank ℚ F ≤ 2`
    under `[FiniteDimensional ℚ F]` (proof shape of the green
    `finrank_le_two_of_cyclic_smulRight`: `Submodule.finrank_mono`, `finrank_top`,
    `finrank_span_le_card`, `Fintype.card_range_le`). So DOT's canonical action cannot be the
    common cyclic word on a fibre of rank ≥ 3 — the F3 phenomenon, for the full operator too.
(e) `reading_independent_of_residual`: two component banks that agree at `p` and are both
    killed by `q` off `p` give the same reading. `zero_reading_nonzero_residual` (explicit
    witness, `p = 1`, `F = ℚ × ℚ`, `q = fst`, `v = ![(0,1),(1,0)]`, `c = ![snd, 0]`):
    `q (v 0) = 0`, `v 0 ≠ 0`, `q (push x) = 0` for every `x`, yet `push (0,1) = (0,1) ≠ 0`.
    Hence under (b) alone a zero total reading does NOT imply the residual classes vanish:
    (b) is about the product only.

**Status of A.7 — `REDUCED`.** The reading of the full signed push is the product of the period
factor `c p x` (DOT: `d_g^p ∫_X x H^p`) and the reading `q (π_* M^p)` of ONE pushed cycle. By
DOT's identity that second factor is the reading of an EXISTING cycle class: 0953:13 says the
primitive read of `V = π_* M^p` equals the 0923 reading `Q(I)`, and 0923:20,23 give
`Q(I) = (−1)^p q(π_* E^p) = −m^p q(i_* s_{p−c}(N))`, a Segre class pushed from the centre.
No new source is introduced, and the action is rank one, hence cyclic only in rank ≤ 2.
Two honest caveats. (i) The task's formula `q (π_* M^p) = −q([W])` is NOT in the notes
verbatim; what DOT writes is the line above, and it is paper-level — no Lean statement in the
repo relates `π_* M^p` to any cycle. (ii) "only i = p term integrates" is a degree argument
(paper-level); it is what makes the residual terms vanish as CLASSES (hypothesis of (d)).
For a single selected phase DOT himself says it "need not have this full operator"; then only
(e) applies and the residual classes are merely `q`-invisible.

## Lean file
`GLMProposed/GLMS37W07.lean` (180 lines, `import Mathlib`, no repo imports, no
`maxHeartbeats`). Theorems: `push_apply`, `only_one_component_survives`,
`read_needs_both_factors`, `smulRight_pow_beta`, `smulRight_span_le`,
`finrank_le_two_of_cyclic_smulRight`, `push_eq_rank_one`, `rank_one_span`,
`finrank_le_two_of_cyclic`, `reading_independent_of_residual`,
`zero_reading_nonzero_residual`; `#print axioms` for each. Defs: `pushMap`, `witC`, `witV`,
`witK`. Every Mathlib identifier used occurs in repo `.lean` files (`LinearMap.sum_apply`,
`LinearMap.smulRight_apply`, `Finset.sum_eq_single`, `Finset.sum_eq_single_of_mem`,
`mul_ne_zero`, `Module.End.mul_apply`, `Fin.sum_univ_two`, `LinearMap.fst/snd ℚ ℚ ℚ`,
`Prod.mk.injEq`, `Submodule.finrank_mono`, `finrank_span_le_card`, `Fintype.card_range_le`,
`finrank_top`).   Label: **ABSTRACT-LEAN-UNCHECKED** (never compiled; the `simp` calls in the
witness and the side-goal order of `Finset.sum_eq_single` are the likeliest failure points).

## Places that supply the wanted cycle under another name
* `GSTUniversalResolvedSupportHodge.lean:2638-2648` — `proper_blowup_mixed_push`: an abstract
  ring identity `push (pull source * exceptional^c) = sign * (source*center)`; supplies no
  detector reading and no existence of a cycle with `q ≠ 0`.
* DOT `0923-ist.md:20,23` — `Q(I) = −m^p q(i_* s_{p−c}(N))`: the reading of an existing Segre
  class supported on the centre (paper-level; conditional on the centre, its normal bundle and
  the Segre class being algebraic — 0923:23 "Otherwise actual normal Segre contact on Z is only
  source, not arbitrary q acquisition").
* DOT `0953-ist.md:13` — `V = π_* M^p` "actual weighted p-cycle" whose reading is the factor
  `q (π_* M^p)`; paper-level, not in Lean.
* No Lean module found that produces `∃ Z, q (H.cycleClass p Z) ≠ 0` from free data (agrees
  with F5).

## Slice audit (S15, 2037 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| `GSTTruncatedWorldCohomologyRing` | 488 | abstract commutative operator ring `Z[H,V]/(H^B, V^A)` (`WorldCohomologyRing`, `worldAct`, Lefschetz element `L`, crown `Z[H,V]/(H^3,V^4)`) acting on `WorldCoef` | No — a formal polynomial quotient named "cohomology ring"; no scheme, no cycle, no `cycleClass`; used by 6 modules (e.g. `GSTClassicalHodgeGeometryFirstTwoGenerator.lean:255`) as combinatorial scaffold | `set_option maxHeartbeats 20000000`; "cohomology" is by name only |
| `GSTClimbInfiniteFamily` | 1223 | ℕ-arithmetic: base-3 digits of `4^K`, `the_act_iff_no_cantorian`, never-firing tower, Bezout pins | No — zero occurrences of Hodge / cycleClass / Krylov / OrbitLaw; used by 4 modules (e.g. `GSTCoherentCosmology.lean:227`) | `set_option maxHeartbeats 20000000`; pure combinatorics, no geometry |
| `GSTGeometricRealizationStage2C` | 326 | native scheme front: `NativeSchemeHodgeRealization` on Mathlib `AlgebraicCycle X ℚ`; `hodge_class_has_native_algebraic_cycle` (:144), `native_hodge_subspace_le_cycleClass_range` (:155), `universal_native_scheme_hodge_of_realization_family` (:186) | Conditional only: the conclusion `hodge ≤ range cycleClass` IS the chart-Hodge shape, but from a SUPPLIED realization family | Hidden hypothesis = structure field `basisCycle_address` (:104-107): a finite bank of genuine cycles whose classes hit every Hodge address — Hodge surjectivity assumed as a field; `hodge_of_native_scheme_fiber_obligation` (:250) assumes the obligation; header :23-29 lists the six unimplemented readings (eligible = smooth projective over ℂ, genuine `H^{2p}`, genuine (p,p), Chow, genuine cycle class, realization certificate); `maxHeartbeats 10000000` |

## Repair notes
None assigned.

## What remains
The surviving statement, with every quantifier: for every smooth projective complex scheme `X`,
every `p : ℕ`, every `H : HodgeBigradedBettiData X`, every `α ∈ rationalHodgeSubspace (H.hodgeBigrading p)`
and every detector `q : RationalSingularCohomology .. →ₗ[ℚ] ℚ` with `q α ≠ 0`, there exists
`Z ∈ codimensionCycles X p` with `q (H.cycleClass p Z) ≠ 0` — i.e. `ChartHodgeStatement X H p`
(F1). DOT's action gives `q (a_* b^* x) = d_g^p (∫_X x H^p) · q (π_* M^p)`; by (c) this is
nonzero only if BOTH factors are nonzero, and nothing in the construction forces
`q (π_* M^p) ≠ 0` for the given `q` or `∫_X x H^p ≠ 0` for the given `x` (DOT 0953:13: "Trapped
arbitrary u may have f_H(u)=0"). The residual components are not controlled by `q` (e). On a
fibre of rank ≥ 3 the canonical action is not cyclic (d), so it cannot alone be the single
cyclic word demanded by `NativeGSTSingleFoldOrbitLaw`. Label for the universal acquisition:
`OPEN`.
