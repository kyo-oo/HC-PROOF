# W28 — Orientation signs on the SNC multi-component transfer (GLM session 037)

## Assignment
Task D.28: check the orientation signs on every sheet — DOT `research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md`
§4 "Multi-component actual SNC smoothing source transfer" (:75-:81); slice audit S28 (`research/glm/session-037/SLICES.md:269`).

## Answer in one sentence
The orientation signs are consistent across DOT's two paragraphs and decide only the TOTAL reading of a signed
cycle (cancellation can make it `0`); the transfer conclusion — an independently detector-visible signed `p`-cycle on
the SNC carrier forces one genuine component `A_i` to be read — is sign-free and follows from ℚ-linearity alone, once the
cycle's contact vector is a coboundary of component potentials and the detector vanishes on ambient classes; the carrier
and the visible cycle are SUPPLIED inputs, not produced.   Label: `REDUCED`

## Exact statements relied on (file:line, quoted)
* `2027-01-01-1023-ist.md:77` "No triple intersections ⇒ dual multigraph forest (tree if connected)."
* `:79` "Tree incidence surjective ⇒ any signed p-cycle's link vector equals rational coefficient combination of actual
  A_i, ambient difference q0. Explicit q law orient tree toward root, A_e union on child side, its class unit contact at
  e and zero other edges. For actual B with contact c_e, q(B)=Σ_e c_e(B)q(A_e). This is new actual multicomponent source
  transfer if any independently signed q-visible topological cycle in W. [...] if all blind, all signed W blind regardless
  coefficients. Need genuinely different carrier."
* `:81` "R² stalk restricts to double-seam contacts c_ij=v_i−v_j, jointly injective, triangle cocycle relations at actual
  triple g-zero. [...] global contact sections give simplicial 1-cocycles of the genuine dual complex (connected strata
  cells), H¹=0 ⇒ coboundaries of component potentials. [...] Therefore ANY independently detector-visible signed p-cycle
  in such W forces one genuine A_i q≠0. [...] This is a substantive positive transfer to arbitrary SNC multicomponents
  with genuine topology, not an assertion such target-visible W exists universally."

## Result
**Setup (abstract).** ℚ-vector spaces `C` (cycles), `F` (classes), `cl : C →ₗ[ℚ] F`, detector `q : F →ₗ[ℚ] ℚ`,
components `A : Fin n → C`, contacts `c : Fin n → ℚ`, signed cycle `B` with `cl B = ∑ i, c i • cl (A i)`.

**1. Where the signs enter.** Exactly two places, both gauge choices.
* Edge orientation ("orient tree toward root"): fixes which side's union is `A_e` and the sign of its unit contact `δ_e`.
  On a tree, for `e' ≠ e` both ends of `e'` lie on the same side of the cut at `e`, so `A_e` has contact `0` at `e'` —
  this is the property making the incidence columns the unit vectors.
* The contact coefficients `c_e(B)`: link numbers of `B` at the seams, signed by the same orientation.

**2. The transfer law is orientation-covariant, not termwise invariant.** `B − ∑_e c_e(B) A_e` has zero link vector at
every seam, hence is ambient and `q`-blind (hypothesis on `q`: "ambient difference q0"), so `q(B) = ∑_e c_e(B) q(A_e)`.
Flipping the orientation at one edge sends `c_e(B) ↦ −c_e(B)` and `A_e ↦ Y₀ − A_e` (the complementary union, contact
`−δ_e`). The identity survives as a whole for every orientation; the single terms do not. In the r-fold form the signs
sit in `c_ij = v_i − v_j` with component potentials `v_i`; reversing a seam swaps `i, j`. Both paragraphs therefore
state the same sign-free conclusion. No sign inconsistency found.

**3. What is sign-free (proved abstractly).**
* (a) `q (cl B) = ∑ i, c i * q (cl (A i))` — `map_sum`, `map_smul`.
* (b) `q (cl B) ≠ 0 → ∃ i, q (cl (A i)) ≠ 0`, equivalently `(∀ i, q (cl (A i)) = 0) → q (cl B) = 0` ("if all blind,
  all signed W blind regardless coefficients"). Only `Finset.sum_eq_zero` is used: signs never enter.
* (c) `|c i| ≠ 0 ↔ c i ≠ 0`: forgetting signs does not change WHICH contacted components are read.
* (c) The total reading is NOT sign-free: `n = 2`, `c = ![1, −1]`, `q (cl (A 0)) = q (cl (A 1)) = 1` gives
  `q (cl B) = 0` with both components read. So (b) has no converse: "some component read" is strictly weaker than
  "`B` visible". DOT's transfer needs the visibility of `B` as INPUT; it cannot manufacture it from the components.
* (d) `pot i − pot j + (pot j − pot k) = pot i − pot k` (the triangle relation at triple points);
  `∑ k ∈ range m, (pot k − pot (k+1)) = pot 0 − pot m` (telescoping; induction on `m`); closed paths sum to `0`;
  along any root-ward path `v`, `∑ (pot (v k) − pot (v (k+1))) = pot (v 0) − pot (v m)`.
  The literal statement "∑_{(i,j) ∈ edges} (pot i − pot j) · r i j = 0" is false for arbitrary `r` (one edge,
  `pot 0 = 1`, `pot 1 = 0`, `r = 1`) and is not used by DOT; it is therefore not stated as a theorem.

**4. Status of D.28: `REDUCED`.** The geometric content of DOT :77/:81 reduces to two named inputs:
  (G1) the signed cycle `B` on the smoothing `W` has contact cocycle equal to a coboundary of component potentials
  (tree: incidence columns unit vectors; r-fold: `H¹(dual complex) = 0` and the Leray kernel computation);
  (G2) the detector `q` vanishes on the image of `H²(W)` ("ambient q0").
Given (G1), (G2), the transfer to a read component is elementary and is the content of the Lean file. I did not check
(G1)/(G2) themselves (Mayer–Vietoris, polar duality `H¹ = 0` at :77, Leray at :81): they are outside D.28 and are
recorded as relied upon, not verified. DOT's own caveat stands: "not an assertion such target-visible W exists
universally" (:81), and the `p = 2` triple case "cannot force cocycle/connectedness" (:81).

**5. Consequence for the target.** The components `A_i` are the SNC cut of a SUPPLIED ample carrier `Y₀ ⊂ X`, and the
visible cycle `B` is SUPPLIED. Producing, for arbitrary `X`, `α`, `q` with `q α ≠ 0`, a read component `A_i` is exactly
the F1 acceptance target, hence equivalent to `ChartHodgeStatement` (`HODGE-STRENGTH`). The transfer itself is not
Hodge-strength: it is a conditional with the Hodge-strength hypothesis in its premise.

## Lean file
`GLMProposed/GLMS37W28.lean` — 162 lines, `import Mathlib` only, no repo imports. Label: `ABSTRACT-LEAN-UNCHECKED`.
Theorems: `signed_reading`, `read_signed_forces_read_component`, `blind_components_blind_cycle`,
`read_expansion_forces_read_component` (packaged with `SignedContactExpansion := ∃ c, cl B = ∑ i, c i • cl (A i)`),
`contact_signs_irrelevant_for_visibility`, `contact_signs_irrelevant_for_reading`, `cancellation_witness`,
`cancellation_witness_inhabited` (concrete: `cl = LinearMap.id`, `q = proj 0 + proj 1`, components `Pi.single i 1`),
`contact_cocycle_identity`, `telescopes_to_zero`, `closed_path_contacts_sum_zero`, `path_contacts_telescope`.
Every Mathlib identifier used occurs in owner `.lean` files (`map_sum`, `map_smul`, `smul_eq_mul`, `Finset.sum_eq_zero`,
`abs_eq_zero`, `Fin.sum_univ_two`, `LinearMap.proj`, `Pi.single`, `fin_cases`, `Finset.sum_range_succ`).
`Finset.sum_range_sub` and `abs_ne_zero` do not occur in owner files and were NOT used. Not compiled; expected axioms
`[propext, Classical.choice, Quot.sound]`.

## Places that supply the wanted cycle under another name
* `GSTClassicalHodgeWeightedCyclicCriterion.lean:145` `exists_native_cycle` — supplies `∃ Z, H.cycleClass p Z = alpha.1`
  from a `WeightedLocalCyclicRealization` whose field `seed_mem_atomic` (:59-62) already places the seed in the
  point-cycle span = `LinearMap.range (H.cycleClass p)` (`GSTClassicalHodgeAtomicSpan.lean:129`).
* `GSTClassicalHodgeCoordinatewiseSeedAssembly.lean:240` — same conclusion from `visible` (:180-185), per-sheet atomic
  combinations; by `GSTClassicalHodgeWeightedCyclicCriterion.lean:73-91` this already puts every live direction in the span.
* `GSTClassicalHodgeGlobalArsenalPropagationCrown.lean:93` `every_hodge_class_has_native_cycle` — from the supplied
  `GlobalArsenalPropagation` (algebraic seed in weight 0 + full matrix-unit orbit algebraic).
* `GSTClassicalHodgeCrossWeightNativePropagation.lean:65,135` — `∃ W, H.cycleClass q W = …` from a SUPPLIED graded cycle
  operator with naturality and a SUPPLIED source cycle `Z`.
* None is unconditional. Unconditional supply of a read cycle on arbitrary `X`: none found in S28.

## Slice audit (S28, 1916 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTClassicalHodgeArsenalNonCircularity | 119 | firewall: with a seed, matrix-unit invariance ⇔ `AlgebraicHodgeSubspace = ⊤` (:57-:76) | No | `hseed : … ≠ ⊥` (:58, :69, :101) is a Hodge-strength input; `:80-:94` is a definitional unfolding |
| GSTClassicalHodgeCyclicRealizationEquivalence | 184 | `LocalCyclicRealization` ↔ `LocalCycleSpectralRealization`; crown `:153-:167` | No (conditional) | hypothesis carries `seed_mem_atomic` (`GSTClassicalHodgeLocalCyclicCriterion.lean:133`) = conclusion for the seed; dead `cre_placeholder_unused : True` (:99) |
| GSTClassicalHodgeIntegralWorldEmbedding | 191 | integralizes the live coordinate vector into a finite integer "GST world"; code projectors | No | bookkeeping on `ShapeCoef`/`codeSectorProj`; never touches `codimensionCycles`; only `alpha ≠ 0` (:156) |
| GSTClassicalHodgeConcreteFailureDichotomy | 177 | if `AlgebraicFiber ≠ ⊤` then `= ⊥` or a concrete `TwoSlotEscape` (:120-:149) | No | `:62-:70` imports `rankFreeMatrixUnit_eq_lifted_GST_word`: the abstract matrix unit IS the GST word (the import the firewall warns about) |
| GSTClassicalHodgeConcreteSheetMatrixUnit | 196 | projector/Lefschetz/projector word = matrix unit on a finite square world (`:153-:164`) | No | coefficient-array identity; `hf : isWorldPureHodge f`, `r.1 ≤ s.1`; no `cycleClass` |
| GSTClassicalHodgeCrossWeightNativePropagation | 202 | graded cycle operator, seed transport, propagation family; `targetCycle_spec` (:135) | No (conditional) | `GradedCycleClassOperatorPair` (:46-58), `PureLefschetzSeedTransport` (:108-120) and the source cycle `Z` are SUPPLIED, never constructed |
| GSTClassicalHodgeWeightedCyclicCriterion | 234 | weighted seed with all-nonzero coefficients; `exists_native_cycle` (:145) | No (conditional) | `seed_mem_atomic` (:59-62) is the Hodge statement for the seed; witness chosen by `Classical.choose` (:121-127) |
| GSTClassicalHodgeCoordinatewiseSeedAssembly | 278 | infinite-field hyperplane avoidance assembles one all-nonzero coefficient vector (:127-159) | No (conditional) | `visible` (:180-185) assumes per-sheet atomic combinations, which already give every live direction in the span |
| GSTClassicalHodgeGlobalArsenalPropagationCrown | 133 | propagation + per-weight arsenal ⇒ `every_hodge_class_has_native_cycle` (:93) | No (conditional) | `GlobalArsenalPropagation` (:57-64): algebraic seed 0 + `orbit_algebraic` (:51-53); by the firewall that IS saturation |
| GSTClassicalHodgeLimitlessCosmicLefschetzPropagation | 202 | combinatorics: `2(q−p)` cosmic Lefschetz steps give `choose(2(q−p), q−p) ≠ 0` (:121-:158) | No | integer "cosmos" identity; never identified with a geometric cycle operator |

Tally: 0/10 feed the target. Six are conditional on a conclusion-shaped hypothesis or supplied operator (rows 2, 6, 7, 8, 9
and the saturation half of 4); four are bookkeeping or combinatorics (1, 3, 5, 10). The genuinely unconditional content of
S28 is linear-algebraic or combinatorial (hyperplane avoidance, binomial coefficients, code projectors) and produces no cycle.

## Repair notes
None assigned.

## What remains
For every smooth projective `X`, `p`, every `α ∈ rationalHodgeSubspace (H.hodgeBigrading p)` and every `q : _ →ₗ[ℚ] ℚ` with
`q α ≠ 0`: produce `Z : codimensionCycles V.X p` with `q (H.cycleClass p Z) ≠ 0` — equivalently (F1) `ChartHodgeStatement V H p`.
DOT's transfer turns into this only if one additionally SUPPLIES, for such `X, p, α, q`: an SNC ample `p`-cut
`Y₀ = ∪ A_i ⊂ X` with transverse smoothing `W ⊂ X × P¹`, a signed `p`-cycle `B` on `W` with `q(B) ≠ 0` whose contact
cocycle is a coboundary (G1), and a detector vanishing on ambient classes (G2). Items G1, G2 and the existence of `B` are
`OPEN`; the sign check itself is complete and consistent.
