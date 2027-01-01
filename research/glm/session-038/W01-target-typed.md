# W01 — The target typed on the original X, and "point identities suffice"

## Assignment
(a) Read how the owner defines cycles / points / words; (b) type the deliverable with every
quantifier; (c) prove in Lean that point identities extend to all actual cycles (and to `B`);
(d) state the corollary `T (cl B) = r (cl B) • cl c ≠ 0` and flag the tension with Astra's
blocking claim. Lean file: `GLMProposed/GLMS38W01.lean` (131 lines, no sorry/axiom/opaque).

## Answer in one sentence (LEAN-UNCHECKED for (b),(c); PROVED-PAPER for (d))
The target is `GLMS38W01.Deliverable V H p` (structure below) and the extension lemma is fully
general — in the owner's setup EVERY element of `codimensionCycles V.X p` IS a finite ℚ-combination
of unit point cycles, by the owner's own linear equivalence `finiteNativeEquiv V p`, so the lemma
`point_identity_extends` needs no extra hypothesis; nothing is missing for the general element.

## Exact statements relied on (file:line, quoted)
* `GSTGeometricRealizationStage2D.lean:42-46`: `noncomputable def codimensionCycles (X : Scheme.{u}) (p : Nat) : Submodule ℚ (AlgebraicCycle X ℚ) where carrier := {Z | Z.support ⊆ {x : X | Order.coheight x = p}}` (+:49 `zero_mem'`, `add_mem'`, `smul_mem'`). So its elements are actual native rational algebraic cycles with support in the coheight-p locus; it is NOT presented as a free space on points.
* `GSTNativeCodimensionCyclePresentation.lean:33-34`: `abbrev CodimensionPoint (X : Scheme.{u}) (p : Nat) := {x : X // Order.coheight x = p}` — "the generic-point coordinate of an irreducible codimension-p subvariety". This is the owner's notion of an ACTUAL codimension-p point (W34 session-037: coheight = codimension because `coheight x = 0 ↔ IsMax x`).
* `:37-47`: `noncomputable def codimensionPointCycle (X) (p) (x : CodimensionPoint X p) : codimensionCycles X p` = `Function.locallyFinsuppWithin.single x.1 (1 : ℚ)`.
* `:51-52`: `abbrev FiniteCodimensionPresentation (X) (p) := CodimensionPoint X p →₀ ℚ`; `:57-61`: `realizeFiniteCodimensionPresentation X p φ := φ.sum fun x q => q • codimensionPointCycle X p x`.
* `GSTClassicalHodgePointKernelOperatorLift.lean:137-144`: `noncomputable def compactCyclePresentationLinearEquiv (X : Scheme.{u}) [CompactSpace X] (p : Nat) : FiniteCodimensionPresentation X p ≃ₗ[ℚ] codimensionCycles X p` (toLinearMap := realizePresentationLinear, left/right inverse proofs `presentation_realizeFiniteCodimensionPresentation`, `realize_presentationOfNativeCycle`).
* `GSTClassicalHodgeCoherentNativeDescent.lean:42-45`: `def finiteNativeEquiv (V : SmoothProjectiveComplexScheme) (p : Nat) : FiniteCodimensionPresentation V.X p ≃ₗ[ℚ] codimensionCycles V.X p` (via `letI : CompactSpace V.X := smoothProjectiveCompactSpace V`); `:47-51` `finiteNativeEquiv_single : finiteNativeEquiv V p (Finsupp.single x q) = q • codimensionPointCycle V.X p x`. CONSEQUENCE (used in W01): the point cycles span the whole submodule — elements ARE finite combinations of point cycles in Lean, not only on paper.
* `GSTProjectiveOverC.lean:75-79`: `structure SmoothProjectiveComplexScheme where X : Scheme ... smooth : Smooth structureMap; projective : ProjectiveOverC X structureMap` (so `V.X : Scheme.{0}`, the original X).
* `GSTGeometricRealizationStage2G.lean:126-137`: `structure HodgeBigradedBettiData (V) where analytification : AnalytificationData V; hodgeBigrading : ∀ p, HodgeBigrading (RationalSingularCohomology analytification (2*p)) (2*p); cycleClass : ∀ p, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2*p)`. Linearity: it is literally a `LinearMap` (`→ₗ[ℚ]`), so `H.cycleClass p (a • Z + b • Y) = a • H.cycleClass p Z + b • H.cycleClass p Y` for free.
* `:103-108`: `noncomputable def rationalHodgeSubspace {VQ} [AddCommGroup VQ] [Module ℚ VQ] {p} (D : HodgeBigrading VQ (2*p)) : Submodule ℚ VQ := ((D.ppComponent).restrictScalars ℚ).comap ...`.
* `GSTClassicalHodgeCycleOperatorNaturality.lean:50-58`: `structure CycleClassOperatorPair (V) (H) (p) where cycleOperator : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p; cohomologyOperator : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] RationalSingularCohomology H.analytification (2*p)` — YES, a linear endomorphism of `E := RationalSingularCohomology H.analytification (2*p)`.
* `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-77`: `structure RealizedFiniteClosedCorrespondence (V) (H) (p) where geometry : FiniteClosedCorrespondence V; cohomologyOperator : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] RationalSingularCohomology H.analytification (2*p); realizes_on_points : geometry.RealizesAmbientOnPoints (H := H) cohomologyOperator`.
* `:204-208`: `abbrev RealizedCorrespondenceWord (V) (H) (p) := List (WeightedRealizedCorrespondence V H p)` with `WeightedRealizedCorrespondence := ℚ × RealizedFiniteClosedCorrespondence V H p` (:199-201). `:256-262`: `noncomputable def realizedWordPair : RealizedCorrespondenceWord V H p → CycleClassOperatorPair V H p | [] => CycleClassOperatorPair.zero | (q,R) :: W => CycleClassOperatorPair.add (CycleClassOperatorPair.smul q R.operatorPair) (realizedWordPair W)`.
* Astra's `GSTSUniversalRead.lean:28-32` (`Bank`): cycles `z i ∈ pulseSet V p ∧ ReducedPair V p (z i)`; `pulseSet` is `GSTNativeActualPulseRange.lean:24`, `ReducedPair` is `GSTSNativeFlux.lean:113`, `birth_two_points` is `GSTSNativeFlux.lean:350`. These are predicates on a FINITE FAMILY of cycles, not a definition of "point"; the owner's point notion remains `CodimensionPoint`.

## Result
(b) Typed target (LEAN-UNCHECKED), `GLMProposed/GLMS38W01.lean:38-51`:
```
structure Deliverable (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop where
  B : codimensionCycles V.X p
  c : codimensionCycles V.X p
  hB : H.cycleClass p B ≠ 0
  hc : H.cycleClass p c ≠ 0
  hcHodge : H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ
  W : RealizedCorrespondenceWord V H p
  hrB : r (H.cycleClass p B) ≠ 0
  point_identity : ∀ x : CodimensionPoint V.X p,
    (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
      r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c
```
"Actual codimension-p point" is quantified as `x : CodimensionPoint V.X p` (owner's subtype) and its
cycle as `codimensionPointCycle V.X p x`; no extra owner predicate exists or is needed. `B` and `c`
are NOT assumed primitive or Hodge (only `cl c` Hodge, as BOSS requires).

(c) Proved in Lean (LEAN-UNCHECKED):
* `pointCycles_span V p : codimensionCycles V.X p ≤ Submodule.span ℚ (Set.range fun x : CodimensionPoint V.X p => (codimensionPointCycle V.X p x : AlgebraicCycle V.X ℚ))` — via `(finiteNativeEquiv V p).surjective`, `finiteNativeEquiv V p φ = realizeFiniteCodimensionPresentation V.X p φ` (`rfl`), `Submodule.sum_mem`, `Submodule.subset_span`.
* `point_identity_extends (T : E →ₗ[ℚ] E) (r : E →ₗ[ℚ] ℚ) (c) (hpoint : ∀ x : CodimensionPoint V.X p, T (H.cycleClass p (codimensionPointCycle V.X p x)) = r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c) (Z : codimensionCycles V.X p) : T (H.cycleClass p Z) = r (H.cycleClass p Z) • H.cycleClass p c` — `Submodule.span_induction` on `pointCycles_span`, using `map_add`/`map_smul` (linearity of `T`, `r`, `H.cycleClass p`) and `add_smul`, `smul_smul`. STRONGEST VERSION: it holds for EVERY `Z : codimensionCycles V.X p`, because the submodule is spanned by point cycles (owner's equivalence). Nothing is missing.
* `realizedWord_point_identity_extends` (same for `T = (realizedWordPair W).cohomologyOperator`), `Deliverable.onRange` (the delivered word equals `r (·) • cl c` on the whole range of `cl`, for all `Z`), and `Deliverable.cohomologyOutput_ne_zero`.

(d) Corollary (PROVED-PAPER; the Lean form is in `cohomologyOutput_ne_zero`): under `h : Deliverable V H p`,
`T_W (cl B) = r (cl B) • cl c` with `r (cl B) ≠ 0` (`hrB`) and `cl c ≠ 0` (`hc`), hence `T_W (cl B) ≠ 0`
(`smul_ne_zero`; `E` is a ℚ-vector space, no zero divisors). So `W` reads `B` with nonzero Hodge output.
Furthermore `onRange` says `T_W (cl Z) = r (cl Z) • cl c` for EVERY actual cycle `Z`, i.e. `r ⊗ cl c`
IS realized on the whole cycle-class range by an owner `RealizedCorrespondenceWord`.
TENSION WITH ASTRA (question, NOT resolved): Astra's `GSTSUniversalRead.lean:92-93`/`:148-149` builds `B` with `cl B ≠ 0` and proves `r (cl B) = 0` for every `r` for which `r ⊗ cl c` is realized. If Astra's "realized" means "there is an owner `RealizedCorrespondenceWord W` with `T_W = r ⊗ cl c` on `range (H.cycleClass p)`", then a `Deliverable` with Astra's `B, c` is IMPOSSIBLE (contradiction), and conversely if a `Deliverable` exists with some `B, c` then it is not Astra's blocked pair. The two are compatible only if Astra's notion is strictly narrower (e.g. requires the identity on ALL of `E`, off-range, or an extra condition on `W`).
QUESTION FOR ASTRA: exactly which class of `(r, W)` does "r ⊗ cl c is realized" range over in the blocking theorem — equality on `range (H.cycleClass p)` only, or on all of `E`, or with an additional restriction on `W` (which)? If "all of `E`": the Deliverable's `W` need not satisfy it (off-range is unconstrained, and BOSS gives no credit off-range), so the blocking theorem does not block the Deliverable.

## Lean file
`GLMProposed/GLMS38W01.lean` — imports `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra`,
`GSTClassicalHodgeCoherentNativeDescent`; header "GLM-PROPOSED — LEAN-UNCHECKED (session 038, W1)";
ends with `#print axioms` for all five theorems. Compile-risk points (no toolchain here):
1. `have heq : finiteNativeEquiv V p φ = realizeFiniteCodimensionPresentation V.X p φ := rfl` — needs unfolding `finiteNativeEquiv` (a `def` with a `letI`) and `compactCyclePresentationLinearEquiv`; the owner's own `compactCyclePresentationLinearEquiv_apply` is proved by `rfl`, so this should hold; fallback `simp [finiteNativeEquiv, compactCyclePresentationLinearEquiv_apply]` with `letI : CompactSpace V.X := smoothProjectiveCompactSpace V`.
2. `AddMemClass.coe_sum`/`AddMemClass.coe_smul` in the `simp only` (Mathlib names; `Submodule.coe_smul` form is used in the repo). Fallback: `Submodule.coe_sum`, `Submodule.coe_smul`.
3. Argument order of `Submodule.span_induction` taken from `GSTAmbientLineChartLaw.lean:128` (`refine Submodule.span_induction ?_ ?_ ?_ ?_ hx`).
4. `smul_ne_zero hscalar hvector` order taken from `GSTClassicalHodgeLocalSeedBareLefschetzExtinction.lean:133`.
5. `AlgebraicCycle V.X ℚ` needs `open AlgebraicGeometry` (added).

## What remains (exact statement, every quantifier)
`∃ V : SmoothProjectiveComplexScheme, ∃ H : HodgeBigradedBettiData V, ∃ p : ℕ, Deliverable V H p` —
i.e. actual `B c : codimensionCycles V.X p`, a read `r : E →ₗ[ℚ] ℚ` and an owner word
`W : RealizedCorrespondenceWord V H p` with `cl B ≠ 0`, `cl c ≠ 0`, `cl c ∈ rationalHodgeSubspace (H.hodgeBigrading p)`,
`r (cl B) ≠ 0`, and the point identity at every `x : CodimensionPoint V.X p`. This W01 only types the target
and proves that point identities suffice (REDUCED: constructing `(V, H, p, B, c, r, W)` is the open input).
Missing input: a positive construction of one `W` realizing `r ⊗ cl c` on the range for an `r` with `r (cl B) ≠ 0`;
whether such exists simultaneously with Astra's blocked `B` is the Astra question above (OPEN).
