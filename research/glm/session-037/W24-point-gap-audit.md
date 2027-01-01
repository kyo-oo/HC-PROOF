# W24 — Point agreement versus an arbitrary off-range extension (C.24 audit)  (GLM session 037)

## Assignment
Audit, via `point_gap`, whether point agreement of two cohomology extensions can certify the action of a
freely chosen off-range extension; files `GSTSWordFusion.lean:556-682`,
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:60-90`; slice S12 (`SLICES.md:139-142`).

## Answer in one sentence
Point agreement constrains an operator only on `LinearMap.range cl`; the off-range action of an extension
is free data (the owner's own `point_adjust` installs it as `D - A`, and `transferPair` manufactures a
whole family of point-agreeing operators indexed by the free functional `g`), so for a Hodge class `α` off
the native image no point-level datum determines `q (T α)` — it does exactly when `α` is a cycle class.
Label: `OBSTRUCTED` (witness `GLMS37W24.point_gap`, ABSTRACT-LEAN-UNCHECKED).

## Exact statements relied on (file:line, quoted)
`GSTSWordFusion.lean` (all in `namespace GSTSConstructionField.QuantaFlux.Fusion`; `E`, `U` are the local
notations of `:476-477`; `transferPair` is `:557-560`, its docstring `:556` reads "square-zero transfer on both sides of the cycle-class map"):
```lean
557 def transferPair (g : E →ₗ[ℚ] ℚ) (c : codimensionCycles V.X p) : CycleClassOperatorPair V H p where
559   cycleOperator := (g.comp (H.cycleClass p)).smulRight c
560   cohomologyOperator := g.smulRight (H.cycleClass p c)
569 /-- Agreement on every native point can be extended to exact agreement
570 by a signed pair with zero native action. Only the pointwise license
571 permits this adjustment. It says nothing about canonical action off range. -/
572 theorem point_adjust (D : Module.End ℚ E)
573     (W : RealizedCorrespondenceWord V H p)
574     (R : RealizedFiniteClosedCorrespondence V H p)
575     (matchOn : ∀ x : CodimensionPoint V.X p,
576       (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
577         D (H.cycleClass p (codimensionPointCycle V.X p x))) :
578     ∃ W' : RealizedCorrespondenceWord V H p,
579       (realizedWordPair W').cycleOperator = (realizedWordPair W).cycleOperator ∧
580       (realizedWordPair W').cohomologyOperator = D            -- proof 581-595
599 theorem point_gap (D : Module.End ℚ E) (b : codimensionCycles V.X p)
600     (hit : D (H.cycleClass p b) ≠ 0)
601     (absent : ∀ W : RealizedCorrespondenceWord V H p,
602       (realizedWordPair W).cohomologyOperator ≠ D)
603     (W : RealizedCorrespondenceWord V H p) :
604     ∃ x : CodimensionPoint V.X p,
605       (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) ≠
606         D (H.cycleClass p (codimensionPointCycle V.X p x))     -- proof 607-619
626 theorem failure_split [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
627     (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U) (hz : H.cycleClass p a ≠ 0)
628     (fail : ¬ ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
629       C.seedCycle = a ∧ C.IsKrylovCyclic) :
630     (∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (H.cycleClass p)) ∨
631     ∃ (b c : codimensionCycles V.X p) (g : E →ₗ[ℚ] ℚ),
632       H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0 ∧
633       H.cycleClass p c ∈ U ∧ H.cycleClass p c ≠ 0 ∧
634       (transferPair H p g c).cycleOperator b = c ∧
635       (∀ x, (transferPair H p g c).cycleOperator ((transferPair H p g c).cycleOperator x) = 0) ∧
637       (∀ x, (transferPair H p g c).cohomologyOperator ((transferPair H p g c).cohomologyOperator x) = 0) ∧
639       ∀ W : RealizedCorrespondenceWord V H p,
640         ∃ x : CodimensionPoint V.X p,
641           (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) ≠
642             (transferPair H p g c).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x))
                                                               -- proof 644-678
```
Supporting statements. The letter's only point-coupling, `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean`:
```lean
67  structure RealizedFiniteClosedCorrespondence (V) (H) (p) where
72    cohomologyOperator : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p)
75    realizes_on_points : geometry.RealizesAmbientOnPoints (H := H) cohomologyOperator
```
`GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-236`:
`RealizesAmbientOnPoints K T := ∀ x : CodimensionPoint V.X p, H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))`.
`GSTSOriginalWord.lean:19-22`: `licensed H p A := (∃ W, (realizedWordPair W).cohomologyOperator = A) ∧ ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p), A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)`.
`GSTSWordFusion.lean:480-489` `word_or_native_trap`: either a cyclic certificate from `a`, or `α q b` with
`q α.val ≠ 0`, `q (H.cycleClass p b) = 0` and `∀ g y, licensed H p (g.smulRight y) → q (g.smulRight y (H.cycleClass p b)) = 0`.
`GSTClassicalHodgeAtomicSpan.lean:129-134`: `LinearMap.range (H.cycleClass p) = pointCycleClassSpan p (H.cycleClass p)` (the span of point classes, `:48-51`);
`codimensionCycles` is the free ℚ-space of cycles supported on the coheight-p locus (`GSTGeometricRealizationStage2D.lean:42-46`). So point agreement = agreement on the range (used by the owner at `:611-616`).
Callers: `transferPair`/`point_adjust`/`point_gap`/`failure_split` have no consumer outside `GSTSWordFusion.lean`; its only importer is `GSTSUniversalRead.lean` (which restates `transferPair`, `:116-119`).

## Result
**(i) Free data chosen by `point_adjust`, and what is proved about it.** Given any operator `D` that agrees with a word
`W` on every point class, the theorem builds `S := ⟨R.geometry, R.cohomologyOperator + (D - A), _⟩` (`:582-583`, `A := (realizedWordPair W).cohomologyOperator`)
and returns `W' := (1, S) :: (-1, R) :: W`. The free datum is the cohomology extension `D - A`. What is proved about it: nothing
beyond linearity at point arguments — the whole proof of the letter's point field is `:584-587`:
`rw [R.realizes_on_points x, LinearMap.add_apply, LinearMap.sub_apply]; unfold A; rw [matchOn x, sub_self, add_zero]`.
Its off-range values are never touched; the docstring says so (`:569-571`). The conclusion `:578-580` is (1) equal cycle
operators — true for any `S` because `S.geometry = R.geometry` and `1 • s + (-1) • s = 0` (`:589-591`) — and (2) the tautology that
`W'` realizes `D` exactly (`:592-595`). So `point_adjust` states: *every* point-agreeing extension is a word operator; it is a
realisation statement, not a certification of any off-range action. The gap is already in the structure `:67-76`: one geometry may carry
two different operators (here `R.cohomologyOperator` and `+ (D - A)`); the only coupling is `realizes_on_points`.

**(ii) Dependence on the off-range values of the chosen extension.**
* `point_adjust` `:583`: the extension `D - A` is free; the conclusion depends on its off-range values only in the trivial sense that the
  conclusion *is* `D` (`:580`). It yields no invariant: two extensions agreeing on points give two different words.
* `transferPair` `:559-560`: for ANY functional `g` the pair `((g ∘ cl).smulRight c, g.smulRight (cl c))` satisfies `cycleClass_natural`
  (`:561-564`). Functionals `g, g̃` agreeing on `range cl` give the SAME cycle operator but cohomology operators that only point-agree;
  their difference at `y` is `(g y - g̃ y) • cl c`, arbitrary off the range. The off-range action is exactly the free part of `g`.
* `failure_split` `:655-662`: the witness `g := (r (cl b))⁻¹ • (r - (r (cl c) / q (cl c)) • q)` is pinned at two points only,
  `gb : g (cl b) = 1`, `gc : g (cl c) = 0`; all other values (including on the off-range Hodge part of `U`) are whatever `r`, `q` give.
  Every conclusion (`:663-677`) uses only the trapped cycle data (`hb`, `nz`, `inside : H.cycleClass p c ∈ U` at `:652`, `live`) and the two values `gb`, `gc`: the cycle-operator laws `:664-667`,
  square-zero of the cohomology operator `:668-670`, and `absent` `:673-677` (licensed because `g x • cl c ∈ U` for every `x`, then `trap g (cl c)`).
  Hence the STATEMENT is invariant under off-range changes of `g` — precisely because none of its conclusions is an off-range assertion.
* `point_gap` `:599-606`: `absent` is a statement about the FULL operator `D`; the conclusion is pointwise. With `point_adjust` it is the
  equivalence "`D` is a word operator iff `D` agrees with some word operator on every point". The direction needed for a certification
  (point agreement ⇒ a prescribed off-range value) is the one it does not give, and it is false: `GLMS37W24.point_gap`.
Conclusion: no theorem of the block certifies an off-range fibre action; each is either pointwise or invariant under the free off-range data.

**(iii) Status of C.24: `OBSTRUCTED`.** Point agreement cannot certify an off-range fibre action. Witness (abstract): `T := f.smulRight α`,
`T' := 0` agree on `range cl` and `q (T α) = f α * q α ≠ 0 = q (T' α)`. By `gap_closes_iff_algebraic` / `value_determined_iff_algebraic`
the only classes at which point agreement determines the action are the algebraic ones `α ∈ LinearMap.range cl`; for Hodge `α` that
membership is the chart Hodge statement at `α` (BRIEF F1). So any procedure that "adjusts on points and extends freely off range"
(`point_adjust`) has an undetermined action on every Hodge class that is not a cycle class — and the certificate `word_hodge`
(`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:56-58`) is exactly such an off-range assertion (`cohomologyOperator α.1 ∈ U` for all Hodge `α`).

Abstract law (ℚ-spaces `C F`, `cl : C →ₗ[ℚ] F`, `PointAgreeing cl T T' := ∀ x ∈ LinearMap.range cl, T x = T' x`):
* Step 1 `exists_detector_vanishing_on_range`: `α ∉ range cl → ∃ f, (∀ x ∈ range cl, f x = 0) ∧ f α ≠ 0` (Mathlib `Submodule.exists_dual_map_eq_bot_of_notMem`, owner shape `GSTRelativeGramTrace.lean:102-109`).
* (a) `point_gap`: `α ∉ range cl → q α ≠ 0 → ∃ T T', PointAgreeing cl T T' ∧ q (T α) ≠ q (T' α)`.
* (b) `off_range_undetermined`: `¬ ∀ T T', PointAgreeing cl T T' → q (T α) = q (T' α)`; and `off_range_value_undetermined`: `∃ T T', PointAgreeing ∧ T α ≠ T' α`.
* (c) `gap_closes_iff_algebraic`: `(∀ T T', PointAgreeing cl T T' → q (T α) = q (T' α)) ↔ α ∈ range cl` (given `q α ≠ 0`); `value_determined_iff_algebraic`: same with `T α = T' α`.
* (d) `extension_is_free_data`: `α ∉ range cl → ∃ D, (∀ x ∈ range cl, D x = 0) ∧ D α ≠ 0` (detector-free; `D = f.smulRight α`, `f (D α) = f α * f α ≠ 0`).
* `gap_is_off_range`: for a point-agreeing pair, `T - T'` vanishes on the range and `q (T α) - q (T' α) = q ((T - T') α)`: the gap is the off-range reading of the owner's `D - A`.
Proof of (a): `T x = f x • α`, zero on the range; `q (T α) = q (f α • α) = f α * q α ≠ 0` by `mul_ne_zero`; (c) `←` is `hag α hα`, `→` is (b) contrapositive; (d) as stated.

## Lean file (if any)
`GLMProposed/GLMS37W24.lean` (144 lines, `import Mathlib` only, `#print axioms` on all eight theorems). Label: ABSTRACT-LEAN-UNCHECKED.
Every Mathlib name occurs in owner files: `Submodule.exists_dual_map_eq_bot_of_notMem` (`GSTRelativeGramTrace.lean:103`, finite-free context, `inferInstance` = `Module.Free ℚ F`),
`Submodule.mem_bot` (`:109`), `LinearMap.smulRight`/`_apply` (`GSTSWordFusion.lean:559`, `:664`), `map_smul`, `smul_eq_mul` (`:564`, `:658`), `LinearMap.sub_apply` (`:585`), `mul_ne_zero`, `map_sub`, `map_zero`, `zero_smul`, `LinearMap.zero_apply`, `sub_self`.

## Places that supply the wanted cycle under another name
None found in the audited block or in S12. `failure_split` exhibits `c` with `H.cycleClass p c ∈ U ∧ ≠ 0` (`:632-633`) only inside a disjunction
whose other side is `∃ α, α.val ∉ LinearMap.range (H.cycleClass p)`, and only after `native : α.val ∈ LinearMap.range (H.cycleClass p)` (`:647-652`)
— i.e. conditional on the chart Hodge statement at the trapped class `α`. No unconditional `∃ Z, q (H.cycleClass p Z) ≠ 0` for a prescribed `α`.

## Slice audit (S12 — `SLICES.md:139-142`, 2 modules, 2000 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| `GSTWorldCosmology.lean` | 479 | Combinatorial carrier `ℕ × ℕ → ℤ` (completed `CompletedCosmos`, finite-support `CompactCosmos`), windows `observe`/`extendWindow`/`restrictWindow`, `cosmicObservationEquiv`, axis shifts `cosmicDigitShift`/`cosmicCarryShift` and their finite charts `digitShiftN`/`carryShiftN`, commuting/extinction laws, the 4×3 wave chart as one finite observation (`twelve_cell_is_native_chart` :403). Imports `Mathlib`, `waves.GSTWaveCohomology`. | No geometric input. 19 importers incl. `GSTClassicalHodgeFiniteSupportChart.lean:6`, `GSTClassicalHodgeSquareStrandLocalization.lean:4` (S24); the latter references `digitShiftN`/`carryShiftN`/`WorldCoef` (12 hits), the former none. Supplies no cycle class, no Hodge class, no cohomology of a scheme. | Docstring `:11` "No geometric interpretation is assumed." `set_option maxHeartbeats 10000000`, `maxRecDepth 1000000` (`:16-17`; owner file). No `sorry`/`axiom`/`native_decide`. |
| `GSTGradedWorldAlgebra.lean` | 1521 | Degree `C + d` on rectangular worlds, sector projectors (:26-80), spectral polynomial `worldKunnethPoly` and `worldKunneth_projector_polynomial` (:127-214), `graded_world_crown` (:216); unbounded `cosmicDegree`/`cosmicCharge`/`cosmicTateFold` (:257-370); `CausalHodgeCell` := triple `(cohomologicalDegree, leftWeight, rightWeight : ℕ)` (:404-409) with derived `charge`/`weight`/`purityGap`, tensor and monodromy laws (:411-870); abstract `CoupledPacket A`, `baseBoundaryModule`, curvature readouts over an arbitrary ring (:874-1521). | Only as vocabulary: `HCProof.lean:394-398` `#check`s five names; `HodgeConjecture.lean:16` imports it. Zero occurrences of `SmoothProjectiveComplexScheme`, `cycleClass`, `rationalHodgeSubspace`, `codimensionCycles`, `CodimensionPoint`, `RationalSingularCohomology`, `AlgebraicCycle`. Nothing toward `∃ Z, q (H.cycleClass p Z) ≠ 0`. | "Hodge" here names bidegrees of a bare `ℕ³` structure; all laws are integer/linear identities. `CoupledPacket` docstring `:922`: "This packet is not a Chow carrier." `set_option maxHeartbeats 10000000`, `maxRecDepth 1000000` (`:18-19`). No `sorry`/`axiom`/`native_decide`. |

## Repair notes (if a repair was assigned)
None assigned. (Note for the coordinator: none of the four fusion theorems is consumed by the target cone; `GSTSUniversalRead.lean` is the only importer.)

## What remains
For every chart `(V, H, p)`, every Hodge class `α` with `α.val ∉ LinearMap.range (H.cycleClass p)`, every detector `q : E →ₗ[ℚ] ℚ`
with `q α.val ≠ 0`, and every pair of cohomology operators `T T'` that agree on all codimension-p point classes,
`q (T α.val) = q (T' α.val)` is NOT implied (abstract witness `GLMS37W24.point_gap`); it holds for all such pairs iff
`α.val ∈ LinearMap.range (H.cycleClass p)`. Consequently an off-range extension chosen freely (`point_adjust`'s `D - A`, or the `g` of
`transferPair`) cannot be certified on `α` by point data: C.24 is obstructed for every non-algebraic Hodge class, and for algebraic ones the
question is vacuous (the action is then determined, `gap_closes_iff_algebraic`). OPEN: nothing here produces a cycle for a prescribed `α`.
