# R-A repairs — GLMS38W01 / GLMS38W06 (session 038, after run 53129263400, commit 814c4d7e)

Status: LEAN-UNCHECKED (no toolchain in the sandbox). Edited ONLY `GLMProposed/GLMS38W01.lean`,
`GLMProposed/GLMS38W06.lean`; no git writes. Every Mathlib name introduced below occurs in an
owner .lean file (grep counts given).

## FORM CHANGE (recorded, both files)

`structure Deliverable V H p : Prop` -> `structure Deliverable V H p : Type*`.
Field names, types and order are untouched (B, c, hB, hc, hcHodge, r, W, hrB, point_identity).
Reason: Lean 4 generates no projections for data fields of a Prop-structure (W01:40, W06:161).
The Prop-level target is restored by the new
`def DeliverableHolds (V) (H) (p) : Prop := Nonempty (Deliverable V H p)` in BOTH files.
W06 keeps its own identical copy (no new import, so W06 still does not depend on W1 compiling).
W06 `exists_deliverable_of_pointIdentityToWord` keeps the statement
`∃ h : Deliverable V H p, h.B = B ∧ h.c = c` (an `∃` over a `Type` is a Prop; no change needed).

## W01 (`GLMProposed/GLMS38W01.lean`)

| error | cause | fix |
|---|---|---|
| 40:2 projection B not generated | Prop-structure with data fields | form change above |
| 71:50 `⟨...⟩` expected type undetermined (it is `⟨x, rfl⟩` in `subset_span`, not `⟨Z, hZ⟩`) | `simp only` lacked `Finsupp.sum`, so the goal stayed `↑(Finsupp.sum …) ∈ span`, `Submodule.sum_mem` did not match and the metavariables stayed unassigned | proof of `pointCycles_span` replaced by the proof that already compiled clean in W06 (`heq := rfl`, simp set `realizeFiniteCodimensionPresentation, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul`) |
| 88:26 `(H.cycleClass p).comp subtype` type mismatch | `H.cycleClass p` already has domain `codimensionCycles V.X p` (Stage2G:134), not `AlgebraicCycle`; there is nothing to compose | `point_identity_extends` now does span induction INSIDE `codimensionCycles V.X p` (motive `fun y _ => T (cl y) = …`), using a new `points_span_top` copied from W06 (W1 had no such lemma); body is W06's `induction … using Submodule.span_induction with` whose case names/arity compiled in run 13 |
| 117:84 `unexpected token 'namespace'` | doc comment before `namespace Deliverable` | comment moved below the `namespace` line |
| 122–130 invalid fields W/r/c/B/point_identity/onRange | consequences of 40:2 | resolved by the form change |
| 128 dup-namespace linter (`Deliverable.Deliverable.cohomologyOutput_ne_zero`) | `theorem Deliverable.…` inside `namespace Deliverable` | renamed to `cohomologyOutput_ne_zero` inside the namespace; full name `GLMS38W01.Deliverable.cohomologyOutput_ne_zero` unchanged (so the `#print axioms` lines stay valid) |
| 138/139 unknown constant | consequence | resolved; added `#print axioms points_span_top` |

Extra: `cohomologyOutput_ne_zero` used `smul_ne_zero h.hrB h.hc` (needs a `NoZeroDivisors ℚ (cohomology)`
instance that I could not confirm exists); replaced by W06's inverse-scaling argument
(`smul_smul`, `inv_mul_cancel₀` [99 owner files], `one_smul`, `smul_zero`). Statement unchanged.

## W06 (`GLMProposed/GLMS38W06.lean`)

| error | cause | fix |
|---|---|---|
| 72:6 / 100:10 unknown `operatorPair_cohomology` | real owner lemma is `RealizedFiniteClosedCorrespondence.operatorPair_cohomology` (GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:87, `@[simp]`, `rfl`); it lives in the structure's namespace, not the opened one | fully qualified name |
| 101:4 `change` not defeq | NOT a `List.map` problem: the pattern used `realizedWordPair [single]` whose tail is `realizedWordPair []`, i.e. it carries an extra `+ 0` that the cons goal does not have (`a + 0 + b` vs `a + b` is not definitional) | cons case rewritten: `simp only [List.map_cons]`, then `change` directly to the cons form `(q a • (letter).operatorPair.cohomologyOperator) (cl pt) + (realizedWordPair (tail)).cohomologyOperator (cl pt)`, then `rw [RealizedFiniteClosedCorrespondence.operatorPair_cohomology, LinearMap.smul_apply (93 files), ha, ih x, List.sum_cons]` |
| (latent) `rw […, hK a x, …]` | owner's `RealizesAmbientOnPoints` is stated `cl (K.nativePointImage p x) = T (cl (codimensionPointCycle p x))` — the REVERSE of the direction the old proof rewrote; also `rw` cannot see `T a` through the `.cohomologyOperator` projection of a letter literal | new `have ha : ((⟨K a, T a, hK a⟩ : RealizedFiniteClosedCorrespondence V H p).cohomologyOperator) (cl pt) = cl (image) := (hK a x).symm` (projection reduces by defeq) |
| 161:2 projection B; 187:31/187:41 invalid fields | Prop-structure with data fields | form change above |
| 215:6 / 240:6 unknown `Submodule.eq_top_iff` | the elementwise lemma is `Submodule.eq_top_iff'` (GSTVandermondeDisconnectedSupply.lean:260) | `Submodule.eq_top_iff'` / `.mp` |
| 253:75 `unexpected token 'namespace'` | doc comment before `namespace Deliverable` | comment moved below the `namespace` line |
| 257–264 invalid fields | consequences of 161:2 | resolved by the form change |

## Residual risk (unchecked, CI must confirm)

1. `points_span_top` tail (after `rw [Submodule.eq_top_iff']`) was never elaborated in run 13; it is
   textually the proof of the clean-compiling W06 `pointCycles_span` minus the two `coe` lemmas.
2. The new W06 cons-case `change` relies on the same definitional unfolding (`realizedWordPair` on a
   cons, `+`-split of `LinearMap.add`) that the previous `change` at :96 performed successfully.
3. `Type*` on `Deliverable`: Lean infers the universe from the field types; if any field lives in a
   non-zero universe this is still fine, if all are `Type 0` it collapses to `Type`.
4. `#print axioms` should now show `[propext, Classical.choice, Quot.sound]` and no `sorryAx`.

Not fixed / not attempted: nothing else was reported by run 13 for these two files.
