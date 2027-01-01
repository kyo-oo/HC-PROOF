# R-W06 repairs — GLMProposed/GLMS38W06.lean (session 038, GLM run)

Target of repair: run 53125468338 (commit ed1d22f0), 31 errors, log
`ci-logs/run12/GLMProposed.GLMS38W06/full.log`. Lean 4 / Mathlib v4.33.0-rc2, CI-only
(no local toolchain; every fix below is by reading owner sources, not by compiling).

Status label: LEAN-UNCHECKED until the next CI run.

## Root causes (fixed first)

| # | Root cause | Fix |
|---|------------|-----|
| R1 | `RationalSingularCohomology` lives in `GSTGeometricRealizationStage2F` (`GSTGeometricRealizationStage2F.lean:96`), which the file never opened; autoImplicit turned it into a junk variable. | Added `open GSTGeometricRealizationStage2F` (same open as owner `GSTSOriginalWord.lean` and `GSTSUniversalRead.lean`). |
| R2 | `List.sum l (fun i => …)` is not a Mathlib API (`List.sum : List α → α`); the two uses in statements did not elaborate. | Replaced by `(l.map fun i => …).sum` — the owner's `w.sum` / `List.sum_cons` idiom (`GSTSOriginalWord.lean:104-114`). Same mathematical statement; only the surface syntax changed. Flagged below as a statement-form change. |
| R3 | `set_option maxHeartbeats 1000000` (forbidden by the campaign) | Removed. |
| R4 | `Deliverable.onRange` / `Deliverable.cohomologyOutput_ne_zero` declared as dotted names directly in `namespace GLMS38W06` | Wrapped in `namespace Deliverable … end Deliverable` (names unchanged: `GLMS38W06.Deliverable.onRange`, `GLMS38W06.Deliverable.cohomologyOutput_ne_zero`). |

## Per error line → cause → fix

All line numbers refer to the file as compiled in run 53125468338.

| Log line | Error | Cause | Fix |
|----------|-------|-------|-----|
| 48:9 | Unknown identifier `RationalSingularCohomology` | R1 | R1 |
| 60:9, 75:13, 76:6, 109:21, 112:17, 113:10, 126:21, 143:9, 165:6, 209:9, 210:6, 211:9 | "Function expected at RationalSingularCohomology" (12x) | R1 cascade | R1 |
| 79:57 | `hK i : (K i).RealizesAmbientOnPoints ?m.16` vs `?m.33` | R1 cascade (junk operator type) | R1 |
| 81:8, 116:10 | "Function expected at l.sum" | R2 | R2 |
| 186:10, 238:33, 244:50 | "Function expected at Deliverable" | structure `Deliverable` was not committed because field `r` (165:6) failed | R1 |
| 188:20 | "Function expected at hP" | `PointIdentityToWord` committed as a junk def | R1 |
| 188:9 | rcases failed `x✝ : Sort u_2` | same | R1 |
| 199:55 | `LinearEquiv.surjective (finiteNativeEquiv V p) Z`: `Z : AlgebraicCycle V.X ℚ` but `↥(codimensionCycles V.X p)` expected | genuine proof bug: `intro Z hZ` gives a cycle plus a membership proof; the surjectivity must be applied to `⟨Z, hZ⟩` | `obtain ⟨φ, hφ⟩ := (finiteNativeEquiv V p).surjective ⟨Z, hZ⟩`, then `congrArg` through the coercion (`hco`), `heq := rfl` (`finiteNativeEquiv V p φ` is defeq to `realizeFiniteCodimensionPresentation V.X p φ`, the same defeq the owner's `finiteNativeEquiv_single` relies on). |
| (not in log, masked) | `simp only [realizeFiniteCodimensionPresentation, AddMemClass.coe_sum, …]` could not fire | `Finsupp.sum` must be unfolded explicitly (owner: `GSTNativeCodimensionCyclePresentation.lean:103`) | `simp only [realizeFiniteCodimensionPresentation, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul]` (all four names have owner hits). |
| (not in log, masked) | `Submodule.subset_span ⟨x.1, rfl⟩` | `x.1` is the scheme point, but the range is indexed by `CodimensionPoint V.X p` | `⟨x, rfl⟩` |
| 241:2 | Unknown identifier `point_identity_extends` | consequence of 209-211 | R1 |
| 245:74 | unsolved goals in `cohomologyOutput_ne_zero` | consequence of 244:50 | R1 + new proof (below) |
| 251-255, 259, 260 | Unknown constant `GLMS38W06.*` at `#print axioms` | theorems not committed because their binder types failed | R1 |
| 256-258, 261 | `sorryAx` in `#print axioms` | same | R1 |

## Latent bugs found by reading the bodies (never elaborated in run12 because the statements failed)

These would have surfaced as fresh errors once R1 was fixed, so they were repaired now.
None of them changes a name, hypothesis or conclusion.

1. `word_eval_of_letters` nil case: `simp` → `simp only [LinearMap.zero_apply, List.map_nil, List.sum_nil]`
   (no reliance on `List.sum []` being closed by ground reduction).
2. `word_eval_of_letters` cons case: `rw […, List.sum_cons]` → `rw […, List.map_cons, List.sum_cons]`
   (`(a :: l).map f` is not syntactically a `cons` for `kabstract`).
3. `pointIdentityToWord_of_carrier`: dropped the trailing `← hK x` from `rw [hW, LinearMap.smulRight_apply, ← hK x]`.
   After `LinearMap.smulRight_apply` the pattern of `hK x` no longer occurs, so the `rw` would have failed.
4. `licensed_of_pointIdentityToWord`: dropped `hW'` from `rw [hW', LinearMap.smulRight_apply]`.
   The Hodge-stability goal `A y ∈ U` never mentions the word, so `rw [hW']` had no instance to rewrite.
5. `point_identity_extends`: the local `cl := (H.cycleClass p).comp (codimensionCycles V.X p).subtype` is ill-typed
   (`Submodule.subtype` maps `↥C → M`, but `comp` needs `M → ↥C`; `H.cycleClass p` is only defined on `↥C`).
   Replaced the proof by an induction inside `codimensionCycles V.X p` on
   `Submodule.span ℚ (Set.range (codimensionPointCycle V.X p))`, which is `⊤` by the new auxiliary lemma
   `points_span_top` (owner's `finiteNativeEquiv V p`; same `rfl` + `Finsupp.sum` + `Submodule.sum_mem` shape as
   `pointCycles_span`). Induction runs with `induction hy using Submodule.span_induction with | mem | zero | add | smul`
   (owner idiom, `GSTResearchGeometricOrbitSynthesis.lean:121`). Statement unchanged.
6. `Deliverable.cohomologyOutput_ne_zero`: `smul_ne_zero h.hrB h.hc` needs `NoZeroSMulDivisors ℚ E`, which no owner file
   instantiates for `E = RationalSingularCohomology …`. Replaced by the hand proof the owner uses elsewhere
   (`inv_mul_cancel₀`, `smul_smul`, `one_smul`, `smul_zero`; cf. `GSTSWordFusion.lean:656-659`):
   if `r (cl B) • cl c = 0` then `cl c = (r (cl B))⁻¹ • (r (cl B) • cl c) = 0`, contradicting `h.hc`.

## Statement-form changes (for the owner's attention)

* `word_eval_of_letters` (old line 81) and the `supply` hypothesis of `pointIdentityToWord_of_letters` (old line 116):
  `List.sum l (fun i => q i • …)` → `(l.map fun i => q i • …).sum`. The original text is not valid Mathlib
  syntax; the replacement is the only faithful reading (sum of `q i • cl (K i ∘ x)` over the list). No name,
  hypothesis or conclusion changed otherwise.
* New auxiliary theorem `points_span_top (V : SmoothProjectiveComplexScheme) (p : ℕ) :
  Submodule.span ℚ (Set.range (codimensionPointCycle V.X p)) = ⊤`, with its own `#print axioms` line.

## Checks done

* No `sorry`/`admit`/`native_decide`/`axiom`/`opaque` declaration, no `set_option maxHeartbeats` (grep).
* `#print axioms` kept for all 11 original names plus `points_span_top`.
* Every Mathlib name used in the new proof text has at least one owner-file hit: `List.sum_nil`, `List.map_nil`,
  `List.map_cons`, `List.sum_cons`, `LinearMap.zero_apply`, `LinearMap.smulRight_apply`, `Finsupp.sum`,
  `Submodule.coe_sum`, `Submodule.coe_smul`, `Submodule.sum_mem`, `Submodule.smul_mem`, `Submodule.subset_span`,
  `Submodule.eq_top_iff`, `Submodule.span_induction`, `smul_smul`, `smul_eq_mul`, `inv_mul_cancel₀`, `one_smul`,
  `smul_zero`, `congrArg`.
* `open` set now matches the owner's (`GSTSUniversalRead.lean` opens Stage2F/2G/2D likewise).

## UNFIXED / residual risk (cannot compile locally)

* `heq := rfl` in `pointCycles_span` and `points_span_top` relies on `finiteNativeEquiv V p φ` being definitionally
  `realizeFiniteCodimensionPresentation V.X p φ`. The owner's `finiteNativeEquiv_single`
  (`GSTClassicalHodgeCoherentNativeDescent.lean:47-50`) is proved by exactly that defeq, so this should hold, but it
  is the one step I could not machine-check. Fallback if CI rejects it: use
  `GSTClassicalHodgePointKernelOperatorLift.realizePresentationLinear_apply` through `congrArg` (the route W1's repair took).
* `point_adjust` is called with `LinearMap.smulRight r (H.cycleClass p c) : E →ₗ[ℚ] E` where it expects
  `Module.End ℚ E`; accepted by defeq as in the owner's own call site (`GSTSWordFusion.lean:618`).
