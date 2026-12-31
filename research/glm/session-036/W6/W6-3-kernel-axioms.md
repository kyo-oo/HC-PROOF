# W6-3 — Kernel axioms and forbidden tokens in the import cone of the target (Wave 6, audit 3)

Scope: kyo-oo/HC-PROOF at `d3b23085` (branch `glm53/universal-gst-word`), read with `git show`/`git diff`/`grep`/`rg` and text-only Python readers kept in `/tmp/w63/`. No `lake`/`lean`/`elan` was run and no repo code was executed; `repos/`, `/tmp/mathlib-src`, `map/` were not modified. Nothing below was re-checked by a kernel.
Labels: **OWNER** = words or Lean quoted from the repo or from its records. **GLM-PROPOSED** = my own inference, uncompiled.
Lean citations are from the Lean 4 sources at the pinned tag `v4.33.0-rc2` (raw GitHub) and from the reference manual at lean-lang.org (the "latest" build).

## 1. The cone (import lines read as text)

Method: `import` lines were read after stripping `--` lines and nested `/- … -/` blocks; `waves.X` was resolved to `waves/X.lean`; `import all X` (module syntax, present at the pinned tag: `src/Lean/Parser/Module.lean:95-108`) was read as an import of `X`; the 59 distinct `Mathlib.*` names were not descended. The six `import all` lines in the cone (`GSTSLocalRepair.lean:3-5`, `GSTSReverseFold.lean:3-4`, `GSTSRootReturn.lean:3`) add no file: their targets are reached through other paths (recomputing with and without them gives the same union).

| entry | direct local imports | transitive local closure, incl. self |
|---|---|---|
| `GSTHodgeProofSpine` | 1: `GSTHodgeSingleHypothesisOrbitCore` | 213 |
| `GSTUniversalGenuineClosure` | 5: `GSTCanonicalGenuineFamily`, `GSTHypothesisBBHSAssembler`, `GSTEmptyChartLaw`, `GSTWeightZeroUniversalDischarge`, `GSTCardinalTernaryGeometryReturn` | 278 |
| `GSTQuantaFluxClosure` | 1: `GSTQuantaFluxEscape` | 299 |
| `GSTSOriginalWord` | 3: `GSTClassicalHodgeGeometricPeriodDeterminant`, `GSTSJointSearch`, `GSTHodgeOrbitFrontier` | 249 |

Union: **319 files** (the four entries included), 6 of them under `waves/` (`CardinalWorldsPostulateLaw`, `GSTNCohomology`, `GSTNCohomologyV2`, `GSTNCohomologyV3`, `GSTWaveCohomology`, `GSTWaveCohomologyV2`).
Set facts: the spine cone is contained in each of the other three; the `GSTSOriginalWord` cone is contained in the `GSTQuantaFluxClosure` cone; `GSTUniversalGenuineClosure` ∩ `GSTQuantaFluxClosure` = 258; the 20 files reached only through `GSTUniversalGenuineClosure` are `CardinalWorldsV2`, `GSTCanonicalGenuineFamily`, `GSTCardinalMixedRadixCapacity`, `GSTCardinalTernaryCapacity`, `GSTCardinalTernaryGeometryReturn`, `GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale`, `GSTEmptyChartLaw`, `GSTFinitePointAnalytification`, `GSTFinitePointCohomology`, `GSTFinitePointHodgeData`, `GSTFinitePointWorldCarrier`, `GSTHilbertFamilyReturn`, `GSTHodgeOneSidedOrbitBridge`, `GSTHodgeWeilForwardOrbit`, `GSTHypothesisBBHSAssembler`, `GSTPersistentHilbertReturn`, `GSTQuadraticBlockOrbit`, `GSTUniversalGenuineClosure`, `GSTWeightZeroUniversalDischarge`, `GSTWeilSeedDiscriminator`.
Registration: 318 of the 319 are roots of some `lean_lib` in `lakefile.toml` (`GSTHodgeProofSpine` in `GSTHodgeProofSpineLib` :2137; `GSTUniversalGenuineClosure` :2146; `GSTSOriginalWord` in `GSTQuantaFluxNativeResearchLib` :2312). The one that is not: `GSTQuantaFluxClosure` (no `"GSTQuantaFluxClosure"` entry in `lakefile.toml`; no file under `.github/workflows/` names it or `GSTQuantaFluxNativeResearchLib`).
Inventory cross-check (`map/inventory.json`, Session-035 text scan) over the 319 files: `axiom` 0, `opaque` 0, `sorry` 0, `sorryAx` 0. Whole inventory (1651 files): `axiom` 0, `opaque` 0, `sorry` 60, `sorryAx` 0, `axiom_names` empty everywhere; none of the 60 `sorry` hits lies in the cone. `GLMSingleWord` and `GLMRulingFold` are not in the inventory.

## 2. Axiom, opaque and elaboration-altering declarations (319 files, comment-stripped)

| construct | code-level hits | where |
|---|---|---|
| `axiom` declaration | 0 | 36 word hits, all prose (e.g. `GSTCanonicalGenuineFamily.lean:391` "tactics, ZERO new axioms; expected axiom set for every `#print axioms` receipt above:") |
| `opaque` declaration | 0 | 4 word hits, all prose |
| `@[implemented_by]` | 0 | — |
| `@[extern]` | 0 | — |
| `unsafe` | 0 | 0 word hits |
| `partial` | 0 | 3 word hits, prose ("partial order", `GSTUniversalLefschetzCausalGeometry.lean:50`) |
| `macro_rules` | 1 | `GSTTactic.lean:118-138` |
| `macro` | 1 | `GSTInfiniteFourPowerNavigation.lean:28-35` |
| `elab … : tactic` | 2 | `GSTTactic.lean:92-111` (`gst_omega`), `:143-160` (`gst_end`) |
| `meta def`, `run_cmd`, `run_meta`, `initialize`, `addDecl`, `#eval`, `#reduce`, `unsafeCast`, `castLCProof`, `ofReduceBool`, `bv_decide` | 0 | — |
| `attribute` | 13 lines, 11 files | 8 × `attribute [local instance] MvPolynomial.gradedAlgebra`; 3 × `attribute [local instance] specializationOrder in` (`GSTClassicalHodgeProperCutCodimensionOne.lean:42,55,182`); `attribute [instance] DualityGeometry.addCommMonoid DualityGeometry.module` (`GSTGeneralSpaceDuality.lean:20`, global); `attribute [local reducible]` (`GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:48`, see below) |

Files with zero `axiom`/`opaque`/`@[implemented_by]`/`@[extern]`/`unsafe`/`partial` declarations: **319 of 319**. Files with zero of those and zero `macro_rules`: **317 of 319**; the two others hold only tactic-syntax extensions:
- `GSTTactic.lean:118-138` (OWNER): `macro_rules` defining four new tactic names `gst_carry_cases`, `gst_digit_cases`, `gst_carry_eq_cases`, `gst_origin_residue_cases`; each expands to `(have … := nat_lt_four_cases $C (by assumption); rcases … <;> subst $C)` or the `nat_lt_three_cases` analogue. The two `elab` blocks call `Lean.Elab.Tactic.evalTactic` on a quoted `first | … | omega | …` block. Sole importer inside the cone: `GSTInfiniteFourPowerNavigation`.
- `GSTInfiniteFourPowerNavigation.lean:28-35` (OWNER): `macro "four_power_collision_arith" : tactic =>` a quoted `first | contradiction | omega | nlinarith | (norm_num at * <;> …) | (ring_nf at * <;> …)`.
GLM-PROPOSED: these are syntax abbreviations over standard tactics; they define no constant and the kernel never sees them.

The one reducibility change, in all four cones (`GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:47-49`, OWNER):
```lean
set_option allowUnsafeReducibility true in
attribute [local reducible]
  GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence.graphCorrespondence
```
Lean at the pinned tag, `src/Lean/ReducibilityAttrs.lean:122-125`: "enables users to modify the reducibility settings for declarations even when such changes are deemed potentially hazardous. For example, `simp` and type class resolution maintain term indices where reducible declarations are expanded." Same file `:13`: "Reducibility status for a definition. Controls when `isDefEq` and `whnf` are allowed to unfold it." Reference manual, Attributes §9.3: "Locally-scoped declarations are in effect only for the extent of the section scope in which they're established."
GLM-PROPOSED: the flag concerns the elaborator's unfolding and its simp/type-class indices inside that one file; it is not a kernel switch, it is not visible to importers, and it introduces no axiom. The hazard it disables is an elaboration-consistency check, not a kernel one.

## 3. `sorry` and friends (319 files, comment-stripped; file:line for every hit)

| token | code hits | every hit |
|---|---|---|
| `sorry` | 0 | prose only: `GSTTransferBridge.lean:85`, `GSTFinitePointHodgeData.lean:45`, `:545`, `GSTFinitePointAnalytification.lean:40`, `GSTFinitePointCohomology.lean:42`, `GSTClassicalHodgeCrossCarrierGeometricTransfer.lean:33` |
| `admit` | 0 | prose only: `GSTHodgeAssault.lean:242`, `GSTGraphV2OmniversalCore.lean:313`, `GSTGeometricRealizationStage2E.lean:99`, `GSTClassicalHodgeUniversalTwoSlotNativeClosure.lean:25`, `GSTFinitePointHodgeData.lean:546`, `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:31` |
| `native_decide` | 0 | prose only: `GSTFinitePointCohomology.lean:43`, `GSTFinitePointHodgeData.lean:45`, `:546`, `GSTFinitePointAnalytification.lean:40`, `CardinalWorlds.lean:9` |
| `sorryAx` | 0 | prose only: `GSTTransferBridge.lean:85` |
| `debug.skipKernelTC` | 0 | — |
| `bootstrap.` | 0 | — |
| `trustEvalAsAxioms` | 0 | `lakefile.toml` has no `leanOptions` table (0 occurrences) |
| `set_option maxHeartbeats` | 257 lines, 256 files | values 400000 … 120000000 (10000000 ×112, 20000000 ×59, 30000000 ×29, 100000000 ×16, others smaller counts; maximum at `GSTClassicalHodgeGradedCorrespondenceProgramOrbit.lean:31`); no value `0` |
| `set_option maxRecDepth` | 243 lines, 243 files | 1000000 ×239, 900000 ×1, 800000 ×2, 20000 ×1; no value `0` |
| `set_option allowUnsafeReducibility` | 1 | `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:47` (§2) |
| `set_option trace.Meta.synthInstance true in` | 1 | `GSTClassicalHodgeProjectiveHyperplaneSection.lean:82`, on `instance projectiveHyperplane_isClosedImmersion` (a trace flag) |

63 files set neither `maxHeartbeats` nor `maxRecDepth`. Entry files: `GSTHodgeProofSpine.lean` none; `GSTUniversalGenuineClosure.lean:75-76` `set_option maxHeartbeats 100000000` / `set_option maxRecDepth 1000000`; `GSTQuantaFluxClosure.lean:15` `set_option maxHeartbeats 4000000`; `GSTSOriginalWord.lean` none.
Classification of the heartbeat/recursion raises (GLM-PROPOSED): harmless for the kernel. Lean at the pinned tag, `src/Lean/CoreM.lean:30-33`: `maxHeartbeats`, "maximum amount of heartbeats per command. A heartbeat is number of (small) memory allocations (in thousands), 0 means no limit"; `src/Lean/Util/RecDepth.lean:15-18`: `maxRecDepth`, "maximum recursion depth for many Lean procedures, 0 means no limit". Both limit how long the elaborator may work on one command; raising them changes which commands finish elaborating, not which proof terms the kernel accepts. The kernel-bypassing option is a different one, `src/Lean/Environment.lean:76-79`: `debug.skipKernelTC`, "skip kernel type checker. WARNING: setting this option to true may compromise soundness because your proofs will not be checked by the Lean kernel" — 0 hits. Reference manual (Validating a Lean Proof): honest use "allows for mistakes and bugs in proofs and meta-code … but not for code that clearly only serves to circumvent the system (such as using the debug.skipKernelTC)".
What the forbidden tokens would show up as (reference manual, Axioms §8.4): "The axiom sorryAx is used as part of the implementation of the sorry tactic and sorry term. Uses of this axiom are not intended to occur in finished proofs, as it can be used to prove anything"; "proofs by native evaluation introduce a dedicated axiom for each computation … These axioms track proofs that depend on the correctness of the entire compiler, and not just on the much smaller kernel."
Kernel `decide` (not `native_decide`) occurs as a tactic on 1106 lines in 70 files and `decide_eq_true`/`of_decide_eq_true` on 4 lines in 2 files; it is kernel-checked and adds no axiom.

## 4. `#print axioms` in the entry files and what the repo records

| file | lines | theorem names |
|---|---|---|
| `GSTHodgeProofSpine.lean` | 37-38 | `closeFamily`, `stage2G_of_GST` |
| `GSTUniversalGenuineClosure.lean` | 546-554 | `isKrylovCyclic_of_monogenic`, `exists_cyclic_certificate_of_monogenic_chart`, `canonical_worldLaw_of_empty_chart`, `canonical_chart_status`, `universal_GSTHypothesis_of_inputs`, `universal_Stage2G_of_inputs`, `universal_hodgeConclusion_of_inputs`, `canonical_weight_zero_free`, `universal_GSTHypothesis_via_assembler_of_inputs` |
| `GSTQuantaFluxClosure.lean` | 284-287, 289-293 | `transfer_hit`, `pair_of_hit`, `hit_of_pair`, `hit_iff_pair`, `past_bound`, `last_read`, `word_or_blocked`, `close_weight`, `close_family` |
| `GSTSOriginalWord.lean` | 223-227 | `joint_certificate`, `global_cyclic`, `global_original`, `grow_original`, `original_word` |

None of the four wraps a receipt in `#guard_msgs` (0 hits), so each line prints its result and compares nothing. Whole cone: 2122 `#print axioms` lines in 301 of 319 files.
CI gates: `gst-proof-spine.yml:84-91` builds `GSTHodgeProofSpineLib GSTTriangularOrbitLib GSTHodgeProofReceiptsLib GSTHodgeOneSidedOrbitBridgeLib GSTHodgeWeilForwardOrbitLib GSTHodgeOrbitFrontierLib GSTCampaignSupportLawsLib` and fails only on `grep -nE 'error:|sorryAx|declaration uses .sorry.'`; `glm-universal-gst.yml` fails only on `grep -nE 'sorryAx'` in the axiom log, which it `cat`s and uploads. No workflow greps for `_native` or for a non-standard axiom name. The "every receipt" statements below are therefore offline parses of job logs, not gate results.

Recorded outputs (OWNER, exact):
- `research/proof-assembly/gst-signed-local-word.md:300-306`: "GitHub Actions run 47700128244 at 0702c7ae87546cd2800a390d0fdab51f5bedf6be completed successfully. … Lean reported only [propext, Classical.choice, Quot.sound] for both new lemmas GSTSignedLocalWord.signed_relation_replay and positive_weight_kernel, and for GSTHodgeProofSpine.closeFamily. No sorryAx or project axiom was introduced."
- `research/proof-assembly/wave5/farm-receipts/D2_ci_audit.md:119` (HEAD `0135c834`, run 48257290798, artifact `gst-proof-spine-log` 16262205226): "Axiom-audit parser over the full log (script `parse_axioms.py`): 2,304 "depends on axioms" outputs + 17 "does not depend on any axioms"; every dependency list is a subset of `{propext, Classical.choice, Quot.sound}` — zero non-standard axioms anywhere in the built cone."
- `research/proof-assembly/wave20/ROUND.md:85-89`: "run 49039514751, commit `ff98e04`. All 13 workflow steps green, 9188 module jobs, zero error, zero sorryAx, every axiom receipt `[propext, Classical.choice, Quot.sound]` (verified by parse of the job log)."
- `research/proof-assembly/wave6/ROUND.md:119-127`: "**GREEN: run 48390724438 at `ae852576`, 2026-12-09 — all 13 job steps green, `Build completed successfully (9053 jobs)`, zero `error:`, zero `sorryAx`, the import-registry check PASSED.** … GSTUniversalGenuineClosure (4.7 s). All 40 `#print axioms` lines for the seven modules are exactly `[propext, Classical.choice, Quot.sound]` (zero non-standard)."

Which records hold for the HEAD text (`git diff`, content only):
- Spine. `GSTHodgeProofSpine.lean` and `GSTHodgeSingleHypothesisOrbitCore.lean` are byte-identical to HEAD since `edb85e10` (2026-12-05); `a146ee04` changed only their file mode (`--numstat` 0 0). The 213-file spine cone has 0 content-changed and 0 new files since `ff98e04` (third record). Since `0135c834` (second record) exactly one line differs: `GSTProjectiveOverC.lean`, `noncomputable def projectiveSpace (n : Nat) : Scheme :=` became `noncomputable abbrev projectiveSpace (n : Nat) : Scheme :=`.
- `GSTUniversalGenuineClosure.lean`. Its code (comments stripped) is identical to HEAD since `ae852576`; `5afdba9e` (2026-12-19) changed 48 added / 4 removed comment lines only. Its 278-file cone since `ae852576`: 7 files with content changes (`GSTUniversalGenuineClosure`, `GSTCanonicalGenuineFamily`, `GSTProjectiveOverC`, `GSTPersistentDFoldGraph`, `GSTPersistentDFold`, `GSTNativeWorldtraceSourceReturn`, `GSTWeilSeedDiscriminator`) and 2 new files (`GSTPersistentDFoldGraphCore`, `GSTPersistentDFoldCore`). No file under `research/records`, `research/proof-assembly` or `gst-auto-runs` dated after 2026-12-19 states an axiom output for this lane (search: `propext` together with `GSTHodgeProofSpineLib|GSTUniversalGenuineClosure|GSTCanonicalGenuineFamily`). `wave23/ROUND.md:300` is an in-progress snapshot of run 50553435224 ("Build GST implication, transport and receipts; audit axioms IN PROGRESS").
- `GSTQuantaFluxClosure.lean` and `GSTSOriginalWord.lean`: no `#print axioms` output is recorded for any of their 14 receipts. The only receipt is `research/proof-assembly/gst-auto-runs/2026-12-31-0823-ist.md:33-36`: "Actual proof job explicitly built GSTQuantaFluxClosure with S research and checked errors/sorryAx." (upstream run 52888766929, job 163735375895) — a `sorryAx` check, not an axiom list.

Recorded `[propext, Classical.choice, Quot.sound]`: `closeFamily` (by name, and in the two whole-lane parses); `stage2G_of_GST` (whole-lane parses only); the nine `GSTUniversalGenuineClosure` receipts (whole-lane statement at `ae852576`, a commit whose cone differs from HEAD as listed). Not recorded: `close_family` and the other eight `GSTQuantaFluxClosure` receipts; the five `GSTSOriginalWord` receipts; the three `GLMRulingFold` receipts (§5).

## 5. The GLM modules at `d3b23085`

`GLMSingleWord.lean` (444 lines; `import Mathlib` only, so its local cone is itself): `axiom` 0, `opaque` 0, `unsafe` 0, `partial` 0, `@[implemented_by]` 0, `@[extern]` 0, `macro_rules` 0, `sorry` 0, `admit` 0, `native_decide` 0, `sorryAx` 0, `debug.skipKernelTC` 0, `bootstrap.` 0. Options: `:28 set_option maxHeartbeats 400000`, `:29 set_option linter.unusedSimpArgs false` (a linter flag). 33 `theorem`s; receipts at `:428-442` for 15 of them: `hodgeOrbit_mem_range`, `le_range_of_cyclic`, `range_eq_top_of_cyclic`, `pow_mem_of_sub_sq`, `witness_not_cyclic`, `witness_hodge`, `witness_push_fails`, `witness_no_push`, `blind_subtraction`, `sign_separation_iff`, `pow_mem_of_quadratic`, `smulRight_sq`, `span_le_of_quadratic`, `smulRight_span_le`, `finrank_le_two_of_cyclic_smulRight`. The other 18 (for example `hodgeOrbit_eq` `:58`, `span_orbit_le_range` `:72`) have no receipt line of their own.
Recorded output: `download/HC_PROOF_WORKLOG_ENTRY_036.md:11` — "CI green at `d3b23085`, run 52996386585, job `verify-glm-universal`; all fifteen `#print axioms` lines: `[propext, Classical.choice, Quot.sound]`." and `download/GLM_UNIVERSAL_GST_RETURN.md:68` — "`LEAN PASSED`; every `#print axioms` line reads `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `native_decide`, axiom, or changed target." Both are GLM-session records of the CI log; neither the log nor the artifact `glm-universal-axioms.log` is in this workspace.

`GLMRulingFold.lean` (107 lines; imports `GSTRulingProjectorsRealized`, `GLMSingleWord`; local cone 495 files including itself: 300 of them inside the 319-file cone, 195 outside, among those `GSTRulingProjectorsRealized`, the `GSTQuadric*`, `GSTTwelvePoint*`, `GSTFiniteLine*` and `HamSandwich.*` modules): same token list, all 0; no `set_option` at all; `classical` at `:67`. Receipts at `:103-105`: `quadricFoldOperator_span_le`, `hodgeOrbit_val_eq_pow`, `rank_le_two_of_cyclic_rank_one`.
**No recorded axiom list exists for these three theorems.** `download/GLM_UNIVERSAL_GST_RETURN.md:164` still carries the literal placeholder "job `verify-glm-ruling-fold`: «JOB2ROW»"; `download/HC_PROOF_WORKLOG_ENTRY_036.md:16` says only "CI job `verify-glm-ruling-fold`: see the final return"; no other file under `glm/` or `download/` names these theorems together with an axiom list.
For completeness, the same comment-aware scan over the 495-file cone: `axiom`, `opaque`, `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, `sorry`, `admit`, `native_decide`, `sorryAx`, `debug.skipKernelTC`, `bootstrap.` all 0; `macro_rules` 1, `macro` 1, `elab` 2 (the same `GSTTactic`/`GSTInfiniteFourPowerNavigation` sites); `attribute [reducible]` at `GSTFiniteLineChartBasis.lean:163` and `GSTQuadricWorld.lean:120` besides the `allowUnsafeReducibility` site of §2; other option names `trace.profiler` 15, `autoImplicit` 8, `linter.unusedSimpArgs` 1, `pp.universes` 1; 2940 `#print axioms` lines in 386 files.

## 6. Verdict (GLM-PROPOSED; a text audit, no kernel run)

1. Declarations. Nothing in the 319-file cone declares an axiom or an opaque constant, defines an `unsafe` or `partial` function, or uses `@[implemented_by]`/`@[extern]`; nothing uses `sorry`, `admit`, `native_decide`, `debug.skipKernelTC`, `bootstrap.`, `trustEvalAsAxioms`, `addDecl` or `run_meta`. No source in the cone can therefore add a fourth axiom to any theorem built from it; the standard three are the only ones available (reference manual, Axioms §8.4: `Classical.choice`, `propext`, `Quot.sound`). The Session-035 inventory agrees (§1).
2. Options. The heartbeat and recursion raises do not touch the kernel (§3). The one `allowUnsafeReducibility` site changes elaborator transparency for one definition in one file and nothing in the kernel (§2).
3. Records. `GSTHodgeProofSpine.closeFamily`: recorded `[propext, Classical.choice, Quot.sound]`, and the spine cone at HEAD is content-identical to the commit of the latest whole-lane record (`ff98e04`). `GSTHodgeProofSpine.stage2G_of_GST`: covered by the same whole-lane records, not named in any record. `universal_GSTHypothesis_of_inputs`, `universal_Stage2G_of_inputs`, `universal_hodgeConclusion_of_inputs`: recorded in aggregate at `ae852576`; the lane's cone has since changed in 7 files and gained 2, and no later axiom record for the lane exists. `GSTQuantaFluxClosure.close_family`: no axiom record exists at all; the file is not a lake root in this lakefile.
4. So, by record, the spine implication rests on nothing beyond `propext`, `Classical.choice`, `Quot.sound`. For `universal_GSTHypothesis_of_inputs` the same is recorded at `ae852576` but not for the HEAD cone; for `close_family` there is no record, and only the text audit of §2-§3 speaks, which finds no source of a non-standard axiom in its cone.
5. Two facts bound what an axiom list would show. (i) The two closure routes carry named premises that are hypotheses, not axioms, and so never appear in `#print axioms`: `universal_GSTHypothesis_of_inputs (inp : ClassicalG0Inputs) (hC1 : canonical_fiber_finiteness inp) (hC2 : canonical_live_chart_discharge inp) : GSTHodgeProofSpine.GSTHypothesis (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)` (`GSTUniversalGenuineClosure.lean:387-391`) and `close_family (data : HodgeDataFamily) (fin : ∀ V p, FiniteDimensional ℚ (ClassicalHodgeFiber V (data V) p)) (start : ∀ V p, Start (data V) p) (push : ∀ V p, FinalPush (data V) p) : GSTHypothesis data` (`GSTQuantaFluxClosure.lean:168-171`). (ii) No receipt line is pinned by `#guard_msgs`, and both workflows fail only on `sorryAx`; an unexpected axiom name would be printed in the log but would not by itself fail either gate.
