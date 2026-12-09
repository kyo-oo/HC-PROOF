# D2 — AXIOM / REGISTRATION / CI AUDIT (GST Hodge campaign, Wave D assembly)

**Task ID:** D2 · **Agent:** read-only truth audit · **Date:** 2026-12-09
**Repo:** `kyo-oo/HC-PROOF` @ `/home/z/hc-repo`, branch `integration/gst-hodge-proof-spine`, HEAD `0135c834e7bba8a1d3010c574c02ac39d6113ab6` (verified by `git log`; working tree clean, read-only session, zero pushes).
**CI law:** Lean certification only via GitHub Actions (`gst-proof-spine.yml`); the run artifact log is the receipt.

---

## VERDICT (top line)

**At HEAD `0135c834`, run `48257290798` ("GST Proof Spine", completed success 2026-12-09T08:03:16Z, all 13 steps green) certifies the ENTIRE wave-4 spine: 10 wave-4 modules + GSTNativeWorldtraceSourceReturn + the 3 base roots, zero `error:`, zero `sorryAx`, zero `declaration uses 'sorry'` in the build log, and all 2,321 `#print axioms` outputs (2,304 nonempty + 17 empty) are subsets of `[propext, Classical.choice, Quot.sound]` — including all 22 audited declarations of `GSTUniversalClosure`.** The wave-4 claims in CLOSURE.md are TRUE at this SHA. Everything between `017a2779` and `8df2deff` (7 red runs) is NOT certified — only the final repair commit is.

---

## 1. MODULE VERDICT TABLE (11 focus modules)

Live-code scan = comment-aware scan (Lean block/nested comments and `--` stripped; scanner: `sorry_scan.py`/`repo_scan.py`). CI status keyed to run receipts (§4).

| # | Module | Live-code sorry/admit/axiom/native_decide | Registered root (lakefile.toml) | CI status |
|---|--------|--------------------------------------------|-------------------------------|-----------|
| 1 | `GSTUniversalClosure.lean` (30,024 B) | **CLEAN** (hits at :78-79, :577-578 are honesty-ledger comments; :123…:558 are `#print axioms` audit cmds) | `GSTHodgeProofSpineLib` root #13 (append DONE, line 2142) | **CI-GREEN** run 48257290798 @ 0135c834 — **freshly built** (4.9 s, job 9043/9044); RED at introduction b7e407d3 (run 48252138935) through 8df2deff (run 48256580141) |
| 2 | `GSTHypothesisBBHSAssembler.lean` | **CLEAN** (:146-147 = `#print axioms` cmds) | `GSTHodgeProofSpineLib` | **CI-GREEN** run 48257290798 — cache-replayed (unchanged since green d5da65f4 run 48233406789); RED at introduction 017a2779 |
| 3 | `GSTOrbitTrapFirewall.lean` | **CLEAN** (9 audit cmds) | `GSTHodgeProofSpineLib` | **CI-GREEN** run 48257290798 (replayed from d5da65f4 green); RED at 017a2779 — errors `:122:47-49`, `:209:60-62` (application type mismatch, run 48229000149 artifact) |
| 4 | `GSTCrossWorldCertificateTransfer.lean` | **CLEAN** (9 audit cmds) | `GSTHodgeProofSpineLib` | **CI-GREEN** run 48257290798 (replayed from d5da65f4 green); RED at introduction 017a2779 |
| 5 | `GSTCMDegreeDKrylovDischarge.lean` | **CLEAN** (5 audit cmds) | `GSTHodgeProofSpineLib` | **CI-GREEN** run 48257290798 — freshly built (7.7 s); RED at b7e407d3; last red 8df2deff — error `:292:8` type mismatch (run 48256580141 artifact), fixed by 0135c834 |
| 6 | `GSTHilbertToleranceL1.lean` | **CLEAN** (1 audit cmd) | `GSTHodgeProofSpineLib` | **CI-GREEN** run 48257290798 — freshly built (4.0 s); RED at b7e407d3 |
| 7 | `GSTWeightZeroUniversalDischarge.lean` | **CLEAN** (3 audit cmds) | `GSTHodgeProofSpineLib` | **CI-GREEN** run 48257290798 — freshly built (5.7 s); RED at b7e407d3 — errors `:59`, `:74`, `:76`, `:77`, `:78`, `:101` (run 48252138935 artifact) |
| 8 | `GSTEmptyChartLaw.lean` | **CLEAN** (8 audit cmds) | `GSTHodgeProofSpineLib` | **CI-GREEN** run 48257290798 — freshly built (6.8 s); RED at b7e407d3 — error `:102:15` invalid field notation (run 48252138935 artifact) |
| 9 | `GSTOrbitLawCrossWorldTransfer.lean` | **CLEAN** (2 audit cmds; :54 comment) | `GSTHodgeProofSpineLib` | **CI-GREEN** run 48257290798 — freshly built (6.4 s); RED at b7e407d3 |
| 10 | `GSTDegenerateFamilyRefutation.lean` | **CLEAN** (:64-65 comment, :269 English "admit" in comment; 12 audit cmds) | `GSTHodgeProofSpineLib` — **root-only** (verified: only `GSTUniversalClosure:4` imports it; no lane entry, §3) | **CI-GREEN** run 48257290798 (replayed from d5da65f4 green); RED at 017a2779 — error `:216:8` instance synthesis (run 48229000149 artifact) |
| 11 | `GSTNativeWorldtraceSourceReturn.lean` | **CLEAN** (11 audit cmds) | `GSTHodgeOrbitFrontierLib` root (lakefile:2163) — **not** in spine lib, but built by the SAME workflow step; ALSO an ACTIVE lane ("native worldtrace source return", registered exactly once per import-map.py) | **CI-GREEN** run 48257290798 (replayed; unchanged since before wave 4) |

**All 11 modules: CLEAN + CI-GREEN at `0135c834`.** No focus module has a per-module workflow — the sole certification vehicle on this branch is `gst-proof-spine.yml` (one `lake build` of 6 libs: `GSTHodgeProofSpineLib GSTTriangularOrbitLib GSTHodgeProofReceiptsLib GSTHodgeOneSidedOrbitBridgeLib GSTHodgeWeilForwardOrbitLib GSTHodgeOrbitFrontierLib` + separate `GSTTriangularNativeOrbit` and `GSTNativeSourceDiagnosticsLib` steps, each step followed by a fail-grep on `error:|sorryAx|declaration uses 'sorry'`).

## 1b. Repo-wide sorry/axiom scan (1,097 .lean files, comment-aware)

- **Live `axiom` declarations: ZERO repo-wide.** Live `native_decide`: ZERO. Live `sorryAx`: ZERO.
- **12 files with live-code hits — NONE of them a wave-4 module:**
  - `GSTLawStackRound39/41/43/45/46/47/48/49/50.lean` — 58 live `sorry` tactic tokens ("shape only" draft rounds; e.g. `GSTLawStackRound39.lean:43,50,55,63,70,77`). **All unregistered** (see §2), so no CI lane ever compiles them. All 9 files are comment-balanced (opens=closes), so their live-hit verdicts are scanner-sound.
  - `GSTLawStackRound32.lean:106,108,110` — `admit` is a **structure field name** (`admit : ℤ → L → L → Prop`), not the `admit` tactic; identifier-level false positive for naive greps, unregistered draft (comment-balanced 24/24).
  - `questions/deepmind_problem_406/Challenge.lean:25` — live `sorry` in a problem-statement file (the thing to prove), outside every build.
  - `research/pin/mathlib-51e6992/Category_Basic.lean:149` — `throwError "The goal does not contain 'sorry'"` inside a string literal of a pinned Mathlib snapshot; reference material, not built.
- **Comment-trap defused:** raw grep shows 9 `sorry` lines in `GSTLawStackRound40.lean` (:39,:50,:65,:74,…) — **all of them are inside an accidentally unterminated whole-file comment**: line 16 contains `24d^2/-8d^2`, whose `/-` opens a nested comment that steals the file's only remaining `-/` (line 19), leaving the line-1 header comment open to EOF (opens 13 vs closes 12). Every `sorry`, `theorem`, etc. after line 1 is inert text. Comment-aware scan verdict: NO live escape. (Scanners and naive greps over-report here; Lean itself would choke on the unterminated comment — moot since the file is an unregistered draft.)
- All other grep hits across the repo (≈250 lines) are English/docstring text ("admits…", honesty ledgers "No `sorry`, no new axioms…") — comments only. Wave-4 honesty ledgers were spot-checked line-by-line: all comment-position.
- **Scanner soundness for the focus modules:** all 11 wave-4 modules are comment-balanced (`/-` vs `-/`: 35/35, 3/3, 9/9, 14/14, 11/11, 1/1, 7/7, 17/17, 8/8, 22/22, 13/13), so no live escape can hide behind comment-stripping. Independently, the CLEAN verdicts are **certified by CI itself**: any live `sorry`/`sorryAx` in a registered module would surface as `declaration uses 'sorry'`/`sorryAx` in the build log, and run 48257290798 greps for exactly those tokens — zero hits (§4).

## 2. REGISTRATION AUDIT (lakefile.toml, 2,179 lines, 89 `[[lean_lib]]` blocks)

**`GSTHodgeProofSpineLib`** — lines 2135-2142:
```
name = "GSTHodgeProofSpineLib"        # line 2136
roots = ["GSTHodgeProofSpine", "GSTHodgeProofTransport", "GSTHodgeProofScope",      # 2137
         "GSTOrbitTrapFirewall", "GSTHypothesisBBHSAssembler",                      # 2138
         "GSTDegenerateFamilyRefutation", "GSTCrossWorldCertificateTransfer",       # 2139
         "GSTWeightZeroUniversalDischarge", "GSTCMDegreeDKrylovDischarge",          # 2140
         "GSTEmptyChartLaw", "GSTOrbitLawCrossWorldTransfer",                       # 2141
         "GSTHilbertToleranceL1", "GSTUniversalClosure"]                            # 2142
```
- **13 roots = 3 base + all 10 wave-4 spine modules.** The CLOSURE.md instruction "append GSTUniversalClosure" is **DONE** (last root, line 2142). Minor drift: CLOSURE.md cites "lakefile.toml:2137-2139"; the block now spans 2136-2142.
- `GSTNativeWorldtraceSourceReturn` is registered in `GSTHodgeOrbitFrontierLib` (line 2163, roots incl. GSTHodgeOrbitFrontier, 17 roots) — built by the same workflow step of the same green run. Not a spine-lib root, and it doesn't need to be (it predates wave 4 and is an ACTIVE lane of its own).
- **Registration gaps among the 11 focus modules: NONE.** All 11 are registered exactly once; the CI-generated inventory `research/proof-assembly/module-inventory.md` (diff-enforced by the "Check proof entry points and import registry" step, which PASSED in run 48257290798) shows `Lake roots = 1` for each.
- **Repo-wide gap analysis** (import-graph closure over all 789 unique registered roots; script `gap_analysis.py`, output `gap-analysis-orphans.txt`): 1,097 tracked .lean files, 862 covered by some registered root's transitive import closure, **235 orphan modules on disk outside every registered root closure — unverifiable by any CI lane build**. Contents: 19 `GSTLawStackRound*` drafts (incl. all 9 with live sorries), the `research/pin/mathlib-51e6992` snapshot corpus, `waves/*` historical modules, `questions/*`, assorted retired research modules. This is quarantining-by-non-registration, consistent with repo law; no wave-4 module is in this set. (294 modules are registered more than once — an accepted repo pattern; the import-map CI check enforces "exactly once" only for the 12 ACTIVE + 16 diagnostic lane entry modules.)

**Lane-import violations: NONE (mechanically enforced).** `scripts/gst-proof/import-map.py` (run in CI, PASSED at HEAD) hard-errors if any ACTIVE/DIAGNOSTIC lane's transitive cone contains a `GSTTwelvePoint*` module or a LEGACY module (`GSTHypothesisComplete`, `GSTHypothesisSpanningProof`, `GSTHypothesisSpanningCompilerFace`), or if a lane entry is not registered exactly once. `GSTDegenerateFamilyRefutation` (imports `GSTTwelvePointAnalytification` + 4 more, live imports verified at file lines 5-8) and `GSTUniversalClosure` (imports the refutation) are **roots, not lanes** — inventory role "research/archive", historical lane column "—". The only importer of `GSTDegenerateFamilyRefutation` is `GSTUniversalClosure:4`; **nothing imports `GSTUniversalClosure`**. The "root-only quarantine" claim is VERIFIED.

## 3. THE 22 AUDITED DECLARATIONS — cross-check (CLOSURE.md claim vs module vs CI receipt)

`GSTUniversalClosure.lean` contains exactly **22 `#print axioms` commands** and the declaration check shows 21 theorems + 1 noncomputable def behind them (no new axioms anywhere in the module). All 22 outputs appear in the green run's artifact log with exactly `[propext, Classical.choice, Quot.sound]`:

| # | Declaration (all in namespace `GSTUniversalClosure`) | decl line / audit line | CI log line | Axioms |
|---|---|---|---|---|
| 1 | `not_forall_data_GSTHypothesis` | 118 / 123 | 17032 | propext, Classical.choice, Quot.sound |
| 2 | `hodgeConclusion_of_GSTHypothesis` | 132 / 137 | 17033 | propext, Classical.choice, Quot.sound |
| 3 | `hodgeConclusion_iff_bigradedBetti` | 144 / 155 | 17034 | propext, Classical.choice, Quot.sound |
| 4 | `bigradedBettiHodge_of_GSTHypothesis` | 182 / 229 | 17041 | propext, Classical.choice, Quot.sound |
| 5 | `GSTHypothesis_of_bigradedBetti_and_letter_supply` | 191 / 230 | 17042-17044 | propext, Classical.choice, Quot.sound |
| 6 | `universal_GSTHypothesis_iff` | 207 / 231 | 17045 | propext, Classical.choice, Quot.sound |
| 7 | `universal_GSTHypothesis_iff_hodge_conjecture` | 217 / 232 | 17046-17048 | propext, Classical.choice, Quot.sound |
| 8 | `exists_cycle_of_letter_supply_and_seed` | 246 / 269 | 17049 | propext, Classical.choice, Quot.sound |
| 9 | `subsingleton_hodgeFiber_of_eq_bot` | 281 / 460 | 17050 | propext, Classical.choice, Quot.sound |
| 10 | `exists_cyclic_certificate_of_subsingleton_chart` | 300 / 461 | 17051-17053 | propext, Classical.choice, Quot.sound |
| 11 | `exists_cyclic_certificate_of_empty_fiber_chart` | 307 / 462 | 17054-17056 | propext, Classical.choice, Quot.sound |
| 12 | `emptyWordSeedCertificate_hodgeOrbit_zero` | 335 / 463 | 17057-17059 | propext, Classical.choice, Quot.sound |
| 13 | `isKrylovCyclic_of_monogenic` | 346 / 464 | 17060 | propext, Classical.choice, Quot.sound |
| 14 | `exists_cyclic_certificate_of_monogenic_chart` | 361 / 465 | 17061-17063 | propext, Classical.choice, Quot.sound |
| 15 | `native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights` | 380 / 466 | 17064-17066 | propext, Classical.choice, Quot.sound |
| 16 | `native_GST_single_fold_orbit_law_of_subsingleton_weights` | 396 / 467 | 17067-17069 | propext, Classical.choice, Quot.sound |
| 17 | `native_GST_law_of_dead_or_monogenic_world_for_family` | 405 / 468 | 17070-17072 | propext, Classical.choice, Quot.sound |
| 18 | `chart_level_free_territory` | 422 / 469 | 17073 | propext, Classical.choice, Quot.sound |
| 19 | `hodgeAtWeight_of_chart_law_at_middle_world` | 484 / 510 | 17074-17076 | propext, Classical.choice, Quot.sound |
| 20 | `hodgeAtWeight_of_GSTHypothesis_at_middle_world` | 500 / 511 | 17077-17079 | propext, Classical.choice, Quot.sound |
| 21 | `the_closure_verdict` | 521 / 545 | 17080 | propext, Classical.choice, Quot.sound |
| 22 | `emptyWordSeedCertificate` (noncomputable def) | 317 / 558 | 17140 | propext, Classical.choice, Quot.sound |

The expected-axioms claim `[propext, Classical.choice, Quot.sound]` is therefore **CI-VERIFIED, not just asserted**: the workflow's log grep (`sorryAx`, `declaration uses 'sorry'`) plus the presence of every audit line in the tee'd artifact is the enforcement mechanism.

Additional wave-4 audit receipts in the same log (all standard axioms only): BBHS assembler 2, OrbitTrapFirewall 9, CrossWorldCertificateTransfer 9, CMDegreeDKrylovDischarge 5, HilbertToleranceL1 1, WeightZeroUniversalDischarge 3, EmptyChartLaw 8, OrbitLawCrossWorldTransfer 2, DegenerateFamilyRefutation 12, NativeWorldtraceSourceReturn 11 — each count matches the module's source `#print axioms` commands exactly.

## 4. CI RUN LEDGER (branch `integration/gst-hodge-proof-spine`, workflow "GST Proof Spine", `.github/workflows/gst-proof-spine.yml`, 108 runs total on branch; all runs below are `push` events, single job `proof`)

| SHA | Run id | Status | Conclusion | Created | Failed step (from run artifacts) |
|---|---|---|---|---|---|
| ee2ad321 (wave-2/3 legs: persistent wave capacity + Hilbert tolerance return) | 48202395917 | completed | **success** | 2026-12-09T01:09:39Z | — |
| **017a2779** (big module batch 1: refutation, firewall, BBHS assembler, cross-world transfer) | 48229000149 | completed | **FAILURE** | 04:30:32Z | Build+audit step: `GSTOrbitTrapFirewall.lean:122:47-49`, `:209:60-62` type mismatch; `GSTDegenerateFamilyRefutation.lean:216:8` instance synthesis |
| d5da65f4 (repair: orbit-trap arity + degenerate-family datum idiom) | 48233406789 | completed | **success** | 05:05:56Z | — (batch-1 modules certified here first) |
| **b7e407d3** (big module batch 2: weight-zero, CM-degree-D, empty-chart, orbit-law transfer, l1 tolerance, universal closure assembly) | 48252138935 | completed | **FAILURE** | 07:27:21Z | Build+audit: `GSTEmptyChartLaw.lean:102:15`; `GSTWeightZeroUniversalDischarge.lean:59,74,76,77,78,101` |
| e62755a7 (repair 1) | 48253562933 | completed | **FAILURE** | 07:37:27Z | Build+audit |
| 0d62d222 (repair 2) | 48254626890 | completed | **FAILURE** | 07:44:56Z | Build+audit |
| 53424e0e (repair 3) | 48255304681 | completed | **FAILURE** | 07:49:40Z | Build+audit |
| 218d764b (repair 4) | 48256091538 | completed | **FAILURE** | 07:55:05Z | Build+audit |
| 8df2deff (repair 5) | 48256580141 | completed | **FAILURE** | 07:58:34Z | Build+audit: `GSTCMDegreeDKrylovDischarge.lean:292:8` type mismatch |
| **0135c834 (HEAD, repair 6: orbit-step rewrite order)** | **48257290798** | completed | **SUCCESS** | 08:03:16Z | **NONE — all 13 job steps green**, incl. `Check proof entry points and import registry` and `Build GST implication, transport and receipts; audit axioms` |

Per-module workflows: **none exist** for any wave-4 module (no `GSTUniversalClosure.yml`, no `gst-universal-closure.yml`, nothing referencing the 11 module names — verified by grepping all 237 workflow files; only `gst-proof-spine.yml` references `GSTHodgeProofSpineLib`). On this branch the spine workflow is the ONLY workflow that runs (HEAD has exactly 1 run, across all workflows).

### Green-run receipt forensics (artifact `gst-proof-spine-log`, id 16262205226, downloaded and parsed)

- `Build completed successfully (9044 jobs)`; log greps: **0 × `error:`**, **0 × `sorryAx`**, **0 × `declaration uses 'sorry'`**.
- Axiom-audit parser over the full log (script `parse_axioms.py`): 2,304 "depends on axioms" outputs + 17 "does not depend on any axioms"; **every dependency list is a subset of `{propext, Classical.choice, Quot.sound}`** — zero non-standard axioms anywhere in the built cone.
- Fresh builds at HEAD: `GSTWeightZeroUniversalDischarge` (5.7 s), `GSTOrbitLawCrossWorldTransfer` (6.4 s), `GSTEmptyChartLaw` (6.8 s), `GSTCMDegreeDKrylovDischarge` (7.7 s), `GSTHilbertToleranceL1` (4.0 s), `GSTUniversalClosure` (4.9 s).
- Cache-replayed (content-hash-identical to the d5da65f4 green build, audit lines re-emitted): `GSTHypothesisBBHSAssembler`, `GSTOrbitTrapFirewall`, `GSTCrossWorldCertificateTransfer`, `GSTDegenerateFamilyRefutation`, `GSTNativeWorldtraceSourceReturn`, plus the 3 base roots. Replay is content-addressed: any post-d5da65f4 edit would force a rebuild, so these audit lines are valid for HEAD content.

## 5. DISCREPANCIES FOUND

1. **No material proof-integrity discrepancy.** All wave-4 claims in CLOSURE.md verified at HEAD.
2. **(informational) "CI-green Wave-3 modules" composition claim is only true in the final state.** The wave-4 modules were RED from their introduction commits through 8df2deff (7 consecutive red runs, real Lean errors extracted from the artifacts, listed in §4). If any report claims the wave-4 legs were certified at b7e407d3 or earlier — that is FALSE; they are certified ONLY at `0135c834`.
3. **(minor) CLOSURE.md's registration pointer is stale:** "lakefile.toml:2137-2139" → the actual roots block is 2136-2142 (the list grew). The append itself is correctly executed.
4. **(hygiene, outside wave-4 scope)** 235 orphan modules on disk can never be CI-certified as standalone builds, including 9 draft files with 58 live `sorry` tokens (`GSTLawStackRound39/41/43/45/46/47/48/49/50`), a misleading `admit` field name in `GSTLawStackRound32.lean:106`, and `GSTLawStackRound40.lean` whose unterminated line-16 comment (`24d^2/-8d^2`) swallows the whole file — 9 apparent `sorry`s, all inert text (see §1b). They are effectively quarantined by non-registration, and no CI lane on this branch compiles them — but a naive repo-wide grep for `sorry` will flag them; the spine CI grep only sees what it builds.
5. **(false alarm resolved during audit)** GSTTwelvePoint* modules are registered (2× each, lines 946-947 and 1270-1271) and covered by the `GSTDegenerateFamilyRefutation` root closure — an early anomalous pass of my gap-analysis tool reported them as orphans; re-verified via 4 independent methods (raw lakefile grep, tomllib parse, committed CI inventory, fresh import-graph closure): NOT orphans. Current `gap-analysis-orphans.txt` is the corrected, self-consistent output.

## 6. WHAT IS ACTUALLY CERTIFIED GREEN TODAY

At **SHA `0135c834`**, via **run `48257290798`** (the only run at this SHA; artifact verified locally):

- `GSTHodgeProofSpineLib` (13 roots): base `GSTHodgeProofSpine`, `GSTHodgeProofTransport`, `GSTHodgeProofScope` + wave-4 modules `GSTOrbitTrapFirewall`, `GSTHypothesisBBHSAssembler`, `GSTDegenerateFamilyRefutation` (root-only, quarantined from lanes), `GSTCrossWorldCertificateTransfer`, `GSTWeightZeroUniversalDischarge`, `GSTCMDegreeDKrylovDischarge`, `GSTEmptyChartLaw`, `GSTOrbitLawCrossWorldTransfer`, `GSTHilbertToleranceL1`, `GSTUniversalClosure`.
- `GSTHodgeOrbitFrontierLib` (17 roots) incl. **`GSTNativeWorldtraceSourceReturn`**; `GSTTriangularOrbitLib`; `GSTHodgeProofReceiptsLib`; `GSTHodgeOneSidedOrbitBridgeLib`; `GSTHodgeWeilForwardOrbitLib`; plus `GSTTriangularNativeOrbit` and `GSTNativeSourceDiagnosticsLib` (separate steps).
- The import-registry/inventory check: PASSED (no ACTIVE-lane TwelvePoint/legacy import; all 12 ACTIVE + 16 diagnostic lanes registered exactly once; committed inventory = regenerated inventory).
- Axiom audit for the whole 6-lib cone and all 22 closure declarations: `[propext, Classical.choice, Quot.sound]` only, zero sorry/sorryAx/native_decide.

**Nothing else is certified on this branch today.** Every earlier SHA in the wave-4 assembly (017a2779…8df2deff) is red and stays red; ee2ad321 and d5da65f4 are green but predate the closure module.

## Evidence files (this directory)

- `ci-run-48257290798-0135c834-gst-proof-spine.log` — the downloaded green-run build log (1.5 MB, 17,141 lines; `grep -c "error:"` = 0).
- `actions-runs-branch.json` — raw GitHub Actions API response for the branch (108 runs).
- `gap-analysis-orphans.txt` — corrected registration-gap output (235 orphans listed).
- `sorry_scan.py`, `repo_scan.py`, `parse_axioms.py`, `gap_analysis.py`, `debug_gap.py` — audit scripts (comment-aware scanner + TOML/import-graph tools, all local & read-only).
