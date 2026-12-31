# W6-4 — Integration and CI: what the repo's CI gates and what "green" certifies

GLM audit, wave 6 / audit 4. Clone `repos/HC-PROOF`, branch `glm53/universal-gst-word`, head `d3b23085`, base `ed3f1f9f` (= `origin/integration/gst-hodge-proof-spine`). No lake or lean was run; every statement is read from files or git history. **GLM-PROPOSED** marks my inference, not owner text. The local ref `integration/gst-hodge-proof-spine` is `ce55ed72`, 5 commits behind `origin`.

**Answer.** The owner's gate `gst-proof-spine.yml` kernel-compiles `GSTHodgeProofSpineLib` (196 roots, including `GSTHodgeProofSpine` and `GSTUniversalGenuineClosure`) and fails on `error:`, `sorryAx` or `declaration uses 'sorry'`. A green run certifies that `closeFamily` and the *conditional* theorem `universal_GSTHypothesis_of_inputs` type-check without `sorry`. It pins no axiom list (`#guard_msgs` occurs 0 times in the repo), and it never compiles `GSTQuantaFluxClosure.close_family`, `GSTQuantaFluxOrbit.totality` or `GSTSOriginalWord`, which no workflow builds. **GLM-PROPOSED:** at the integration head the gate's inventory step fails on a clean checkout before any Lean runs (section 2).

## 1. Workflows that build Lean

Of 240 files in `.github/workflows/`, 231 contain `lake build`, 5 use `lake env lean`, and 7 never mention `lake` (`advanced-gst-dependency-audit`, `gst-entire-lean-source-map`, `gst-integer-surgery-optimizer`, `gst-fermat-cubic-405-rank`, `gst-finite-line-lane-rider`, `gst-full-lean-import-audit`, `gst-k3-cyclotomic-graph-rank`). 200 workflows build one `lake build` target each, 8 build two, 5 build three, 7 build five to fifteen, and 20 have no `lake build` line. Push-branch filters (a workflow may list several): `research/*` 156, `mathbox/**` 64, `main` 63, `sol/**` 14, `clean/**` 7, `integration/**` 3, `glm53/*` 1, `astra/*` 1. 238 of 240 also accept `workflow_dispatch`.

Failure greps in use (`grep -nE`, number of workflows): `'error:|sorryAx|✖'` 108; `'error:|sorryAx|unknown constant|unknown identifier'` 52; `'error:|sorryAx|unknown identifier|unsolved goals|failed to synthesize'` 15; `'error:'` 12; `'^[[:space:]]*(axiom|sorry|admit)[[:space:]]'` 4; `'sorryAx'` 2; `'error:|sorryAx|declaration uses .sorry.'` 2; `'error:|sorryAx|declaration uses .sorry'` 2; four further single-use variants. Among the four workflows below, only the gate and the GLM workflow match `error:` together with `declaration uses .sorry`. The four are:

- `.github/workflows/gst-proof-spine.yml` (push to `integration/gst-hodge-proof-spine`, plus dispatch). Targets: `GSTTriangularNativeOrbit`; `GSTNativeSourceDiagnosticsLib`; `GSTHodgeProofSpineLib GSTTriangularOrbitLib GSTHodgeProofReceiptsLib GSTHodgeOneSidedOrbitBridgeLib GSTHodgeWeilForwardOrbitLib GSTHodgeOrbitFrontierLib GSTCampaignSupportLawsLib`. Fails on import-map exit, inventory diff, lake exit, or `'error:|sorryAx|declaration uses .sorry.'`.
- `gst-owner-matching-wave-birth.yml` (same branch). Target `GSTOwnerMatchingWaveBirthLib`; fails on lake exit or `grep -E "declaration uses 'sorry'|sorryAx"` (lines 105-106). Does not reach the target.
- `gst-source-construction.yml` (same branch). Target `GSTSourceConstructionLib`. Its build step is `set +e` … `exit 0` (lines 258-261), so it never fails on a Lean error and certifies nothing.
- `glm-universal-gst.yml` (push to `glm53/universal-gst-word`, plus dispatch). Targets `GLMSingleWord` and `GLMRulingFold` in two jobs.

### 1a. The owner's gate, `.github/workflows/gst-proof-spine.yml`

Quoted in full with file line numbers; blank lines are dropped.
```yaml
  1| name: GST Proof Spine
  3| on:
  4|   push:
  5|     branches:
  6|       - 'integration/gst-hodge-proof-spine'
  7|     paths:
  8|       - '**/*.lean'
  9|       - 'GSTHodgeProof*.lean'
 10|       - 'GSTHodgeTriangularDischarge.lean'
 11|       - 'GSTHodgeOneSidedOrbitBridge.lean'
 12|       - 'GSTHodgeWeilForwardOrbit.lean'
 13|       - 'GSTQuadraticBlockOrbit.lean'
 14|       - 'GSTTriangularNativeOrbit.lean'
 15|       - 'GSTHodgeSingleHypothesis*.lean'
 16|       - 'GSTHodgeOrbitFrontier.lean'
 17|       - 'GSTNativeEffectiveChowBudget.lean'
 18|       - 'GSTNativeCalibrationCancellation.lean'
 19|       - 'GSTNativeLocalExcessBranch.lean'
 20|       - 'GSTWeilSeedDiscriminator.lean'
 21|       - 'research/proof-assembly/**'
 22|       - 'lakefile.toml'
 23|       - 'lake-manifest.json'
 24|       - 'lean-toolchain'
 25|       - 'scripts/gst-proof/**'
 26|       - '.github/workflows/gst-proof-spine.yml'
 27|   workflow_dispatch:
 29| permissions:
 30|   contents: read
 32| concurrency:
 33|   group: gst-proof-spine-${{ github.ref }}
 34|   cancel-in-progress: true
 36| jobs:
 37|   proof:
 38|     runs-on: ubuntu-24.04
 39|     timeout-minutes: 300
 40|     steps:
 41|       - uses: actions/checkout@v5
 42|       - name: Check proof entry points and import registry
 43|         run: |
 44|           python3 scripts/gst-proof/import-map.py
 45|           python3 scripts/gst-proof/import-map.py --format inventory > /tmp/gst-module-inventory.md
 46|           diff -u research/proof-assembly/module-inventory.md /tmp/gst-module-inventory.md
 47|       - name: Restore pinned Lean toolchain
 48|         uses: actions/cache/restore@v4
 49|         with:
 50|           path: ~/.elan
 51|           key: hc-lean-toolchain-Linux-quadric-points-gate
 52|           restore-keys: hc-lean-toolchain-Linux-
 53|       - name: Install pinned Lean and fetch matching Mathlib cache
 54|         shell: bash
 55|         run: |
 56|           set -euo pipefail
 57|           if [ ! -x "$HOME/.elan/bin/lake" ]; then
 58|             curl -fsSL --retry 3 https://github.com/leanprover/elan/releases/download/v4.2.4/elan-x86_64-unknown-linux-gnu.tar.gz |
 59|               tar xz -C "$RUNNER_TEMP" elan-init
 60|             "$RUNNER_TEMP/elan-init" -y --default-toolchain none
 61|           fi
 62|           echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
 63|           export PATH="$HOME/.elan/bin:$PATH"
 64|           lake exe cache get
 65|       - name: Build isolated triangular elimination
 66|         run: lake build GSTTriangularNativeOrbit
 67|       - name: Build independent source diagnostics
 68|         shell: bash
 69|         run: |
 70|           set -euo pipefail
 71|           lake build GSTNativeSourceDiagnosticsLib 2>&1 | tee gst-source-diagnostics.log
 72|           if grep -nE 'error:|sorryAx|declaration uses .sorry.' gst-source-diagnostics.log; then
 73|             exit 1
 74|           fi
 75|       - name: Restore GST build cache
 76|         uses: actions/cache/restore@v4
 77|         with:
 78|           path: .lake/build
 79|           key: hc-lean-incremental-Linux-proof-spine-${{ github.sha }}
 80|           restore-keys: |
 81|             hc-lean-incremental-Linux-proof-spine-
 82|             hc-lean-incremental-Linux-quadric-points-gate-
 83|             hc-lean-incremental-Linux-
 84|       - name: Build GST implication, transport and receipts; audit axioms
 85|         shell: bash
 86|         run: |
 87|           set -euo pipefail
 88|           lake build GSTHodgeProofSpineLib GSTTriangularOrbitLib GSTHodgeProofReceiptsLib GSTHodgeOneSidedOrbitBridgeLib GSTHodgeWeilForwardOrbitLib GSTHodgeOrbitFrontierLib GSTCampaignSupportLawsLib 2>&1 | tee gst-proof-spine.log
 89|           if grep -nE 'error:|sorryAx|declaration uses .sorry.' gst-proof-spine.log; then
 90|             exit 1
 91|           fi
 92|       - name: Save successful GST build cache
 93|         if: success()
 94|         uses: actions/cache/save@v4
 95|         with:
 96|           path: .lake/build
 97|           key: hc-lean-incremental-Linux-proof-spine-${{ github.sha }}
 98|       - uses: actions/upload-artifact@v4
 99|         if: always()
100|         with:
101|           name: gst-proof-spine-log
102|           path: |
103|             gst-proof-spine.log
104|             gst-source-diagnostics.log
105|           if-no-files-found: ignore
```

### 1b. The GLM workflow, `.github/workflows/glm-universal-gst.yml`

Job 1 (`verify-glm-universal`, lines 1-78) is quoted in full with file line numbers; blank lines are dropped. Job 2 (`verify-glm-ruling-fold`, lines 80-136) repeats job 1 after substituting `glm-ruling-fold` for `glm-universal`, `GLMRulingFold` for `GLMSingleWord`, `verify-glm-ruling-fold` for `verify-glm-universal`, and `timeout-minutes: 170` for `150`; the only lines that still differ are quoted after job 1.
```yaml
  1| name: GLM Universal GST (single-word obligation)
  3| on:
  4|   push:
  5|     branches:
  6|       - glm53/universal-gst-word
  7|     paths:
  8|       - 'GLM*.lean'
  9|       - 'lakefile.toml'
 10|       - '.github/workflows/glm-universal-gst.yml'
 11|   workflow_dispatch:
 13| permissions:
 14|   contents: read
 16| concurrency:
 17|   group: glm-universal-gst-${{ github.ref }}
 18|   cancel-in-progress: true
 20| jobs:
 21|   verify-glm-universal:
 22|     runs-on: ubuntu-24.04
 23|     timeout-minutes: 150
 24|     steps:
 25|       - uses: actions/checkout@v5
 26|       - name: Restore pinned Lean toolchain
 27|         uses: actions/cache/restore@v4
 28|         with:
 29|           path: ~/.elan
 30|           key: hc-lean-toolchain-${{ runner.os }}-${{ hashFiles('lean-toolchain') }}
 31|       - name: Install pinned Lean and Mathlib cache
 32|         shell: bash
 33|         run: |
 34|           set -euo pipefail
 35|           if [ ! -x "$HOME/.elan/bin/lake" ]; then
 36|             curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.0-rc2 || curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.0-rc2
 37|           fi
 38|           echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
 39|           export PATH="$HOME/.elan/bin:$PATH"
 40|           lake exe cache get
 41|       - name: Check proof entry points and import registry
 42|         run: |
 43|           python3 scripts/gst-proof/import-map.py
 44|       - name: Kernel compile the GLM single-word lemmas
 45|         shell: bash
 46|         run: |
 47|           set -euo pipefail
 48|           export PATH="$HOME/.elan/bin:$PATH"
 49|           if lake build GLMSingleWord > glm-universal-lean.log 2>&1; then
 50|             echo 'LEAN PASSED: GLM single-word obligation lemmas'
 51|           else
 52|             echo 'LEAN FAILED: GLM single-word obligation lemmas'
 53|             grep -nE 'error:|sorryAx|✖' glm-universal-lean.log | tail -n 100 || true
 54|             tail -n 60 glm-universal-lean.log
 55|             exit 1
 56|           fi
 57|           if grep -nE 'error:|sorryAx|declaration uses .sorry' glm-universal-lean.log; then
 58|             echo 'FORBIDDEN TOKEN IN BUILD LOG'
 59|             exit 1
 60|           fi
 61|       - name: Print axioms of the final theorems
 62|         shell: bash
 63|         run: |
 64|           export PATH="$HOME/.elan/bin:$PATH"
 65|           lake env lean GLMSingleWord.lean > glm-universal-axioms.log 2>&1 || { tail -n 60 glm-universal-axioms.log; exit 1; }
 66|           cat glm-universal-axioms.log
 67|           if grep -nE 'sorryAx' glm-universal-axioms.log; then
 68|             echo 'FORBIDDEN: sorryAx in axiom printout'
 69|             exit 1
 70|           fi
 71|       - uses: actions/upload-artifact@v4
 72|         if: always()
 73|         with:
 74|           name: glm-universal-lean-logs
 75|           path: |
 76|             glm-universal-lean.log
 77|             glm-universal-axioms.log
 78|           retention-days: 14
```

Job 2 lines that still differ:
```yaml
 80|   verify-glm-ruling-fold:
 82|     timeout-minutes: 170
 95|             curl -sSf https://raw.githubusercontent.com/elan-init/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.0-rc2 || curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.0-rc2
103|       - name: Kernel compile the repo-typed ruling-fold instantiation
109|             echo 'LEAN PASSED: GLM ruling-fold instantiation'
111|             echo 'LEAN FAILED: GLM ruling-fold instantiation'
112|             grep -nE 'error:|sorryAx|✖' glm-ruling-fold-lean.log | tail -n 120 || true
119|       - name: Print axioms of the ruling-fold theorems
```

Job 2 also omits job 1's `tail -n 60` line (:54). Job 1's install line (:36) names `leanprover/elan`; job 2's (:95) names `elan-init/elan`. Both fall back to `https://elan.lean-lang.org/elan-init.sh`, and neither uses the owner's pinned `v4.2.4` tarball (gate :58). **GLM-PROPOSED:** whether these URLs resolve was not verified. Unlike the gate, the GLM workflow runs `import-map.py` without the `--format inventory` diff, and its `paths:` filters omit `research/proof-assembly/**`.

## 2. What a green gate run certifies

- **Lake roots built.** Line 66 builds the single root `GSTTriangularNativeOrbit` (`GSTTriangularOrbitLib`, lakefile:2187-2188) with no log grep. Line 71 builds `GSTNativeSourceDiagnosticsLib` (lakefile:2213). Line 88 builds seven libs; `GSTHodgeProofSpineLib` has 196 roots (lakefile:2137-2181), among them `GSTHodgeProofSpine` (:2137), `GSTCanonicalGenuineFamily` (:2145) and `GSTUniversalGenuineClosure` (:2146).
- **`#print axioms`.** The workflow has none of its own; the step title "audit axioms" (:84) is realised only by the `sorryAx` grep on the build log (:89). The commands sit in the sources and run during the build: `GSTHodgeProofSpine.lean:37-38` (`closeFamily`, `stage2G_of_GST`), `GSTUniversalGenuineClosure.lean:546-554` (nine, including `#print axioms universal_GSTHypothesis_of_inputs` at :550), `GSTHodgeProofTransport.lean:86-88`, `GSTHodgeProofScope.lean:23`, `GSTCanonicalGenuineFamily.lean:375-378`. Whether their output reaches `gst-proof-spine.log` under `lake build` was not verified.
- **No pinning.** `#guard_msgs` occurs in no `.lean` file in the repo. The expected set `[propext, Classical.choice, Quot.sound]` is prose only (`GSTUniversalGenuineClosure.lean:573`).
- **Fails when.** (1) `import-map.py` exits non-zero; (2) `diff -u` on the inventory exits non-zero (:46); (3) `lake build` exits non-zero (`set -euo pipefail` at :70 and :87); (4) `grep -nE 'error:|sorryAx|declaration uses .sorry.'` matches in either teed log (:72, :89).
- **Does not fail when.** A printed axiom list contains any axiom other than `sorryAx`, or a module declares a new `axiom`. No real `axiom` declaration exists in tracked `.lean` files at `d3b23085` (the 7 regex hits are prose inside doc-comments).
- **Certified (kernel type-check, no `sorry`):** `GSTHodgeProofSpine.closeAt` (:22), `closeFamily` (:28), `stage2G_of_GST` (:32), and `GSTUniversalGenuineClosure.universal_GSTHypothesis_of_inputs` (:387). The last is the target only in conditional form: `theorem universal_GSTHypothesis_of_inputs (inp : ClassicalG0Inputs)` `(hC1 : canonical_fiber_finiteness inp)` `(hC2 : canonical_live_chart_discharge inp) : GSTHodgeProofSpine.GSTHypothesis (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)`. Green certifies `hC1 → hC2 → target`; it does not discharge `hC1` or `hC2`, which the module itself describes as "five named grade-labeled hypothesis definitions, consumed as explicit parameters" (:563-566).
- **Not certified:** `GSTQuantaFluxClosure.close_family` (:168, which takes `fin`, `start`, `push` hypotheses for arbitrary `data`), `GSTQuantaFluxOrbit.totality` (:190), and every theorem in `GSTSOriginalWord.lean`. Verified: `GSTQuantaFluxClosure` has 0 hits in `lakefile.toml` and 0 in any workflow; its only importer is `GSTQuantaFluxNativeResearch.lean:4`, a root of `GSTQuantaFluxNativeResearchLib` (lakefile:2392), which no workflow builds. `GSTSOriginalWord` (lakefile:2312) and `GSTQuantaFluxOrbit` (:2319) are roots of the same unbuilt lib. `GLMSingleWord` and `GLMRulingFold` (`GLMUniversal`, lakefile:2395-2397) are built only by `glm-universal-gst.yml`.
- **Integration-head defect (GLM-PROPOSED).** `ed3f1f9f` committed the inventory row `| [CheckRound1123](../../CheckRound1123.lean) | research/archive | — | 29 | 0 |`, but `CheckRound1123.lean` is tracked in no branch (`git log --all -- CheckRound1123.lean` is empty; `ed3f1f9f` has 1787 tracked `.lean` files against 1788 inventory rows). `import-map.py` collects files with `git ls-files --cached --others --exclude-standard` (:157), so it includes untracked files. A clean checkout therefore regenerates the inventory without that row, and `diff -u` (:46) fails before any Lean step. A green gate on `ed3f1f9f` cannot have come from a clean CI checkout.

## 3. The lake registry and `import-map.py`

- `lakefile.toml` has 94 `[[lean_lib]]` blocks. Registrations, counted as occurrences of the quoted name: `GSTHodgeProofSpine` 1 (:2137, `GSTHodgeProofSpineLib`); `GSTUniversalGenuineClosure` 1 (:2146, same lib); `GSTQuantaFluxClosure` 0; `GSTSOriginalWord` 1 (:2312, `GSTQuantaFluxNativeResearchLib`); `GLMSingleWord` 1 (:2397, `GLMUniversal`); `GLMRulingFold` 1 (:2397, `GLMUniversal`). These match the inventory's "Lake roots" column.
- **Checked**, for each of the 69 lanes in `ACTIVE ∪ DIAGNOSTICS` (13 + 56; the 4 `LEGACY` lanes are exempt): (a) the transitive local import closure contains no module starting `GSTTwelvePoint` and none of `GSTHypothesisComplete`, `GSTHypothesisSpanningProof`, `GSTHypothesisSpanningCompilerFace`, else `parser.error(f"{name} imports fixed-model proof modules: {', '.join(banned)}")` (:172); (b) the lane entry is registered exactly once, else `parser.error(f"{name} must be registered exactly once, found {registered[name]}")` (:174). Both exit with status 2.
- **Not checked:** five `LANES` labels that belong to no role set (`bounded atomic family return`, `cardinal mixed radix capacity`, `cardinal ternary capacity`, `cardinal ternary geometry return`, `permanent Hilbert return`); anything about the two GLM modules or `GSTQuantaFluxClosure`, which are not lanes (their registration count is printed, not enforced); any theorem statement; `LEGACY` lanes (`GSTHypothesisSpanningProof` is registered 3 times and passes). Import parsing stops at the first `\nset_option` (:129).

## 4. The module inventory

`research/proof-assembly/module-inventory.md:5` reads "Total modules: 1789; active cone: 228; diagnostic-only cone: 90." at `d3b23085` (228 active, 90 diagnostic, 1471 research/archive). The role is computed at `import-map.py:178-188`: `active` if the module lies in the union of import closures of the 13 `ACTIVE` lane entries, else `diagnostic` if it lies in the union over the 56 `DIAGNOSTICS` entries, else `research/archive`. Registration in the lakefile plays no part. Rows: `GSTHodgeProofSpine` active (:809); `GSTUniversalGenuineClosure` research/archive (:1595) although it is a spine-lib root, because `GSTHodgeProofSpine.lean` imports only `GSTHodgeSingleHypothesisOrbitCore` (:1) and the dependency runs the other way (`GSTCanonicalGenuineFamily.lean:4` imports `GSTHodgeProofSpine`); `GSTQuantaFluxClosure` research/archive with 0 roots (:1462); `GSTSOriginalWord` research/archive (:1505); `GLMRulingFold` (:15) and `GLMSingleWord` (:16) research/archive.

## 5. Integration history for the target files

`git log --oneline -20 -- GSTHodgeProofSpine.lean GSTUniversalGenuineClosure.lean GSTQuantaFluxClosure.lean GSTSOriginalWord.lean lakefile.toml` returns 20 commits. Only two touch a cone module; the other 18 touch `lakefile.toml` alone.

- Touching cone modules: `d64ba82e` 2026-12-31 (kyo-oo), `GSTQuantaFluxClosure.lean`, "Prove native sharp p-cut branches and genuine singular-chain contact detector; integrate verified Astra closure"; `b59276ae` 2026-12-31 (kyo-oo), `GSTSOriginalWord.lean`, "Integrate exact Astra GSTSOriginalWord from verified Quanta-Flux dependency cone".
- Lakefile only, 2026-12-31 (kyo-oo): `442c19e0` "Register 41 verified native geometry upgrades in QFSL research library"; `6feef42a` "Register all verified conormal, actual packet and weighted source upgrades"; `91f73d59` "Register verified native geometric source upgrades in QFSL library"; `7a80c758` "Register exact Astra Quanta-Flux Orbit/Escape dependency cone"; `3b930e38` "GST QFSL: lakefile.toml verified scheduler and source upgrade"; `19ab49ab` "GST: register verified completed normal quotient length"; `8a810797` "GST: register verified formal axis, box and diagonal Jacobian quotient length modules"; `46e5f5e5` "GST: register prior native drafts and Quanta-Flux Source Law for compilation".
- Lakefile only, GLM: `bd27cfa5` 2027-01-01 (kyo-oo) "GLM: rank corollary and repo-typed ruling-fold instantiation (GLMRulingFold), registered as a lake root with its own CI job"; `91c5e87a` 2026-12-31 (GLM (z.ai)) "GLM: the single-word obligation made exact (honest-orbit range lemma, nilpotent-word rank bound, witness world with no cyclic word, blind-read identities)".
- Lakefile only, 2026-12-20/21 (Z User), subjects truncated: `f2e87288` "Wave-30 W30-ASM1 (the integration push): S-B'S SHEAR FAMILY LANDED + …"; `b81da51f` "Wave-29 R9 G1 (the one-round opus swarm): THE REPAIR SHIELD TOTAL + …"; `337766c6` "Wave-28 R8 G1-2 (the shield-strike push): SHIELD III'S SECOND WAVE + …"; `542667c5` "Wave-28 R8 G1-1 (the vault push, mid-round): THE C10 KEYSTONE FAMILY + …"; `87eef92d` "Wave-27 G1-5 (the integration pass): THE M5 CAPSTONE — …"; `00f0dd96` "Wave-27 G1-4 (the integration pass): THE CREST — …"; `28a8dc6d` "Wave-27 G1-3 (the integration pass): THE LAYER-1 CONSUMERS — …"; `686d1b83` "Wave-27 G1-2 (the integration pass): THE NOTES-FORGE FIVE — …".
- Introducing commits (each added its file in the same commit; all are ancestors of `ed3f1f9f`): `close_family` in `d64ba82e` (2026-12-31, kyo-oo); `universal_GSTHypothesis_of_inputs` in `4dd4aabc` (2026-12-09, Z User, "Prove fold unitality, Vandermonde-Krylov spanning, weight-zero Vandermonde discharge, dimension ladder, and stratification gate; ship the G0 skeleton in hypothesis form; …"); `totality` in `aa26f091` (2026-12-31, kyo-oo, "Integrate exact Astra GSTQuantaFluxOrbit from verified Quanta-Flux dependency cone"). `GSTHodgeProofSpine.lean` was added in `edb85e10` (2026-12-05, kyo-oo).

## 6. Branch hygiene of `glm53/universal-gst-word`

`git log --oneline ed3f1f9f..d3b23085 --stat` lists 9 commits. `GLMSingleWord.lean` is touched by all nine (`91c5e87a` adds it, +285). `bd27cfa5` adds `GLMRulingFold.lean` (+107), extends `.github/workflows/glm-universal-gst.yml` (+58, on top of the +78 that `91c5e87a` added), and changes one `lakefile.toml` line and two inventory lines. The remaining commits are `7b1d690a`, `8fef19a7`, `3f1e710c`, `17c67698`, `4c2e4714`, `2d64c31a`, `d3b23085`, all `GLMSingleWord.lean` only. No file outside `GLMSingleWord.lean`, `GLMRulingFold.lean`, `lakefile.toml`, `.github/workflows/glm-universal-gst.yml`, `research/proof-assembly/module-inventory.md` is touched. The tip equals `origin/glm53/universal-gst-word`, and its merge base with `origin/integration/gst-hodge-proof-spine` is `ed3f1f9f`.

Net `lakefile.toml` diff `ed3f1f9f..d3b23085` is one hunk, `@@ -2390,3 +2390,8 @@`, appended after the `GSTQuantaFluxNativeResearchLib` roots; its five added lines are `+` (blank), `+# GLM (Session 036): the single-word obligation, abstract Mathlib-only lemmas.`, `+[[lean_lib]]`, `+name = "GLMUniversal"`, `+roots = ["GLMSingleWord", "GLMRulingFold"]`. Per commit, `91c5e87a` added the block with `roots = ["GLMSingleWord"]` and `bd27cfa5` changed that one line to `roots = ["GLMSingleWord", "GLMRulingFold"]`.

The inventory's net diff changes "Total modules: 1788" to "1789", adds `| [GLMRulingFold](../../GLMRulingFold.lean) | research/archive | — | 2 | 1 |` and `| [GLMSingleWord](../../GLMSingleWord.lean) | research/archive | — | 0 | 1 |`, and removes the `CheckRound1123` row discussed in section 2. At `d3b23085` the 1789 rows equal the 1789 tracked `.lean` files. All five changed files match the gate's `paths:` filters (`'**/*.lean'`, `'lakefile.toml'`, `'research/proof-assembly/**'`), so merging the branch into integration triggers the gate.
