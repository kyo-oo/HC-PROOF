# BRIEF FRONT-WMERGE — the Route C merge (the W front's final landing)

You are a Lean 4 strike agent in the HC-PROOF campaign (the Hodge conjecture
assault). Your Task ID: FRONT-WMERGE.

## LAWS (absolute)
- Repo: `/home/z/hc-repo`, branch `research/gpt6-gst-hypothesis-part1-chow-square-20261110` (already checked out). Work ONLY in this repo.
- CI-ONLY Lean law: NEVER run lake/lean locally, NEVER git push, NEVER create axioms, NEVER native_decide. You WRITE/EDIT files; the commander pushes; CI (Lean 4.33.0-rc2 + Mathlib) owns compilation.
- ZERO `sorry` anywhere in files you touch.
- CORPUS-COMPOSITION LAW: mapped composition of existing names only; cite file:line at each use.
- You ARE ALLOWED to edit ONLY these four files: `GSTQuadricRulingWordRouteC.lean`, `GSTQuadricHodgeData.lean`, `GSTQuadricFinalAssembly.lean`, `GSTClayClosureOfGST.lean`. Do NOT edit lakefile.toml or workflows (the commander does; return the needed entries in your final message).

## TARGET
Execute THE MERGE — the FRONT-W route report's §7 steps 2-4 (step 1 is DONE by strike 140).

## READ FIRST (in this order)
1. `research/records/FRONT-W-route-report.md` — the complete design (Route C: the σ-compatible middle-class redesign). §7 is your merge plan; §3 the identity argument; R1-R9 the risk sites with alternates.
2. `GSTQuadricRulingWordRouteC.lean` — the 836-line draft, COMPLETE (zero real sorry): §0 the seed-swap gate + `quadricRulingSeedSwap_of_pointSwap` (:235, takes `hpt : QuadricRulingPointSwap m` as a hypothesis), §1 the one functional + the C-class (`quadricMiddleCycleClassC` :288), §2 `quadricHodgeDataC` (:382), §3 the letter (`quadricRulingSwapLetter_realizes` :487), §4 the word (`quadricRulingSwapWordC` :555), §5 W_hodge (:599), §6 hconj (:660), §7 `quadricRulingSwapWordC_gates` (:734).
3. `GSTQuadricRulingPointSwap.lean` — STRIKE 140, CI-GREEN: `quadricRulingPointSwap (m : ℕ) : QuadricRulingPointSwap m` (unconditional, kernel-stamped). THE GATE IS DISCHARGED. Check the exact namespace.
4. `GSTQuadricHodgeData.lean` — the file you merge into: `quadricMiddleCycleClass` (:545-572, the TWO-choice-functional design to be REPLACED by the C-design), `quadricMiddleCycleClass_seedA/_seedB`, `quadricHodgeData` (:751-772), the fiber receipts, the closure `quadric_world_hodge_closure` (:972-1173). READ THE PORT NOTES at the end (QH-1..QH-7) — they are this file's last CI battle's elaborator laws; obey them.
5. `GSTQuadricFinalAssembly.lean` — the capstone `quadric_world_hodge_closure_of_gates` (:189-278).
6. `GSTClayClosureOfGST.lean` — `clay_quadric_of_gates` (:182-255).

## THE MERGE PLAN (execute ALL steps)

### STEP 2 (register the draft's gate discharge)
Add `import GSTQuadricRulingPointSwap` to `GSTQuadricRulingWordRouteC.lean`. Wherever the draft takes `QuadricRulingPointSwap m` as a hypothesis (`quadricRulingSeedSwap_of_pointSwap`'s `hpt` :235, and the §7 gates bundle :734+), thread the discharge `GSTQuadricRulingPointSwap.quadricRulingPointSwap m` (verify the exact qualified name in that green file) so the §7 result `quadricRulingSwapWordC_gates` becomes unconditional at its lattice input. Keep every other proof untouched.

### STEP 3 (the redesign merge into GSTQuadricHodgeData.lean)
Replace `quadricMiddleCycleClass` (:545-572) by the C-design `quadricMiddleCycleClassC` (from the RouteC draft §1: `Z ↦ φ Z • α + φ (σ_* Z) • β` with φ := the one functional reading (1,0) on (Z_A, Z_B), σ_* := the involution's native pushforward at the middle weight — the draft's §1 has the full construction). Thread the seed-swap binder: `quadricHodgeData` (:751-772) gains the `hswap : QuadricRulingSeedSwap m Z_A Z_B`-shaped input (the draft's `QuadricRulingSeedSwap` :161 and its §2 `quadricHodgeDataC` :382 have the exact threading — mirror it). Re-prove `quadricMiddleCycleClass_seedA/_seedB` through the gate (the drafted `quadricMiddleCycleClassC_seedA/_seedB` :343/:358 are the twins). THE BIGRADING IS UNCHANGED so every fiber receipt (`quadricHodgeData_middleFiber`, `_liveFiber`, `_zeroFiber`, `_deadFiber`) transfers verbatim — mirror them with the C-class spelling only where the class appears (the closure's `hclassA` site :1008-1011). Re-run the closure `quadric_world_hodge_closure` at the merged data (R7's verdict: the closure proof consumes only (i) the seed equation `class Z_A = α`, (ii) the fiber receipts (bigrading-only, unchanged), (iii) the gates — so the re-run is the same proof body with the C-twin seed equations).

### STEP 4 (the re-freeze)
`GSTQuadricFinalAssembly.lean`: thread the new `hswap` binder into the data-term of `quadric_world_hodge_closure_of_gates` (fed with the drafted reduction at the ruling seeds: `quadricRulingSeedSwap_of_pointSwap m (the lattice input) … (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)` — check the draft's exact spelling at :235-261). Then ADD new public theorems (do NOT rewrite the capstone's statement if you can avoid it — the least-risk path: ADD the word-triple construction theorems): the W/W_hodge/hconj triple at the assembled data spelling (adapt the draft's §7 `quadricRulingSwapWordC_gates` + `_hodge` + `_hconj` to the final assembly's exact assembled data term), so the three word gates have unconditional constructions.
`GSTClayClosureOfGST.lean`: only if needed — add the corresponding receipts at the assembled data (mirror `clay_quadric_of_gates` with the word-triple constructed), or leave untouched if the assembly additions suffice. Minimal-touch principle.

## RISK LAWS (from the report R1-R9 + QH-1..QH-7 + the strike-140 laws)
QH-1: the smart `▸` CANNOT be used in dite-branches — the explicit `Eq.mpr (congrArg …)` transports. QH-2: `split` ONLY on the dites. QH-3: the instance-boundary — term-mode `▸`-casts (`equation ▸ lemma-term`). QH-7: the FULLY SPELLED data-term everywhere; the seed-reading bridges go through `Subtype.ext`. R2: the dite receipts at the C-data mirror the corpus pattern verbatim (the explicit `Eq.rec` transport, `split` only, the case-1 `rfl` through proof irrelevance); the new `hswap` binder rides the transported branch — the re-elaboration disease may strike; alternate: term-mode `Eq.mpr (congrArg …)` transports. R3: the `A`-instance/data-instance boundary — the corpus's own closure rw's the same-shaped receipt (`GSTQuadricHodgeData.lean:1010`). R4: the `ofBijective`-coe unification via `LinearEquiv.symm_apply_apply`. R8: the phantom opens (`open GSTHigherDimensionalStressTest` for `rulingSwapLetter`, `GSTQuadricPrimitiveRulingGeometry` for `RulingCycle`, the Stage2D/2F/2G opens — mirror the existing opens of each file). STRIKE-140 LAW (the coe law): `rw [Ideal.mem_comap]`'s output rides the RINGHOM coe while a graded-hom action lemma's pattern rides the GRADED coe — `rw`'s keyed matching does NOT unfold one into the other; the repair: the Iff's `.mpr` inside `refine` + the `show`-bridge into the target coe spelling + the same-spelling `rw`.

Verify EVERY name you use exists (grep the repo). The draft's citations were authoring-time; re-verify the load-bearing ones (`quadricRulingInvolution`, `quadricSwapOperator`, `quadricMiddleAtlas`, `realizedWordPair`, `graphCorrespondence`, `quadricOneLetterWord`, `nativePointPushforward_eq`, `quadricRulingInvolution_coheight`, `quadricRulingInvolution_pointResidueWeight`, `quadricRulingInvolution_apply_apply`).

## FINAL MESSAGE
Return: (1) per-file summary of the edits, (2) the lakefile `[[lean_lib]]` entries needed (a `GSTQuadricRulingWordRouteCLib` + any root additions), (3) the CI watch-lists, (4) the risk sites you flagged. Do NOT edit lakefile.toml or .github/workflows yourself.
