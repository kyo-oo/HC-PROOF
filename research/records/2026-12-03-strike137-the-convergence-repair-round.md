# Strike 137 — THE CONVERGENCE REPAIR ROUND (THE CAPSTONE GREEN + the word packaging GREEN + ML-3 part 1)

**Date**: 2026-12-03 (the locked-in final round, session 3)
**Branch tips**: `b2c1a8b` (state recovery) → `2146988c` (the 16-site repair) → `492dd74b` (the V-type law) → `9f2a65ef` (the equiv-direction law) → `cff612ae` (ML-3 part 1)

## THE ROUND'S KERNEL STAMPS (the certified convergence architecture)

* **`GSTQuadricRulingWord` GREEN** (run at `492dd74b`) — the W-gate's packaging
  layer: `quadricOneLetterWord` (the one-letter realized word), the packaging
  receipt `quadricOneLetterWord_cohomologyOperator` (the word's pair IS the
  correspondence's operator — the `add`/`smul`/`zero`/`realizedWordPair`
  equation assembly), and **`quadricRulingWordOfSpine`** — the W-gate's
  reduction: given the geometric cycle-class spine at the assembled quadric
  Hodge data, the ruling-swap involution's graph realization packaged as the
  one-letter word (the word EXISTS as soon as the spine does — Route C is
  the W-gate's discharge front).
* **`GSTQuadricFinalAssembly` GREEN** (run 47171647477 at `9f2a65ef`) —
  **THE CAPSTONE `quadric_world_hodge_closure_of_gates`**: the gate-reduced
  FIRING of `quadric_world_hodge_closure` — from the named gates
  (G0 classification, G2 path-joinedness, G3 live homology, α β hαβ,
  G5 ruling lattice, Z hZne, W W_hodge hconj), **BOTH ELEMENTWISE CONJECTURE
  FORMS** (`EveryHodgeClassIsRationalAlgebraic` ∧
  `EveryHodgeClassIsFiniteRationalCombination`) land at the assembled quadric
  Hodge data at **every `m ≥ 1`**. Everything between the named gates and
  both conjecture forms is PROVED: the κ-family is reduction-only
  (`quadricKappaZero` the constant class + the ML-2 choice classes at the
  live weights from G3; `quadricKappa_ne_zero` both branches), hmono₀ is the
  scaffold's `mono₀_of_gates` at G2 through the definitional carrier, the
  firing is strike 128's executed closure at the full plug-in scope.

## THE CAPSTONE'S ROAD TO GREEN (three repair pushes)

1. **`2146988c` — the 16-site body repair**: the five phantom namespace
   opens (`GSTGeometricRealizationStage2D/2G`, `GSTComponentCohomologyZero`,
   `GSTNonzeroCohomologyOfHomology`, `GSTHigherDimensionalStressTest` — for
   `codimensionCycles`, `rationalHodgeSubspace`, `componentCohomologyZeroEquiv`,
   `exists_nonzero_cohomology_of_nontrivial_homology`, `rulingSwapLetter`);
   G2 reshaped to the scaffold's choice-function gate (`Path x y` is a TYPE,
   not a Prop — the data-gate form, matching `mono₀_of_gates`'s `hpath`
   binder); ALL TEN hZne-slot lambdas replaced by the theorem's own `hZne`
   binder (the lambdas produced κ-nonvanishing, the slot wants Z-nonvanishing).
2. **`492dd74b` — THE V-TYPE NAMESPACE LAW**: `HodgeBigradedBettiData`,
   `RealizedFiniteClosedCorrespondence`, `RealizedCorrespondenceWord` all bind
   `V : GSTProjectiveOverC.SmoothProjectiveComplexScheme`; the word file's
   unqualified `SmoothProjectiveComplexScheme` resolved to the root spelling —
   **`open GSTProjectiveOverC`** (the green CorrespondenceAlgebra's own open
   block is the law). Result: the word lane GREEN; the assembly's own body
   CLEAN (its run's only errors were the word file's five V-type mismatches).
3. **`9f2a65ef` — THE EQUIV-DIRECTION LAW**: `e (e.symm f) = f` is
   **`LinearEquiv.apply_symm_apply`** (`symm_apply_apply` is the flipped
   composition `e.symm (e b) = b`) — the capstone's last standing site
   (line 128, `quadricKappaZero_ne_zero`'s h1). Result: GREEN.

## ML-3 PART 1 (in CI battle at `cff612ae`, lane `gst-quadric-middle-pair`)

`GSTQuadricMiddlePair.lean` — the middle-pair reduction engine, part 1:

* `QuadricMiddleHomology m` — the named homology gate: two closed degree-`2m`
  cycles of the honest cone-quotient space + the pair non-boundary law (the
  primitive rank-2 homology input).
* `quadricMiddle_separatorA/B` — the separator pair through the annihilator
  engine on the **boundary quotient** (the annihilator's own internal route,
  doubled): `φA` reads 1 on `zA`, 0 on `zB`, vanishes on every boundary;
  `φB` the mirror.
* The successor content mapped and named in the header: the wrapped classes
  (the ML-2 pattern doubled), the **reading-linearity gate** (the evaluation
  at a fixed cycle is linear in the cochain — the pair-independence's one
  honest linear-algebra input; ML-2 dodged it), the independence assembly
  (the relation pushed through the linear homology iso, reassembled as ONE
  quotient image via the `Submodule.mkQ` linearity, read at the two cycles).

## THE ROUND'S ELABORATOR LAWS (banked)

1. **THE V-TYPE NAMESPACE LAW**: the correspondence-algebra structures bind
   `V : GSTProjectiveOverC.SmoothProjectiveComplexScheme`; any file that
   names them must `open GSTProjectiveOverC` — an unqualified
   `SmoothProjectiveComplexScheme` elsewhere resolves to the root spelling.
2. **THE EQUIV-DIRECTION LAW**: `e (e.symm f) = f` is `apply_symm_apply`;
   `e.symm (e b) = b` is `symm_apply_apply` — pick by the composition order.
3. **THE PATH-TYPE LAW**: `Path x y` is a `Type` (the path structure), never a
   Prop; a path-joinedness PROP must be `Nonempty (Path x y)`-shaped, but the
   scaffold's `hpath` binder is the CHOICE FUNCTION `∀ x y, Path x y` (a
   data gate, like G0).
4. **THE hZne-SLOT LAW**: `quadricHodgeData`'s hZne binder wants
   `Z p ≠ 0` (the cycles), NOT the κ-classes — the closure's hκne is a
   SEPARATE binder that never enters quadricHodgeData.
5. **THE GATE-BODY CASCADE LAW**: a poisoned binder (autoImplicit phantom)
   aborts that binder's region; errors BELOW it may mask deeper shape errors —
   the assembly's 10 wrong lambdas surfaced only as the 253:28 mismatch
   because the 190/205/230 phantoms poisoned everything above.
6. **THE WORKFLOW-ARTIFACT LAW**: the lanes' grep tails eat error bodies —
   the FULL Lean log rides the `*.log-artifact` upload; ALWAYS pull the
   artifact for the bodies.
7. **THE MULTIEDIT-INDENT LAW**: MultiEdit is sequential-per-edit in this
   harness (a failed trailing edit does not roll back applied ones) — verify
   the file state after any partial failure report.

## THE STATE OF THE GATES (the certified architecture's residue)

| Gate | Content | Status |
|------|---------|--------|
| G0 `QuadricPointsGate m` | `ComplexPoint (quadricWorld m) ≃ QuadricSpace m` | named gate (strike 129/130 chart machinery is the route; the F1 discharge files — `GSTFiniteLinePointsGateDischarge*` — are the multi-file template) |
| G2 `QuadricSpacePathJoined m` | the choice-function path-joinedness | named gate |
| G3 `QuadricLiveHomology m` | `Nontrivial H_{2p}` at live weights | named gate (THE deep front — no corpus engine) |
| α β hαβ | the middle pair | ML-3 part 1 pushed; part 2 mapped (wrapped classes + reading-linearity + assembly) |
| G5 `QuadricRulingLattice m` | the ruling coheight facts | named gate (bricks GREEN; the chain war continues) |
| Z hZne | the codim-family | direct plug-ins (the tower's linear family GREEN for p ≤ m; the p > m sub-quadric route is the successor) |
| W W_hodge hconj | the ruling-swap realized word | the packaging GREEN + the spine reduction GREEN — Route C (the spine instance) is the discharge front |

## NEXT (the mapped successor fronts, in priority order)

1. ML-3 part 2: the wrapped classes + the reading-linearity + the assembly
   (the module's header holds the map; the boundary-quotient separator route
   is banked in part 1).
2. Route C (the spine front) for the W-gate — the biggest new-math piece.
3. G0's discharge — the multi-file chart-classification campaign, mirroring
   the F1 discharge wave.
4. G3 — the honest quadric homology front (the deepest; start at m=1
   calibration per the council map).
5. The lattice chain war (the lower bound + the `QuadricRulingLatticeUpper`).
6. The tower's p > m half (the sub-quadric route: the restricted form's
   irreducibility).

## ML-3 PART 1 GREEN (postscript, run at `e48f2cc4`)

The `gst-quadric-middle-pair` lane went GREEN on its third run: the named
homology gate `QuadricMiddleHomology m` + the two separators
(`quadricMiddle_separatorA/B` — the annihilator engine on the boundary
quotient, doubled) are KERNEL-STAMPED. The two repair rounds banked:

8. **THE CARRIER-SPELLING LAW (the deepest of the round)**: the
   boundary-quotient type must ride the SHORT COMPLEX'S OWN `X₂` spelling
   (the range's carrier); a chains-spelling in the `⧸`-type resolves
   `Submodule.hasQuotient` at a second, defeq-but-distinct instance — the
   "not type-correct under implicit transparency" disease that kills rw
   and simp at range boundaries.
9. **THE PLAIN-RANGE LAW**: `LinearMap.mem_range` of a PLAIN linear map
   (the boundary `f : X₁ →ₗ X₂`) gives the VALUE equation directly — no
   `Subtype.val` congrArg (that was ML-2's toCycles-range case, whose
   codomain was the kernel subtype).
10. **THE SET-QUOTIENT INSTABILITY LAW**: `set q := Submodule.mkQ B`
    poisons the goal's quotient instances; full spellings (no `set`, no
    `show`) are the stable form. `LinearMap.smul_zero` does not exist —
    the finishers are `smul_zero`/`map_zero`/`smul_eq_mul`.
11. **THE ABEL LAW**: module-level linear identities
    (`t • zB - zA = (-1) • zA + t • zB`) close by `abel` after
    `rw [hw, neg_one_smul]`.
12. **THE DISPLAY-CORRUPTION REAFFIRMATION**: the bash transport eats
    `[h`-bytes BOTH WAYS — an `rg` display can show corruption that is NOT
    in the file; the Read tool and the CI logs are the only honest
    witnesses.

## THE ROUND'S FINAL TALLY (all kernel-stamped this session)

| Stamp | Content |
|-------|---------|
| `GSTQuadricRulingWord` GREEN | the W-gate's packaging: `quadricOneLetterWord`, the operator receipt, `quadricRulingWordOfSpine` (the W-gate reduces to the spine) |
| `GSTQuadricFinalAssembly` GREEN | **THE CAPSTONE `quadric_world_hodge_closure_of_gates`** — from the named gates, BOTH elementwise conjecture forms at every `m ≥ 1`; everything between the gates and the closure PROVED |
| `GSTQuadricMiddlePair` GREEN | ML-3 part 1: the `QuadricMiddleHomology` gate + the boundary-quotient separator pair |
