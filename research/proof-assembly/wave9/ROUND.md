# WAVE 9 — LANE 9-a CLOSED: the ambient projective Hodge bigrading (G0-B's ℙ^n base case)

**GREEN receipt: run 48513219199 at `3507777`, 2026-12-10 — all steps green
(the full 9061-job build; `GSTProjectiveHodgeBigrading` built fresh in 3.8 s),
zero `error:`, zero `sorryAx`, the import-registry check PASSED (after the
canonical inventory regeneration commit), every `#print axioms` receipt
exactly `[propext, Classical.choice, Quot.sound]`.**

## The strike

The named next strike #1 of the wave-8 round record (`wave8/ROUND.md`): the
G0-B gate at the ambient base case — CONSTRUCTED:

* `GSTProjectiveHodgeBigrading.projectiveWorld n : SmoothProjectiveComplexScheme`
  — the packaged ambient carrier: the scheme `projectiveSpace n`, the
  canonical structure map, the SMOOTHNESS
  `projectiveSpace_smoothness n : Smooth (projectiveSpaceToBase n)` — the
  quadric/line lanes' locality cascade (`finiteLine_smoothness` /
  `quadric_smoothness` verbatim, partner branch deleted): the universe-0
  local-instance fork, source-locality at the variable cover
  (`projCover_iSup` from `projCoverHomogeneous` + `projCoverAdjoin`), the
  per-chart `basicOpenIsoSpec` retype, the wave-8 chart square
  (`projChartSquare`), the affine criterion `HasRingHomProperty.Spec_iff`
  with the per-chart `projChart_ringHom_smooth` (via `projChartEquiv` =
  `AlgEquiv.ofBijective` + `Algebra.Smooth.of_equiv`), and the identity
  closed immersion (isomorphisms are closed immersions;
  `CategoryTheory.IsIso.id`).
* `projectiveWorldAnalytification n` — the G0-A row at the ambient carrier:
  the wave-8 `g0A_analytification_unconditional` applied, no gate input.
* `GSTProjectiveHodgeBigrading.purePPBigrading VQ p` — the pure-(p,p)
  bigrading engine for ANY rational vector space (the `stashBigrading`
  pattern transposed from slot 0 to the diagonal slot `ppIndex p`):
  `(p,p)`-slot = ⊤, off-diagonal slots = ⊥, with the independence
  (`iSupIndep_def` + `iSup₂_le` + `disjoint_iff, top_inf_eq`) and spans
  (`le_iSup` at the diagonal) laws — pure module algebra, no geometry.
* `theProjectiveHodgeBigrading : ProjectiveHodgeBigradingData` — the G0-B
  row's record (the wave-8 gate mirror): the bigrading family
  `projectiveHodgeBigrading n p` at every dimension and weight over the
  honest degree-2p singular cohomology of the ambient analytification,
  carrying the purity law (`ppComponent = ⊤`) and the degeneracy law as
  fields; NO gate input.
* `projectiveHodgeFiber_eq_top n p` — THE FIBER LAW: under the constructed
  bigrading every degree-2p rational class of the ambient analytification
  is a rational Hodge class (`rationalHodgeSubspace_of_top`) — the
  downstream input for the monogenic/BBHS consumers at the ambient rows.
* `g0B_projective_row n p` — the assembled row statement.

## The honest classical input (unchanged grade)

The construction is the GENUINE Hodge bigrading of the ambient projective
space exactly under the classical PURITY theorem (the true Hodge
decomposition of degree-2p classes is concentrated in bidegree (p,p); odd
cohomology vanishes).  That theorem is classical, NOT in Mathlib at the pin,
and NOT proved here; the row is graded `classical-unimplemented` exactly as
`GSTCanonicalGenuineFamily` records G0-B.  What the kernel certifies: the
family exists with its purity/degeneracy/fiber laws, over the honest wave-8
analytification, for every ambient dimension at once.

## The repair loop (one round; ZERO Lean repairs)

1. Run 48512840347 at `0150935` RED at the import-registry check ONLY: the
   module inventory was stale (1113 vs 1114 modules; the new module's row
   missing) — all Lean build steps skipped.  The canonical fix (the repo's
   own `scripts/gst-proof/import-map.py --format inventory`, the same
   command CI runs, the same fix every module-adding commit made:
   a94403e, f6cf339): commit `3507777`.
2. Run 48513219199 at `3507777` GREEN.  The Lean module itself compiled
   clean on the FIRST push — no elaboration errors, no repair rounds on the
   Lean side.  (The transposition discipline held: every proof body is a
   CI-green twin — `stashBigrading`, `quadChartMap_injective`,
   `quadChartEquiv`, `quadPolySmooth`, `quadChart_smooth`,
   `quadChart_ringHom_smooth`, `lineCoverHomogeneous`, `lineCoverSpan`,
   `lineCover_iSup`, `finiteLine_smoothness`/`quadric_smoothness` — with
   the partner branch deleted and the wave-8 ambient chart algebra as the
   substrate.)

New scar for the ledger: a module-adding push must regenerate
`research/proof-assembly/module-inventory.md` IN THE SAME COMMIT (the CI's
registry check runs BEFORE the Lean build steps; a stale inventory kills the
run in ~17 seconds without ever compiling the new module).

## Where the nine-gate ledger now stands

| Gate | Status after this round |
|---|---|
| G0-A analytification | **DISCHARGED UNCONDITIONALLY** (wave 8) |
| G0-B genuine Hodge bigrading | **ℙ^n BASE CASE CONSTRUCTED** (this lane: the pure-(p,p) family + fiber law; the genuineness graded classical-unimplemented — the purity theorem) |
| G0-C genuine cycle-class map | open (classical-unimplemented: fundamental classes) |
| G0-D geometric cycle-class spine | open (classical-unimplemented: the four arteries, incl. `algebraic_is_hodge`) |
| C-0 weight-zero generator | open (classical: augmentation + GAGA connectedness; the ambient connectedness input is the natural next row, via the cone-quotient chart sections + the path-connected union chain) |
| C-1 Betti fiber finiteness | open (classical) |
| C-2 live-chart discharge | open (**HC-grade**: return law + capacity count + successor-fold supply) |
| S-1 the seed side | open (**HC-grade**) |
| S-2 the supply side | open (**HC-grade**) |

The certified boundary theorem is unchanged: G2-for-G0 ⟺ HC on the live
charts ∧ collision-recycling.

## Named next strikes (in dependency order)

1. G0-C at the ambient base case: the fundamental-class map for the linear
   subspaces of ℙ^n (the Chern-class/cell route; the honest degree-2p
   cohomology computation — the H^{2p} ≅ ℚ·h^p row — is the load-bearing
   classical input, downstream of this lane's purity twin).
2. C-0's connectedness input at the ambient carrier: path-connectedness of
   `projectiveWorldAnalytification n`'s cone-quotient space (the chart
   sections' continuity via the coinduced-topology universal property, the
   path-connected union chain over the standard charts, the n = 0 singleton
   case) — the first of C-0's two named classical inputs at the ambient
   rows.
3. The F1' gate on genuine middle-world varieties (the wave-7 fixture
   witness converted to a live-chart construction).

The engine never stops; it never lies.
