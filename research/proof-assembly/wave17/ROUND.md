# WAVE 17 — THE AMBIENT LINE CHART LAW + THE SPHERE-BRIDGE DRAFT

**Branch:** integration/gst-hodge-proof-spine.
**Lane 17-b commit:** 4266399 (module + lakefile root + inventory 1123→1124), repair
rounds: 5599562 (the header-order/inventory repair), 2261315 (the four
`rationalHodgeSubspace` parenthesization repairs), 41a798d (the haveI instance
bridge, superseded), e194eef (the definitive fix: `ambientLineChartDatum`
marked `@[reducible]` — the projection-spelling instance pathology).
**GREEN: run 48926925200 at e194eef (job 150479568617) — ALL 13 STEPS
SUCCESS, 9080 spine jobs, zero error, zero sorryAx, zero sorry.** Every
`#print axioms` receipt of the module: `[propext, Classical.choice,
Quot.sound]` — including THE LAW ITSELF
(`GSTAmbientLineChartLaw.lean:469: 'ambientLineChart_orbitLaw' depends on
axioms: [propext, Classical.choice, Quot.sound]`).
**Lane 17-a (the draft):** GSTProjectiveLineSphereBridge.lean — TRACKED,
UNREGISTERED, UNBUILT (the GSTLawStackRound43 draft discipline: outside
every lane closure, never in a lakefile lib). NOT a CI claim.

## LANE 17-b — THE MATHEMATICS (the first positive-dimensional ambient orbit law)

At `projectiveWorld 1` (the complex projective line, the wave-8/9/10/11
constructed ambient world), the designed honest chart datum
`ambientLineChartDatum κ` — parameterized by an arbitrary degree-2 class
`κ` of the honest analytification — and THE FULL ORBIT LAW:

```lean
theorem ambientLineChart_orbitLaw (κ) :
    NativeGSTSingleFoldOrbitLaw (projectiveWorld 1) (ambientLineChartDatum κ)
```

for EVERY `κ` (the finite-line honesty precedent: the law holds for every
sphere class including zero; nonvanishing gates only the liveness receipt).

* **The datum:** the wave-8/9 honest analytification `projectiveWorldAnalytification 1`;
  the bigrading — weight 0 the closed-row degree-zero pure-(p,p) design
  (`theProjectiveHodgeBigrading.bigrading 1 0`), weight 1 the wave-44
  span bigrading on the single class, weights `p+2` the finite-line stash
  pattern (`GSTFiniteLineHonestHodgeData.lean:202-217` verbatim); the
  cycle-class maps — weight 0 the PROVED honest augmentation map
  `ambientCycleClassZero 1` (wave 11), weight 1 the designed
  mass-to-class reading `Z ↦ (nativeCycleMass … 1 Z) • κ`, zero above.
* **The certificates:** weight 0 by the wave-11 augmentation row
  (`ambient_weight_zero_chart_cyclic 1 _ rfl rfl` — the three-arm-match
  consumption, NO adapter needed: both rfls held at CI round 2); weight 1
  by the universal closure's monogenic engine at the honest wave-14-b
  `[pt]` subspace cycle (the seed-mass equation via `nativeCycleMass_point`);
  the dead weights by the BBHS subsingleton row over the stash-⊥ fibers.
* **The law:** the wave-46 merged live-core engine
  `positive_dimensional_live_core_law` — the exact consumption pattern of
  the finite-line gate.
* **The receipts:** the Clay receipt (both conjecture forms at the datum);
  the κ-conditional liveness (`ambientLineChart_live_one`: κ ≠ 0 → the
  weight-1 fiber is ⊥-free).
* **The honesty ledger (module header):** the span-vs-true-(1,1)-locus
  identification, the designed cycle-class's degree identification, and
  the stash vanishing are the LEDGERED classical inputs; nothing is
  claimed at projectiveWorld n for n ≥ 2.

## LANE 17-a — THE DRAFT (the sphere bridge; the design is COMPLETE)

`GSTProjectiveLineSphereBridge.lean` — the homeomorphism bridge between
the ambient line's analytification space and the corpus's concrete unit
2-sphere, plus the cohomology transfer of the nonzero degree-2 sphere
class — the first positive-degree class at any ambient projective world.

**Constructed and complete in the draft:** the cone↔Option roundtrips
(`coneToOptPt`'s setoid respect; both quotient roundtrips via
`Quotient.sound`); the space-level composites over the corpus's wave-10
`ambientConeEquiv 1` (both continuity receipts already CI-green); both
function-level cancellation laws (reducing to the corpus's Riemann laws
`sphereToCoord_coordToSphere`/`coordToSphere_sphereToCoord`); the
stereographic distance computation
(`dist_stereoImageVec_northPole_sq`: squared distance = 4/(normSq t + 1));
the forward pole ε-δ (`coneSphereLift_pole_continuousAt`); the affine
norm-square formula (`sphereAffine_normSq`: normSq t = (1+s₂)/(1−s₂));
the forward continuity assembly; the cohomology transfer and iso receipts
(`plConePullback_comp_pushback`/`plConePushback_comp_pullback`);
`ambientLineClassOf_ne_zero`; `exists_nonzero_ambient_line_class`; the
lane-17-b composition receipts.

**Three designated seams (flagged `sorry` + the DESIGNATED REPAIR POINTS
footer — the draft discipline, never in a lane closure):** the inverse's
non-pole branch assembly; the inverse's pole TUBE argument (the design:
ball B(v₀,r₀) → the ℂ*-scaled tube B((c,0),|c|r₀) by saturation, the
landing `dist (t,1) (t,0) = 1 < |t| r₀` once normSq t > 1/r₀², the
neighborhood `s₂ > (1−r₀²)/(1+r₀²)`); the northPole element spelling in
the case split. The pinned-spelling repair list (WithLp.continuous_toLp,
Subtype.dist_eq, dist_pi_lt_iff, the TopCat.ext binder) is banked in the
module footer.

**The next strike:** complete the three seams (the tube's mathematics is
designed in full — the module header §; the CI round-2 experience shows
the spelling battles resolve in one round with the log in hand), register
as the next spine root, and fire `exists_live_ambient_line_chart`.

## THE REPAIR LEDGER (CI rounds so far)

* Round 1 (4266399, run 48924889406, red 0m09s): the gate step — the
  committed inventory row said "Local imports: 0" vs CI's 9 (the
  pre-repair header had `set_option`/`noncomputable section` BEFORE the
  imports — illegal Lean 4 order, and the import-parse zeroing); the
  header-order fix + inventory regeneration (5599562).
* Round 2 (5599562, run 48925023768, red ~3m): the four
  `rationalHodgeSubspace` parenthesization defects (the unapplied
  bigrading family passed where the weight-applied bigrading is required);
  every other error — the unknown-identifier chains, cyclic_one's
  sorry-cascade, the dead-tactic warnings — was downstream of these four
  roots. Fixed at 2261315. THE TWO-RFL WEIGHT-ZERO ROW HELD (the adapter
  repair point did not fire).
* Round 3 (2261315, run 48925842067, red ~2m): ONE error — the instance
  synthesis at the monogenic engine's projection-spelled binder
  (`Module ℚ (RationalSingularCohomology (ambientLineChartDatum κ)
  .analytification (2 * 1))`); every other declaration of the module
  elaborated. Repaired by a haveI bridge (41a798d).
* Round 4 (41a798d, run 48926448706, red ~2m): the haveI path DIAMONDED
  against the literal-spelling path (synthesized-vs-inferred AddCommMonoid
  mismatch). THE ROOT OF BOTH ROUNDS: the datum's projections are stuck at
  instances transparency (a regular def does not unfold there) — the
  definitive fix: `@[reducible]` on `ambientLineChartDatum` (e194eef), the
  haveI removed.
* Round 5 (e194eef, run 48926925200): **GREEN.**

Axiom receipts: all `[propext, Classical.choice, Quot.sound]` (the artifact
audit; zero sorryAx). Era-scar banked: a CONSTRUCTED datum consumed by
generic engines must be `@[reducible]` — its projections are needed at
instances transparency, and no haveI bridge can repair the duality (the
bridge itself diamonds).
