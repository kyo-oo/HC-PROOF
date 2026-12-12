# WAVE 18 — LANE 18-a: THE AMBIENT PROJECTIVE CHART LAW AT EVERY AMBIENT PROJECTIVE WORLD

**Branch:** integration/gst-hodge-proof-spine.
**Lane 18-a commits:** a1c030e (module + lakefile root 34 + inventory 1125 →
1126), repair round: d71e2e3 (the `smul_eq_mul` trap cure + the κ-free
algebraic-eq-top strengthening).
**GREEN: run 48957725849 at d71e2e3 (job 150579542634) — ALL 13 STEPS
SUCCESS, 9081 spine jobs, zero error, zero sorryAx, zero sorry.** All
THIRTY `#print axioms` receipts of the module — including THE LAW
(`ambientProjectiveChart_orbitLaw`), THE CAPACITY-ENGINE FIRING
(`ambientProjectiveChart_capacity_cyclic`), the derived live-capacity
chart (`ambientProjectiveChart_liveCapacityChart`) and the Clay receipt
(`ambientProjectiveChart_clay`) — are exactly `[propext, Classical.choice,
Quot.sound]` (verified by a timestamp-stripping parse of the CI log; the
only `error:`/`sorryAx` strings in the log are the workflow's own
grep-gate echoes).

## LANE 18-a — THE MATHEMATICS (the wave-13 named next strike, closed)

At EVERY ambient projective world `projectiveWorld n` (`n` arbitrary), the
designed honest chart datum and THE FULL ORBIT LAW:

```lean
theorem ambientProjectiveChart_orbitLaw (n : Nat)
    (kappa : AmbientProjectiveClassFamily n) :
    NativeGSTSingleFoldOrbitLaw (projectiveWorld n)
      (ambientProjectiveChartDatum n kappa)
```

for EVERY class family `kappa` (including the all-zero family — the
finite-line/lane-17-b honesty precedent; nonvanishing gates only the
liveness receipts).  This closes the wave-13 record's named next strike
#2 at the designed-datum honesty layer: "the FULL orbit law at every
ambient projective world", generalizing lane 17-b from `n = 1` to all `n`.

* **The datum** (`ambientProjectiveChartDatum n kappa`, `@[reducible]` — the
  wave-17 rounds-3/4 instance-synthesis cure): the wave-8/9 honest
  analytification; the bigrading — weight 0 the closed-row degree-zero
  pure-(p,p) design (`theProjectiveHodgeBigrading.bigrading n 0`), every
  weight `1 ≤ p ≤ n` the wave-44 span bigrading on the single class
  `kappa p`, every weight `p > n` the stash pattern (the lane-17-b
  three-arm match generalized to the `if h : q + 1 ≤ n` cutoff arm); the
  cycle-class maps — weight 0 the PROVED honest augmentation map
  `ambientCycleClassZero n` (wave 11), every weight `1 ≤ p ≤ n` the
  designed mass-to-class reading `Z ↦ (nativeCycleMass … p Z) • kappa p`,
  zero above the cutoff.
* **The general seed-mass equation** (`ambientSubspaceCycle_mass_one`,
  the `(n, p)`-general form of the lane-17-b n=p=1 instance): the honest
  codimension-`p` subspace cycle `ambientSubspaceCycle n p` has mass one
  at every `(n, p)` with `p ≤ n` — a one-line defeq application of the
  corpus's own uniform `nativeCycleMass_point` (general in `V` and `p`);
  the wave-14-b `[pt]`-cycle instance was the only one previously in the
  corpus.
* **The law** (per-weight assembly — the wave-46 merged engine is the
  `n = 1` three-arm shape and does NOT fit arbitrary `n`): weight 0 by
  the wave-11 augmentation row (`ambient_weight_zero_chart_cyclic n _
  rfl rfl` — both rfls held at the cutoff-arm match, the two-datum
  precedent); every weight `1 ≤ p ≤ n` by the universal closure's
  monogenic empty-word engine at the subspace cycle (the designed fiber
  IS the span of the class; the seed's designed class IS the class);
  every weight `p > n` by the BBHS subsingleton row over the stash-⊥
  fiber.
* **THE C-2 CAPACITY DISCHARGE** (the command scroll's principal strike):
  at every live chart (`1 ≤ q+1 ≤ n`, `kappa (q+1) ≠ 0`), the FULL
  cardinal-capacity configuration of the C-2 gate is DERIVED (never
  assumed): the singleton fiber basis (the wave-13 compiler
  `singletonBasis` at the fiber seed, whose nonvanishing is the wave-14-a
  `seed_ne_zero_of_class_ne_zero`), the algebraic-eq-top row (κ-free —
  the row holds at the zero class too), the coarsest world structure
  `emptyWorlds Unit`, the constant world family at the algebraic Hodge
  subspace, the vacuous return law, the ternary capacity inequality
  `3^0 < |recurrentLabels|` (`coarsest_capacity_of_top`), and the free
  rank-one successor-fold supply — and
  `GSTCardinalTernaryGeometryReturn.originalX_cyclic_of_cardinal_capacity`
  is FIRED on it: **the first capacity-engine firing at POSITIVE weights**
  (the wave-13 firings were all at weight 0), at every live chart of
  every ambient projective world.  The `LiveCapacityChart` receipt
  (`ambientProjectiveChart_liveCapacityChart`) is the DERIVED C-2
  configuration in the closure's own packaging.
* **The receipts:** the Clay receipt (both conjecture forms at the datum,
  every ambient world); the per-weight κ-conditional liveness
  (`kappa (q+1) ≠ 0` → the weight-`q+1` fiber is ⊥-free).
* **The honesty ledger (module header):** the span-vs-true-(p,p)-locus
  identification at weights `1 ≤ p ≤ n`, the designed-class-vs-fundamental-
  class identification, and the classical vanishing at `p > n` are the
  LEDGERED classical inputs; nothing is claimed about the maps being THE
  G0-C fundamental-class maps, and nothing is claimed at any non-ambient
  `SmoothProjectiveComplexScheme`.

## The repair ledger (CI rounds)

* Round 1 (a1c030e, run 48957147770, red ~3 min): ONE root error —
  `GSTAmbientProjectiveChartLaw.lean:214:29`, the `map_smul'` field of the
  mass-to-class map: `rw [map_smul, smul_smul, ← smul_eq_mul]` (the verbatim
  corpus-green body of the lane-17-b original) TRAPS at general `p`: the
  reversed `smul_eq_mul` pattern `?a * ?b` matches the DEGREE INDEX
  `2 * p` (a Nat mul) inside the dependent type of `kappa p`, and the
  rewrite motive explodes ("kappa p … expected to have type
  RationalSingularCohomology … _a").  The lane-17-b original's
  degree-literal `2` is trap-free — the trap is a NEW general-`p` scar.
  Everything else in the module elaborated on round 1 (all 30
  declarations; only the tail rewrite of one field was red).
  **THE CURE (d71e2e3):** close the post-`map_smul` goal by the EXACT
  scalar-tower associator — `rw [map_smul]; exact smul_assoc q
  (nativeCycleMass … p Z) (kappa p)` — no kabstract, no motive, defeq
  unification only.  **ERA-SCAR BANKED: never `rw [← smul_eq_mul]` (or any
  implicit-argument `?a * ?b` rewrite) in a context whose TYPE INDICES
  contain Nat muls — the kabstract pattern matches the index and the
  dependent motive explodes; instantiate explicitly or close by `exact`
  with a named algebra lemma.**
* Round 2 (d71e2e3, run 48957725849): GREEN, all 13 steps, zero
  error/sorryAx/sorry, all 30 receipts `[propext, Classical.choice,
  Quot.sound]`.
* The round-1 linter warning (`hk` unused in the algebraic-eq-top row) was
  repaired by STRENGTHENING the row to its κ-free form (the proof never
  used the hypothesis — the row holds at the zero class too); both
  capacity-discharge call sites updated.

## The ledger after the wave

* The FULL orbit law at every ambient projective world: CLOSED at the
  designed-datum honesty layer (the span/stash design; the true-(p,p)
  identifications remain the ledgered classical inputs — the same
  honesty layer at which lane 17-b's line law was certified).
* C-2's capacity face at rank-1 live charts: DERIVED AND FIRED at every
  positive weight of every ambient world (wave-13's weight-0-only firings
  generalized).  The rank ≥ 2 frontier is unchanged (the diagonal-letter
  classification still pins it to a non-scalar Hodge-compatible realized
  letter).
* The liveness front (honest NONZERO classes): lane 17-a's sphere bridge
  at `n = 1` (three designed seams, the draft is COMPLETE); at general
  `(n, p)` the honest fundamental classes of the linear subspaces
  `ℙ^(n-p) ⊂ ℙ^n` and the `H^{2p}` nonvanishing remain the ledgered
  classical core.
* G0-A/B/C/D at arbitrary `V`, C-1 fiber finiteness at arbitrary `V`:
  unchanged (the nine-gate ledger of `GSTUniversalGenuineClosure`).

## Named next strikes

1. **Lane 17-a completion** (the sphere bridge's three designated seams —
   the design is complete, the spelling battles resolve in one CI round
   per the round-2 experience): `exists_live_ambient_line_chart` — the
   first LIVE positive-weight ambient chart with an HONEST NONZERO class
   at `n = 1`; then the ℙ¹ weight-1 chart of lane 18-a becomes genuinely
   live via the composition receipt.
2. **The honest ambient classes at general `(n, p)`**: the fundamental
   classes of the linear subspaces `ℙ^(n-p) ⊂ ℙ^n` in the honest rational
   singular cohomology of the wave-8/9 analytification (the heavy
   classical core) — composing with this lane's datum gives the honest
   liveness at every weight of every ambient world.
3. **The rank ≥ 2 supply front** (unchanged from wave 13): a non-scalar
   Hodge-compatible realized letter — the eigenvalue/Lefschetz
   computation on the graph letters at the ambient worlds, where the
   pure-(p,p) bigrading makes Hodge compatibility free.
4. **C-1 fiber finiteness at arbitrary `V`** (the Betti finiteness gate) —
   unchanged.
