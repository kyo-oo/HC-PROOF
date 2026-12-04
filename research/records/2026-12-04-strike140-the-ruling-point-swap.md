# Strike 140 — THE RULING POINT SWAP: the W front's named gap closed

**Date**: 2026-12-04 (the total-comprehension round)
**Branch**: `research/gpt6-gst-hypothesis-part1-chow-square-20261110`
**File**: `GSTQuadricRulingPointSwap.lean` (new) + `GSTQuadricRulingPointSwapLib` (lakefile) + `gst-quadric-ruling-point-swap.yml` (CI lane)

## THE TARGET

`QuadricRulingPointSwap m` — the single named DRAFT-GAP of the W front
(`FRONT-W-route-report.md` gap 1, the Route C draft `GSTQuadricRulingWordRouteC.lean`
§0): the involution `σ : X_j ↦ X_{2m+1-j}` exchanges the two ruling generic points:

```
(quadricRulingInvolution m).hom (quadricRulingPointA m) = quadricRulingPointB m
(quadricRulingInvolution m).hom (quadricRulingPointB m) = quadricRulingPointA m
```

## THE ROUTE (the finite-line twin transposed — GATE-L's own machinery)

The twin is `GSTFiniteLineCycleCorrespondenceAction.lean:150-256` (all green, the
M-cycle letters' point-action receipts):

* **L1** `quadricRulingInvolution_apply_ideal`: the point-action receipt —
  `(σ x).asHomogeneousIdeal = x.asHomogeneousIdeal.comap (quadSwapGraded m)`,
  the pin's `ProjectiveSpectrum.comapFun` chain closed by the show-bridge `rfl`
  (the twin's `finiteLineCycle_apply_ideal` — the SAME pinned
  ProjectiveSpectrum.Functor, so the chain is carrier-generic).
* **L2** `quadricRulingIdealA_comap_swap`: the ideal exchange —
  `(quadSideHomogeneousIdeal m (quadSideA m)).comap σ =
  quadSideHomogeneousIdeal m (quadSideB m)`.  The twin's
  `lineRotate_commap_genericIdeal` with the block arithmetic replaced by the
  PLAIN ORDER FLIP `j ≤ m ↔ 2m+1-j > m` (`quadSwapEquiv_val` + `omega`); the two
  span receipts (`quadSideIdealB_le_comap` / `quadSideIdealA_le_comap`) ride
  `Ideal.span_le` + `Ideal.mem_comap` + the variable action
  `quadSwapGraded_X` (the descent square `quadQuotientSwapLift_mk` + the rename
  rule `quadRingSwapHom_X`); the ≤ half rides the graded roundtrip
  `quadSwapGraded_sq`.
* **L3** `quadricRulingInvolution_pointA/_pointB`: the point exchange —
  `projectiveSpectrum_ext` (`GSTFiniteLinePointAlgebra.lean:788-797`) is
  **CARRIER-GENERIC** (stated for an arbitrary graded ring; the proof is
  irrelevance + rfl) — so the "quadric twin" the route report feared is the SAME
  THEOREM, imported.  The back half is `quadricRulingInvolution_apply_apply`
  (the GREEN point-level σ² law, `GSTQuadricRulingAction.lean:95-99`).

**Unconditional at every `m`** (no `NeZero` — the whole battle is index
arithmetic).  `quadricRulingPointSwap m : QuadricRulingPointSwap m` is the
discharge.

## WHAT THIS UNLOCKS

With the Route C draft's §0 reduction `quadricRulingSeedSwap_of_pointSwap`
(green given this gate): `QuadricRulingSeedSwap` (the cycle-level seed exchange
σ_* Z_A = Z_B ∧ σ_* Z_B = Z_A) at every lattice `m ≥ 1` — the redesigned middle
cycle class `quadricMiddleCycleClassC Z = φ Z • α + φ (σ_* Z) • β`'s one named
input.  The W-triple (W, W_hodge, hconj) is UNCONDITIONAL at the C-data given
the seed swap (the word side never touches the gate).  THE MERGE (the route
report's §7): swap `quadricMiddleCycleClass` → the C-design inside
`quadricHodgeData`, thread `hswap`, re-run the strike-128 closure, re-freeze the
W binders — Route C's remaining work is the MERGE, not new mathematics.

## THE CORPUS COMPANION (this round's other deliverable)

The total-comprehension sweep: EVERY ONE of the 1050 Lean files read in detail
(the orchestrator's spine reads + 24 sector/bulk agents), the per-file digests
banked at `research/records/SWEEP-Q1|F1|MV|C1|M2|B00…B17*.md`, the synthesis at
`THE-CORPUS-COMPANION-total-comprehension.md`.  The corpus tool inventory is
now COMPLETE and BATTLE-GRADE: no battle may ever again drift into classical
re-derivation — every gate's discharge route is a mapped corpus composition.

## Honesty ledger

No `sorry`, no new axioms, no `native_decide` in the new file.  The CI lane
`gst-quadric-ruling-point-swap.yml` owns the kernel check.  Risk sites (CI
will adjudicate): the `show`-bridge in `quadSwapGraded_X` (the involution
file's own `map_mem` pattern); the two `change`-at-hypothesis order flips
(the `quadSideA/B` def unfolds by `change`, the Seeds file's own
`quadSideA_isotropic` pattern); the `rw [quadSideIdeal, quadSideIdeal,
Ideal.span_le]` double-rewrite (the Seeds file's own `rw [quadSideIdeal,
Ideal.span_le]` pattern, doubled for the two occurrences); the defeq middle in
`h1.trans h2` (the twin's own `Eq.trans` composition).

---

# STRIKE 140 FINAL — **GREEN, KERNEL-STAMPED** (run 47259184007 at `fadfbc0a`, 2026-12-04T03:28Z)

**`GSTQuadricRulingPointSwap.quadricRulingPointSwap (m : ℕ) :
QuadricRulingPointSwap m`** — KERNEL-STAMPED: depends on axioms
`[propext, Classical.choice, Quot.sound]` (the standard three).  Same stamp
for quadSwapGraded_X, quadSideIdealB_le_comap, quadSideIdealA_le_comap,
quadricRulingIdealA_comap_swap, quadricRulingInvolution_apply_ideal,
quadricRulingInvolution_pointA, quadricRulingInvolution_pointB.  Zero
errors, zero sorryAx (the lane's audit grep clean).

THE W FRONT'S SINGLE NAMED DRAFT-GAP IS CLOSED — unconditionally at every
`m`.  QuadricRulingSeedSwap now follows at every lattice `m ≥ 1` via the
Route C draft's `quadricRulingSeedSwap_of_pointSwap` (green given this
gate); the W-triple (W, W_hodge, hconj) is unconditional at the C-data.

## THE COE LAW (repair 1, run 47258172644 → 47259184007 — banked for every future file)

17. **THE RINGHOM-COE vs GRADED-COE LAW**: `rw [Ideal.mem_comap]`'s output
    rides the RINGHOM coe `⇑(σ.toRingHom)`, while a graded-hom action lemma's
    pattern rides the GRADED coe `⇑σ` — `rw`'s keyed matching does NOT unfold
    the one into the other (defeq yes, syntax no).  THE REPAIR PATTERN: (i)
    the Iff's `.mpr` inside `refine` (defeq-unification — no pattern matching
    at all), (ii) the `show`-bridge into the target coe spelling, (iii) then
    the same-spelling `rw`.  This law supersedes raw `rw`-chains at every
    graded-hom membership site.
