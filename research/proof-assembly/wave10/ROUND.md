# WAVE 10 — LANE 10-a CLOSED: the ambient projective analytic connectedness (C-0's connectedness input)

**GREEN receipt: run `48603966368` at `e20d124`, 2026-12-10T17:31Z — all 13
steps green (`proof` job `success`; import-registry check PASSED, triangular
elimination PASSED, source diagnostics PASSED, the
`GSTHodgeProofSpineLib GSTTriangularOrbitLib GSTHodgeProofReceiptsLib
GSTHodgeOneSidedOrbitBridgeLib GSTHodgeWeilForwardOrbitLib
GSTHodgeOrbitFrontierLib` build PASSED, zero `error:`, zero `sorryAx`),
every `#print axioms` receipt exactly
`[propext, Classical.choice, Quot.sound]`.**

Seven repair rounds total (`5f7951e` → `e20d124`); the final round-7 commit
is the kill.

## The strike

The named next strike #2 of the wave-9 round record
(`research/proof-assembly/wave9/ROUND.md`): **C-0's connectedness input at
the ambient carrier** — CONSTRUCTED, no hypothesis, all `n` at once:

* `coneSegmentPath n x y h` — the straight affine segment in the punctured
  cone `ℂ^{n+1} \ {0}`, under the pointwise nonvanishing hypothesis
  (`continuous_induced_rng` on the subtype carrier).
* `coneRotation n x := i • x` — the quarter-rotation detour vertex; the
  segment reassembly lemmas `cone_segment_rotate` /
  `cone_segment_detour` (`c₁(t) = (1-t) + t·i`, `c₂(t) = (1-t)·i + t·d`).
* `scalar_rotate_ne_zero` / `scalar_detour_ne_zero` — the detour
  multipliers never vanish (`t = 0 ∧ t = 1` excluded by `unitInterval`
  bounds; `d ≠ 0` from `d < 0`).
* `coneDetourPath` — the two-segment detour path, deployed exactly when the
  direct segment hits the origin (`y` a negative real multiple of `x`;
  `mul_left_cancel₀` + `linear_combination` algebra, `hpos`/`hd` signs).
* `coneJoinPath n x y : Path x y` — **THE PUNCTURED CONE IS PATH-JOINED**
  (`by_cases` on the segment hypothesis, `Classical.choose` on the bad
  witness).
* `coneSpaceJoinPath n q r : Path q r` — **THE CONE-QUOTIENT SPACE IS
  PATH-JOINED** (representatives + `Path.map` through the continuous
  quotient map).
* `ambientJoinPath n : ∀ x y, Path x y` — **THE AMBIENT ANALYTIFICATION IS
  PATH-JOINED** (pullback along the continuous inverse cone equivalence),
  packaged as `ambientPathConnectedSpace n : PathConnectedSpace
  (ComplexPoint (projectiveWorld n))`.
* `subsingleton_zerothHomotopy_of_pathJoined` — the path-component
  collapse (verbatim mirror of the kernel-checked quadric-scaffold lemma,
  per the restatement convention).
* `mono_zero_of_pathJoined n κ hκ0 hpath` — **THE H⁰ MONOGENICITY
  REDUCTION**: a nonzero degree-zero class generates H⁰ as a ℚ-module on a
  path-joined honest carrier (the component-H⁰ machine
  `componentCohomologyZeroEquiv`, the quadric-scaffold transposition).
* `c0_ambient_connectedness_row n` — the assembled C-0 connectedness row:
  path-joinedness ∧ H⁰ monogenicity, at the ambient carrier, all `n`.

## The weight-0 assembly now standing (three CI-green modules, one premise apart)

```
mono_zero_of_pathJoined (this lane, wave 10)   :  path-joined + κ ≠ 0  ⟹  H⁰ monogenic in κ
weight_zero_cyclic_of_generator (wave 4)      :  monogenic in class(genuine native Z) ⟹  ∃ Krylov-cyclic certificate at weight 0
fundamentalCycle_hodge_zero (wave 4)          :  the seed Hodge-membership is FREE at weight 0 (fiber = ⊤)
```

The single remaining row of the weight-0 chart at the ambient world is the
**G0-C augmentation reading**: `H.cycleClass 0 (codimensionZeroFundamentalCycle
(projectiveWorld n)) ≠ 0` (the κ of the reduction instantiated at the genuine
native component cycle). Closing it needs the honest weight-0 cycle-class map
at the ambient world, i.e. the scheme-component ↔ analytic-path-component
dictionary (`Proj ℂ[x₀..xₙ]` irreducible / component dictionary / indicator
functions) — the G0-C row, a wave-scale lane, NOT claimed here. The
`mono_zero_of_pathJoined` theorem consumes `κ ≠ 0` as an explicit named
premise exactly as the quadric scaffold does.

## New scars (round 7 and the repair history)

1. **The postponed-metavariable instance death (round 7, THE KILL).**  The
   pinned-vintage (`v4.33.0-rc2`, `Mathlib/Topology/Order.lean:797`)
   signature is
   `theorem continuous_coinduced_rng {t : TopologicalSpace α} : Continuous[t, coinduced f t] f`
   with `f` a SECTION VARIABLE — a bare
   `.map (continuous_coinduced_rng)` leaves `f` a postponed metavariable
   that the surrounding `Path q r` goal can NEVER determine (`q`, `r` are
   opaque locals), and the elaborator dies with
   `typeclass instance problem is stuck` AT THE ARGUMENT SITE.  The fix is
   the Mathlib-native pattern (`Topology/Constructions.lean:740`,
   `continuous_quotient_mk'`): give the continuity receipt its FULL type
   first — every topology argument spelled
   (`@Continuous (projectiveCone n) (projectiveConeSpace n)
   (projectiveCone_topologicalSpace n) (projectiveConeSpace_topologicalSpace n)
   (Quotient.mk (projectiveConeSetoid n))`) — so unification is pure defeq
   (`projectiveConeSpace_topologicalSpace n` IS
   `coinduced (Quotient.mk (projectiveConeSetoid n)) inferInstance` by
   delta) and `Path.map` consumes a concrete `Continuous` have.
   **RULE: never pass a section-variable-implicit Mathlib lemma as a
   `.map`-style functional argument without an expected type that pins
   every implicit.**
2. Repair rounds 1–6 (`5f7951e`, `1a62f97`, `feea568`, `eb27e13`, `a0bb6ee`,
   `b0560ca`) were all aimed at the SURROUNDING algebra (joinedness data
   defs, Ne-symmetries, `hyd` field-simp/linear_combination forms, `hsplit`
   by ring, `hbb` associational form, the dropped redundant carrier
   receipt) — the actual blocker was the ONE elaboration form above, first
   correctly diagnosed in round 7.  **RULE: when a lane survives N repair
   rounds with the error unmoved, stop polishing the neighborhood and
   re-derive the error's ACTUAL mechanism from the pinned Mathlib source
   before the next commit.**

## Ledger after this round

G0-A closed (wave 8); G0-B's ambient base case constructed (wave 9);
**C-0's connectedness input at the ambient carrier CLOSED (this round)**;
G0-C/D + the remaining C-0 row (the augmentation reading) + C-1 are
classical debt (the honest cycle-class spine — not in Mathlib); C-2/S-1/S-2
the HC-grade frontier.  The boundary theorem stands:
**G2-for-G0 ⟺ HC on the live charts ∧ collision-recycling.**

The literal `∀ data, GSTHypothesis data` universal is REFUTED in-model
(`GSTDegenerateFamilyRefutation.not_forall_GSTHypothesis`, CI-green, root
module — the degenerate family is legal data under the Stage-2G free-field
semantics); the provable universal is over the canonical genuine family
`canonicalGenuineFamilyOf inp` of `ClassicalG0Inputs`, whose remaining
fields are exactly the gates above.  No unconditional theorem named
`universal_GSTHypothesis` exists or can exist over the free `HodgeDataFamily`
type without breaking consistency with the CI-green refutation.

## Named next strikes

1. **The G0-C weight-0 augmentation reading at the ambient world** (the κ
   nonvanishing consumed by `mono_zero_of_pathJoined`): the honest weight-0
   cycle-class map at `projectiveWorld n` — route: `Proj ℂ[x₀..xₙ]`
   irreducibility (one coheight-zero point) + the component dictionary +
   the constant-one indicator ≠ 0 (a component point exists).  Closing this
   row completes the ENTIRE weight-0 chart of the ambient world through
   `weight_zero_cyclic_of_fundamental_generator` — the first fully
   unconditional GST chart row at a positive-dimensional world.
2. The G0-B bigrading gate beyond the ambient row (live charts).
3. The first live-chart F1′ application (wave-7 record).
