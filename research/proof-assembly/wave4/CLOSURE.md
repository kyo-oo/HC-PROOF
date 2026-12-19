# GST UNIVERSAL HYPOTHESIS — THE CLOSURE VERDICT (Wave 4, task 5-a)

Module: `campaign/wave4/GSTUniversalClosure.lean` (namespace `GSTUniversalClosure`).
Every leg is a composition of the four CI-green Wave-3 modules; zero
`sorry`/`axiom`/`native_decide`; `#print axioms` on all 22 audited declarations.

## REFUTED — the literal universal is FALSE in-model
- `not_forall_data_GSTHypothesis : ¬ ∀ data : HodgeDataFamily, GSTHypothesis data`.
- Witness (Wave-3 D1): `degenerateFamily` (discrete analytification + `stashBigrading`
  + zero cycle-class map), killed at `twelvePointWorld`, weight 0, by the nonzero
  augmentation class via `noOrbitLawForZeroCycleClass`.
- Consequence: the provable universal target is G2-for-G0 (an independently
  justified canonical family), never `∀ data`.

## PROVED — unconditional
- Law ⇒ payload: `hodgeConclusion_of_GSTHypothesis` (the spine's `closeFamily`) —
  every rational Hodge class of every world is the class of an actual native cycle
  and a finite rational combination of point-cycle classes.
- Payload ⟺ Stage-2G statement: `hodgeConclusion_iff_bigradedBetti`.
- Free territory: `chart_level_free_territory` — on every chart whose rational Hodge
  fiber is `= ⊥` (`exists_cyclic_certificate_of_empty_fiber_chart`), subsingleton
  (`exists_cyclic_certificate_of_subsingleton_chart`), or monogenic by the class of
  one genuine algebraic cycle (`exists_cyclic_certificate_of_monogenic_chart`),
  cyclicity is FREE (empty word, seed = 0 or the generator); world-level
  `native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights`; per-family
  `native_GST_law_of_dead_or_monogenic_world_for_family`. Landing-module mirrors.
- Cross-world: `hodgeAtWeight_of_GSTHypothesis_at_middle_world` — a family law
  realizes the Hodge statement on every exceptional center stabilized to a family
  middle world (F1 transfer composed with the law).

## EQUIVALENT TO HC — the honest closure
- `universal_GSTHypothesis_iff` (data) (hsupply : RealizedLetterSupply data) :
  `GSTHypothesis data ↔ BigradedBettiHodgeFamily data` — assembler ⟸, `stage2G_of_GST` ⟹.
- `universal_GSTHypothesis_iff_hodge_conjecture`: the same equivalence with
  `EveryHodgeClassIsRationalAlgebraic (data V)` at every world — modulo the
  realized-letter operator supply, the law IS the rational Hodge conjecture.
- The supply is NOT free: `exists_cycle_of_letter_supply_and_seed` (+ the Wave-3
  orbit-trap firewall) — a full realized letter span plus ONE algebraic seed already
  gives every Hodge class of that weight a native cycle representative; the BBHS
  premise of the assembler is exactly this seed. One frontier remains, and it is
  HC-grade (no-free-lunch: cyclicity at a live weight forces a nonzero algebraic class).

## NOT CLAIMED
- Empty-VARIETY charts (WAVE2 D3): reduces to the dead-chart case but still needs
  the uncommitted empty-space cohomology step (`Subsingleton (RationalSingularCohomology A n)`).
- Live charts of rank ≥ 2: the HC-grade core, untouched (by design and by theorem).
- No total honest family (G0) is constructed anywhere in the campaign.
  (STILL TRUE for the TOTAL family — but see the correction ledger below:
  G0-A was DISCHARGED at arbitrary `V` by wave 8; the outstanding record
  debt is G0-B/G0-C/G0-D only.  Do not cite this wave-4 row as evidence
  that G0-A is open.)

## CI / registration (for the push agent)
- Append `"GSTUniversalClosure"` to the `GSTHodgeProofSpineLib` roots
  (lakefile.toml:2137-2139); regenerate the module inventory; push per WAVE2 §P.
- The module imports `GSTDegenerateFamilyRefutation` (twelve-point cone), so it is
  root-only — it can NEVER be a lane entry; roots are not in any lane closure.
- Expected axiom audit: `[propext, Classical.choice, Quot.sound]` only.

Summary: the forall-data question is answered NO (`not_forall_data_GSTHypothesis`);
the law's content is exactly the Hodge conjecture modulo the operator supply
(`universal_GSTHypothesis_iff_hodge_conjecture`); everything outside the live
rank-≥-2 core is discharged for free (`chart_level_free_territory`).

---

## POST-WAVE CORRECTION LEDGER (appended by W3-H per AUDIT-W2I, at HEAD `56a171b`)

This wave-4 record is the campaign's closure verdict; the rows above are
preserved verbatim (every one of them is true as stated).  The corrections
below supersede STALE READINGS of two rows and record the true last mile.

### R5 — the G0-A row is DISCHARGED (dead front; do not re-strike)

The family module's wave-6 ledger (`GSTCanonicalGenuineFamily.lean`) once
declared: "No construction for an arbitrary `SmoothProjectiveComplexScheme`
exists anywhere in the campaign", citing this file's "No total honest family
(G0)" row.  That reading is DEAD since wave 8:
`GSTProjectivePointsGate.g0A_analytification_unconditional (V) :
AnalytificationData V` (`GSTProjectivePointsGate.lean:1940`) constructs the
honest analytification at ARBITRARY `V` through the ambient projective
points gate (`g0A_analytification_of_projectivePointsGate`,
`GSTG0GateDischargeGAGA.lean:341-344`); re-certified in the subsumption
ledger (`GSTUniversalClosureHodgeSubsumption.lean:57-59, :349`).  The
outstanding record debt is G0-B/G0-C/G0-D — the M1 row below.  "No total
honest family" remains true ONLY because of those three fields.

### R1 — the last mile's true name: "G0-B/C/D + C-1 + C-2" (M1 first)

The wave-2 arithmetic "discharging C-1 + C-2 yields the Universal GST
Hypothesis" omits the record entirely: the assembly
(`universal_GSTHypothesis_of_inputs`, `GSTUniversalGenuineClosure.lean:380`)
consumes SIX named hypotheses.  The dependency-ordered map (AUDIT-W2I §6):

1. **M1 — THE RECORD: G0-B, G0-C, G0-D at arbitrary `V`.**  Routes: de
   Rham/`E_1` (B); orientation/Gysin (C); Gysin-compatibility + hard
   Lefschetz (D laws 2-3).  ℙⁿ closed UNDER four named classical gates
   (`GSTG0DebtPn`); model worlds synthesized.  The family is a term only
   when M1 is built.
2. **M2 — C-1 at arbitrary `V`:** classical Betti finiteness (the green F-1
   reduction, `GSTBettiFinitenessGate` §5).  Zero Hodge content.
3. **M3 — C-2's HODGE FACE at every live chart (HC-grade — the campaign's
   core target):** CERTIFIED the rational Hodge conjecture for the family by
   `hodge_of_closure_gates` (`GSTUniversalClosureHodgeSubsumption.lean:266-271`);
   the collapse `liveCapacityChart_iff` (`GSTLiveChartCollapse.lean:147-215`)
   strips the worldtrace dress; the W2-E toll proves the gate's live branch
   FORCES the chart Hodge statement at any world system.
4. **M4 — C-2's SUPPLY FACE at every rank ≥ 2 live chart (operator-grade,
   S-2's fold twin):** letters + operator + fold supply at some basis; the
   arbitrary-world gates GL-1 (`CanonicalGraphLetterHodgeLiaison`) + GL-2
   (`CanonicalShiftLetterSupply`), `GSTCanonicalGraphLetterSupply` §3.
5. **M5 — THE ASSEMBLY AND BOTH LANDINGS: GREEN**, zero debt — all the
   wave-2 claim ever certified.

Dependency: M1 → {M2, M3, M4} → M5.

### The wave-23 strikes (appended to the record)

* **THE LINE-CHART CHAIN — the named missing lemma DISCHARGED at the
  chart.**  W1-C `GSTBlockPairLetter` (`blockPairLetter` +
  `blockPairLetter_hodgeCompatible` at `(finiteLineWorld M, lineDatum M ω,
  1)`) + W2-B `GSTBlockPairLetterOperator`
  (`blockPairLetter_hodgeOperator_eq`: the letter's operator IS
  `shiftLetter (lineOneBasis M ω hω) j` at the R4-pinned leg order) + W1-E
  `GSTLineOneFoldSupply` (`lineOne_fold_supply`,
  `GSTFiniteLineCapacityChart.lean:374-381`, DISCHARGED via the span
  triangle: fold = letter sum → letters in span → M=1 base) + W1-F
  `GSTWeaponPackaging` (`GSTHypothesis_of_lineChart_rows` feeding TGR:393)
  + W1-H `GSTCanonicalOrbitLawsSiblings` (twelvePoint + quadric orbit-law
  packaging).  The wave-22 frontier items 1-3 (GAP-B/GAP-E/the one exact)
  are CLOSED at this chart; the GAP-B pair-correspondence geometry
  (`GSTBlockPairCorrespondenceAbstract`, `GSTBlockPairCorrespondence`)
  remains the named seam.
* **THE PER-CHART CERTIFICATE + UNIVERSAL ASSEMBLY (W2-G,
  `GSTPerChartCertificate`).**  The weapon split into (A) the per-chart
  constructor `cyclic_certificate_of_prime_recurrent_capacity` (TGR:407-420
  at ONE chart, every input per-chart, no hidden universal) and (B) the
  universal assembly shape: `GSTHypothesis_of_chartDischarge` — the exact
  discharge record per chart (dead ∨ monogenic ∨ prime row), fed
  world-by-world by `chartDischarge_patch`; the canonical family's theorem
  `universal_GSTHypothesis_of_prime_discharge` (C-1 + prime per-chart C-2 ⇒
  `GSTHypothesis`).
* **THE TOLL THEOREM (W2-E, `GSTArbitraryWorldReturnLaw`).**
  `algebraicHodgeSubspace_eq_top_of_returnLaw_capacity`: conjuncts (i)+(ii)
  at ANY world system FORCE `AlgebraicHodgeSubspace V H p = ⊤` — the fold
  supply (iii) is never touched.  The free face
  (`worldtraceReturnLaw_constant`: the isolated conjunct (i) costs
  NOTHING), the sharp face (`worldtraceReturnLaw_full_iff`: at the landed
  ROW-3 system the law IS the chart Hodge statement), and the gate analysis
  `canonical_live_chart_discharge_forces_chartHodge` — the C-2 gate's live
  branch FORCES chart-HC; the `hbig` demand (AUDIT-W1G §2.3) is a forced
  consequence, not a packaging choice.
* **W2-C's REFUTATION (`GSTIndependentKrylovRoute`).**  The independent
  Krylov-certificate route (owner machinery: `forcedWave`, D-fold birth,
  cardinal/radix engines, reaching `IsKrylovCyclic` WITHOUT the span gate)
  is REFUTED at the operator step, in Lean: the radix-capacity gate is the
  cyclicity gate in radix dress (IFF, TGR:317-326); the forced wave is a
  change of basis of the strict orbit, never an amplifier; the word algebra
  is a weighted SUM algebra — a certificate's operator is locked inside the
  span of its letters, and the only free letters (identity/constant graphs)
  are scalar, hence line-stable, hence dead off the monogenic line.  The
  owner's source machinery produces CYCLES and consumes operators as
  fields; no source→operator converter exists in the corpus.
* **THE ARBITRARY-WORLD INSTRUMENTS (W2-F/W2-D).**
  `GSTArbitraryWorldCapacityCount` (the C-2(ii) count at arbitrary charts —
  receipt for R3: (ii) is generic, never per-world debt);
  `GSTCanonicalGraphLetterSupply` (the C-2(iii) instrument at arbitrary
  charts: `chartMatrixUnits_span_eq_top`, the diagonal refutation
  `fold_not_mem_span_diagUnits`, the GL-1/GL-2 gate ledger).
* **THE INTEGRATION COMMITS.**  `e3dcaca` (W2-H: `GSTBlockPairLetter` +
  `GSTLineOneFoldSupply` + `GSTWeaponPackaging` + `GSTCanonicalOrbitLawsSiblings`
  landed as `GSTHodgeProofSpineLib` ROOTS + `GSTSourceConstructionLib`,
  inventory 1237 → 1241, cones frozen) and `56a171b` (W3-F: the six
  wave-2 modules — `GSTBlockPairLetterOperator` (W2-B),
  `GSTCanonicalGraphLetterSupply` (W2-D), `GSTArbitraryWorldReturnLaw`
  (W2-E), `GSTArbitraryWorldCapacityCount` (W2-F),
  `GSTPerChartCertificate` (W2-G), `GSTIndependentKrylovRoute` (W2-C) —
  as spine ROOTS + the source-construction lane + trigger list, plus the
  W2-G `[NeZero q]` repair on `GSTWeaponPackaging`;
  `GSTBlockPairCorrespondenceAbstract`/`GSTG0IdentificationSeam` deferred
  pending NOTES; inventory 1241 → 1247, cones frozen).

*The ledger now tells the truth: the target is M3, the record is M1, and
the assembly was never the debt.*

## WAVE-24 LEDGER SYNC (appended by W6-J — AUDIT-W4I §3 + the wave-5/6 deltas verified at HEAD `8bd54c9`; AUDIT-W6I absent from the drops dir)

**The correction this ledger owes:** the wave-23 entry above says the
model-world closure landed "with exactly two named residues".  AUDIT-W4I
§1.1 killed the second one: **R-OFF(0) is REFUTED at the landed family, not
open.**  The landed `offWorldDatum` (`GSTModelWorldClosure.lean:162-167`)
carries `cycleClass := fun _ => 0`; H⁰ of every nonempty analytification
carries the nonzero fundamental class
(`arbitraryFundamentalClass_ne_zero`, `GSTG0CArbitraryWorld.lean:219-231`);
a cyclic weight-0 certificate forces that class into the zero map's range.
So `hoff0` is FALSE at every nonempty off-world and `modelWorld_GSTHypothesis`
is VACUOUS on its entire off-world arm.  The refutation is a theorem in the
corpus: `GSTCorpusCorrections.hoff0_refuted` (`:231`; commit `2410637`, four
corpus receipts, zero new math); the stamps sit at
`GSTModelWorldClosure.lean:55` and `GSTArbitraryChargeLayer.lean:102`.

**The debt, exact and dependency-ordered (supersedes every earlier row):**

- **M1 — THE RECORD.** G0-B (the true Hodge decomposition at arbitrary `V`;
  W3-A landed the interface + the filtration gate + the gate-to-bigrading
  engine — HB-CONJ / HB-FIL named open), G0-C (the weight-0 leaf CONSTRUCTED
  at every `V` — `arbitraryCycleClassZero`; positive weights open), G0-D
  (laws 2/3 frozen as exact gates).  G0-A CLOSED (wave 8).  Wave-23/24
  subtracted ZERO from M1 at arbitrary `V`.
- **M2 — C-1.** Betti finiteness of the fibers — classical-unimplemented.
  Untouched this wave.  Not optional.
- **M3 — CHART-HC AT EVERY LIVE CHART.** The rational Hodge conjecture for the
  canonical family, certified irreducible (subsumption + collapse + toll).
  Wave-23/24 subtracted ZERO: every chart-HC win of the wave sits at a
  SYNTHESIZED datum (`lineDatum`, the stash-bigrading off-world datum,
  `quadricHodgeData`/`quadricResidueDatum`) — the tautological stratum.
- **M4 — THE FOLD SUPPLY.** (a) `hT0` at the line world, weight 0, `M ≥ 2` —
  compatibility certified REAL (AUDIT-W4I §2.4); W5-C's drop claims the
  spanning and is NOT landed (no NOTES, no kernel verdict) — OPEN; (b) the
  disconnected-carrier weight-0 supply at every off-world — OPEN (the
  augmented arm closes weight 0 at CONNECTED nonempty carriers only);
  (c) `QuadricRulingLetterRealized` on the quadric SUPPLY route — OPEN.
- **M5 — the assembly and both landings: GREEN.**

Dependency: M1 → {M3, M4}; M2 independent; all four → M5.

**The model-world residues, re-stated:**

- **R-QUADRIC — OPEN, four named gates** (`GSTQuadricOrbitLawResidue`,
  commit `8bd54c9`; the orbit law itself LANDED at the constructed datum and
  `modelWorld_GSTHypothesis_of_quadricGates` instantiates the closure under
  the gates): `QuadricLiveHomology m` (G3), `QuadricMiddleHomology m`, G5
  `QuadricRulingLattice m`, and the truncation family `Z` + `hZne`.  AUDIT-W4I
  named five (+ the supply-route gate); the landing constructs the seed-swap
  row under G5 — the successor audit reconciles the count and stamps the
  tautological stratum (zero M3 subtraction).
- **R-OFF(0) — REFUTED at the landed family.**  The genuine debt it pointed
  at is carried by the AUGMENTED arm (`GSTOffWorldWeightZero`, `8bd54c9`:
  `offWorldDatumAugmented`, `modelWorldAugmented_GSTHypothesis`): (i) the
  re-landing — done in shape, kernel verdict owed; (ii) `hconn` —
  connectedness of every off-world analytification, classical-unimplemented,
  the REDUCED residue; (iii) the disconnected-carrier supply = M4(b).  R8 (a
  NAMED nonempty off-world) is OPEN.  The two arms are never identified.

**The wave-24 deltas, verified:** the `[NeZero q]` repair (`56a171b`); the
GAP-B instance `GSTBlockPairCorrespondence` (`a8350fb`); the
`unitSphereType` chain repair — three `open GSTSphereUnionComponents` lines,
name resolution only (`2410637`); the charge-vacuity stamp
(`positiveWeightChargeCondition_zero_satisfiable`) with the corrected
reference shape `PositiveWeightChargeConditionNonvanishing` (`2410637`); the
ECS verdict at ALL DEPTHS (`fold_not_mem_wordSpan_of_isEcs`,
`GSTCompositionDFoldGeneralization.lean:558`, `8bd54c9`); the target-space
extension with input-independence restored and the carry kept free
(`8bd54c9`).  Inventory 1237 → 1260; cones frozen at 228/90; T1 held at every
pass.  **Zero kernel verdicts on any wave-23/24 module** — the push front is
loaded in `wave23/ROUND.md` §6.

*One residue open behind four gates, one refuted, the debt M1 + M2 + M3 + M4
— and the kernel has not yet spoken on a line of it.*
