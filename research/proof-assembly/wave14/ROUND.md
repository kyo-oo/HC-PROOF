# WAVE 14 — LANE 14-a: THE RANK-ONE CLOSURE AT EVERY CHART

**Status:** GREEN.  Run **48693405900** on `0b0031f` (all 13 steps green,
`Build completed successfully (8712 jobs)` on the spine lane + `1024 jobs` on
diagnostics, `Built GSTAmbientRankOneClosure (4.2s)`, all ELEVEN
`#print axioms` receipts `[propext, Classical.choice, Quot.sound]`, zero
`error:`, zero `sorryAx`).  Lane commit `ea1142d` (module + lakefile root +
inventory regenerated 1118 → 1119), then ONE repair round `0b0031f` (the
carrier-generic bigrading premise).  The pre-repair run `48690843514` at
`ea1142d` failed exactly at the audited defect (the two pre-push audit
agents independently predicted the line-189 carrier mismatch), confirming
the audit's value: one CI round saved.  New spine root
`GSTAmbientRankOneClosure` (roots 33 → 34).

## The mathematics

The wave-12 collapse left C-2 at a live chart with exactly two faces:
chart-Hodge and the successor-fold supply.  Wave 13 made the supply free at
rank one and pinned rank ≥ 2 to a non-scalar Hodge-compatible letter.
This lane closes the OTHER face at every ONE-DIMENSIONAL chart:

1. **THE RANK-ONE CLOSURE** (`chartHodgeStatement_of_finrank_one_seed`,
   `exists_cyclic_certificate_of_finrank_one_seed`,
   `liveCapacityChart_of_finrank_one_seed`).  From
   `Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1` and ONE native
   codimension-`p` cycle whose class is Hodge and nonzero, the green Mathlib
   idiom `finrank_eq_one_iff_of_nonzero'` (the engine behind the corpus's
   rank-one geometric realization) forces every rational Hodge class of the
   chart to be a rational multiple of the seed class.  Consequently: the
   chart-level Hodge statement HOLDS (every class is the class of a rational
   multiple of the seed cycle), the monogenic certificate engine FIRES, and
   the FULL cardinal-capacity configuration `LiveCapacityChart` of gate C-2
   is DERIVED — the wave-12 collapse's reverse face with the wave-13 free
   rank-one supply and the singleton-basis compiler.  At a rank-one chart
   with a nonzero native seed, EVERYTHING closes, by theorem.

2. **HODGE COMPATIBILITY IS FREE AT AN EQ-TOP CHART**
   (`hodgeCompatible_of_rationalHodgeSubspace_eq_top`).  At a chart whose
   rational Hodge subspace is everything, every realized closed
   correspondence is Hodge-compatible.  Applied at the canonical family at
   the ambient projective worlds (given the wave-9 bigrading premise), this
   greens EVERY graph letter of EVERY endomorphism
   (`canonical_ambient_graphLetter_hodgeCompatible`) — the first green
   NON-DIAGONAL letter family of the corpus.  The wave-13 diagonal
   classification pins the rank ≥ 2 supply to a non-scalar Hodge-compatible
   letter; at ambient charts the COMPATIBILITY face of that demand is now
   free, and the remaining content is exactly the fold-spanning.
   Non-scalarity itself is NOT claimed.

3. **THE CANONICAL AMBIENT RANK-ONE ROWS** (§3).  At
   `canonicalGenuineFamilyOf inp (projectiveWorld n)`, weight `p`, given
   THREE explicit named inputs — the pure-(p,p) bigrading identification
   `hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p`
   (carrier-generic, so it lives over the input's own analytification), the
   Betti one-dimensionality `hrank` (the named classical input), and the
   fundamental-class nonvanishing `hne` (the named classical input) — the
   chart closes on BOTH routes: `canonical_ambient_chartHodge_of_rank_one`,
   `canonical_ambient_cyclic_of_rank_one` (the monogenic certificate), and
   `canonical_ambient_liveCapacityChart_of_rank_one` (the full C-2 capacity
   configuration, derived).  The ambient rows' remaining classical debt is
   thereby isolated, by theorem, to exactly `hbg`, `hrank`, `hne` per
   `(n, p)` — nothing hidden.

## Repair scar (banked, round 1)

- **THE CARRIER-GENERIC BIGRADING PREMISE**: a bigrading premise of the
  form `inp.hodgeBigrading V p = projectiveHodgeBigrading n p` is
  ILL-TYPED — the RHS lives over `projectiveWorldAnalytification n` while
  the LHS lives over the input's own `inp.analytification V`; the carriers
  (the analytic spaces) are not definitionally equal for a variable input.
  State such premises against the CARRIER-GENERIC wave-9 engine:
  `inp.hodgeBigrading V p = purePPBigrading _ p`, closed by
  `rationalHodgeSubspace_purePP_eq_top`.  Era-scar: any future
  input-vs-constructed equation over `HodgeBigrading` must be stated at the
  generic engine, never at an analytification-indexed specialization.

## Lane 14-b (banked battle draft)

`research/proof-assembly/wave14/DRAFT-lane-14b.md` — the ambient
linear-subspace sources: the full `GSTAmbientSubspaceSource.lean` draft
(the substitution kernel equality transposed from the corpus's
`ker_blockProjClosedAt` template, the Proj point assembly, the coheight
tower + Krull battle plan, the subspace cycle), with TEN named repair
risks.  NOT registered until the §4 coheight battle is filled.

## Ledger after the wave

- C-2 at rank-one charts with a nonzero native seed: CLOSED (all three
  faces — chart-Hodge, certificate, LiveCapacityChart — derived).
- The non-scalar letter front: compatibility face OPENED at ambient charts
  (all endomorphism graph letters green); fold-spanning remains.
- The ambient rows' classical debt: exactly `hbg` + `hrank` + `hne` per
  `(n, p)`, all named, none hidden.

## Named next strikes

1. **Lane 14-b** — the ambient subspace sources: fill the §4 coheight
   battle (the tower + Krull plan is fully drafted), register
   `GSTAmbientSubspaceSource`, run the repair loop; the subspace cycle then
   feeds the lane-14-a rows' `Z` parameter.
2. **The `hne` discharge via the degree trace**: instantiate
   `ProjectiveDegreeTraceSemantics` at `projectiveWorld n` and fire
   `cycleClass_ne_zero_of_effective_presentation` on the subspace cycle —
   the named candidate for making the ambient rows' nonvanishing input
   DERIVED.
3. **Lane 14-c** — the ambient coordinate-swap endomorphism (the
   `quadricRulingInvolution` recipe transposed to `MvPolynomial.renameEquiv`
   on `Fin (n+1)`): the non-identity endomorphism whose graph letter is
   green by lane 14-a's free-compat, feeding the non-scalar front.
4. **The tolerance supply at the Weil fixture** (wave-12 strike 3,
   unchanged), now composable with the rank-one closure wherever the
   fixture's charts are rank one.
5. **C-1 fiber finiteness** — the gate that licenses finite bases at
   arbitrary charts; the rank-one closure shows that C-1 + a seed closes
   everything at rank one.
