# ROUND 7 — THE HODGE SUBSUMPTION CERTIFICATION

Date: 2026-12-15 · Base: fb06fb7 (branch integration/gst-hodge-proof-spine,
CI green: proof + verify both success at fb06fb7).

## What this round certifies (module GSTUniversalClosureHodgeSubsumption)

The campaign's central structural verdicts, converted from research prose
to machine-checked Lean:

1. **THE SUBSUMPTION** (`hodge_of_closure_gates`): the two closure gates
   C-1 (`canonical_fiber_finiteness`, classical-unimplemented) and C-2
   (`canonical_live_chart_discharge`, HC-grade) PROVABLY imply the canonical
   family's `BigradedBettiHodgeStatement` — the rational Hodge conjecture
   in its exact Stage-2G normal form.  Elementwise form:
   `everyHodgeClass_of_closure_gates` (`EveryHodgeClassIsRationalAlgebraic`).
   A claimed unconditional discharge of C-2 at the canonical family is a
   claimed proof of the Hodge conjecture for that family.

2. **THE EQUIVALENCE UNDER SUPPLY** (`GSTHypothesis_iff_hodge_of_letterSupply`):
   given S-2 (`CanonicalRealizedLetterSupply` — the live rank >= 2 letter
   supply), the Universal GST Hypothesis and the canonical Hodge conjecture
   S-1 are EQUIVALENT, both directions certified (Stage-2G landing forward,
   BBHS assembler backward).  The closure debt is EXACTLY: HC + the letter
   supply (at rank >= 2 charts) + the classical gates (C-1, G0-B/C/D).

3. **THE RANK-ONE TERRITORY** (`universal_GSTHypothesis_of_rank_one_charts`):
   if every finitely-based chart of the canonical family carries a nonzero
   algebraic seed and is one-dimensional (`CanonicalRankOneCharts`), the
   FULL Universal GST Hypothesis holds — the capacity engine
   `liveCapacityChart_of_finrank_one_seed` fires at every live chart
   through the original assembly `universal_GSTHypothesis_of_inputs`.
   `rankOneCharts_of_hodge`: under S-1 the premise reduces to the pure
   dimension statement `finrank ≤ 1`.

4. **THE FREE RANK-ONE LETTER SUPPLY** (`letterSupply_of_fin_one_basis`): at
   any one-dimensional chart of any datum, the S-2 operator supply is FREE —
   the genuine diagonal identity correspondence is Hodge-compatible
   (`diagonalRealized_hodgeCompatible`, new) and its operator spans the
   one-dimensional operator space.  Supply debt at rank-one charts: none.

## The honest ledger update

G0-A is CLOSED since wave 8 (`GSTProjectivePointsGate.g0A_analytification_unconditional`)
— the nine-gate ledger's G0-A line was stale.  The full remaining debt of
the unconditional universal closure, after this round: C-1 (classical
finiteness), C-2 at live rank >= 2 charts (the capacity configuration —
subsumes the Hodge conjecture per (1), plus the letter supply per (2)),
G0-B/C/D record fields, and the campaign's named price list at the CM
charts (I-LETTER, I-LIVE, I-MODTATE, I-HEIGHT, I-RADIX, MIXED-FINITE-END,
N5 SURVIVOR-LIVE).  No unconditional proof of the full closure exists or
can exist short of the Hodge conjecture — this is now a certified theorem,
not a research opinion.

## The CI coverage repair

Round 6's push registered `GSTCampaignSupportLawsLib` (GSTCampaignSupportLaws +
GSTCampaignWindowLaws) in the lakefile but NO workflow built it; the
owner-matching lane also omitted the `GSTCampaignStallHandoff.lean` path
entry (its fb06fb7 run triggered only via the lakefile.toml path).  This
round repairs both: the gst-proof-spine job's build line now includes
`GSTCampaignSupportLawsLib`, and the owner-matching workflow's paths include
`GSTCampaignStallHandoff.lean`.  The campaign-support modules are now
machine-compiled by CI at this commit — closing the verification gap.

## Verification

New module: zero real `sorry` (one comment-mention, corpus convention),
expected axioms `[propext, Classical.choice, Quot.sound]` for all eight
receipts.  Import-map gate exit 0; inventory regenerated (1175 modules);
dependency audit clean.  CI lane: gst-proof-spine (proof job, now building
the campaign support laws lib) + gst-owner-matching-wave-birth (verify job)
on this branch.

## FINAL CI RECEIPTS (the four-round repair ledger)

The coverage repair exposed that GSTCampaignWindowLaws and
GSTCampaignSupportLaws had NEVER been machine-compiled (the round-6 report's
"four CI-green modules" claim was true only for TheoremSK, via the spine
lib, and StallHandoff, via the owner-matching lib; the support-laws lib was
registered but built by no workflow).  Four repair rounds followed:

* `e1c41e8` — proof RED (16 errors: 13 WindowLaws Mathlib-vintage drift, 3
  SupportLaws, 6 first-compile defects of the subsumption module).  verify
  GREEN.
* `7e9c6c0` — SupportLaws fully GREEN; subsumption 7/8 green; one
  name-shadow and one stuck instance left.
* `789f691` — WindowLaws fully GREEN (all seven theorems
  `[propext, Quot.sound]`, zero sorryAx).
* `1485070` — **PROOF LANE GREEN**: the subsumption module's all eight
  theorems certified (receipts `[propext, Classical.choice, Quot.sound]`;
  the job's own error/sorryAx grep gate passed), SupportLaws' seventeen
  theorems certified, WindowLaws' seven theorems certified, TheoremSK
  re-certified with the spine lib.  The verify lane's last run (e1c41e8,
  success) covers the owner-matching content unchanged since.

The repair era-scars banked: the mem_span_singleton witness orientation
(`c • a = x`); the instance-path mismatch of eq_top_iff' + span-membership
at a beta-reduced constant family (cured by the corpus's own
top_unique + subset_span + smul_mem pattern); the module tactic for
dependent-motive scalar exchanges; the autoImplicit poison cured by
`open GSTClassicalHodgeExactClayStatement`; the shadowed `hk` inside the
climb induction; omega fed pure-Nat hypotheses only (the d+1 ≤ 1
pre-step).
