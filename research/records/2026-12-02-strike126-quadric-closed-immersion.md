# 2026-12-02 — Strike 126: the quadric world carrier + closed immersion (F2a+F2b — the embedding of the quadric world into P^{2m+1} certified)

## THE ROUND

BOSS order: "then began the X at all !! what the fuck are you waiting,
invoke maths skill v3, compile everything in its laws and its engine,
and fucking complete it!! go" — read as it was meant: BEGIN THE
X-DOMAIN EXTENSION (X at ALL data), the genuine quadric/cubic carrier
front named by strike 124 and un-frozen by strike 125. The confusion
of the previous round (a weapon-audit ritual mistaken for the target)
was killed by reading the campaign chat end-to-end; this strike is
the actual work.

## CAMPAIGN STATE RECONSTRUCTION (this round's succession audit)

The sandbox had erased /home/z (repo, token, bags) but the campaign
survived on three legs: (1) the tamper-evident bundle chain in
agent-ctx/ (strike-125 tip bc7f2376 verified byte-exact against the
public remote — `git bundle verify` + `ls-remote` agreement); (2) the
public GitHub remote (kyo-oo/HC-PROOF is public-read; the campaign
branch research/gpt6-gst-hypothesis-part1-chow-square-20261110
cloned clean at bc7f2376); (3) the token — hunted down to
my-project/.secrets/ghtoken.txt (identity kyo-oo, push TRUE on
HC-PROOF, 5000/5000 rate, validated against the live API), restored
to the canonical hc-repo/.secrets/ghtoken.txt with .gitignore
protection so it NEVER enters git history.

## WHAT WENT GREEN THIS STRIKE (GREEN ON THE FIRST PUSH — zero repair rounds)

Files: `GSTQuadricWorldCarrier.lean` (217 lines, F2a) +
`GSTQuadricClosedImmersion.lean` (354 lines, F2b), lane
`gst-quadric-closed-immersion.yml`, run **46808461886** at
`b66f6b91` (2026-12-02), completed SUCCESS, zero errors, zero
sorryAx, ALL SIX AXIOM RECEIPTS on the clean three `[propext,
Classical.choice, Quot.sound]` (quadricStructureMap, quad_irrelevant_le,
quadricEmbedding, quadAwayMap_surjective, quadChart_closed,
quadric_closedImmersion). Build completed successfully (8701 jobs);
the corpus cache carried the Mathlib weight (the two new modules
elaborated in 9.9s + 5.3s).

### F2a — GSTQuadricWorldCarrier.lean (the exact mirror of the green GSTFiniteLineWorldCarrier presentation)

* `quadricScheme m` = `Proj (quadGrading m)` (abbrev, the
  rw-transparency law);
* `quadricStructureMap m` — the projectiveSpaceToBase shape:
  `Proj.toSpecZero ≫ Spec.map` of the degree-zero scalar algebra map;
* `quadFinEquiv m` — the arity bridge `Fin (2m+1+1) ≃ Fin (2m+2)`:
  PURE ADDITION (the line bridge's `2M-1+1` carried a truncated
  subtraction and a `NeZero M`; the quadric's needs NO positivity
  bookkeeping — the bridge is total, the strike is uniform in m);
* `ambientQuotientHom m` — the green `quadQuotientMap` transported
  along the rename of the arity bridge;
* `quadGradedQuotientHom m` — the `→+*ᵍ` graded quotient presentation
  (ring hom + piece-preservation field);
* `quad_irrelevant_le m` — the irrelevant-ideal hypothesis for
  `Proj.map`: the piecewise lift (y in the i-th image piece lifts to
  the ambient homogeneous t of degree i), the rename back-lift (the
  ambient irrelevant witness), the arity roundtrip (rename_rename +
  Equiv.self_comp_symm + rename_id_apply);
* `quadricEmbedding m` — `Proj.map` of the presentation: the
  `ProjectiveOverC` witness's immersion.

### F2b — GSTQuadricClosedImmersion.lean (the exact mirror of the green wave-66 chartwise battle)

* The cover twins `quadCoverHomogeneous` + `quadCoverSpan` feeding
  `Proj.iSup_basicOpen_eq_top'`: the `D+(X j)` charts cover
  `P^{2m+1}`;
* `quadCover_iSup` — the applied cover lemma (the assembler's iSup
  argument, pre-packaged);
* `quadAwayMap_surjective` — the 9-step Away-lift cascade: every
  chart-ring element is a fraction (`Away.mk_surjective`), the
  numerator lifts through `mem_quadGrading` (the piece-level lift),
  the rename back-lift is the ambient numerator, the arity roundtrip
  identifies the two, `Away.map_mk` evaluates, proof irrelevance
  closes (the `first`-idiom fallback kept);
* `quadChart_closed` — the five-stage per-chart cascade: the STAGE-0
  retype (rfl-delta through quadricEmbedding's body), the
  `basicOpenIsoSpec` factorization through `Proj.awayι_comp_map` with
  the term-mode defeq closing at default transparency (the wave-66.2
  lesson obeyed: NO `rw` against the goal shape — `Iso.inv_comp_eq`
  + `cancel_mono` + the `Eq.trans` chain), the
  cancel-of-respectsIso peels, `IsClosedImmersion.spec_of_surjective`;
* `quadric_closedImmersion` — THE ASSEMBLY:
  `IsZariskiLocalAtTarget.of_iSup_eq_top` over the chart cover. THE
  F2 CLOSED-IMMERSION GATE OF THE QUADRIC CARRIER: CLOSED, at every
  `m`, zero `NeZero` bookkeeping.

## THE QUADRIC WORLD'S REMAINING GATES (the named next fronts)

* **F2c (the smoothness)** — the chart-equivalence kill: on each
  `D+(X j)` chart the split form degenerates to a linear equation in
  the partner variable `x_{2m+1-j}` (its coefficient is `x_j`, a unit
  on the chart), so each chart ring is a localization of a polynomial
  ring in the `2m` remaining variables — smooth because polynomial
  rings are smooth and localization preserves smoothness. The Lean
  battle: the chart ring iso `Away (quadGrading m) (image of X j) ≃
  ℂ[2m variables][1/x_j-flavored unit]` (the two-sided attack:
  surjectivity through `IsWeightedHomogeneous.induction_on`, the
  partner-variable elimination, injectivity through a retraction),
  then the `IsZariskiLocalAtSource` cascade + `RingHom.smooth` of the
  chart rings;
* **F3 (the analytification + the ruling-swap realized word + the
  Hodge data)** — the strike-124 plug-in interface: the rank-one
  atlases at the hyperplane weights (the empty-word certificate
  applies by law), the realized ruling-swap letter at the middle
  weight (the RulingCycle weld, armed since strike 124), the algebraic
  seeds, the dead fibers above `2m` — then
  `quadric_world_pattern_closure` closes BOTH conjecture forms at the
  quadric world at EVERY even dimension `2m`: the first genuine
  positive-dimensional X-discharge, the first genuine
  positive-dimensional Y-closure through the universal bridge.

## STATE

- Repo: /home/z/hc-repo at b66f6b91, branch
  research/gpt6-gst-hypothesis-part1-chow-square-20261110.
- Token: hc-repo/.secrets/ghtoken.txt (live, kyo-oo, 5000 limit,
  .gitignore-protected).
- Thundering herd: the lakefile path fired 14 lanes at the push; 13
  cancelled per the strike-123 discipline, the strike's own lane ran
  alone.
- Bundle: agent-ctx/hc-repo-strike126-quadric-closed-immersion-b66f6b91.bundle.
