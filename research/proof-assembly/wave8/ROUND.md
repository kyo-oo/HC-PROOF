# WAVE 8 — LANE 8-a CLOSED: the ambient projective points gate (G0-A)

**GREEN receipt: run 48501730440 at `ebcdc2f`, 2026-12-10 — all lanes green
(source-diagnostics 1024 jobs, proof-spine 8712 jobs, full 9060 jobs), zero
`error:`, zero `sorryAx`, import-registry check PASSED.**

## The strike

The ONE named residual of the GAGA strike (`GSTG0GateDischargeGAGA.lean:261`,
the wave-7 round's named next strike) is DISCHARGED by construction:

* `GSTProjectivePointsGate.theProjectivePointsGate : ProjectivePointsGateData`
  — the classification of the complex points of EVERY ambient projective
  space `ℙ^n_ℂ = Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ)` as
  the `ℂ*`-lines of the punctured cone, for all `n` at once.  Axioms:
  `[propext, Classical.choice, Quot.sound]`.
* `GSTProjectivePointsGate.g0A_analytification_unconditional
  (V : SmoothProjectiveComplexScheme) : AnalytificationData V` — every
  smooth projective complex scheme carries its honest analytification with
  NO gate input: the G0-A field of the nine-gate ledger is now a THEOREM
  (the composition `g0A_analytification_of_projectivePointsGate` with §13's
  constructed gate, a plain definition).  Axioms: `[propext, Classical.choice,
  Quot.sound]`.
* The two laws (`projGateSectionProjForward`, `projForwardProjGateSection`),
  the reconstruction (`projChartPointSectionOfSection`), the scaling
  invariance and the backward map — all certified, same clean axioms.

## The repair loop (rounds 3 and 4 of lane 8-a, on top of the two wave-8 rounds)

Round 3 (`3a95910`) killed the fifteen elaboration-error families of the run
at `8b819f4`; round 4 (`ebcdc2f`) killed the four residual families of the
run at `3a95910`.  New scars for the ledger:

1. **The statement-context metavariable**: `MvPolynomial.aeval f (MvPolynomial.X a)`
   in a theorem STATEMENT leaves the source ring stuck (`CommSemiring ?m`);
   fold to the `aeval_X` normal form (`f a`) or let the goal's expected type
   flow in first.
2. **rw's own rfl**: a trailing explicit `rfl` after a rw-chain that closes
   through structure eta / category associativity errors with `no goals`;
   rw's built-in rfl does more than it displays.
3. **The coercion-carried index**: `Subtype.val`'s implicit predicate
   (`fun a => a ≠ chartIndex`) carries the chart index INSIDE the coercion
   term — every `rw [indexEq]` on a goal mentioning a coerced
   `projFree n j`-element is motive-ill, even though the index occurs "only
   in a type".  Kill: pre-prove the transported application as a standalone
   `have` (whose goal never mentions the coerced element), then rw the WHOLE
   application.
4. **The transport package**: dependent-`hpre` transports (readings at two
   propositionally equal chart indices) are packaged ONCE as
   `projChartReadingAssignIndexCongr` with the index as a VARIABLE — `subst`
   + proof irrelevance close it definitionally; every downstream
   index-identifying rewrite consumes it by name, never by raw rw.
5. **The calc-Trans wall with a term-level `?_`**: a two-step calc whose last
   step's proof-TERM carries a `?_` cannot synthesize its chaining instance;
   dismantle into `have … := rfl` + `rw` + `refine Quotient.sound ⟨…, ?_⟩`.
6. **The display artifact** (ledger 113 again): the Bash tool's output path
   eats the two-character sequence `[h` after `rw ` in DISPLAYED text
   (`cat -A`, `sed -n p`, `git diff`); `od -c` shows the bytes clean.  The
   "mangled twin" scare was a display illusion — the quadric twins were
   never corrupted on disk (they are merely outside the current build cone).

## Where the nine-gate ledger now stands

| Gate | Status after this round |
|---|---|
| G0-A analytification | **DISCHARGED UNCONDITIONALLY** (this lane; `g0A_analytification_unconditional`) |
| G0-B genuine Hodge bigrading | open (classical-unimplemented: singular↔de Rham + Hodge-to-de Rham degeneration) |
| G0-C genuine cycle-class map | open (classical-unimplemented: fundamental classes) |
| G0-D geometric cycle-class spine | open (classical-unimplemented: the four arteries, incl. `algebraic_is_hodge`) |
| C-0 weight-zero generator | open (classical: augmentation + GAGA connectedness) |
| C-1 Betti fiber finiteness | open (classical) |
| C-2 live-chart discharge | open (**HC-grade**: return law + capacity count + successor-fold supply) |
| S-1 the seed side | open (**HC-grade**: the elementwise Hodge statement) |
| S-2 the supply side | open (**HC-grade**: the realized-letter supply) |

The certified boundary theorem is unchanged: G2-for-G0 ⟺ HC on the live
charts ∧ collision-recycling.  The honest open core after this round is
G0-B/C/D + C-0/C-1 (the classical formalization debt: the Hodge decomposition,
fundamental classes, and their laws, none of which exist in Mathlib) and
C-2/S-1/S-2 (the HC-grade source-birth frontier).

## Named next strikes (in dependency order, unchanged in kind)

1. G0-B at the ambient base case: the Hodge bigrading of `ℙ^n` (its
   degree-2p cohomology is one-dimensional with algebraic basis — the
   cellular/Hodge structure of projective space is the one chart where the
   genuine bigrading is constructible with today's corpus).
2. G0-C at the ambient base case: the fundamental-class map for the linear
   subspaces of `ℙ^n` (Chern-class/cell route).
3. The F1' gate on genuine middle-world varieties (the wave-7 fixture
   witness converted to a live-chart construction).

The engine never stops; it never lies.
