# WAVE 6 — The completion round: seven modules, the G0 skeleton shipped, five new laws

Checkpoint in: `06bc960408814dd5a8c0c1d97ac070f1c71c10b1` (branch
`integration/gst-hodge-proof-spine`). The owner's standing correction remains
in force: the degenerate-family refutation (`GSTDegenerateFamilyRefutation.lean`,
`cycleClass := fun _ => 0`) refutes only the artificial ∀-data formulation
excluded by G0; it is quarantined root-only and is never cited as a verdict
against the original Universal GST Hypothesis. A refutation of the original
requires a genuine admissible geometric counterexample satisfying the original
acceptance contract (`research/proof-assembly/target-contract.md`). None exists
in the campaign.

## The farm round (owner order: finish the entire work; nothing pending)

Lanes fired simultaneously, then relaunches by the wave-5 zero-reading
countermeasure, then one commander-authored core:

* **6-a** — `GSTFoldMod3Unitality.lean` (Law 3 module: fold mod-3 unitality
  and digit-regularity covariance). Lane died once on a context deadline;
  the zero-reading relaunch delivered (198 lines, pure Mathlib import). The
  frozen-fold fixture `![![25,0,0],![0,0,-625],![0,1,-14]]` recovered from the
  corpus .wl receipts (`classical-determinantal-fold.wl`, `weil-seed-discriminator.wl`);
  det = 15625 = 5^6 (two-method: sympy + PARI), ≡ 1 (mod 3), char poly
  x^3 − 11x^2 + 275x − 15625.
* **6-b** — the multi-component weight-zero discharge, the largest committable
  non-HC-grade gap. Two lanes died on this content (context deadlines); the
  META-THINKING verdict: the module carries two heavy loads (the Vandermonde
  proof + the corpus certificate glue). Split executed:
  `GSTVandermondeKrylov.lean` (the pure Vandermonde–Krylov spanning law,
  commander-authored after a third agent failure: the nonsingInv row
  extraction over `vandermonde * diagonal`, function-space form and
  basis-diagonal transported form) +
  `GSTWeightZeroVandermondeDischarge.lean` (the conditional discharge: finite
  component-model basis + one Hodge-compatible realized letter acting
  diagonally with distinct rational eigenvalues + augmentation-type seed
  coordinates ⇒ the weight-`0` chart closes; the orbit bridge through
  `realizedWordPair`'s additive fold proved by induction).
* **6-c** — `GSTDimensionLadder.lean` (the dimension ladder: certificates at
  `p ≤ d` + dead charts above `d` ⇒ the full `NativeGSTSingleFoldOrbitLaw`;
  the iff form; the death bridges; the empty/cohomology-vanishing forms; the
  family ladder over the spine's exact `GSTHypothesis` spelling).
* **6-d** — `GSTStratificationGate.lean` (the wave-5 Law 6 boundary theorem
  in gate form, both faces: dead ∨ monogenic ∨ (supply ∧ chart-HC) ⇒ the law
  via the BBHS assembler + the monogenic closer (restated locally, the
  assembler precedent) + `weight_of_full_realized_span`; the orbit-trap
  converse face via the firewall; the iff corollary: the residual content is
  exactly HC on the live strata).
* **6-e** — the D1 skeleton CONVERTED FROM SORRIES TO NAMED HYPOTHESES:
  `GSTCanonicalGenuineFamily.lean` (`ClassicalG0Inputs`: the four G0 fields
  A/B/C/D as explicit parameters, the green assembly, the spine corollaries)
  + `GSTUniversalGenuineClosure.lean` (the five gates C-0/C-1/C-2/S-1/S-2 as
  `Prop`-def hypothesis gates; `universal_GSTHypothesis_of_inputs` = the
  chart battery; the mandated landings by one-application modus ponens
  `stage2G_of_GST`/`closeFamily`; the assembler route; the 9-gate ledger
  table). Zero sorry tokens anywhere; every classical debt is now an
  explicit named hypothesis of a certified-conditional theorem. The
  import-map verdict: the `GSTCardinalTernaryGeometryReturn` import under a
  spine root is NOT forbidden (the script gates only its frozen lane
  entries; no checked lane's closure changes).
* **6-f** — the Sigma/D-fold source-birth discovery lane (the owner's
  directive: the ℓ¹ tolerance, cubic CM cyclicity, cross-world transfer as
  ACTIVE tools; break through with own discoveries). Five new laws (below),
  each two-method verified; compute receipts in `compute/`.

## The five new laws (lane 6-f; full derivations in `farm-receipts/6f_discovery_lane.md`)

* **Law 7 (kernel-free tolerance transfer, F1′)** — the cross-world payload
  needs NO middle cyclicity: one ℓ¹-packet (< 1) per center basis vector
  inside the recover-image of the middle-orbit span suffices; norm-transport
  lemma: the transported ℓ¹ norm is the partial shadow-block norm.
  Strictness evidenced by a computed non-cyclic middle certificate that
  still delivers the full payload.
* **Law 8 (ℓ¹-widened adelic window return)** — mixed-modulus witnesses may
  now miss by ℓ¹ < 1/q; sharpness computed (constant tolerance FALSE).
* **Law 9 (radix-brittleness of the mod-3 regular-seed law)** — the CM-cubic
  discharge and the regular-seed gates are INCOMPARABLE; exact criterion:
  regular seed at radix q ⟺ T mod q cyclic; bad radices ⊆ divisors of the
  discriminant (cofinite good set); the gap closed by the radix-2 rescue.
* **Law 10 (mixed-radix capacity domination: no enlargement)** — the
  dichotomy `6^n < |rec₆| ⇒ 2^n < |rec₂| ∨ 3^n < |rec₃|`; mixed discharge is
  a corollary of its prime siblings. Meta-law: adelic mixing helps on the
  existential (window) axis, is void on the cardinal (capacity) axis.
* **Law 11 (mod-3 unit-transfer twin)** — shadow-block mod-3 unit digits in
  the middle-orbit span transfer to center unit-digit witnesses; unified
  meta-law: transfer gates only ever need the center-relevant directions;
  middle cyclicity pays for ker(recover).

## Registration

Seven new roots appended to `GSTHodgeProofSpineLib` (now 20 roots):
`GSTFoldMod3Unitality`, `GSTVandermondeKrylov`,
`GSTWeightZeroVandermondeDischarge`, `GSTDimensionLadder`,
`GSTStratificationGate`, `GSTCanonicalGenuineFamily`,
`GSTUniversalGenuineClosure`. Inventory regenerated
(1106 modules; all seven registered exactly once; active cone unchanged;
import-lane checks pass). Expected axiom audit for every new declaration:
`[propext, Classical.choice, Quot.sound]`.

## The honest open core after this round

G2-for-G0 ⟺ HC on the live charts ∧ collision-recycling formalization
(the certified boundary theorem, now in gate-module form with the skeleton's
nine classical inputs as named hypothesis gates). The classical debts
G0-A..D, C-0, C-1 are explicit named gates (GAGA analytification → genuine
bigrading → fundamental classes → Betti finiteness, in dependency order);
C-2(i)/S-1 are the HC-grade faces; C-2(ii)/(iii)+S-2 are the source
population/operator supply frontier, now armed with Laws 7–11.

## Named next strikes (fully specified; nothing pending)

1. `GSTToleranceTransferL1` (F1′; cheapest after Law 7's spec).
2. `GSTL1AdelicWindow` (Law 8).
3. `GSTPrimeRadixRegularSeed` (base-free Law 1 per Law 9's criterion).
4. `GSTTransferredMod3Units` (Law 11).
5. `GSTRadixCapacityDomination` (Law 10; makes a corpus theorem a corollary).
6. The G0 classical gate discharge in dependency order (GAGA first).

## CI RECEIPT (the certification)

**GREEN: run 48390724438 at `ae852576`, 2026-12-09 — all 13 job steps green,
`Build completed successfully (9053 jobs)`, zero `error:`, zero `sorryAx`,
the import-registry check PASSED.** All seven modules built fresh:
GSTFoldMod3Unitality (5.8 s), GSTDimensionLadder (5.8 s),
GSTCanonicalGenuineFamily (5.0 s), GSTVandermondeKrylov (6.2 s),
GSTWeightZeroVandermondeDischarge (3.5 s), GSTStratificationGate (4.8 s),
GSTUniversalGenuineClosure (4.7 s). All 40 `#print axioms` lines for the
seven modules are exactly `[propext, Classical.choice, Quot.sound]`
(zero non-standard).

## The repair loop (10 rounds, 4dd4aab → ae85257)

1. `4dd4aab` RED — first blind push (the wave-4 shape): nonsingInv dot-notation
   dead in Mathlib 4.33; `Basis.sum_repr`/`Basis.equivFun_apply` are
   `Module.Basis.*` (dot-notation required); `LinearMap.one_apply` absent
   (identity application is `rfl` — corpus precedent); cast-spelling chains
   in the fold module; subtype-rewrite motive failures in the death bridge;
   LE-shaped chart-statement applications.
2. `5788b0d` RED — DimensionLadder + StratificationGate + both skeleton
   modules GREEN. Residual: show-equation `push_cast` leftovers (`rfl`
   closes), the frozen `decide` (kernel decides the 3×3 determinant),
   Vandermonde entry/adjugate.
3. `77e3750` RED — FoldMod3Unitality GREEN. Discovery: **Mathlib 4.33's
   `vandermonde v i j = v i ^ j` is the TRANSPOSE of the power/table
   convention** — the system is `(vandermonde lamf)ᵀ * diagonal vf`.
4. `162fc2b` RED — the beta-redex hides the `e.symm (e i)` patterns.
5. `f05a685` RED — `simp only []` does NOT beta-reduce.
6. `ac5defe` RED — explicit beta-reduced restatements (`have h1' : ... := h1`)
   make the patterns reachable.
7. `079d8c8` RED — the ACTUAL TRUTH of every "symmetry rewrite" failure since
   round 2: `rw [X, X]` — the FIRST rewrite fires on ALL occurrences, the
   SECOND finds nothing and fails. ONE rewrite is the whole fix.
8. `12a51e9` RED — **GSTVandermondeKrylov GREEN** (the core law certified).
   The build advanced into the discharge module: an unapplied-lemma `.symm`
   and forbidden proof-projections (`.1` on an `∃` witness of non-Prop type).
9. `792d479` RED — a splice casualty (the smul bullet's opener).
10. `ae85257` **GREEN — the full batch certified.**

## New laws recorded from the repair loop itself

- **Law R-A (the transposed Vandermonde convention).** Mathlib 4.33's
  `Matrix.vandermonde v i j = v i ^ (j : ℕ)` (row = point, column = power).
  The power/table Krylov system is `(vandermonde lamf)ᵀ * diagonal vf`;
  `det_transpose` carries the determinant. Any future Krylov-table module
  starts from this orientation.
- **Law R-B (the single-rewrite law).** `rw [X, X]` fails: one invocation of a
  rewrite already fires on every matching occurrence. Recorded as ledger
  scar 117.
