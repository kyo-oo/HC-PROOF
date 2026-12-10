# WAVE 13 — LANE 13-a: THE SUCCESSOR-FOLD SUPPLY FRONT OPENED

**Status:** GREEN.  Run 48674711828 on `d285d3eb` (all 13 steps green,
`Build completed successfully (9065 jobs)`, `Built GSTAmbientSuccessorFoldSupply
(4.4s)`, all sixteen `#print axioms` receipts `[propext, Classical.choice,
Quot.sound]`, zero `error:`, zero `sorryAx`).  Lane commit `9cf8f0a3`
(module + lakefile root + inventory regenerated 1117 → 1118), then three
repair rounds: `7c510d86` (repr-vintage Basis constructor, name
qualification, Fin-literal inlining, have-ascription transports), `81d13c0e`
(the lapply type-annotation), `d285d3eb` (the annotation's codomain
completed).  New spine root `GSTAmbientSuccessorFoldSupply` (roots 32 → 33).

## The mathematics

At the wave-12 record the strict successor-fold supply
`successorFold n b b.coord ∈ span(hodgeOperators of Hodge-compatible realized
letters)` was a HYPOTHESIS in every one of its ten corpus occurrences — the
supply face of gate C-2 was empty.  This lane opens it:

1. **The free rank-one supply** (`successorFold_rank_one_eq_zero`,
   `successorFold_rank_one_mem_span`).  At `d = 0` the fold's dite branch
   `i.val + 1 < 0 + 1` is false at the unique index, so the fold is the ZERO
   operator, and the zero operator lies in every realized-letter span.
   The first PROVED supply-membership theorems of the corpus: the supply
   face of C-2 is unconditionally retired at every rank-one chart.

2. **The diagonal-letter classification** (`rank_one_of_successorFold_scalar`,
   `diagonal_letter_supply_iff_rank_one`,
   `rank_one_of_supply_of_scalar_letters`).  The diagonal letter — the only
   realized correspondence with a green `HodgeCompatible` receipt — supplies
   a chart EXACTLY at rank one (iff, both faces proved).  The scalar-only
   supply pin: if every Hodge-compatible letter acts as a scalar multiple of
   the identity, the supply forces `d = 0`.  At rank ≥ 2 the fold's shift
   action on the basis is not scalar while the diagonal acts as the
   identity, so the supply front's remaining content at higher-rank charts
   is EXACTLY a non-scalar Hodge-compatible realized letter — the frontier
   is pinned by theorem, not interpretation.

3. **The generic coarsest-world bundle** (`vacuous_return_law_coarsest`,
   `coarsest_capacity_of_top`).  The return law at the coarsest constant
   world family is vacuous for ANY submodule; at `A = ⊤` the
   recurrent-label population contains the full native ternary residue space
   (`3 ^ 1` labels, all recurrent, via the radix-3 bridge +
   `nativeRadix_card_of_top`), so the rank-one capacity inequality
   `3 ^ 0 < |recurrentLabels|` holds.  Both abstract module lemmas,
   reusable at every chart.

4. **The derived ambient weight-zero capacity configurations**
   (`singletonBasis`, `canonicalAmbientWeightZeroFiberBasis`,
   `ambientZeroChartDatumWeightZeroFiberBasis`,
   `canonical_ambient_weight_zero_liveCapacityChart`,
   `ambientZeroChartDatum_liveCapacityChart`,
   `canonical_ambient_weight_zero_capacity_cyclic`,
   `ambientZeroChartDatum_capacity_cyclic`).  At every ambient projective
   world, the FULL cardinal-capacity configuration of the C-2 gate — the
   coarsest world structure, the constant world family at the algebraic
   Hodge subspace, the vacuous return law, the ternary capacity inequality,
   and the rank-one successor-fold supply — is DERIVED (never assumed) from
   the wave-11 augmentation reading, and the capacity engine
   `originalX_cyclic_of_cardinal_capacity` is fired on it: the first
   honest-world instances where the capacity route produces its
   Krylov-cyclic certificate from a fully derived configuration.  The
   zero-chart-datum pair is FULLY UNCONDITIONAL (no hypothesis at all); the
   canonical-family pair carries exactly the wave-11 instantiation premises
   (hA, hcl).  The algebraic-eq-top rows consume the green gate lemma
   `seed_mem_algebraicHodgeSubspace`.

## Repair scars (banked, rounds 1–3)

- **THE REPR-VINTAGE `Module.Basis`** (round-1 CI receipt): this vintage's
  `Basis` structure carries the single `repr` field of type
  `M ≃ₗ[R] (ι →₀ R)` — the anonymous constructor takes ONE equiv.  The
  singleton-basis compiler is built as `LinearEquiv.ofBijective` of the
  evaluation map `g ↦ (g 0) • v` (injective by the one-hot escape on
  `v ≠ 0`; surjective by the generator row), inverted.  Banked as an
  era-scar: never project `Module.Basis` through a (toFun, linearIndep,
  span_eq) constructor shape in this toolchain.
- **THE FOUR-NAMESPACE `emptyWordSeedCertificate` AMBIGUITY**: the name is
  re-declared in `GSTWeightZeroUniversalDischarge` (the original),
  `GSTStratificationGate`, `GSTUniversalGenuineClosure`, `GSTUniversalClosure`
  — opening all four namespaces makes the bare name ambiguous.  Every
  reference in the new module is fully qualified to the discharge original.
- **`have`-bound `Fin` literals do not unfold under `rfl`**: the last/first
  generator indices are inlined as constructor literals with `show`-reduced
  dite conditions (`show ¬ (d + 1 < d + 1); omega`).
- **`simp at h2` closes `(if i = i then 1 else 0) = 0` itself** (ite-eval +
  the literal-equality simproc reduce it to `False`): a trailing `exact`
  after such a `simp` is dead code and errors `No goals to be solved`.
  The one-hot nonvanishing block now ends `exact absurd (hcoef i) (by simp)`.
- **THE DISPLAY LAYER EATS `[h` IN BASH OUTPUT** (the display-vs-bytes law,
  re-confirmed at its strongest): `sed -n` displayed `rw [heval]` as
  `rw eval]`.  Hexdump proved the bytes intact; the phantom was NOT patched
  (ledger 113 discipline).  Byte-level edits go through python with
  RUNTIME-CONSTRUCTED bracket strings (`chr(91)`/`chr(93)`) and
  pattern-count assertions; a self-inflicted `RB + RB`-for-`RB + ')'`
  construction bug was caught by the same count-verification discipline.
- The cross-analytification `rw`-stall at implicit transparency (wave-11
  AUDIT): family-vs-input and `2 * 0`-vs-`0` spellings ride `have`
  ascriptions + `Eq.trans` at default transparency; the Along-transport
  lemma is stated as `≠ 0` directly (the cross-type `Eq` is ill-typed).

## Ledger after the wave

- C-2's supply face: OPENED.  Rank-one charts: supply PROVED (free).  Rank
  ≥ 2 charts: the exact remaining content pinned — a non-scalar
  Hodge-compatible realized letter (G0-B-dependent Hodge compatibility of
  non-identity graph letters; the letter adapters exist via
  `canonicalGraphLetter` given G0-D).
- The first fully derived `LiveCapacityChart` instances at honest worlds
  (ambient projective, weight 0, canonical family + the constructed
  zero-chart datum), each with the capacity engine fired.
- The rest of the frontier unchanged: ambient higher-weight class maps
  (the `H^{2p}` computation — the heavy classical core, feeding both the
  monogenic rows and any higher-rank supply), C-1 fiber finiteness,
  G0-B/C/D at arbitrary V, the tolerance supply at the Weil fixture.

## Named next strikes

1. **The non-scalar letter front (rank ≥ 2 supply).**  The classification
   reduces the rank ≥ 2 supply to: construct a Hodge-compatible realized
   correspondence whose hodgeOperator is not scalar (graph letters of
   non-identity endomorphisms are the intended family — their Hodge
   compatibility is G0-B dependent, their spanning is the remaining
   eigenvalue/Lefschetz computation).  First battlefield: the ambient
   projective worlds at weight `1 ≤ p ≤ n`, where the pure-(p,p) bigrading
   makes Hodge compatibility free (`rationalHodgeSubspace = ⊤`) and the
   monogenic rows would make chart-HC classical.
2. **The ambient higher-weight class maps** (wave-11/12 carryover, the
   heavy classical core): the honest fundamental classes of the linear
   subspaces ℙ^(n−p) ⊂ ℙⁿ; monogenic rows at `1 ≤ p ≤ n`; dead-chart
   vanishing at `p > n` — closes the FULL orbit law at every ambient
   projective world.
3. **The tolerance supply at the Weil fixture** (wave-12 strike 3,
   unchanged), now composable with this lane's free rank-one supply
   wherever the fixture's charts have rank one.
4. **C-1 fiber finiteness** (Betti finiteness of the genuine singular
   cohomology at each weight) — the gate that licenses finite bases at
   arbitrary charts.
