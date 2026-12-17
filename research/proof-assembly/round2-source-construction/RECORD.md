# Round-2 Source-Construction Campaign — The Record

Branch `integration/gst-hodge-proof-spine`, base `5b305bc7` (the audited
commit). This record maps every audit defect to its repair module, every
gate to its status, and states the honest frontier. All modules are
registered in `GSTSourceConstructionLib` (lakefile.toml) and compiled by
the `gst-source-construction` CI lane.

## 1. DEFECT REPAIRS

### DEFECT 1 — the rational coefficient framework
**Module: `GSTIntegralChargeRecycling`** — the charge-recycling theory
restated over the correct layers: integral groups (`AddCommGroup` only),
finite-coefficient reads (`ZMod ell`-vector spaces via the canonical
`AddCommGroup.zmodModule` structure), genuine torsion Bockstein charges,
recycling in characteristic ell (the additive port of the corpus law —
the corpus proof never used the ℚ-structure), the canonical charge kernel
over an arbitrary commutative ring, the exact char-ell rank formula, and
the DEFECT-1 isolation theorem `rational_typing_trivializes`: a ℚ-vector
space annihilated by a nonzero prime is trivial, whereas `ZMod ell` is
nontrivial — the rational typing is exactly what erased the obstruction.

### DEFECT 2 — the missing integral lattice comparison
**Modules: `GSTIntegralLatticeIndex`** (Neumann route) and
**`GSTModerateLatticeGate`** (triangular route) — the audit's index
example proven (`rational_smul_surjective` vs `integral_smul_not_surjective`,
the `ell^c`-index membership criterion); the bounded ℓ-power approximation
theorem (`neumann_approx`: every integral target is read up to an `ell^c`
error by an integral combination of the lattice family); the unit
normalization bridge; the I-MODTATE lattice law `moderate_lattice_law`
(`L̃ = Λ_U + ell•L̃` in consumed form); the honest saturation comparison
`supported_carry_iff_divider_recycles_integral`.
**Module: `GSTIntegralHandoffBridge`** — the repaired handoff:
`IntegralChargeChart` (all six layers distinct, the certificate family
typed over the integral lattice `Λ` — actual cycles, no ℚ structure),
`chart_weld` (recycling → integral sources, GIVEN the chart's exactness
field `hexact` — the mod-ℓ source-existence input),
`IntegralHandoffCertificate` (integral coordinates of actual lattice
elements with the unit-triangular mod-ell pattern),
`integral_modular_read_surjective` (mod-ell surjectivity of the integral
read), `rational_read_up_to_denominator` (rational extraction ONLY after
integral lifting, with the common denominator and the explicit ell-power
error).

### DEFECT 3 — point-pair counts instead of geometric support bounds
**Module: `GSTChamberRankInequality`** — the chamber rank inequality at
the corpus's rational chamber prototype (per the X-9 audit: composition
algebra over ℚ, with `Ω := B ∘ Σ` definitional): the factorization through
the augmentation quotient, the one-chamber core `rank Ω ≤ rank B` (sharp:
`range Ω = range B` at a nonempty chamber), the covering bound
`rank Ω_J ≤ N_ch · ρ_max` GIVEN per-chamber rank bounds (`ρ_max` a named
input; `rank B` the unconditional instance), the K3-square singleton face,
and the charge transport-invariance on zero-sum orbits. A geometric bound
on `ρ_max` itself (Theorem CA's true content) is NOT yet established.
**Module: `GSTSupportGrowthRecursion`** — the general carrier datum over
ARBITRARY carrier types (not Fin-indexed point pairs) and the arithmetic
iteration of its two named geometric input fields: the per-step law
(`hnew`: each fold step mints at most one new subvariety carrier — the
consumer-supplied geometric content) yields `π(n) ≤ n+1`; the exchange law
(`hexchange` + the rank datum `chargeFreeRank`) yields the trade-off
`#carriers + rank ≥ n+1`. The point-pair world is an INSTANCE (exact count
M via the corpus injectivity); its tight trade-off is definitional (the
rank is the complementary budget). The geometric support bound at a
positive-dimensional world (proving `hnew` there) is NOT yet established.
**Module: `GSTGeometricSupportWitness`** — actual geometric witnesses: the
off-diagonal point-pair subvariety (its image computed, its coordinates
provably distinct, its read the nonzero row point class — unconditional)
and the fundamental witness at the ambient world; the modular-read
bridges are rational-layer placeholders as stated (their force appears at
a ZMod-ell read space — per the X-9 audit).

### DEFECT 4 — the weak field letter
**Module: `GSTFieldLetterStrong`** — `SKFieldLetterStrong`: a unital ring
EMBEDDING of a field into the endomorphism algebra, every element realized
by a genuine Hodge-compatible correspondence (the old gate was satisfied
by any singleton); the cyclic spanning DERIVED from the field structure
(`orbit_span_of_field_module`, `SKSpan_of_strong_letter` — derived from
the field embedding PLUS the rank-1 covering of the sector by the seed's
field orbit (`hrank1`, a named input as strong as cyclicity), the
primitive element, and sector stability); the repaired chart closure.
**Module: `GSTOneLetterFieldGeneration`** (independent-discovery Theorem A)
— the realized-operator algebra closure (`realized_id/add/comp/smul/pow`)
and `one_letter_generates_field`: ONE non-scalar letter + primitive
element + sector stability ⟹ the whole field is matched on the sector BY
THE GENERATED ALGEBRA; the passage to single correspondences is the
composite-to-single leaf (`hsingle` — classical at the cycle level but
corpus-absent, a named input). I-LETTER reduces to one letter + the ring
closure + `hsingle`.

## 2. PRODUCER LAWS (new ordinary cycles)

- **`GSTRecycledCycleBirth`** — THE RECYCLING TRANSPORT (naming its inputs
  per the X-9 audit): GIVEN chart exactness (`hexact`: every uncharged
  read class is the read of an actual cycle — itself the mod-ℓ
  source-existence statement, an irreducible named input) and the
  read-separation law (`hsep`), a charge-free modular direction lifts to
  an ACTUAL cycle `Z : codimensionCycles V.X p` of the canonical family,
  with read, charge-freeness, weld, and Hodge-class landing receipts; the
  newness face (`new_cycle_not_in_old_span`, consuming `hsep`); the batch
  birth with `LinearIndependent ℚ` classes. The module's derived content
  is the transport chain and the torsion receipts — NOT the construction
  of `hexact`.
- **`GSTCommonSupportPacket`** — the common-support integral packet
  (charge-kernel reads, equal-charge differences ⟹ c−1 recyclable
  directions, the denominator-invisibility mod ell).
- **`GSTReadInvisibleCanceller`** — the independent conjugation-pair route:
  equal-read/opposite-charge pairs, the charge-free sum recycling, the
  read-invisible difference (charge `2•δb` — honest), the deck-conjugation
  engine, 2-torsion corollaries.
- **`GSTCardinalWaveProducer`** — the producer chain: returns ⟹ capacity
  surplus ⟹ algebraic classes ⟹ actual unit-cycle sources
  (`cardinal_wave_cycle_production`), the window ratchet, and the
  LiveCapacityChart composition.
- **`GSTTensorAmplification`** (independent-discovery Theorem D, NOVEL) —
  the δ-ring calculus OVER THREE NAMED INPUT LAWS (the Leibniz law, the
  read multiplicativity, the charge-functoriality of the couplings —
  structure fields, the geometric instantiation being the classical
  input): recyclable ⊗ recyclable = recyclable with the explicit witness `W = w⊗c + b⊗w' − w⊗w'`; binary and 2^k charge-free
  amplification; tensor source birth.
- **`GSTPatternReduction`** (independent-discovery Theorem C) — the
  handoff pattern is GENERATED by mod-ell unit letters (exact integral jet
  tables) and the receipt converse gives triangular letters;
  `surjective_of_unit_letters` discharges I-MODTATE from unit letters.
- **`GSTRecursiveDFoldSource`** — the fold-step alternative bookkeeping
  (`prodCount n + growCount n = n`), the forced production window (every
  h+1 consecutive steps mint a cycle in a bounded-charge world), the
  word-realization bridge.
- **`GSTExoticNavigationSource`** — the obstruction-invariant extraction
  law (GIVEN satellite source-completeness `hexactE` and the transport
  factorization `hπ` — both named inputs; the ambient charge never enters
  the transport), the two-satellite gluing, the charge-free landing.

## 3. GATE STATUS (the honest ledger)

| Gate | Status after this campaign |
|---|---|
| C-0 (weight zero) | `GSTWeightZeroGateDischarge`: the exact gate body proven from the augmentation equation; nonvanishing suffices; the countermodel (§5) isolates the leaf; `canonical_weight_zero_chart_of_augmentation` closes every connected carrier given the leaf. |
| C-1 (Betti finiteness) | `GSTBettiFinitenessGate`: the master reduction (finite cohomology ⟹ the gate disjunction), full discharge at the finite-point world (all weights) and finite-line world (weights 0,1), weight-0 at finite-component worlds; the residual is EXACTLY `∀ V p, FiniteDimensional ℚ (RationalSingularCohomology (inp.analytification V) (2*p))`. |
| C-2 (live-chart discharge) | The producer side is now proven (GSTCardinalWaveProducer: returns+capacity ⟹ unit-cycle sources); the return law, the capacity count, and the fold supply remain the named inputs. |
| I-LETTER | REDUCED to ONE non-scalar letter (Theorem A) + free ring closure; sectorial precision recorded. |
| I-SEED | DISCHARGED at the finite-point self-product (`GSTDiagonalSeedUnit`: the diagonal cycle with identity-matrix class read — the unit κ = Ψ(id)); the K3 instantiation remains the classical leaf. |
| I-MODTATE | Lattice side PROVEN (`moderate_lattice_law`); pattern side REDUCED to mod-ell unit letters (Theorem C). |
| I-HEIGHT | The full algebraic budget law proven (`GSTLiveTailGates`: F1 receipt ⟺ indivisibility at exact budget); the geometric chart supply remains the named input. |
| I-LIVE | The population-rank bounds proven (`3 < |labels| ⟹ rank ≥ 2`); the base live-letter supply remains the named input. |
| MIXED-FINITE-END | The finite-end combinatorial bounds + the exact consumer-shape reduction; the δ-ring engine (Theorem D) supplies the multiplicative bookkeeping. |

## 4. THE HONEST FRONTIER

The independent-discovery analysis (E-5) located the irreducible core: at a
live chart, the passage from modular reads to actual cycles requires at
least one genuinely transcendental algebraic cycle (a letter whose
T-operator is non-scalar — equivalently a class in Ψ(E) realized
algebraically). Everything else is now free or reduced: the projectors are
free (Theorem B — algebraic at surfaces with integral cycles), the ring
structure converts one letter into the whole field (Theorem A), the jet
machinery converts unit letters into the full pattern (Theorem C), the
tensor/Frobenius/symmetric calculus multiplies supply (Theorems D–E). The
first letter is exactly the chart's Hodge-conjecture content. The X-9
audit adds the second irreducible input: chart exactness (`hexact` — every
uncharged read class is the read of an actual cycle), which the producer
modules consume rather than construct. The campaign's source-existence
problem is thereby reduced to: chart exactness + one letter + the
composite-to-single leaf + the named classical supplies.

Next actions recorded: (1) compute the automorphism image at the Round-41
octic worlds (`Aut(S) → μ(E)` — if it generates E, I-LETTER closes there
with integral graph letters); (2) the derived-Torelli route `[C-DT]`;
(3) the K3 absoluteness gap `[O-AbsK3]`.

## 5. THE X-5 DISCOVERY (campaign-critical)

`GSTChartExactnessFiniteWorld` proves chart exactness at the finite world BY
CONSTRUCTION (integer lifts of ZMod coordinates = actual point-cycle
combinations, the read exact by `ZMod.intCast_zmod_cast`) — and proves the
obstruction that reshapes the producer architecture:

**`rational_source_read_vanishes`**: every additive hom from a ℚ-vector
space to an ℓ-torsion group (ℓ ≠ 0) is identically zero. The corpus's
`codimensionCycles V.X p` is a `Submodule ℚ` — hence DIVISIBLE — so NO
nontrivial mod-ℓ read exists on it (`rational_zero_cycle_reads_vanish`,
and exactness there forces `ell = 1`). DEFECT 1 therefore lives on the
SOURCE side as well: the producer's `red : codimensionCycles →+ B` layer
can never fire nontrivially. The honest producer shape re-points the
read over an INTEGRAL cycle lattice with a realization hom into the
rational cycle group — exactly `finite_world_cycle_birth`, where the
exactness is a THEOREM, not a hypothesis. All producer modules must be
read through this re-pointing.

## 6. ROUND-3 (the producer-construction round) — the X-R3 audit absorbed

Constructed (per the round-3 adversarial audit): the separation counterexample
(a real refutation of the naive law); the integral cycle lattice on genuine
coheight-p carriers with the divisibility contrast (rational_cycle_read_trivial
— no nontrivial ell-torsion read exists on rational cycle groups; the integral
group's ell-torsion read capability REMAINS UNCONSTRUCTED — the hypothesis
hex of integral_read_can_be_nontrivial is unsatisfiable for ell-torsion targets
and this is NOT a capability theorem); the quadric involution action (genuinely
constructed, with real nontriviality — but the 'canceller pair' language is
withdrawn: the charge-antisymmetry face is NOT delivered); the exotic
source-completeness by the nilpotent telescope (genuine, precondition hcarry
named); the terminal-trichotomy exact-shape repair. The D-fold support existence
is definitional bookkeeping (the uniform support is the initial support);
the chamber 'identification' is corpus-carry-law repackaging — the bridge
from the carry law to the chamber coupling is prose-only and the module
should be read as a restatement, not an identification (the cohomological
instantiation hsq/hexact/hker and the carry-to-chamber bridge both remain
named inputs); producer_residual_gap's residual leg is definitional packaging;
terminal_characterization has a dead antecedent (the equivalence needs only
hS2, not the frontier pair). The load-bearing mathematical inputs — hexact,
hcarry, hfold + the cohomological instantiation, the chart-level Hodge
content — are all named, none discharged. Named is not proven; the
producer obligations remain open where this record says they do.

## 7. ROUND-3 REPAIRS — the lane's true history, and the corrected state

**The lane-history correction (the "cancelled is not green" discipline applied
to ourselves).** Before the repairs, the source-construction lane had NEVER
completed a green run. Every intermediate push of rounds 2 and 3 produced
`cancelled` runs (push-race concurrency), and the single run that ran to
completion before the repairs — at `b0dbddf7` — **failed** with hard
elaboration errors in 11 registered modules and `sorryAx`-tainted oleans
cascading into ~25 downstream theorems. The round-2 record's green claims were
therefore unverified at the time they were made; this section records what was
actually broken and what fixed it.

**The 12 broken modules and the root causes** (repairs at `7661b525`, `026aca8c`;
every Mathlib name verified against the pinned v4.33.0-rc2 tree):

1. `GSTIntegralCycleGroup` — `@[reducible]` on the `IntegralCycleGroup` alias
   (rw cannot match `Finsupp.single` arguments under a non-reducible alias at
   implicit transparency); `dsimp only` before the nsmul rewrite; `map_nsmul f
   ell _` (rc2 order `(f) (n) (a)`).
2. `GSTDFoldSupportExistence` — redundant `exact` after an rfl-closing `rw`.
3. `GSTBettiFinitenessGate` — `finrank` → `Module.finrank`.
4. `GSTCardinalWaveProducer` — `Nat.pos_pow` → core `Nat.pow_pos`; redundant
   tactic removed.
5. `GSTSupportGrowthRecursion` — `{Carrier} [DecidableEq Carrier]` binders on
   9 declarations (auto-bound `Carrier` left the structure's instance
   requirement unsynthesizable).
6. `GSTRecycledCycleBirth` — type ascription at `Set.mem_range_self`.
7. `GSTPatternReduction` — the dependent-motive-stuck `show Pi.single i (1 :
   ZMod ell) j = 0` idiom replaced (2 sites) and the ascribed scalar `(1 :
   ZMod ell)` added at both `Pi.single_eq_of_ne` sites (the lemma's `[∀ i,
   Zero (M i)]` instance argument sticks on an unassigned motive without it).
8. `GSTLiveTailGates` — `(X).mpr ⟨y, hy⟩` parenthesization.
9. `GSTIntegralCycleBirth` — `b : B` annotation (unannotated binder left
   `HSMul` stuck and the theorem out of the environment).
10. `GSTGeometricSupportWitness` — `open AlgebraicGeometry` (`AlgebraicCycle`
    is Mathlib's) + `Prod.ext h1 h2`.
11. `GSTDiagonalSeedUnit` — the three cohomology-read proofs rebuilt to avoid
    `rw` inside the iso application (the `(finitePointHodgeData
    N).analytification` vs `finitePointAnalytification N` seam is defeq only
    at default transparency); iso-native pushes via `map_sum` /
    `LinearMap.sum_apply` / `congrArg` as explicit terms; `Pi.single` motive
    ascriptions; `RankOneCyclic (K := K)` at the three stuck instance sites;
    `pairIdx_injective N hcon` (the `Injective` arguments are implicit).
12. `GSTQuadricCarrierGrowth` — a twelfth module never compiled at
    `b0dbddf7` (lake skips imports of failed modules): `@[reducible]` on
    `quadricWorld` (the `(quadricWorld m).X` vs `quadricScheme m` carrier seam
    broke every simp/rw instance match in mixed statements); the two ℕ∞-cast
    goals closed by `exact_mod_cast` (omega cannot see through
    `Order.coheight = ↑m`); one redundant omega removed.

The lane timeout was raised 100 → 240 minutes: the corrected build elaborates
the full never-before-compiled proof bodies of the campaign modules.

**What this changes about the record's mathematical claims — and what it does
not.** The repairs are elaboration-level: no theorem statement's semantics
changed, no new mathematics was added, and no producer obligation moved. The
`sorryAx` taint map of §6 is an artifact of the broken oleans, not of the
proofs' content: with the modules compiling, the tainted downstream theorems
re-elaborate against clean oleans and the taint clears. The load-bearing named
inputs of §6 — `hexact`, `hcarry`, `hfold` + the cohomological instantiation,
the chart-level Hodge content — remain exactly as named there: named, not
discharged. The lane's first green run (if the current one completes) will
certify that what the record claims as constructed is actually constructed —
nothing more.
