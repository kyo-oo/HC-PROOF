# D1 — G0 CANONICAL FAMILY + UNIVERSAL CLOSURE SKELETON (Wave D assembly)

Sub-agent: **D1** (G0 canonical family + universal closure skeleton).
Worktree: `/home/z/hc-lean` (detached at `0135c834e7bba8a1d3010c574c02ac39d6113ab6`, the spine branch HEAD).
Main clone `/home/z/hc-repo`: **untouched** (clean tree, same HEAD). No push, no local Lean/lake run (CI LAW).
Files written (only these two):

| File (in `/home/z/hc-lean`) | Proof-term `sorry` count | Content |
|---|---|---|
| `GSTCanonicalGenuineFamily.lean` | **4** (G0-A, G0-B, G0-C, G0-D) | the G0 canonical genuine family + independent-justification spine |
| `GSTUniversalGenuineClosure.lean` | **5** (C-0, C-1, C-2, S-1, S-2) | the universal closure assembly: `GSTHypothesis canonicalGenuineFamily` + mandated landing |

Quarantined `GSTDegenerateFamilyRefutation.lean`: untouched, not imported by either new module.

---

## PART 1 — THE DATA-STRUCTURE MAP (verbatim, read-only from the main clone)

### 1.1 The spine (`GSTHodgeProofSpine.lean`, whole file = 40 lines)

```lean
abbrev HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V

def GSTHypothesis (data : HodgeDataFamily) : Prop :=
  ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)

def HodgeConclusion (data : HodgeDataFamily) : Prop :=
  ∀ V, EveryHodgeClassIsRationalAlgebraic (data V) ∧
    EveryHodgeClassIsFiniteRationalCombination (data V)

theorem closeFamily (data : HodgeDataFamily) (h : GSTHypothesis data) :
    HodgeConclusion data :=
  fun V => closeAt (h V)

theorem stage2G_of_GST (data : HodgeDataFamily) (h : GSTHypothesis data) :
    ∀ V, BigradedBettiHodgeStatement V (data V) :=
  fun V => (everyHodgeClassIsRationalAlgebraic_iff_stage2G (data V)).mp
    (closeFamily data h V).1
```
`closeAt` = `exactHodge_of_one_GST_fold_orbit` + `finiteRationalCombination_of_one_GST_fold_orbit`
(`GSTHodgeSingleHypothesisOrbitCore.lean:40-53`). **Landing is PROVEN; modus ponens mandatory; no new definition of `GSTHypothesis` permitted** (contract) — my drafts comply.

### 1.2 The per-world datum (`GSTGeometricRealizationStage2G.lean:126-137`)

```lean
structure HodgeBigradedBettiData (V : SmoothProjectiveComplexScheme) where
  analytification : AnalytificationData V
  hodgeBigrading :
    ∀ p : Nat,
      HodgeBigrading
        (RationalSingularCohomology analytification (2 * p)) (2 * p)
  cycleClass :
    ∀ p : Nat,
      codimensionCycles V.X p →ₗ[ℚ]
        RationalSingularCohomology analytification (2 * p)
```

Underlying pieces (all in the active/canonical-data cones):
* `SmoothProjectiveComplexScheme` (`GSTProjectiveOverC.lean:75`): `X : Scheme`, `structureMap : X ⟶ complexBase`, `Smooth`, `ProjectiveOverC` (actual closed immersion into `Proj` of the standard graded ring). No twelve-cell data anywhere.
* `AnalytificationData V` (`GSTGeometricRealizationStage2F.lean:60-63`): `space : TopCat`, `pointsEquiv : ComplexPoint V ≃ space`. **The only genuinely new analytic datum** — Stage 2F's header lists it as deliberately-visible classical input.
* `RationalSingularCohomology A n` (`Stage2F.lean:96-99`): the actual homology of Mathlib's rational singular cochain complex (`singularChainComplexFunctor` + `linearYonedaObj`) — the genuine Betti carrier, not supplied data.
* `codimensionCycles X p` (`GSTGeometricRealizationStage2D.lean:42-59`): native `AlgebraicCycle X ℚ` supported on the coheight-`p` locus — the genuine rational cycle space.
* `HodgeBigrading VQ n` (`Stage2G.lean:77-85`): complex submodules `component : Fin (n+1) → Submodule ℂ (ℂ ⊗[ℚ] VQ)` with `iSupIndep` + `⨆ = ⊤`; `rationalHodgeSubspace` **derived** as the pullback of `ppComponent` along `1 ⊗ —` (`Stage2G.lean:103-109`). The `(p,p)` subspace is NEVER supplied independently.
* `BigradedBettiHodgeStatement V H` (`Stage2G.lean:152-157`) := `∀ p, rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)` — literally the elementwise rational Hodge conjecture in normal form.

### 1.3 The law and the certificate (`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`, `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-125`)

```lean
def NativeGSTSingleFoldOrbitLaw (V) (H) : Prop :=
  ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
```
`RealizedCorrespondenceKrylovCertificate` = genuine realized correspondence `word : RealizedCorrespondenceWord V H p` (List of ℚ-weighted `RealizedFiniteClosedCorrespondence`s) + `word_hodge` (Hodge preservation) + `seedCycle : codimensionCycles V.X p` + `seed_hodge`; `IsKrylovCyclic` := `span ℚ (range hodgeOrbit) = ⊤`. Its `exists_cycle` converts cyclicity into actual native cycle representatives.

`RealizedFiniteClosedCorrespondence V H p` (`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76`): `geometry : FiniteClosedCorrespondence V` + `cohomologyOperator` + `realizes_on_points` — what the **supply** supplies; `HodgeCompatible` (:120-124) and `hodgeOperator` (:128-140) act on `ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)`.

`GeometricCycleClassSpine V H` (`GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92`): the independent-justification interface — `algebraic_is_hodge`, `pushforward_naturality`, `principalCutPair(_native)`, `principalCut_hodge`; **standard classical laws, no algebraicity-surjectivity**. Green adapter: `graphRealized G f` (:162-173) turns every `ComplexSchemeEndomorphism V` into a realized letter, given a spine.

### 1.4 The BBHS assembler (`GSTHypothesisBBHSAssembler.lean:116-127`) — Wave 3, D5

```lean
theorem GSTHypothesis_of_bigradedBetti_and_letter_supply
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (hbbh : ∀ V, BigradedBettiHodgeStatement V (data V))
    (hsupply : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      ∃ (d : ℕ) (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V (data V) p))
        (ι : Type) (R : ι → RealizedFiniteClosedCorrespondence V (data V) p)
        (hR : ∀ i, (R i).HodgeCompatible),
      Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤) :
    GSTHodgeProofSpine.GSTHypothesis data
```
Dead-branch lemma `exists_cyclic_certificate_of_subsingleton_fiber` (:89-98) restated locally (the landing module is outside the active cone). Engine at live charts: `weight_of_full_realized_span` (`GSTHodgeOrbitFrontier.lean:452-488`).

### 1.5 Free territory (Wave 4, discharged)

* `GSTEmptyChartLaw.native_GST_single_fold_orbit_law_of_empty_chart` (:218-225): empty complex-point set ⇒ the whole world law, every weight, every datum. Unconditional.
* `GSTWeightZeroUniversalDischarge` (:60-121): `emptyWordSeedCertificate`, `fundamentalCycle_hodge_zero` (seed Hodge membership FREE at weight 0 via `rationalHodgeSubspace_eq_top_of_degree_zero`), `weight_zero_cyclic_of_fundamental_generator` (monogenic weight-0 gate). Explicit NOT-CLAIMED: the π₀ ≥ 2 multi-component case (needs per-component projector letters — the next supply-frontier increment).
* `GSTUniversalClosure` §5 mirrors (root-only module — see quarantine below): `exists_cyclic_certificate_of_monogenic_chart`, `native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights`, per-family forms.
* Green H⁰ machine: `GSTComponentCohomologyZero.componentCohomologyZeroEquiv` (:492-494): `RationalSingularCohomology A 0 ≃ₗ[ℚ] (ZerothHomotopy ↥A.space → ℚ)` — unconditional, any analytification (H⁰ = functions on path components).

### 1.6 The capacity⇒sources battery (the "existing battery")

* `GSTNativeWorldtraceSourceReturn`: `decode`, `mem_of_native_worldtrace_windows`, `actual_source_of_native_worldtrace_windows` — the 3-power window arithmetic return (active cone).
* `GSTCardinalTernaryCapacity`: `recurrentLabels` (:135-139), `units_of_recurrent_capacity` — cardinal ternary label capacity.
* `GSTPersistentHilbertReturn`: `successorFold` (:20-23), `strictNativeFrame` (:234).
* `GSTHilbertFamilyReturn`: `NegligibleWorlds S` (:259-263) + `countableWorlds`/`meagreWorlds`.
* `GSTCardinalTernaryGeometryReturn` (section MixedWorld):
  * `originalX_sources_of_cardinal_capacity` (:31-54): basis + worlds + return law + `3^n < |recurrentLabels|` ⇒ every fiber class is an actual cycle class.
  * `originalX_cyclic_of_cardinal_capacity` (:74-97): same + `successorFold`-span ⇒ a **cyclic certificate** at that chart. ← the engine my skeleton consumes.
  * `GSTHypothesis_of_prime_recurrent_capacity` (:393-420): the whole family law from the per-chart dead-or-capacity disjunction (prime-radix variant).

### 1.7 The verdict and its quarantine (`GSTUniversalClosure.lean`, root-only)

* `not_forall_data_GSTHypothesis : ¬ ∀ data : HodgeDataFamily, GSTHypothesis data` (:118-121) — witness: the DEGENERATE family (discrete analytification + `stashBigrading` + zero cycle-class map) killed at `twelvePointWorld` weight 0. **Quarantine status:** the refutation targets `∀ data`; the canonical G0 family is NOT the degenerate family, so the verdict does not obstruct G2-for-G0 — it *demands* it. The module imports `GSTDegenerateFamilyRefutation` (twelve-point cone) ⇒ root-only, NEVER a lane entry; my new modules therefore DO NOT import it and mirror the needed free-territory bodies locally (the established assembler precedent).
* `universal_GSTHypothesis_iff` / `universal_GSTHypothesis_iff_hodge_conjecture` (:207-232): supply + BBHS ⇔ law ⇔ elementwise Hodge conjecture. `exists_cycle_of_letter_supply_and_seed` (:246-267): the orbit trap — supply+seed IS the Hodge statement; both faces are the one HC-grade frontier.

### 1.8 What the branch already has for genuine worlds (the adapters inventory)

* Honest analytifications, CONSTRUCTED, fixed model worlds only: `quadricAnalytificationUnconditional` (`GSTQuadricPointsGateDischarge.lean:1237`), `finiteLineAnalytification` (`:414`), `finitePointAnalytification` (`:497`), `twelvePointAnalytification` (`:449`) — all via explicit per-world points gates (`ComplexPoint V ≃ <honest space>`).
* Per-world Hodge data assemblies from SUPPLIED seeds: `quadricHodgeData` (`GSTQuadricHodgeData.lean:865-887`), `finiteLineHodgeData` (:206), `finitePointHodgeData` (:406), `twelvePointHodgeData` (:391) — world-specific, parameterized by seed functionals/cycles; **no total honest family exists** (CLOSURE.md:47).
* This confirms the campaign verdict: G0's three inputs (analytification, bigrading, cycle-class) have no construction for arbitrary `V` — they are the named sorry gaps of my skeleton.

---

## PART 2 — THE SKELETON MAP (the assembly plan)

Legend: **GREEN-EXISTS** = module + declaration, kernel-checked/campaign-green, consumed verbatim. **SORRY-GAP** = named missing mathematical input, marked `sorry` in the draft (CI rejects sorry-tainted pushes by design).

### Layer 0 — genuine V → the canonical G0 family (`GSTCanonicalGenuineFamily.lean`)

```
V : SmoothProjectiveComplexScheme
├── [GREEN-EXISTS] GSTProjectiveOverC.SmoothProjectiveComplexScheme (X, structureMap, Smooth, ProjectiveOverC)
│
├── (1) analytification
│   ├── [GREEN-EXISTS] Stage2F.AnalytificationData (the interface: space + pointsEquiv)
│   └── [SORRY-GAP G0-A] canonicalAnalytification V : AnalytificationData V
│         MISSING: AnalytificationOfSmoothProjectiveComplexScheme — Serre/GAGA
│         analytification of an ARBITRARY smooth projective complex scheme
│         (generalize the per-world points-gate discipline — e.g.
│         GSTQuadricAnalytification.QuadricPointsGate — from the model worlds
│         to arbitrary V; classical topology via the projective embedding).
│
├── (2) Hodge bigrading
│   ├── [GREEN-EXISTS] Stage2G.HodgeBigrading (structure) + rationalHodgeSubspace (derived)
│   └── [SORRY-GAP G0-B] canonicalHodgeBigrading V p : HodgeBigrading (H^{2p}) (2p)
│         MISSING: HodgeDecompositionOfSmoothProjectiveComplexScheme —
│         singular↔de Rham comparison (GAGA + de Rham), hypercohomology of the
│         holomorphic de Rham complex, E₁-degeneration for smooth projective;
│         ppComponent p must BE the true H^{p,p}.
│
├── (3) cycle-class map
│   ├── [GREEN-EXISTS] Stage2D.codimensionCycles (the genuine cycle space)
│   └── [SORRY-GAP G0-C] canonicalCycleClass V p : codimensionCycles V.X p →ₗ[ℚ] H^{2p}
│         MISSING: FundamentalClassOfCodimensionPCycle — fundamental class of an
│         integral codim-p subvariety (smooth case: orientation class of W^an;
│         general: Chow's lemma + Gysin pushforward, or c₁(𝒪(W)) + splitting
│         formula), ℚ-linearly extended. NOT assumed surjective (that is HC).
│         Zero map is refuted as a candidate by the quarantined refutation.
│
├── [GREEN-EXISTS-ASSEMBLY] canonicalGenuineHodgeData V : HodgeBigradedBettiData V
│         (⟨canonicalAnalytification, canonicalHodgeBigrading, canonicalCycleClass⟩)
├── [GREEN-EXISTS-ASSEMBLY] canonicalGenuineFamily : GSTHodgeProofSpine.HodgeDataFamily
│
├── (4) independent justification (the "justified" of G0)
│   ├── [GREEN-EXISTS] GeometricCycleClassSpine (interface, laws stated)
│   └── [SORRY-GAP G0-D] canonicalSpine V : GeometricCycleClassSpine V (canonicalGenuineHodgeData V)
│         MISSING (one per artery):
│         · AlgebraicCyclesHaveHodgeTypePP  → algebraic_is_hodge (seed-side enabler)
│         · CycleClassPushforwardNaturality → pushforward_naturality (Gysin square)
│         · GradedLefschetzRealization      → principalCutPair(_native)
│         · LefschetzPreservesHodgeSectors  → principalCut_hodge
│
└── GREEN corollaries (modulo G0-D): canonical_algebraic_is_hodge,
    canonical_pointClass_is_hodge, canonicalGraphLetter (the letter adapter:
    every ComplexSchemeEndomorphism V → RealizedFiniteClosedCorrespondence,
    via graphRealized; Hodge-compatibility NOT claimed — that is S-2).
```

### Layer 1 — the G2 assembly (`GSTUniversalGenuineClosure.lean`)

```
GSTHypothesis canonicalGenuineFamily  (= ∀ V, NativeGSTSingleFoldOrbitLaw V (canonicalGenuineFamily V))
└── per chart (V, p):  canonical_chart_status V p  [GREEN case analysis over C-1, C-2]
    │
    ├─ DEAD chart (Subsingleton (ClassicalHodgeFiber V FV p))
    │   └── [GREEN-EXISTS] GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber
    │         (the dead branch of GSTTriangularAt.native; zeroWordCertificate seed)
    │
    ├─ MONOGENIC chart (∃ genuine cycle Z whose class generates the fiber)
    │   └── [GREEN-EXISTS mirrors] emptyWordSeedCertificate /
    │         emptyWordSeedCertificate_hodgeOrbit_zero / isKrylovCyclic_of_monogenic /
    │         exists_cyclic_certificate_of_monogenic_chart  — verbatim bodies of
    │         GSTUniversalClosure §5 (root-only, quarantined cone), restated locally.
    │       · weight-0 special case [GREEN-EXISTS]:
    │         GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (seed membership FREE)
    │         + weight_zero_cyclic_of_fundamental_generator, fed by
    │         [SORRY-GAP C-0] canonical_weight_zero_generator (hconn, hne)
    │             MISSING: FundamentalClassAugmentationOnComponents (cl₀ of the
    │             fundamental component cycle = constant-1 under the GREEN H⁰
    │             machine componentCohomologyZeroEquiv) + GAGA connectedness
    │             (one-component ⇒ path-connected analytification).
    │         ⇒ canonical_weight_zero_free [GREEN modulo C-0]
    │
    ├─ LIVE CAPACITY chart (LiveCapacityChart V FV p)
    │   ├── [GREEN-EXISTS engine] GSTCardinalTernaryGeometryReturn.originalX_cyclic_of_cardinal_capacity
    │   │     (capacity ⇒ sources ⇒ strictNativeFrame ⇒ cyclic certificate)
    │   └── the configuration itself, decomposed:
    │       [SORRY-GAP C-1] canonical_fiber_finiteness — every fiber dead or finite basis
    │             MISSING: FiniteBettiNumbersOfSmoothProjectiveCarrier (GAGA + finite
    │             cell decomposition / algebraic de Rham finiteness). No Module.Finite
    │             instance for RationalSingularCohomology exists anywhere in the corpus.
    │       [SORRY-GAP C-2] canonical_live_chart_discharge — live ⇒ monogenic ∨ capacity, with
    │             (i)  MISSING return law: worlds S, NegligibleWorlds J, U with
    │                  non-negligible return ⇒ algebraicity [HC-grade arithmetic input]
    │             (ii) MISSING capacity count: 3^n < |recurrentLabels J.negligible b U|
    │                  [the unit-digit witness population — the live rank ≥ 2 SOURCE BIRTH]
    │             (iii) MISSING successorFold-span: successorFold n b b.coord ∈ span of the
    │                  Hodge-compatible realized letters' operators [the OPERATOR SUPPLY;
    │                  intended letters: canonicalGraphLetter (green adapter, needs G0-D)]
    │
    └─ EMPTY chart (boundary record, cannot fire for projective V)
        └── [GREEN-EXISTS] GSTEmptyChartLaw.native_GST_single_fold_orbit_law_of_empty_chart

universal_GSTHypothesis : GSTHodgeProofSpine.GSTHypothesis canonicalGenuineFamily
   [GREEN assembly; sorries live only in the named frontier lemmas]
```

### Layer 2 — the mandated landing (modus ponens, no new definitions)

```
[GREEN-EXISTS] universal_Stage2G :=
    GSTHodgeProofSpine.stage2G_of_GST canonicalGenuineFamily universal_GSTHypothesis
    : ∀ V, BigradedBettiHodgeStatement V (canonicalGenuineFamily V)
[GREEN-EXISTS] universal_hodgeConclusion :=
    GSTHodgeProofSpine.closeFamily canonicalGenuineFamily universal_GSTHypothesis
    : GSTHodgeProofSpine.HodgeConclusion canonicalGenuineFamily
      (∀ V, EveryHodgeClassIsRationalAlgebraic ∧ EveryHodgeClassIsFiniteRationalCombination)
```

### Alternative route recorded — supply + seed ⇒ assembler (the honest equivalence)

```
[GREEN-EXISTS] GSTHypothesisBBHSAssembler.GSTHypothesis_of_bigradedBetti_and_letter_supply
   ├── [SORRY-GAP S-1] canonical_bigradedBettiHodge — the SEED side: BBHS for the
   │       canonical family = the rational Hodge conjecture in its exact Stage-2G
   │       normal form (everyHodgeClassIsRationalAlgebraic_iff_stage2G). HC-grade.
   └── [SORRY-GAP S-2] canonical_realizedLetterSupply — the SUPPLY side:
           dead-classification (C-1 again) + finite fiber basis + Hodge-compatible
           realized letters spanning End ℚ (fiber). Letters: canonicalGraphLetter;
           Hodge compatibility (G0-B dependent) + spanning = the live rank ≥ 2 frontier.
universal_GSTHypothesis_via_assembler [GREEN application of the assembler]
```
Orbit-trap bookkeeping: S-1 (seed) and C-2(i) (return law) are the two faces of the SAME
HC-grade content (per `exists_cycle_of_letter_supply_and_seed`); C-2(ii)/(iii) and S-2
are the source-population/operator-supply frontier — the campaign's live rank ≥ 2 core.
The capacity route (Layer 1) and the assembler route are BOTH recorded; they share the
frontier, and either one closes the universal theorem once its gaps are discharged.

---

## PART 3 — SORRY LEDGER (9 proof-term sorries, each named)

| ID | Declaration (file) | Missing mathematical input | Grade |
|---|---|---|---|
| G0-A | `canonicalAnalytification` (Family) | `AnalytificationOfSmoothProjectiveComplexScheme` — GAGA analytification for arbitrary V (generalize the per-world points gates) | classical, unimplemented |
| G0-B | `canonicalHodgeBigrading` (Family) | `HodgeDecompositionOfSmoothProjectiveComplexScheme` — Hodge decomposition (de Rham comparison + E₁-degeneration) | classical, unimplemented |
| G0-C | `canonicalCycleClass` (Family) | `FundamentalClassOfCodimensionPCycle` — fundamental classes, ℚ-linear | classical, unimplemented |
| G0-D | `canonicalSpine` (Family) | `AlgebraicCyclesHaveHodgeTypePP`, `CycleClassPushforwardNaturality`, `GradedLefschetzRealization`, `LefschetzPreservesHodgeSectors` | classical, unimplemented |
| C-0 | `canonical_weight_zero_generator` (Closure) | `FundamentalClassAugmentationOnComponents` + GAGA connectedness (H⁰ machine + weight-0 ⊤ already GREEN) | classical, unimplemented |
| C-1 | `canonical_fiber_finiteness` (Closure) | `FiniteBettiNumbersOfSmoothProjectiveCarrier` | classical, unimplemented |
| C-2 | `canonical_live_chart_discharge` (Closure) | (i) worldtrace return law [HC-grade]; (ii) `3^n < \|recurrentLabels\|` unit-digit witness population [source birth]; (iii) successorFold operator span [supply] | **the HC-grade core** |
| S-1 | `canonical_bigradedBettiHodge` (Closure) | BBHS for the canonical family = the rational Hodge conjecture (seed side) | **HC-grade** |
| S-2 | `canonical_realizedLetterSupply` (Closure) | Hodge-compatible realized letters spanning `End ℚ` of every live fiber (supply side) | **HC-grade** |

Honest assessment: G0-A/B/C/D, C-0, C-1 are *classical mathematics not yet formalized in the corpus* (GAGA, Hodge theory, fundamental classes, Betti finiteness) — heavy but not open problems. C-2(i), S-1 (and the shared frontier C-2(ii)/(iii), S-2) are the Hodge-conjecture-grade content; the skeleton isolates them by name so the campaign can see exactly what remains beyond classical implementation work.

## PART 4 — CI / push protocol notes

* Registration (after ALL sorries eliminated): append `"GSTCanonicalGenuineFamily"` and `"GSTUniversalGenuineClosure"` to the `GSTHodgeProofSpineLib` roots (lakefile.toml:2137-2140); regenerate the inventory (`scripts/gst-proof/import-map.py`); never lane entries.
* Import cones: Family = Mathlib + spine cone + closed-correspondence algebra (clean). Closure additionally imports the Wave-4 root modules (`GSTEmptyChartLaw`, `GSTWeightZeroUniversalDischarge` — already spine roots) and the capacity lane `GSTCardinalTernaryGeometryReturn` (GSTHodgeOrbitFrontierLib root, diagnostic cone). If the push gate forbids the diagnostic cone under a spine root, restate `originalX_cyclic_of_cardinal_capacity` locally (the assembler's `exists_cyclic_certificate_of_subsingleton_fiber` precedent).
* Neither module imports `GSTUniversalClosure` or `GSTDegenerateFamilyRefutation` (quarantine preserved; needed bodies mirrored locally with attribution).
* Draft honesty: `#print axioms` will show `sorryAx` on the sorry-tainted declarations — expected; CI grep (`error:|sorryAx|declaration uses 'sorry'`) rejects this draft BY DESIGN. Never push sorry-tainted.

## PART 5 — State at hand-off

* Worktree `/home/z/hc-lean`: detached at `0135c834`, untracked: exactly the two draft files. Nothing committed (deliberate — the push agent owns the certified push).
* Main clone `/home/z/hc-repo`: clean, branch `integration/gst-hodge-proof-spine`, HEAD `0135c834`, untouched.
* No local Lean/lake run; no push to any remote; `GSTDegenerateFamilyRefutation.lean` untouched.
* Next actions for the campaign: (Wave D) eliminate the classical gaps G0-A..D + C-0 + C-1 in dependency order (G0-A first — everything sits on the honest analytification); the capacity/assembler frontier (C-2, S-1, S-2) is the HC-grade remainder and should be attacked per-chart, starting with the source-birth witnesses (unit-digit labels) at the smallest live ranks.
