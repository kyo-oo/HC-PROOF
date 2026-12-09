# LANE 6-e RECEIPT — G0 skeleton conversion to hypothesis form (wave 6)

Task ID: 6-e. Branch surveyed: `integration/gst-hodge-proof-spine` @ HEAD `06bc960408814dd5a8c0c1d97ac070f1c71c10b1`
(read-only; nothing in the repo was modified). Drafts surveyed in full:
`/home/z/hc-lean/GSTCanonicalGenuineFamily.lean` (270 lines, 4 sorry gates),
`/home/z/hc-lean/GSTUniversalGenuineClosure.lean` (469 lines, 5 sorry gates).

Deliverables (this lane only; NOT pushed, NOT registered, NO repo files edited):

1. `campaign/wave6/lane-6e/GSTCanonicalGenuineFamily.lean` — converted family module.
2. `campaign/wave6/lane-6e/GSTUniversalGenuineClosure.lean` — converted closure module.
3. This receipt.

Both modules contain ZERO `sorry`/`admit`/`native_decide` tokens (the substrings
do not occur anywhere in either file, including prose), no `axiom` declarations,
no new definition of `GSTHypothesis` (applications only), and none of the banned
imports. `set_option maxHeartbeats 100000000` / `maxRecDepth 1000000` only.
No Lean toolchain exists in this sandbox — the modules preserve the drafts'
kernel-checked bodies verbatim wherever the drafts were green, and every new
line follows a repo-proven elaboration pattern (cited below).

---

## (i) Input-structure design decision, with the exact type-dependency analysis

**Decision: a plain `structure ClassicalG0Inputs` with FOUR fields
(G0-A `analytification`, G0-B `hodgeBigrading`, G0-C `cycleClass`, G0-D
`spine`), with the green assembly `canonicalGenuineHodgeDataOf` defined
BEFORE the structure so the `spine` field can reference the datum assembled
from the first three fields.** One record; every downstream theorem takes
`inp : ClassicalG0Inputs` explicitly.

### The type dependency chain (why this order is forced)

1. `HodgeBigrading`'s first explicit argument is the rational singular
   cohomology group, so field G0-B's type
   `∀ V p, HodgeBigrading (RationalSingularCohomology (analytification V) (2*p)) (2*p)`
   mentions field G0-A. Same for G0-C (`→ₗ[ℚ] RationalSingularCohomology (analytification V) (2*p)`).
   Inside a Lean 4 structure, later fields may reference earlier fields by
   name — proven pattern in this very repo:
   `GSTClassicalHodgeGeometricCycleClassSpine.lean:81-84`, where the field
   `principalCutPair_native` references the earlier field `(principalCutPair p).cycleOperator`.
2. Field G0-D's type is `GeometricCycleClassSpine V ⟨datum of the first three fields⟩`.
   The datum must be a PREVIOUSLY DECLARED def taking the three functions,
   because inside the structure being defined there is no name yet for "the
   assembled datum". Hence `canonicalGenuineHodgeDataOf` (§1 of the module)
   is declared first, taking the three input functions as ordinary
   parameters, and the spine field is then
   `GeometricCycleClassSpine V (canonicalGenuineHodgeDataOf analytification hodgeBigrading cycleClass V)`.
   The dependency is one-directional (fields → def → spine field); no cycle.
   This is exactly the alternative the task brief sketched ("the assembly
   defined first as a def taking the three fields, then the structure with
   all four").
3. `canonicalGenuineFamilyOf (inp) : GSTHodgeProofSpine.HodgeDataFamily :=
   fun V => canonicalGenuineHodgeDataOf inp.analytification inp.hodgeBigrading inp.cycleClass V`
   is then definitionally transparent: `canonicalGenuineFamilyOf inp V`
   delta-beta-reduces to the datum the spine field talks about, so
   `(inp.spine V).algebraic_is_hodge p Z` type-checks against goals phrased
   over `canonicalGenuineFamilyOf inp V` by `isDefEq` at default transparency
   (no `simp` needed), and the field receipts are `rfl`.

### Alternatives considered and rejected

* **Individual parameters on every theorem** (no record): rejected — the
  dependent function types (`∀ V p, HodgeBigrading (RationalSingularCohomology
  (an V) (2*p)) (2*p)`) would have to be re-pinned in every signature, every
  `rcases` would re-unfold them, and the "one instantiation closes
  everything" story of the campaign would be lost.
* **`spine` as a separate parameter OUTSIDE the structure**: rejected — it
  decouples the justification laws from the datum they justify; every
  closure-side theorem would need an extra `hspine` parameter, and nothing
  would prevent mixing spines of one datum with the family of another.
* **`class ClassicalG0Inputs`**: rejected — instance search is exactly what
  this discipline forbids; the inputs must be passed explicitly.
* **Family-first design** (define `canonicalGenuineFamilyOf` from a record
  with three fields, then a spine parameter over the family): circular — the
  spine field's type needs the assembled datum, the datum is built from the
  fields, so the def-before-structure order chosen is the minimal acyclic
  ordering.
* Note: a structure declared inside `noncomputable section` is a proven
  pattern here (`GeometricCycleClassSpine` itself is declared at
  `GSTClassicalHodgeGeometricCycleClassSpine.lean:60` inside the
  `noncomputable section` opened at :36).

The five closure-side gates are NOT folded into the record: they are
`Prop`-valued defs over `inp` (`canonical_fiber_finiteness`,
`canonical_live_chart_discharge`, `canonical_weight_zero_generator`,
`canonical_bigradedBettiHodge`, `CanonicalRealizedLetterSupply`), consumed as
explicit named parameters `hC0 hC1 hC2 hS1 hS2`. This keeps the data/proof
split clean (the record carries data; the hypotheses carry the remaining
mathematical debts) and lets each theorem list exactly the gates it consumes.

---

## (ii) The full hypothesis ledger (name → grade → where consumed)

Family module gates (fields of `ClassicalG0Inputs`):

| Gate | Hypothesis name | Grade | Where consumed |
|---|---|---|---|
| G0-A | `ClassicalG0Inputs.analytification` (missing input `AnalytificationOfSmoothProjectiveComplexScheme`, Serre GAGA) | classical-unimplemented | `canonicalGenuineHodgeDataOf`, `canonicalGenuineFamilyOf` — hence every theorem of both modules; also the connectedness premises of C-0 |
| G0-B | `ClassicalG0Inputs.hodgeBigrading` (missing input `HodgeDecompositionOfSmoothProjectiveComplexScheme`) | classical-unimplemented | every assembly of both modules |
| G0-C | `ClassicalG0Inputs.cycleClass` (missing input `FundamentalClassOfCodimensionPCycle`) | classical-unimplemented | every assembly of both modules |
| G0-D | `ClassicalG0Inputs.spine` (missing inputs `AlgebraicCyclesHaveHodgeTypePP`, `CycleClassPushforwardNaturality`, `GradedLefschetzRealization`, `LefschetzPreservesHodgeSectors`) | classical-unimplemented | `canonical_algebraic_is_hodge`, `canonical_pointClass_is_hodge`, `canonicalGraphLetter` (family §4) |

Closure module gates (Prop defs, consumed as named parameters):

| Gate | Hypothesis name | Grade | Where consumed |
|---|---|---|---|
| C-0 | `canonical_weight_zero_generator inp` (missing inputs `FundamentalClassAugmentationOnComponents` + GAGA connectedness) | classical-unimplemented | `canonical_weight_zero_free` (as `hC0`) |
| C-1 | `canonical_fiber_finiteness inp` (missing input `FiniteBettiNumbersOfSmoothProjectiveCarrier`) | classical-unimplemented | `canonical_chart_status`, `universal_GSTHypothesis_of_inputs` (as `hC1`) |
| C-2 | `canonical_live_chart_discharge inp` (missing inputs: return law (i) + capacity count (ii) + successor-fold operator supply (iii) — the live rank ≥ 2 source birth) | HC-grade | `canonical_chart_status`, `universal_GSTHypothesis_of_inputs` (as `hC2`) |
| S-1 | `canonical_bigradedBettiHodge inp` (the rational Hodge conjecture in Stage-2G normal form) | HC-grade | `universal_GSTHypothesis_via_assembler_of_inputs` (as `hS1`) |
| S-2 | `CanonicalRealizedLetterSupply inp` (realized-letter operator supply) | HC-grade | `universal_GSTHypothesis_via_assembler_of_inputs` (as `hS2`) |

Grade tally: 6 classical-unimplemented (G0-A/B/C/D, C-0, C-1), 3 HC-grade
(C-2, S-1, S-2) — total 9 gates, matching the task's list. Instantiating all
nine closes the entire conditional assembly:
`(inp, hC1, hC2) → GSTHypothesis (canonicalGenuineFamilyOf inp)` and
`(inp, hS1, hS2) → GSTHypothesis (canonicalGenuineFamilyOf inp)`, each
landed by one application of `stage2G_of_GST` / `closeFamily`.

---

## (iii) Verification that every draft-referenced name exists at HEAD 06bc960

All names the drafts use were re-verified on disk at HEAD (the drafts were
written at 0135c834). Additionally, the only `.lean` files changed since
0135c834 are `GSTMod3RegularSeed.lean` and `GSTAdelicWindowReturn.lean`
(new wave-5 frontier roots) — mechanically verified to be OUTSIDE the drafts'
import cone, so the cone is unchanged.

| Draft-referenced name | Location at 06bc960 |
|---|---|
| `GSTHodgeProofSpine.HodgeDataFamily` | GSTHodgeProofSpine.lean:13 |
| `GSTHodgeProofSpine.GSTHypothesis` | GSTHodgeProofSpine.lean:15-16 |
| `GSTHodgeProofSpine.HodgeConclusion` | GSTHodgeProofSpine.lean:18-20 |
| `GSTHodgeProofSpine.closeFamily` | GSTHodgeProofSpine.lean:28-30 |
| `GSTHodgeProofSpine.stage2G_of_GST` | GSTHodgeProofSpine.lean:32-35 |
| `AnalytificationData` (fields `space`, `pointsEquiv`) | GSTGeometricRealizationStage2F.lean:60-63 |
| `ComplexPoint` | GSTGeometricRealizationStage2F.lean:51 |
| `RationalSingularCohomology` (+ `AddCommGroup`/`Module` instances) | GSTGeometricRealizationStage2F.lean:96, 104, 110 |
| `HodgeBigrading` | GSTGeometricRealizationStage2G.lean:77-85 |
| `rationalHodgeSubspace` | GSTGeometricRealizationStage2G.lean:103-109 |
| `HodgeBigradedBettiData` (fields at :128-137) | GSTGeometricRealizationStage2G.lean:126-137 |
| `BigradedBettiHodgeStatement` | GSTGeometricRealizationStage2G.lean:152-157 |
| `codimensionCycles` | GSTGeometricRealizationStage2D.lean:42 |
| `CodimensionPoint` | GSTNativeCodimensionCyclePresentation.lean:33 |
| `codimensionPointCycle` | GSTNativeCodimensionCyclePresentation.lean:37 |
| `GeometricCycleClassSpine` (+ all 5 fields) | GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92 |
| `GeometricCycleClassSpine.pointClass_is_hodge` | GSTClassicalHodgeGeometricCycleClassSpine.lean:97-103 |
| `RealizedFiniteClosedCorrespondence` | GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76 |
| `RealizedFiniteClosedCorrespondence.HodgeCompatible` | GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:120-124 |
| `RealizedFiniteClosedCorrespondence.hodgeOperator` | GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:128-140 |
| `RealizedFiniteClosedCorrespondence.graphRealized` | GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:162-173 |
| `RealizedCorrespondenceWord` | GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:204-208 |
| `CycleClassOperatorPair.zero` | GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:213-215 |
| `realizedWordPair` | GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:256-262 |
| `RealizedCorrespondenceKrylovCertificate` (fields `word`/`word_hodge`/`seedCycle`/`seed_hodge`) | GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62 |
| `RealizedCorrespondenceKrylovCertificate.seed` / `.hodgeOrbit` / `.IsKrylovCyclic` | GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:78 / :92 / :123-125 |
| `ClassicalHodgeFiber` | GSTClassicalHodgeFiberedCosmology.lean:44 |
| `AlgebraicHodgeSubspace` | GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:164 |
| `NegligibleWorlds` | GSTHilbertFamilyReturn.lean:259 |
| `recurrentLabels` | GSTCardinalTernaryCapacity.lean:135 |
| `successorFold` | GSTPersistentHilbertReturn.lean:20-23 |
| `originalX_cyclic_of_cardinal_capacity` | GSTCardinalTernaryGeometryReturn.lean:74-97 |
| `NativeGSTSingleFoldOrbitLaw` | GSTHodgeSingleHypothesisOrbitCore.lean:29-34 |
| `exists_cyclic_certificate_of_subsingleton_fiber` | GSTHypothesisBBHSAssembler.lean:89-98 |
| `GSTHypothesis_of_bigradedBetti_and_letter_supply` | GSTHypothesisBBHSAssembler.lean:116-144 |
| `GSTEmptyChartLaw.native_GST_single_fold_orbit_law_of_empty_chart` | GSTEmptyChartLaw.lean:218-223 |
| `GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate` | GSTWeightZeroUniversalDischarge.lean:60-72 |
| `GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero` | GSTWeightZeroUniversalDischarge.lean:76-81 |
| `GSTWeightZeroUniversalDischarge.weight_zero_cyclic_of_fundamental_generator` | GSTWeightZeroUniversalDischarge.lean:116-121 |
| `codimensionZeroFundamentalCycle` | GSTClassicalHodgeCodimensionZeroFundamentalCycle.lean:92-96 |
| `rationalHodgeSubspace_eq_top_of_degree_zero` | GSTFinitePointHodgeData.lean:460 |
| `componentCohomologyZeroEquiv` | GSTComponentCohomologyZero.lean:492-494 |
| `everyHodgeClassIsRationalAlgebraic_iff_stage2G` | GSTClassicalHodgeExactClayStatement.lean:69-76 |
| `GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism` | GSTClassicalHodgeAnalytificationFunctoriality.lean:36-39 |
| `ZerothHomotopy` | Mathlib (`Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy`); repo-proven usage pattern at GSTQuadricClassScaffold.lean:88, :113 |

Import-cone computation at HEAD (reusing import-map.py's own parser):
family cone = 213 modules, closure cone = 274 modules; banned modules
(`GSTTwelvePoint*`, `GSTHypothesisComplete`, `GSTHypothesisSpanningProof`,
`GSTHypothesisSpanningCompilerFace`) in either cone: **NONE**.

---

## (iv) import-map.py finding: GSTCardinalTernaryGeometryReturn under a new spine root

`scripts/gst-proof/import-map.py` gates ONLY the lane ENTRY modules listed in
its frozen `LANES` dict, and only for lanes in `ACTIVE ∪ DIAGNOSTICS`
(:55-64, :125-134): for each such entry it errors if (a) the transitive
import closure contains a `GSTTwelvePoint*` module or one of the legacy
suffix modules, or (b) the entry is not registered exactly once in
lakefile.toml.

Findings:

1. **A new spine root is not itself gated.** `GSTCanonicalGenuineFamily` /
   `GSTUniversalGenuineClosure` are not in `LANES`; the script never checks
   their closures directly.
2. **No checked lane's closure changes.** The closure computation runs
   downward from lane entries; nothing in the repo imports the new modules,
   so every ACTIVE/DIAGNOSTICS lane's closure (and its banned-check and
   registration-count) is byte-identical before and after registration.
3. **The pulled cone is clean.** The 274-module cone of the closure module's
   imports contains no hard-banned module (computed mechanically, (iii)
   above). `GSTCardinalTernaryGeometryReturn` itself is registered exactly
   once (`GSTHodgeOrbitFrontierLib`, lakefile.toml:2170), and its own lane
   ("cardinal ternary geometry return") is in `DIAGNOSTICS`, so its closure
   already passes the script's banned-check today.
4. **VERDICT: import-map.py does NOT forbid the import.** It would not error
   at CI. Per the task instruction, the restatement therefore stays OUT of
   the module; it is prepared as receipt appendix A only.

Caveats for the commander's registration decision (policy, not mechanics):

* The inventory format classifies a module's role by reachability from the
  frozen lane entries, so both new roots will be labeled `research/archive`
  in the role column until some lane imports them (cosmetic artifact; no
  error is raised).
* The soft hygiene question — a `GSTHodgeProofSpineLib` root reaching into
  the `GSTHodgeOrbitFrontierLib` diagnostic cone — is exactly the
  "push-time registration decision, not a mathematical one" the draft flagged.
  Appendix A gives a fallback that removes the reach entirely.
* Registration mechanics: append `"GSTCanonicalGenuineFamily"` and
  `"GSTUniversalGenuineClosure"` to the `GSTHodgeProofSpineLib` roots
  (lakefile.toml:2137-2142) — CI builds libs by roots, so without this the
  modules are not built at all. Both files must land at the repo root (or
  the import `GSTCanonicalGenuineFamily` needs a matching path).

---

## (v) Exact signatures of the converted modules

### GSTCanonicalGenuineFamily (namespace `GSTCanonicalGenuineFamily`)

```lean
noncomputable def canonicalGenuineHodgeDataOf
    (analytification : ∀ (V : SmoothProjectiveComplexScheme), AnalytificationData V)
    (hodgeBigrading : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading (RationalSingularCohomology (analytification V) (2 * p)) (2 * p))
    (cycleClass : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      codimensionCycles V.X p →ₗ[ℚ]
        RationalSingularCohomology (analytification V) (2 * p))
    (V : SmoothProjectiveComplexScheme) : HodgeBigradedBettiData V

structure ClassicalG0Inputs where
  analytification : ∀ (V : SmoothProjectiveComplexScheme), AnalytificationData V
  hodgeBigrading : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    HodgeBigrading (RationalSingularCohomology (analytification V) (2 * p)) (2 * p)
  cycleClass : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology (analytification V) (2 * p)
  spine : ∀ (V : SmoothProjectiveComplexScheme),
    GeometricCycleClassSpine V
      (canonicalGenuineHodgeDataOf analytification hodgeBigrading cycleClass V)

def canonicalGenuineFamilyOf (inp : ClassicalG0Inputs) :
    GSTHodgeProofSpine.HodgeDataFamily

theorem canonicalGenuineFamilyOf_analytification (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) :
    (canonicalGenuineFamilyOf inp V).analytification = inp.analytification V   -- rfl

theorem canonicalGenuineFamilyOf_cycleClass (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (canonicalGenuineFamilyOf inp V).cycleClass p = inp.cycleClass V p        -- rfl

theorem canonical_algebraic_is_hodge (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (Z : codimensionCycles V.X p) :
    (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p)

theorem canonical_pointClass_is_hodge (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (x : CodimensionPoint V.X p) :
    (canonicalGenuineFamilyOf inp V).cycleClass p (codimensionPointCycle V.X p x) ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p)

noncomputable def canonicalGraphLetter (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme)
    (f : GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V)
    (p : Nat) :
    RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
```

### GSTUniversalGenuineClosure (namespace `GSTUniversalGenuineClosure`)

Section variables `{V} {H} {p}` as in the draft. §1 mirrors unchanged:
`emptyWordSeedCertificate`, `emptyWordSeedCertificate_hodgeOrbit_zero`,
`isKrylovCyclic_of_monogenic`,
`exists_cyclic_certificate_of_monogenic_chart` (bodies verbatim from the
draft); §2 `LiveCapacityChart V H p : Prop` unchanged. New/converted:

```lean
theorem canonical_worldLaw_of_empty_chart (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (hempty : IsEmpty (ComplexPoint V)) :
    NativeGSTSingleFoldOrbitLaw V (canonicalGenuineFamilyOf inp V)

def canonical_fiber_finiteness (inp : ClassicalG0Inputs) : Prop          -- C-1
def canonical_live_chart_discharge (inp : ClassicalG0Inputs) : Prop      -- C-2
def canonical_weight_zero_generator (inp : ClassicalG0Inputs) : Prop    -- C-0

theorem canonical_weight_zero_free (inp : ClassicalG0Inputs)
    (hC0 : canonical_weight_zero_generator inp)
    (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton (ZerothHomotopy ↥(inp.analytification V).space))
    (hne : Nonempty ↥(inp.analytification V).space) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) 0,
      C.IsKrylovCyclic

theorem canonical_chart_status (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp) (hC2 : canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ∨
    (∃ Z : codimensionCycles V.X p, …monogenic conjunct…) ∨
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p

theorem universal_GSTHypothesis_of_inputs (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp)
    (hC2 : canonical_live_chart_discharge inp) :
    GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)

theorem universal_Stage2G_of_inputs (inp : ClassicalG0Inputs)
    (h : GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V (canonicalGenuineFamilyOf inp V)

theorem universal_hodgeConclusion_of_inputs (inp : ClassicalG0Inputs)
    (h : GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)) :
    GSTHodgeProofSpine.HodgeConclusion
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)

def canonical_bigradedBettiHodge (inp : ClassicalG0Inputs) : Prop       -- S-1
def CanonicalRealizedLetterSupply (inp : ClassicalG0Inputs) : Prop      -- S-2

theorem universal_GSTHypothesis_via_assembler_of_inputs (inp : ClassicalG0Inputs)
    (hS1 : canonical_bigradedBettiHodge inp)
    (hS2 : CanonicalRealizedLetterSupply inp) :
    GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)
```

Bodies: `universal_GSTHypothesis_of_inputs` is the draft's §5 battery
verbatim (dead → `exists_cyclic_certificate_of_subsingleton_fiber`;
monogenic → §1 mirror; capacity → `originalX_cyclic_of_cardinal_capacity`);
the landings are single applications of `stage2G_of_GST` / `closeFamily`;
the assembler route is a single application of
`GSTHypothesis_of_bigradedBetti_and_letter_supply`; `canonical_chart_status`
is the draft's §4 `rcases` over `hC1`/`hC2`; `canonical_weight_zero_free` is
the draft's §3 green body over `hC0`.

---

## (vi) Residual CI risks (specific, with repairs)

The modules have NOT been compiled (no Lean toolchain in this sandbox). All
conversion steps follow repo-proven patterns; the residual risks, ranked:

1. **`rfl` receipts one layer deeper than the draft** (MEDIUM-LOW).
   `(canonicalGenuineFamilyOf inp V).analytification = inp.analytification V`
   must reduce by: delta `canonicalGenuineFamilyOf` → beta →
   structure-instance projection → projection `ClassicalG0Inputs.analytification`
   → delta nothing (field access). All default-transparency steps; the
   draft's identical-shape receipts were `rfl` one def shallower.
   Repair if it bites: `by simp only [canonicalGenuineFamilyOf]` then `rfl`,
   or `by unfold canonicalGenuineFamilyOf; rfl`.
2. **Parameter names shadowing structure field names in the
   `canonicalGenuineHodgeDataOf` `where` clause** (`analytification :=
   analytification V` etc., LOW): the RHS identifiers resolve to the local
   parameters first; no global bare `analytification`/`hodgeBigrading`/
   `cycleClass` is exported by any opened namespace. Repair: rename the
   parameters (`an`, `hb`, `cc`) — a five-line diff, no semantic change.
3. **The `spine` field referencing `canonicalGenuineHodgeDataOf` applied to
   earlier fields** (LOW): Lean 4 structure fields may reference earlier
   fields; the repo-proven instance is `principalCutPair_native` referencing
   `(principalCutPair p).cycleOperator`
   (GSTClassicalHodgeGeometricCycleClassSpine.lean:81-84). If the structure
   elaborator balks at applying a pre-defined def to the field binders, the
   repair is a `def ClassicalG0InputsSpineOf (an) (hb) (cc) := ∀ V,
   GeometricCycleClassSpine V (canonicalGenuineHodgeDataOf an hb cc V)` and
   typing the field as `ClassicalG0InputsSpineOf analytification hodgeBigrading
   cycleClass` (pure re-spacing).
4. **`rcases` over def-wrapped Prop hypotheses** (`rcases hC1 V p with …`,
   `rcases hC2 V p hbasis with …`, LOW): the application `hC1 V p` forces the
   unfold during elaboration and `rcases`/`obtain` whnf the disjunction; the
   draft consumed the def-wrapped `LiveCapacityChart` the same way. Repair if
   needed: `rw [canonical_fiber_finiteness] at hC1` style unfold first, or
   `rcases (show … ∨ … from hC1 V p) with …`.
5. **Defeq across `canonicalGenuineFamilyOf inp V` vs
   `canonicalGenuineHodgeDataOf inp.analytification inp.hodgeBigrading
   inp.cycleClass V`** in `canonical_algebraic_is_hodge`,
   `canonical_pointClass_is_hodge`, `canonicalGraphLetter` (LOW): the spine
   field's datum and the family datum are delta-beta equal; `exact` checks at
   default transparency. Repair: insert `show` with the family spelling.
6. **The §1 mirror `simp [realizedWordPair, CycleClassOperatorPair.zero]`**
   (LOW): preserved verbatim from the draft; the same lemma set is used at
   GSTNativeSingleFoldOrbitLawLanding.lean:144. If the Mathlib simp set
   shifted at the rc2 toolchain, the in-cone fallback body is the
   weight-zero discharge's own pattern (GSTWeightZeroUniversalDischarge.lean:
   65-70: `have h0 : … = 0 := rfl; simp only [h0, LinearMap.zero_apply]`).
7. **`#print axioms` output**: expected `[propext, Classical.choice,
   Quot.sound]` for every receipt (no `sorryAx` is possible — no sorry
   exists). If a receipt prints an unexpected axiom name, it would indicate
   an instance in the elaborated statements, not a module defect.
8. **Registration-dependent build**: CI compiles `lean_lib` roots only. Both
   modules must be added to `GSTHodgeProofSpineLib` roots AND land at importable
   paths, or the closure module's `import GSTCanonicalGenuineFamily` fails at
   CI. This is a repo-side registration action, deliberately NOT performed
   by this lane.
9. **Policy risk, not mechanical**: the closure module's import of
   `GSTCardinalTernaryGeometryReturn` passes import-map.py (finding (iv));
   if the commander nevertheless forbids the diagnostic reach, apply
   appendix A level 2 (a ~20-line patch, no mathematical content change —
   the engine's content moves from a green corpus theorem into the named
   hypothesis).

---

## Appendix A — fallback restatement of `originalX_cyclic_of_cardinal_capacity`

NOT applied (import-map.py does not forbid the import; finding (iv)). Two
levels, in decreasing reach:

**Level 1 (vocabulary-preserving).** Keep `LiveCapacityChart` (whose
vocabulary `NegligibleWorlds`/`recurrentLabels`/`successorFold` lives in
GSTHilbertFamilyReturn/GSTCardinalTernaryCapacity/GSTPersistentHilbertReturn)
but stop importing `GSTCardinalTernaryGeometryReturn`; replace the battery's
third leg by a named hypothesis over the same shape:

```lean
/-- Active-cone restatement placeholder for the capacity-⇒-sources engine
(`GSTCardinalTernaryGeometryReturn.originalX_cyclic_of_cardinal_capacity`,
:74-97): the engine is green in the corpus; this hypothesis re-imports its
conclusion as an explicit named gate when the engine module itself is not
importable. -/
def CanonicalCapacityEngine : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) (S : Type) (J : NegligibleWorlds S) (n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)),
    (∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} → x ∈ AlgebraicHodgeSubspace V H p) →
    3 ^ n < Nat.card (recurrentLabels J.negligible b U) →
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) →
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
```

and `universal_GSTHypothesis_of_inputs` takes
`(hcap : CanonicalCapacityEngine)` with third leg
`exact hcap V _ p S J n b U hdesc hcap' hT`. This level still imports the
capacity vocabulary modules (all `GSTHodgeOrbitFrontierLib` roots), so it
only removes `GSTCardinalTernaryGeometryReturn` and its mixed-radix cone
from the reach — partial mitigation.

**Level 2 (fully active-cone).** Fold the engine into gate C-2 itself:
replace the third disjunct of `canonical_live_chart_discharge` (and of
`canonical_chart_status`) by the direct conclusion

```lean
    ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) p,
      C.IsKrylovCyclic
```

delete `LiveCapacityChart` (§2) and the third battery leg (the leg becomes
`exact hcap`), and drop the imports `GSTCardinalTernaryGeometryReturn` plus
the opens `GSTHilbertFamilyReturn`, `GSTCardinalTernaryCapacity`,
`GSTPersistentHilbertReturn`. The module's import cone shrinks to
`GSTCanonicalGenuineFamily + GSTHypothesisBBHSAssembler + GSTEmptyChartLaw +
GSTWeightZeroUniversalDischarge` — every remaining import is spine-lib
registered or active-cone. Cost: gate C-2 absorbs the green engine's
content, so the hypothesis becomes weaker (the capacity CONFIGURATION is
no longer visible in the module); the mathematical statement of
`universal_GSTHypothesis_of_inputs` is unchanged. Recommended only if the
registration policy hard-forbids any `GSTHodgeOrbitFrontierLib` reach from a
spine root.

---

## Provenance

* Surveyed at HEAD `06bc960` on `integration/gst-hodge-proof-spine`; no repo
  file was opened for writing; no push, no registration, no lakefile change.
* Drafts' green bodies preserved verbatim: closure §1 mirrors, §2
  `LiveCapacityChart`, §4 rcases, §5 battery, landings, §6 assembler
  application; family receipts and corollary bodies are the draft's
  one-liners with the input-record substitution only.
* Docstrings: the drafts' honest MISSING-INPUT labels were kept and
  converted from SORRY-GAP form to HYPOTHESIS form with the exact grades
  (classical-unimplemented vs HC-grade), per the campaign's honesty
  pattern; the drafts' historical status-ledger citations were preserved and
  re-verified as existing at HEAD.
