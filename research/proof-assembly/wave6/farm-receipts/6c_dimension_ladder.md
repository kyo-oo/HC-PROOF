# WAVE 6 / LANE 6-c RECEIPT — `GSTDimensionLadder.lean`

Author: lane 6-c subagent. Repo read at `/home/z/my-project/hc-repo`,
branch `integration/gst-hodge-proof-spine`, HEAD `06bc960`
(Lean 4.33.0-rc2 + Mathlib v4.33.0-rc2). Module staged at
`campaign/wave6/lane-6c/GSTDimensionLadder.lean` (not pushed, not registered,
no repo file edited). The task's own wording of the target is the wave-5
record item: "The dimension ladder (certs at p ≤ d + dead above d ⇒ full law)"
(`research/proof-assembly/wave5/FARM_ROUND.md:103`).

---

## (i) Survey findings (with file:line receipts)

### The exact statement being reduced

* `NativeGSTSingleFoldOrbitLaw (V) (H) : Prop := ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`
  — `GSTHodgeSingleHypothesisOrbitCore.lean:29-34` (namespace
  `GSTHodgeSingleHypothesisConditional`).
* `RealizedCorrespondenceKrylovCertificate` (fields `word`, `word_hodge`,
  `seedCycle : codimensionCycles V.X p`, `seed_hodge`) and
  `IsKrylovCyclic := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤`
  — `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-63, 123-125`.
* Family spelling: `HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V`,
  `GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)`
  — `GSTHodgeProofSpine.lean:13-16` (read in full, 40 lines; `closeAt` at :22-26).

### What makes a chart DEAD in this corpus

Death = **subsingletonity of the rational (p,p) fiber**. The consuming engine:

* `GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber
  (hsub : Subsingleton (ClassicalHodgeFiber V H p)) : ∃ C, C.IsKrylovCyclic`
  — `GSTHypothesisBBHSAssembler.lean:89-98`. Body: `letI := hsub; ⟨zeroWordCertificate, top_unique; rw [Subsingleton.elim x 0]⟩`.
  It is the kernel-checked restatement of the dead branch of
  `GSTTriangularAt.native` (`GSTHodgeTriangularDischarge.lean:81-91`), restated
  because `GSTNativeSingleFoldOrbitLawLanding` sits OUTSIDE the active cone.

Corpus-supported SOURCES of fiber death (all converted inside the new module):

1. **Empty chart.** `IsEmpty (ComplexPoint V)` ⇒ subsingleton degree-`2p`
   cohomology for every `p` ⇒ subsingleton fiber ⇒ the full free law:
   `GSTEmptyChartLaw.lean:151-180` (§0–§3 chain: no points → no singular
   simplices → zero chains → subsingleton cochains → subsingular cohomology),
   `:199-207` (§4: fiber death), `:218-223` (the empty-chart free law).
2. **Subsingleton degree-2p rational singular cohomology** ⇒ subsingleton fiber
   (a submodule of a subsingleton module is subsingleton — the §4 pattern,
   `GSTEmptyChartLaw.lean:199-207`). This is the ONLY ambient-triviality →
   fiber-death conversion available anywhere in the corpus.
3. **Fiber = ⊥** (bigrading-level death): `subsingleton_hodgeFiber_of_eq_bot`
   pattern lives in banned-cone modules
   (`GSTNativeSingleFoldOrbitLawLanding.lean`, `GSTFiniteLineHonestHodgeData.lean`,
   `GSTQuadricHodgeData.lean`) — hence restated locally (3-line `mem_bot` body)
   with attribution.

**Negative finding (important).** A CYCLE-side triviality is NOT death: the
fiber is definitionally `rationalHodgeSubspace (H.hodgeBigrading p)`, a
submodule of `RationalSingularCohomology H.analytification (2*p)`
(`GSTClassicalHodgeFiberedCosmology.lean:44-48`;
`GSTGeometricRealizationStage2G.lean:103-118`), with no definitional dependence
on `codimensionCycles V.X p` or on the coheight-p strata. `grep` over the whole
repo found no lemma of the shape `Subsingleton (codimensionCycles …) →
Subsingleton (ClassicalHodgeFiber …)` or `IsEmpty (CodimensionPoint …) → …fiber…`
— and such a lemma would be mathematically false as a theorem. So death-above-`d`
is carried as an explicit HYPOTHESIS, and the module proves only genuine glue.

### Does genuine dimension machinery exist?

Partially — the ORDER/COHEIGHT half yes, the COHOMOLOGY half no:

* `CodimensionPoint X p := {x : X // Order.coheight x = p}` —
  `GSTNativeCodimensionCyclePresentation.lean:33-34`.
* `codimensionCycles X p` = cycles with `Z.support ⊆ {x | Order.coheight x = p}`,
  membership `Iff.rfl` — `GSTGeometricRealizationStage2D.lean:42-66`.
* Stalk Krull dimension = coheight (Mathlib `AlgebraicGeometry.ringKrullDim_stalk_eq_coheight`):
  `GSTClassicalHodgeSchemeCodimensionStalk.lean:31-34`; also
  `GSTGeneralSpaceSchemeStalkFamily.lean:48`. Several active modules build on it
  (`mem_codimensionStratum_iff_stalk`, `codimensionPointOfStalkDimension`, :47-69).
* `Order.coheight` is **ℕ∞-valued** with the standard cast API: pinned snapshot
  `research/pin/mathlib-51e6992/Order_KrullDimension.lean:100`
  (`coheight (a) : ℕ∞ := height (α := αᵒᵈ) a`); corpus cast usage
  `GSTFiniteLinePointAlgebra.lean:1215`
  (`Order.coheight … ≤ ((1 : ℕ) : ℕ∞)`) and
  `GSTClassicalHodgeSeparatorRelativeCoheightOne.lean:143-146`
  (`ENat.coe_le_coe.mp`, `ENat.ne_top_iff_exists`). The pinned `Order_KrullDimension.lean`
  (read) exposes the full `coheight_le_iff` / `coheight_le` / LTSeries API;
  pinned `Topology_KrullDimension.lean:39` defines `topologicalKrullDim` with only
  three mapping lemmas (subspace/inducing/homeomorph) — nothing connecting it to
  scheme points or to singular cohomology.
* **No scheme-level coheight bound.** Nothing in the corpus proves
  `∀ x : V.X, Order.coheight x ≤ d` for a smooth projective complex carrier;
  the ringKrullDim quotient lemmas that do exist
  (`GSTClassicalHodgeLocalRegularCutDimension.lean:27-54`) are
  research/archive and local-algebra (`ringKrullDim (R ⧸ span {f}) + 1 = ringKrullDim R`),
  not a global bound. ⇒ the bound is stated as a HYPOTHESIS (`hbd`).
* **No cohomological vanishing.** `RationalSingularCohomology A n` is the actual
  homology of the `linearYonedaObj` dual of Mathlib's singular chain complex of
  the supplied analytification (`GSTGeometricRealizationStage2F.lean:71-99`);
  the corpus proves subsingletonity ONLY in the empty-space case
  (`GSTEmptyChartLaw.lean:151-180`). No degree-bound/vanishing theorem for
  singular cohomology exists (task's expectation confirmed). ⇒ the vanishing is
  a HYPOTHESIS (`hvanish`), labeled as the classical dimension vanishing.

### Precedent / cone findings

* A ladder with the same mathematical shape already exists OUTSIDE the active
  cone: `GSTHigherDimensionalStressTest.native_gst_single_fold_orbit_law_of_dimension_ladder`
  (`GSTHigherDimensionalStressTest.lean:151-165`). It imports
  `GSTNativeSingleFoldOrbitLawLanding` (:9), which imports the hard-banned
  `GSTHypothesisSpanningCompilerFace` (`GSTNativeSingleFoldOrbitLawLanding.lean:5`;
  suffix in `LEGACY_SUFFIXES`, `scripts/gst-proof/import-map.py:66-67`). It
  CANNOT be imported; the new module is the active-cone spelling, with the dead
  branch cited to the assembler's kernel-checked restatement instead.
* All planned imports are registered in `lakefile.toml` roots and atlas-active
  (or wave-3/4 green): GSTHodgeProofSpine (the ACTIVE "implication" lane),
  GSTHypothesisBBHSAssembler, GSTClassicalHodgeRealizedCorrespondenceKrylovFinale,
  GSTClassicalHodgeFiberedCosmology, GSTGeometricRealizationStage2D/2F/2G,
  GSTNativeCodimensionCyclePresentation, GSTClassicalHodgeSchemeCodimensionStalk
  (not imported, only surveyed), GSTEmptyChartLaw.
  No banned module (GSTUniversalClosure, GSTDegenerateFamilyRefutation,
  GSTTwelvePoint*, GSTHypothesisSpanning*, legacy) is imported, and none occurs
  in the transitive closure (spine + assembler + empty-chart-law cones are all
  self-declared and map-checked green).

---

## (ii) Exact theorem signatures (as written)

Namespace `GSTDimensionLadder`; all other names via the opens listed in (iii).

§1 Ladder:
```
theorem native_fold_orbit_law_of_bounded
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (d : Nat)
    (hbelow : ∀ p : Nat, p ≤ d → ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic)
    (habove : ∀ p : Nat, d < p → Subsingleton (ClassicalHodgeFiber V H p)) :
    NativeGSTSingleFoldOrbitLaw V H

theorem native_fold_orbit_law_iff_bounded
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (d : Nat)
    (habove : ∀ p : Nat, d < p → Subsingleton (ClassicalHodgeFiber V H p)) :
    NativeGSTSingleFoldOrbitLaw V H ↔
      ∀ p : Nat, p ≤ d → ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
```
(the task's target signature for (a) is matched verbatim; (b) is the death-gated iff
with the finite d+1-weight slice on the right).

§2 Death bridges:
```
theorem classicalHodgeFiber_subsingleton_of_eq_bot
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (hbot : ClassicalHodgeFiber V H p = ⊥) : Subsingleton (ClassicalHodgeFiber V H p)

theorem classicalHodgeFiber_subsingleton_of_cohomology_subsingleton
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (hco : Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    Subsingleton (ClassicalHodgeFiber V H p)

theorem habove_of_cohomology_vanishing
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (d : Nat)
    (hvanish : ∀ p : Nat, d < p → Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    ∀ p : Nat, d < p → Subsingleton (ClassicalHodgeFiber V H p)

theorem native_fold_orbit_law_of_bounded_cohomology_vanishing
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (d : Nat)
    (hbelow : ∀ p : Nat, p ≤ d → ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic)
    (hvanish : ∀ p : Nat, d < p → Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    NativeGSTSingleFoldOrbitLaw V H

theorem native_fold_orbit_law_of_bounded_or_empty_chart
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (d : Nat)
    (hbelow : ∀ p : Nat, p ≤ d → ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic)
    (habove : ∀ p : Nat, d < p → IsEmpty (ComplexPoint V) ∨ Subsingleton (ClassicalHodgeFiber V H p)) :
    NativeGSTSingleFoldOrbitLaw V H
```

§3 Chart-level dimension machinery (order half; cohomology half stays classical):
```
theorem isEmpty_codimensionPoint_of_coheight_le
    {X : Scheme} (d : Nat) (hbd : ∀ x : X, Order.coheight x ≤ (d : ℕ∞)) :
    ∀ p : Nat, d < p → IsEmpty (CodimensionPoint X p)

theorem subsingleton_codimensionCycles_of_isEmpty
    {X : Scheme} (p : Nat) (hempty : IsEmpty (CodimensionPoint X p)) :
    Subsingleton (codimensionCycles X p)

theorem subsingleton_codimensionCycles_of_coheight_le
    (X : Scheme) (d : Nat) (hbd : ∀ x : X, Order.coheight x ≤ (d : ℕ∞)) :
    ∀ p : Nat, d < p → Subsingleton (codimensionCycles X p)
```

§4 Family level (spine spelling):
```
theorem GSTHypothesis_of_bounded_family
    (data : GSTHodgeProofSpine.HodgeDataFamily) (dbound : SmoothProjectiveComplexScheme → Nat)
    (hbelow : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), p ≤ dbound V →
      ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) p, C.IsKrylovCyclic)
    (habove : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), dbound V < p →
      Subsingleton (ClassicalHodgeFiber V (data V) p)) :
    GSTHodgeProofSpine.GSTHypothesis data

theorem GSTHypothesis_iff_bounded_family
    (data : GSTHodgeProofSpine.HodgeDataFamily) (dbound : SmoothProjectiveComplexScheme → Nat)
    (habove : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), dbound V < p →
      Subsingleton (ClassicalHodgeFiber V (data V) p)) :
    GSTHodgeProofSpine.GSTHypothesis data ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), p ≤ dbound V →
        ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) p, C.IsKrylovCyclic
```

§5 Consumption:
```
theorem hodge_pattern_closure_of_bounded
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (d : Nat)
    (hbelow : ∀ p : Nat, p ≤ d → ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic)
    (habove : ∀ p : Nat, d < p → Subsingleton (ClassicalHodgeFiber V H p)) :
    EveryHodgeClassIsRationalAlgebraic H ∧ EveryHodgeClassIsFiniteRationalCombination H
```

Honesty ledger (also in the module docstring): `habove` (fiber death above d),
`hvanish` (the classical cohomological dimension vanishing), and `hbd` (the
classical Krull/coheight bound for the carrier) are HYPOTHESES in exactly the
statements that consume them; nothing classical is silently discharged; the
cycle-chart triviality is proved as chart-level bookkeeping and is explicitly
documented NOT to imply fiber death.

---

## (iii) Imports

```
import Mathlib
import GSTHodgeProofSpine
import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
import GSTClassicalHodgeFiberedCosmology
import GSTGeometricRealizationStage2D
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTNativeCodimensionCyclePresentation
import GSTHypothesisBBHSAssembler
import GSTEmptyChartLaw
```
All are repo-root, `lakefile.toml`-registered modules; every one was verified
registered and (where listed) atlas-active; wave-3/4 modules
(GSTHypothesisBBHSAssembler, GSTEmptyChartLaw) are self-declared green with
green cones. No quarantined/banned module occurs, and the earlier stress-test
ladder is deliberately NOT imported (its cone reaches
`GSTHypothesisSpanningCompilerFace`).

Opens used: `AlgebraicGeometry`, `GSTProjectiveOverC`,
`GSTGeometricRealizationStage2D/2F/2G`, `GSTClassicalHodgeFiberedCosmology`,
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale`,
`GSTClassicalHodgeExactClayStatement`, `GSTHodgeSingleHypothesisConditional`,
`GSTHypothesisBBHSAssembler`, `GSTNativeCodimensionCyclePresentation`,
`GSTHodgeProofSpine`, `GSTEmptyChartLaw`.

---

## (iv) Residual CI risks (specific; repair points also embedded in the file footer)

1. **The ℕ∞ cast seam in `isEmpty_codimensionPoint_of_coheight_le`.**
   `rw [x.2] at hle` then `ENat.coe_le_coe.mp hle`. `ENat.coe_le_coe` is
   corpus-confirmed (`GSTClassicalHodgeSeparatorRelativeCoheightOne.lean:145`)
   and coheight's ℕ∞-valuedness is pinned + corpus-confirmed
   (`GSTFiniteLinePointAlgebra.lean:1215`); residual risk is only the exact
   elaborated form of the inserted `↑p`/`↑d` casts. Fallbacks (in order):
   `by exact_mod_cast hle` for `p ≤ d`; then
   `have hle' : (p : ℕ∞) ≤ (d : ℕ∞) := by rw [← x.2]; exact hbd x.1`;
   then the fully cast-free reshaped hypothesis
   `hbd : ∀ x : X, ∀ p : Nat, d < p → Order.coheight x ≠ p` with body
   `⟨fun x => hbd x.1 p hp x.2⟩`.
2. **`subsingleton_codimensionCycles_of_isEmpty`** is the only proof touching
   the `AlgebraicCycle` (= `Function.locallyFinsupp`) carrier. The chain
   `apply Subtype.ext; ext y; … show …` mirrors the kernel-green pattern
   `GSTClassicalHodgePointNormalForm.lean:86-107` line by line (including the
   `have hySupport : … := hne` defeq-support-membership step and the direct
   `Z.2 hySupport` application). Risks: `ext y` selecting a different extensionality
   path — fallback `Function.locallyFinsuppWithin.ext` (pinned
   `Topology_LocallyFinsupp.lean:146-147`, @[ext]); the final `show` pin
   mismatching — fallback `rw [hZy, hWy]`.
3. **`haveI := hempty; exact IsEmpty.false (⟨y, …⟩ : CodimensionPoint X p)`**
   — the `haveI`-then-`IsEmpty.false` shape is the kernel-green empty-chart
   pattern (`GSTEmptyChartLaw.lean:58-59`); the anonymous constructor is
   type-ascribed (campaign binder-pinning rule). Fallbacks: `isEmptyElim`
   after the same `haveI` (corpus: `GSTClassicalHodgeCodimensionPointTower.lean:209`),
   or restate the binder as instance-implicit
   `[hempty : IsEmpty (CodimensionPoint X p)]` (corpus style,
   `GSTClassicalHodgeCodimensionPointTower.lean:205`).
4. **`(Submodule.mem_bot (R := ℚ)).mp hmem`** — corpus-confirmed spelling
   (`GSTNativeSingleFoldOrbitLawLanding.lean:180`); fallback `simp` after the
   `rw [hbot] at hmem`.
5. **Ladder dead/live split** — `intro p; by_cases hpd : p ≤ d; … omega`;
   identical shape re-elaborated from the kernel-green stress-test body
   (`GSTHigherDimensionalStressTest.lean:160-165`); only residual risk is
   `omega` proving `d < p` from `¬p ≤ d`, which is unconditional.
6. **Inherited cone risk.** Importing `GSTEmptyChartLaw` (wave-4) means any CI
   failure of that file at HEAD propagates here. It is registered and built by
   CI regardless; the dependency adds no new proof risk to that file but couples
   build status. If undesired, delete that import and
   `native_fold_orbit_law_of_bounded_or_empty_chart` (the only consumer) — all
   other theorems stand independently.

Hard-law compliance: zero `sorry`/`admit`/`native_decide`; no `axiom`
declarations; no new axioms expected beyond
`[propext, Classical.choice, Quot.sound]` (13 `#print axioms` lines at module
end); `set_option maxHeartbeats 100000000`, `maxRecDepth 1000000` only;
no `decide` sweeps at all (NO-OOM law moot); English-only, no CJK; no existing
repo file edited.

---

## (v) Key proof structures

* **The ladder (a).** `intro p`, split `p ≤ d` (`by_cases`); live branch feeds the
  hypothesis certificate verbatim; dead branch applies
  `exists_cyclic_certificate_of_subsingleton_fiber (habove p hlt)`. Nothing else:
  the whole theorem is the dead/live case split plus `omega` for the boundary.
* **The iff (b).** Forward: the full law a fortiori restricted to the slice.
  Backward: the ladder. (`habove` is needed only backward — matching the
  mathematical fact that the slice is a weakening of the law.)
* **The death bridges (c).** `eq_bot`: membership in `⊥` is `= 0` via
  `Submodule.mem_bot`, then `Subtype.ext` of the two zeros.
  `cohomology_subsingleton`: verbatim §4 empty-chart pattern —
  `⟨fun x y => Subtype.ext (@Subsingleton.elim _ hco x.1 y.1)⟩`
  (`GSTEmptyChartLaw.lean:199-207`). `habove_of_cohomology_vanishing` is the
  pointwise composition; the vanishing-form ladder and the empty-chart
  disjunctive ladder are two compositions of the same bridges.
* **The chart-level glue (d).** `isEmpty_codimensionPoint_of_coheight_le`:
  a codimension-p point contradicts the bound after `rw [x.2]` + `ENat.coe_le_coe`
  + `absurd … (by omega)`. `subsingleton_codimensionCycles_of_isEmpty`:
  `Subtype.ext` + `ext y`; a nonzero coefficient at `y` would put `y` in the
  cycle's support, and `Z.2 hySupport : Order.coheight y = ↑p` exhibits a
  codimension-p point, contradicting `IsEmpty` — the point-normal-form argument
  (`GSTClassicalHodgePointNormalForm.lean:104-107`) with `IsEmpty.false` in
  place of the by-contra hypothesis.
* **Family forms (§4).** Pointwise assembly: `fun V => native_fold_orbit_law_of_bounded V (data V) (dbound V) …`
  against the spine's `GSTHypothesis` (transparent def), exactly the
  `closeFamily` pattern (`GSTHodgeProofSpine.lean:28-30`).
* **Consumption (§5).** `GSTHodgeProofSpine.closeAt` applied to the ladder —
  the dimension-d pattern closure inside the active cone.

Suggested commander actions (next steps out of my lane): register
`GSTDimensionLadder` as a `HCProof` lib root, add the lane to the CI workflow,
and after kernel check, downstream lanes may consume
`native_fold_orbit_law_iff_bounded` / `GSTHypothesis_iff_bounded_family` as the
finitary reduction, with `habove`/`hvanish`/`hbd` as the named classical gates
that the G0 debt (analytification, dimension theory) would eventually discharge.
