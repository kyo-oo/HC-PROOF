# LANE 6-d RECEIPT — `GSTStratificationGate.lean` (Wave 6)

Author: lane 6-d. Repo (read-only): `hc-repo` @ `integration/gst-hodge-proof-spine`,
HEAD `06bc960`. Module staged at `campaign/wave6/lane-6d/GSTStratificationGate.lean`
(687 lines). Not pushed, not registered, no existing repo file edited. All repo
`file:line` references below were verified by reading HEAD.

---

## (i) Survey findings (with file:line receipts)

### i.1 The spine contract (read in full, all 40 lines)

* `GSTHodgeProofSpine.lean:13` — `abbrev HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V`.
* `:15-16` — `def GSTHypothesis (data) : Prop := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)`.
* `:18-20` — `HodgeConclusion`; `:22-26` `closeAt`; `:28-30` `closeFamily`; `:32-35` `stage2G_of_GST`.
* `NativeGSTSingleFoldOrbitLaw V H := ∀ p, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`).
* Plain `def` unfolding is kernel-checked routine: the assembler proves its goal by
  `intro V p` directly on `GSTHypothesis data` (`GSTHypothesisBBHSAssembler.lean:127-128`).

### i.2 What EXACTLY the assembler's supplied (live) branch consumes

`GSTHypothesisBBHSAssembler.GSTHypothesis_of_bigradedBetti_and_letter_supply`
(`GSTHypothesisBBHSAssembler.lean:116-127`), proof body `:127-144`:

* Dead branch `:129-132`: consumes only `Subsingleton (ClassicalHodgeFiber V (data V) p)`,
  closed by the restated dead certificate `exists_cyclic_certificate_of_subsingleton_fiber`
  (`:89-98`, importable — it lives in the assembler module itself).
* Live branch `:133-144` consumes, per chart `(V, p)`:
  1. the finite fiber basis `b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber V (data V) p)`
     (`:122`, from the supply hypothesis);
  2. the realized letters `R`/`hR`/full span (`:123-126`, from the supply hypothesis);
  3. **the seed premise**: `hbbh V p (b 0).2` (`:137`) — i.e. BBHS at THAT chart applied
     to the single class `↑(b 0)`, producing `⟨Z, hZ⟩` with
     `hZ : (data V).cycleClass p Z = ↑(b 0)`, from which `hmem` (`:138-141`) and
     `hseed : b 0 = ⟨(data V).cycleClass p Z, hmem⟩` (`:142-143`, `Subtype.ext hZ.symm`);
  4. then `GSTHodgeProofSpine.weight_of_full_realized_span R hR hfull Z hmem d b hseed`
     (`:144`; the theorem is `GSTHodgeOrbitFrontier.lean:452-460`).

**Answer to the survey question:** the supplied branch's exact seed premise is
*the first vector of the finite fiber basis is the cycle class of one genuine
native codimension-p cycle* (equivalently: the chart-BBHS slice at the single
class `↑(b 0)`). It does NOT consume chart-BBHS at other classes, and it does
not need any seed beyond this. The gate module therefore carries the seed side
per live chart (`LiveSeedSupplyStratum`) and derives the Law-6 wording
"(chart-BBHS) and supply" via the one-frontier lemma (see i.3 and i.4).

### i.3 What EXACTLY the orbit-trap firewall forces

`GSTOrbitTrapFirewall.lean` (importable spine root, `lakefile.toml:2138`):

* `realized_span_preserves_algebraic` `:76-96` — every operator in the rational
  span of the letters' Hodge operators preserves `W := AlgebraicHodgeSubspace V H p`.
* `fiber_eq_algebraic_of_full_realized_span_of_seed` `:109-143` — full realized
  span + ONE nonzero algebraic seed ⇒ `W = ⊤`.
* `fiber_eq_algebraic_of_full_realized_span` `:157-166` — full span + `W ≠ ⊥` ⇒ `W = ⊤`.
* `fiber_eq_algebraic_of_full_realized_span_of_basis_seed` `:175-190` — in the
  EXACT `weight_of_full_realized_span` configuration (full span + seed cycle `Z`
  with Hodge class + basis with `b 0 = ⟨H.cycleClass p Z, hZ⟩`), `W = ⊤` — i.e.
  **the supply plus the seed secretly contains the chart-level Hodge statement**;
  the seed hypothesis is necessary (`:25-33`, `:150-156`: a rank-one fiber with
  `W = ⊥` has full realized span from the diagonal letter alone).

**Answer to the survey question:** the firewall forces
`AlgebraicHodgeSubspace V H p = ⊤` (every Hodge class of the chart's fiber lies
in the native image), which under
`mem_AlgebraicHodgeSubspace_iff` (`GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:173-177`)
and `smoothProjective_cycleClass_range_eq_atomic_span`
(`GSTClassicalHodgeAtomicSpan.lean:129-136`) is exactly the chart-level BBHS.
It does NOT force the law and does NOT produce the supply; it converts
(seed + supply) into chart-HC.

### i.4 The converse machinery (what a cyclic certificate at a chart forces)

* `RealizedCorrespondenceKrylovCertificate.hodgeOrbit_algebraic`
  (`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:113-119`): every
  orbit vector is algebraic (native/cohomology commuting square — the trap).
* `.algebraicHodgeSubspace_eq_top` `:128-136`: cyclicity (orbit spans the fiber)
  ⇒ `W = ⊤`. **This is the orbit-trap converse**: the law at a chart forces the
  chart-level Hodge statement, on every stratum.
* `.exists_cycle` `:140-155`: elementwise cycle representatives.
* The quarantined `GSTUniversalClosure.exists_cycle_of_letter_supply_and_seed`
  (`GSTUniversalClosure.lean:246-267`) = firewall face + `:128-136`-style
  membership extraction — read, and restated locally as
  `chartHodgeStatement_of_seed_and_supply` over the importable pieces (attribution
  in the module).

### i.5 The monogenic machinery and the quarantine handling

* `GSTUniversalClosure` (QUARANTINED — root-only because it imports
  `GSTDegenerateFamilyRefutation`; read only, never imported):
  `universal_GSTHypothesis_iff` `:207-232` (law ↔ BBHS-family under
  `RealizedLetterSupply` `:170-178`), `exists_cycle_of_letter_supply_and_seed`
  `:246-267`, and the section-5 monogenic machinery: `emptyWordSeedCertificate`
  `:317-331`, `emptyWordSeedCertificate_hodgeOrbit_zero` `:335-340` (rfl),
  `isKrylovCyclic_of_monogenic` `:346-356`,
  `exists_cyclic_certificate_of_monogenic_chart` `:361-373`,
  world-level `native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights`
  `:380-392`.
* `GSTWeightZeroUniversalDischarge.lean` (importable, CI-green,
  `lakefile.toml:2140`): `emptyWordSeedCertificate` `:60-72` at weight 0 only
  (same body, `rfl` zero-operator step), monogenic weight-0 closer `:93-107`.
  Weight-0 specialization means it cannot serve general charts — so the
  arbitrary-weight bodies are RESTATED LOCALLY in the gate module
  (`emptyWordSeedCertificate`, `emptyWordSeedCertificate_hodgeOrbit_zero`,
  `isKrylovCyclic_of_monogenic`, `exists_cyclic_certificate_of_monogenic_stratum`),
  exactly per the assembler precedent
  (`GSTHypothesisBBHSAssembler.lean:80-98` restating the dead branch of
  `GSTNativeSingleFoldOrbitLawLanding`, which sits outside the active cone).
* Active-import-cone check (`scripts/gst-proof/import-map.py:55-66`,
  `lakefile.toml:2135-2142`): my three imports (`GSTHodgeProofSpine`,
  `GSTHypothesisBBHSAssembler`, `GSTOrbitTrapFirewall`) are active-cone roots;
  no `GSTTwelvePoint*`, no `GSTHypothesisSpanning*`, no
  `GSTDegenerateFamilyRefutation`, no `GSTUniversalClosure` anywhere in the
  transitive cone.

### i.6 The intended gate shape (research records)

* Wave-5 Law 6 (defect-wall trichotomy): `research/proof-assembly/wave5/FARM_ROUND.md:85-87`
  — "Every chart is dead (free), monogenic (free given one native class), or live
  rank ≥ 2 where the law iff defect-zero ∧ supply."
* The corrected closure picture / boundary theorem: same file `:36-44` —
  "Per live chart the law holds iff the HC-defect is zero AND the operator supply
  is formalized ... **G2-for-G0 iff rational HC on the live charts ∧
  collision-recycling formalization**"; next-step 4 `:103-104` — "the
  stratification theorem in gate form".
* Wave-4 CLOSURE verdict: `research/proof-assembly/wave4/CLOSURE.md:32-41` — the
  equivalence shape (`universal_GSTHypothesis_iff`), the orbit trap ("the supply
  is NOT free"), the HC-grade frontier.
* Stage-2G: `GSTGeometricRealizationStage2G.lean:126-137` (`HodgeBigradedBettiData`),
  `:152-157` (`BigradedBettiHodgeStatement = ∀ p, rationalHodgeSubspace ≤ range cycleClass`),
  `:103-109` (`rationalHodgeSubspace`); `ClassicalHodgeFiber`:
  `GSTClassicalHodgeFiberedCosmology.lean:44-48`; letters:
  `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76`
  (`RealizedFiniteClosedCorrespondence`), `:120-124` (`HodgeCompatible`),
  `:128-136` (`hodgeOperator`), `:204-208` (`RealizedCorrespondenceWord`),
  `:256-262` (`realizedWordPair`); certificates:
  `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-63` (structure),
  `:123-125` (`IsKrylovCyclic`).

---

## (ii) Exact theorem signatures

Namespace `GSTStratificationGate` (V, H, p section-implicit where not bound
explicitly). Definitions:

```lean
def ChartHodgeStatement (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)

def DeadStratum (V) (H) (p) : Prop := Subsingleton (ClassicalHodgeFiber V H p)

def MonogenicStratum (V) (H) (p) : Prop :=
  ∃ Z : codimensionCycles V.X p,
    ∃ hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p),
      ∀ x : ClassicalHodgeFiber V H p,
        ∃ r : ℚ, x = r • (⟨H.cycleClass p Z, hZ⟩ : ClassicalHodgeFiber V H p)

def LiveSupplyStratum (V) (H) (p) : Prop :=
  ∃ (d : ℕ) (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (ι : Type) (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible),
    Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤

def LiveSeedSupplyStratum (V) (H) (p) : Prop :=
  ∃ (d : ℕ) (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)),
    b 0 = ⟨H.cycleClass p Z, hZ⟩ ∧
    ∃ (ι : Type) (R : ι → RealizedFiniteClosedCorrespondence V H p)
      (hR : ∀ i, (R i).HodgeCompatible),
      Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤
```

Theorems (b = forward face, c = converse face, d = gate):

```lean
-- restated monogenic machinery (§2)
noncomputable def emptyWordSeedCertificate (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    RealizedCorrespondenceKrylovCertificate V H p
theorem emptyWordSeedCertificate_hodgeOrbit_zero (Z) (hZ) :
    (emptyWordSeedCertificate Z hZ).hodgeOrbit 0 = ⟨H.cycleClass p Z, hZ⟩   -- rfl
theorem isKrylovCyclic_of_monogenic (C : RealizedCorrespondenceKrylovCertificate V H p)
    (hgen : ∀ x : ClassicalHodgeFiber V H p, ∃ r : ℚ, x = r • C.hodgeOrbit 0) : C.IsKrylovCyclic
theorem exists_cyclic_certificate_of_monogenic_stratum (hmono : MonogenicStratum V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic

-- chart-HC freeness on the free strata (§3)
theorem seed_mem_algebraicHodgeSubspace (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    (⟨H.cycleClass p Z, hZ⟩ : ClassicalHodgeFiber V H p) ∈ AlgebraicHodgeSubspace V H p
theorem chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top (V) (H) (p) :
    ChartHodgeStatement V H p ↔ AlgebraicHodgeSubspace V H p = ⊤
theorem algebraicHodgeSubspace_eq_top_of_dead_stratum (hdead : DeadStratum V H p) :
    AlgebraicHodgeSubspace V H p = ⊤
theorem chartHodgeStatement_of_dead_stratum (hdead : DeadStratum V H p) :
    ChartHodgeStatement V H p
theorem algebraicHodgeSubspace_eq_top_of_monogenic_stratum (hmono : MonogenicStratum V H p) :
    AlgebraicHodgeSubspace V H p = ⊤
theorem chartHodgeStatement_of_monogenic_stratum (hmono : MonogenicStratum V H p) :
    ChartHodgeStatement V H p

-- the firewall face and the one-frontier lemma (§4)
theorem chartHodgeStatement_of_seed_and_supply (d : ℕ)
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hseed : b 0 = ⟨H.cycleClass p Z, hZ⟩)
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hfull : Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤) :
    ChartHodgeStatement V H p
theorem exists_seed_of_chartHodgeStatement (d : ℕ)
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hHC : ChartHodgeStatement V H p) :
    ∃ (Z : codimensionCycles V.X p)
      (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)),
      b 0 = ⟨H.cycleClass p Z, hZ⟩
theorem liveSeedSupplyStratum_iff (V) (H) (p) :
    LiveSeedSupplyStratum V H p ↔ LiveSupplyStratum V H p ∧ ChartHodgeStatement V H p

-- (b) forward face, (c) orbit-trap converse (§5)
theorem GSTHypothesis_of_trichotomy_seed_supply (data : GSTHodgeProofSpine.HodgeDataFamily)
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      DeadStratum V (data V) p ∨ MonogenicStratum V (data V) p ∨
        LiveSeedSupplyStratum V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data
theorem algebraicHodgeSubspace_eq_top_of_GSTHypothesis (data)
    (h : GSTHodgeProofSpine.GSTHypothesis data) (V) (p) :
    AlgebraicHodgeSubspace V (data V) p = ⊤
theorem chartHodgeStatement_of_GSTHypothesis (data)
    (h : GSTHodgeProofSpine.GSTHypothesis data) (V) (p) :
    ChartHodgeStatement V (data V) p
theorem trichotomy_chartHodge_of_GSTHypothesis (data)
    (h : GSTHodgeProofSpine.GSTHypothesis data) (V) (p) :
    DeadStratum V (data V) p ∨ MonogenicStratum V (data V) p ∨ ChartHodgeStatement V (data V) p

-- (d) the gate, three equivalent shapes + collapse + BBHS tie-in + assembler re-derivation
theorem GSTHypothesis_iff_trichotomy_of_live_supply (data)
    (hsupply : ∀ (V) (p), DeadStratum V (data V) p ∨ MonogenicStratum V (data V) p ∨
      LiveSupplyStratum V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data ↔
      ∀ (V) (p), DeadStratum V (data V) p ∨ MonogenicStratum V (data V) p ∨
        (LiveSupplyStratum V (data V) p ∧ ChartHodgeStatement V (data V) p)
theorem GSTHypothesis_iff_seed_trichotomy_of_live_supply (data) (hsupply : ...) :
    GSTHodgeProofSpine.GSTHypothesis data ↔
      ∀ (V) (p), DeadStratum V (data V) p ∨ MonogenicStratum V (data V) p ∨
        LiveSeedSupplyStratum V (data V) p
theorem trichotomy_chartHodge_iff_all_chartHodge (data) :
    (∀ (V) (p), DeadStratum V (data V) p ∨ MonogenicStratum V (data V) p ∨
      ChartHodgeStatement V (data V) p) ↔
        ∀ (V) (p), ChartHodgeStatement V (data V) p
theorem GSTHypothesis_iff_chartHodge_of_live_supply (data) (hsupply : ...) :
    GSTHodgeProofSpine.GSTHypothesis data ↔ ∀ (V) (p), ChartHodgeStatement V (data V) p
theorem chartHodgeFamily_iff_bigradedBetti (data) :
    (∀ (V) (p), ChartHodgeStatement V (data V) p) ↔
      ∀ V, BigradedBettiHodgeStatement V (data V)
theorem GSTHypothesis_of_bigradedBettiHodge_and_live_supply (data)
    (hbbh : ∀ V, BigradedBettiHodgeStatement V (data V))
    (hsupply : ∀ (V) (p), DeadStratum V (data V) p ∨ LiveSupplyStratum V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data
```

Honesty notes (ledger 109): `trichotomy_chartHodge_of_GSTHypothesis` is labeled
in its docstring as the Law-6 disjunction shape whose proven content is the
third disjunct at EVERY chart; the gate iff's forward face is labeled as
re-attaching the stratum data from the hypothesis (the law does not construct
the supply); `LiveSeedSupplyStratum` is labeled HC-grade by virtue of
`liveSeedSupplyStratum_iff`, not by fiat.

---

## (iii) Imports

```lean
import GSTHodgeProofSpine        -- spine root (HodgeDataFamily, GSTHypothesis, stage2G_of_GST)
import GSTHypothesisBBHSAssembler -- active root (dead-branch certificate; supply shape)
import GSTOrbitTrapFirewall       -- active root (firewall converse face)
```

Transitive active-cone coverage supplies everything else used:
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale` (certificates),
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra` (letters),
`GSTClassicalHodgeRankFreeArsenalIrreducibility` (AlgebraicHodgeSubspace),
`GSTClassicalHodgeAtomicSpan` (atomic range theorem),
`GSTGeometricRealizationStage2D/2F/2G`, `GSTClassicalHodgeFiberedCosmology`,
`GSTHodgeOrbitFrontier` (`weight_of_full_realized_span`, via the assembler).
No quarantined/legacy import (verified against `scripts/gst-proof/import-map.py`
banned sets and `lakefile.toml:2135-2142`).

Opens (mirroring `GSTHypothesisBBHSAssembler.lean:71-76` +
`GSTOrbitTrapFirewall.lean:41-50`): `AlgebraicGeometry`, `GSTProjectiveOverC`,
`GSTGeometricRealizationStage2D/2F/2G`, `GSTClassicalHodgeFiberedCosmology`,
`GSTClassicalHodgeRankFreeArsenalIrreducibility`, `GSTClassicalHodgeAtomicSpan`,
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra`,
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale`. Spine names are fully
qualified (`GSTHodgeProofSpine.*`) — no `open GSTHodgeProofSpine`.

---

## (iv) Residual CI risks (specific)

1. **Destructuring behind wrapper defs.** `rcases`/`obtain`/`rintro`/`intro`
   through the plain `def`s (`DeadStratum`, `MonogenicStratum`,
   `LiveSupplyStratum`, `LiveSeedSupplyStratum`, `ChartHodgeStatement`,
   `GSTHypothesis`) relies on whnf at default transparency. Kernel-checked
   precedents: `GSTHodgeTriangularDischarge.lean:84` (rcases on the `def`
   `GSTTriangularAt`), `:86-90` (`apply top_unique; intro x _` on the
   certificate goal); `GSTHypothesisBBHSAssembler.lean:128`
   (`intro V p` on `GSTHypothesis`); `GSTGeometricRealizationStage2G.lean:285`
   (`intro p alpha halpha` on `BigradedBettiHodgeStatement`, i.e. also through
   the `≤` instance). Mitigation if CI balks: convert the five stratum defs to
   `abbrev` (they are pure wrappers; no proof changes needed).
2. **`rw [hW]; trivial`** closing membership in `⊤` after rewriting — precedent
   `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:150-151` (CI-green)
   and `GSTUniversalClosure.lean:262-263`.
3. **`rfl` for `(realizedWordPair []).cohomologyOperator = 0` at general p** —
   precedent `GSTWeightZeroUniversalDischarge.lean:67-68` at p = 0; the match on
   `[]` is p-independent, so the same rfl reduction applies.
4. **Application through wrapper defs** (`hHC (b 0) (b 0).2`, `h V p`,
   `hbbh V p` as a `ChartHodgeStatement`) — precedent
   `GSTHypothesisBBHSAssembler.lean:137` (application through
   `BigradedBettiHodgeStatement` + `≤`) and `GSTHodgeProofSpine.lean:30`
   (`closeAt (h V)` through `GSTHypothesis`).
5. **`Subtype.ext hZ.symm`** for the seed equality — verbatim
   `GSTHypothesisBBHSAssembler.lean:143`.
6. **`simp only [h0, LinearMap.zero_apply]`** inside the structure-instance
   field — verbatim `GSTWeightZeroUniversalDischarge.lean:69-70`.
7. **Name resolution** of `Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)`
   — precedent `GSTWeightZeroUniversalDischarge.lean:106-107` and
   `GSTUniversalClosure.lean:355-356`.
8. **`rw [GSTHypothesis_iff_trichotomy_of_live_supply data hsupply]`** (rewriting
   with a just-proved iff) — standard; if the syntactic match of the iff's LHS
   against the goal's LHS fails (it should not — identical elaborated head), the
   fallback is a manual `constructor` with the two faces re-derived.
9. **Registration** (push agent): new module, staged outside the repo; either a
   new root of `GSTHodgeProofSpineLib` (mirroring `GSTOrbitTrapFirewall`) or a
   lane entry; regenerate the module inventory before push. Expected axiom
   audit `[propext, Classical.choice, Quot.sound]` (all proofs compose CI-green
   pieces; the only locally built objects are the two attributed restatements).

---

## (v) Key proof structures

* **Free assembly (b)** — `GSTHypothesis_of_trichotomy_seed_supply`: `intro V p`
  (chart goal `∃ C, IsKrylovCyclic`); per chart `rcases` the trichotomy:
  dead → `GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber`
  (imported, not restated); monogenic → `exists_cyclic_certificate_of_monogenic_stratum`
  (restated empty-word seed certificate + `isKrylovCyclic_of_monogenic` via
  `top_unique`/`Submodule.smul_mem`/`Submodule.subset_span ⟨0, rfl⟩`); live →
  `GSTHodgeProofSpine.weight_of_full_realized_span R hR hfull Z hZ d b hseed`
  fed the seed side directly.
* **Orbit-trap converse (c)** — `algebraicHodgeSubspace_eq_top_of_GSTHypothesis`:
  `obtain ⟨C, hCyc⟩ := h V p`; `C.algebraicHodgeSubspace_eq_top hCyc`.
  Chart form: membership extraction `⟨alpha, halpha⟩ ∈ W = ⊤`, then
  `rw [mem_AlgebraicHodgeSubspace_iff, ← smoothProjective_cycleClass_range_eq_atomic_span]`
  (the firewall/finale rw chain, `GSTOrbitTrapFirewall.lean:185-187` /
  `GSTUniversalClosure.lean:264-267`).
* **Firewall face** — `chartHodgeStatement_of_seed_and_supply`:
  `GSTOrbitTrapFirewall.fiber_eq_algebraic_of_full_realized_span_of_basis_seed`
  gives `W = ⊤`, then the same membership extraction. Seed direction
  (`exists_seed_of_chartHodgeStatement`): the assembler's live branch verbatim
  (`rcases hHC (b 0) (b 0).2` → `hmem` → `Subtype.ext hZ.symm`).
* **Gate iff (d)** — ⟸ face: per chart rcases the trichotomy; at a live chart
  rcases the RHS disjunct, and chart-HC produces the seed exactly as the
  assembler's live branch, then `weight_of_full_realized_span`. ⟹ face:
  strata re-attached from `hsupply` + `chartHodgeStatement_of_GSTHypothesis`
  (the only mathematical output of the law). The seed-side and compact forms are
  derived via `liveSeedSupplyStratum_iff` and the free-strata collapse
  (`trichotomy_chartHodge_iff_all_chartHodge`), and `chartHodgeFamily_iff_bigradedBetti`
  ties the compact form to the quarantined `universal_GSTHypothesis_iff` shape
  (supply needed only outside the free strata).
* **Assembler re-derivation** — `GSTHypothesis_of_bigradedBettiHodge_and_live_supply`:
  the forward face + one-frontier lemma re-derive the Wave-3 assembler's theorem
  through the gate, showing the assembler is the trichotomy with the monogenic
  stratum suppressed.

Zero `sorry`/`admit`/`native_decide`/new axioms; `#print axioms` emitted for
all 22 theorems plus the restated certificate def (23 audit lines); 687 lines;
`maxHeartbeats 100000000`, `maxRecDepth 1000000`; English only; no CJK.
