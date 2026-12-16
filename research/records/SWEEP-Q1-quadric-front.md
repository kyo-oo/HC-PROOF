# SWEEP-Q1 — QUADRIC FRONT DEEP READ (READ-ONLY COMPREHENSION SWEEP)

Branch `research/gpt6-gst-hypothesis-part1-chow-square-20261110`, HEAD ff156f5a (strike 139 FINAL, G2 GREEN).
Agent: SWEEP-Q1 (read-only). Scope: 18 quadric-front files; `GSTQuadricHodgeData.lean` §1–§3 (lines 1–930) read in full, §4 gate shape skimmed for cross-reference. Skipped per orders: Seeds, RulingLattice, PathJoined, FinalAssembly, PointsGateDischarge, HyperbolicPrimality, ClayClosureOfGST (all orchestrator-read).

---

## SECTION 1 — PER-FILE DIGEST

### 1.1 GSTQuadricRing.lean (421 ln) — ns `GSTQuadricRing`. Imports (corpus): NONE (Mathlib only).
**Role:** the graded-ring substrate (STRIKE 125). Ported 14/14 from CI-green `GSTFiniteLineRing`.
- `abbrev quadRing (m : ℕ) : Type := MvPolynomial (Fin (2 * m + 2)) ℂ`
- `def quadricForm (m : ℕ) : quadRing m := ∑ i : Fin (m + 1), (X (i.castLE (by omega)) : quadRing m) * X (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega))` — the split hyperbolic form `Σ_{i≤m} X i · X (2m+1-i)`
- `theorem quadricForm_homogeneous (m : ℕ) : quadricForm m ∈ MvPolynomial.homogeneousSubmodule (Fin (2 * m + 2)) ℂ 2`
- `def quadFormSet (m : ℕ) : Set (quadRing m) := {quadricForm m}`; `quadFormSet_homogeneous`
- `def quadIdeal (m : ℕ) : Ideal (quadRing m) := Ideal.span (quadFormSet m)`; `quadIdeal_isHomogeneous (m) : (quadIdeal m).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (2*m+2)) ℂ)`
- `abbrev quadQuotient (m : ℕ) : Type := quadRing m ⧸ quadIdeal m` (+ CommRing/Algebra ℂ/DecidableEq instances)
- `def quadQuotientMap (m : ℕ) : quadRing m →ₐ[ℂ] quadQuotient m := Ideal.Quotient.mkₐ ℂ (quadIdeal m)`
- `quadQuotientMap_mk (m) (x) : quadQuotientMap m x = Ideal.Quotient.mk (quadIdeal m) x`; `quadQuotientMap_surjective (m) : Function.Surjective (quadQuotientMap m)`; `quadQuotientMap_eq_zero_iff (m) (x) : quadQuotientMap m x = 0 ↔ x ∈ quadIdeal m`
- `def quadGrading (m : ℕ) (n : ℕ) : Submodule ℂ (quadQuotient m) := Submodule.map (quadQuotientMap m).toLinearMap (MvPolynomial.homogeneousSubmodule (Fin (2*m+2)) ℂ n)`
- `mem_quadGrading (m) (n) (x) : x ∈ quadGrading m n ↔ ∃ t : quadRing m, t ∈ homogeneousSubmodule … n ∧ quadQuotientMap m t = x`; `quadQuotientMap_mem_quadGrading (m) (n) (t) (ht) : quadQuotientMap m t ∈ quadGrading m n`
- `instance quadGrading_gradedMonoid (m) : SetLike.GradedMonoid (quadGrading m)`; `quadQuotient_component_congr`; `quadGrading_isInternal (m) : DirectSum.IsInternal (quadGrading m)`; `instance quadGrading_gradedAlgebra (m) : GradedAlgebra (quadGrading m) := DirectSum.IsInternal.gradedAlgebra (quadGrading_isInternal m)`

### 1.2 GSTQuadricWorldCarrier.lean (217 ln) — ns `GSTQuadricWorldCarrier`. Imports: GSTQuadricRing, GSTProjectiveOverC.
**Role:** F2a — the scheme carrier + closed-embedding input.
- `abbrev quadricScheme (m : ℕ) : Scheme := Proj (quadGrading m)`
- `noncomputable def quadricStructureMap (m : ℕ) : quadricScheme m ⟶ complexBase := Proj.toSpecZero (quadGrading m) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (quadGrading m 0)))`
- `def quadFinEquiv (m : ℕ) : Fin (2 * m + 1 + 1) ≃ Fin (2 * m + 2)` (pure-addition arity bridge, no NeZero bookkeeping)
- `noncomputable def ambientQuotientHom (m : ℕ) : ProjectiveCoordinateRing (2 * m + 1) →ₐ[ℂ] quadQuotient m := (quadQuotientMap m).comp (MvPolynomial.renameEquiv ℂ (quadFinEquiv m)).toAlgHom`; `ambientQuotientHom_mem`
- `noncomputable def quadGradedQuotientHom (m : ℕ) : ProjectiveGrading (2 * m + 1) →+*ᵍ quadGrading m` (toRingHom := (ambientQuotientHom m).toRingHom)
- `theorem quad_irrelevant_le (m : ℕ) : HomogeneousIdeal.irrelevant (quadGrading m) ≤ HomogeneousIdeal.map (quadGradedQuotientHom m) (HomogeneousIdeal.irrelevant (ProjectiveGrading (2 * m + 1)))`
- `noncomputable def quadricEmbedding (m : ℕ) : quadricScheme m ⟶ projectiveSpace (2 * m + 1) := Proj.map (quadGradedQuotientHom m) (quad_irrelevant_le m)`

### 1.3 GSTQuadricWorld.lean (157 ln) — ns `GSTQuadricWorld`. Imports: GSTQuadricRing, GSTProjectiveOverC, GSTQuadricWorldCarrier, GSTQuadricClosedImmersion, GSTQuadricSmoothness, GSTFiniteLineOverBase.
**Role:** F2c completion — the world bundle.
- `theorem quadGradedQuotientHom_gradedZero_algebraMap (m : ℕ) : (GSTFiniteLineOverBase.gradedZeroHom (quadGradedQuotientHom m)).comp (algebraMap ℂ (ProjectiveGrading (2*m+1) 0)) = algebraMap ℂ (quadGrading m 0)` (constants triangle)
- `theorem quadricEmbedding_over_base (m : ℕ) : quadricEmbedding m ≫ projectiveSpaceToBase (2 * m + 1) = quadricStructureMap m` (via `GSTFiniteLineOverBase.Proj_map_comp_toSpecZero`)
- `noncomputable def quadricWorld (m : ℕ) : SmoothProjectiveComplexScheme := ⟨quadricScheme m, quadricStructureMap m, quadric_smoothness m, ⟨2 * m + 1, quadricEmbedding m, quadric_closedImmersion m, quadricEmbedding_over_base m⟩⟩`
- `quadricWorld_carrier (m) : (quadricWorld m).X = quadricScheme m := rfl`; `quadricWorld_structure (m) : (quadricWorld m).structureMap = quadricStructureMap m := rfl`

### 1.4 GSTQuadricSmoothness.lean (1370 ln) — ns `GSTQuadricSmoothness`. Imports: GSTQuadricRing, GSTProjectiveOverC, GSTQuadricWorldCarrier.
**Role:** F2c — the chart-equivalence kill (chart ring = free polynomial algebra in 2m variables). Full §-by-§ inventory (details of the G0 seam in Section 2):
- §1 reflection partner: `quadPartner`, `quadPartner_val`, `quadPartner_ne`, `quadPartner_involution`, `quadPartner_castLE`
- §2 cover twins: `quadCoverHomogeneousOneQ`, `quadCoverHomogeneousQ`, `quadCoverAdjoin`
- §3 block projection: `quadFree` (abbrev subtype), `quadPairIndex`, `quadPairIndex_val`, `quadPairIndex_pair`, `quadFree_of_ne_pairIndex`, `quadPairTerm`, `quadPairTerm_pairIndex`, `quadPairSum`, `quadBlockEval`, `quadBlockEval_X_self`, `quadBlockEval_X_partner`, `quadBlockEval_X_free`, `quadBlockEval_pairIndex_product`, `quadBlockEval_quadricForm (= 0)`, `quadBlockEval_mem_ker`, `quadBlockEval_mem_quadIdeal`, `quadBlockEvalQuot`, `quadBlockEvalQuot_mk`
- §4 `quadHzero`
- §5 `quadChart_awayι_comp'` (the chart square)
- §6 `quadChartRingHom`, `quadChartAlgebra` (instance)
- §6.5 `quadQuotientMap_mem_quadGrading_smul`, `quadX_mem_smul_one`
- §7 `quadChartAssign`, `quadChartMap`, away-fraction arithmetic (`away_mk_mul/add/cast/zero_two`, `const_eval`, `mk_pow`, `monomial_eval`, `homogeneous_eval_aux`, `homogeneous_eval`, `mk_self_frac`, `mk_one_lift`, `mk_two_cast`, `sum_mk_two` — all private), `quadForm_sum_split` (public), `quadPartner_relation` (public), `quadChartMap_X`/`quadBlock_identity_var`/`quadBlock_identity` (private), `quadChartMap_surjective` (public)
- §7.H `quadChartRetracts`, `quadChartRetracts_mk`, `quadChart_retract`, `quadChartMap_injective`
- §8 `quadChartEquiv`, `quadPolySmooth`, `quadChart_smooth`, `quadChart_ringHom_smooth`, **`quadric_smoothness (m : ℕ) : Smooth (quadricStructureMap m)`** (locality cascade: `Proj.iSup_basicOpen_eq_top'` + `basicOpenIsoSpec` + `HasRingHomProperty.Spec_iff`)

### 1.5 GSTQuadricPointsGate.lean (280 ln) — ns `GSTQuadricPointsGate`. Imports: GSTQuadricRing, GSTQuadricWorldCarrier, GSTQuadricWorld, GSTGeometricRealizationStage2F.
**Role:** STRIKE 129 slice 1+2 — the cover strike and the affine chart-point classification.
- `noncomputable def quadricComplexPointImage (m : ℕ) (p : ComplexPoint (quadricWorld m)) (x : complexBase) : quadricScheme m := p.1 x`; `quadricComplexPointImage_eq (rfl)`
- `theorem quadHomogeneous_pos_mem_span_X {m n} (hn : 0 < n) (t : quadRing m) (ht : IsHomogeneous t n) : t ∈ Ideal.span (Set.range (X : Fin (2*m+2) → quadRing m))`
- `theorem quadIrrelevant_le_of_mem_variables (m) (I : Ideal (quadQuotient m)) (h : ∀ a : Fin (2*m+2), quadQuotientMap m (X a) ∈ I) : (HomogeneousIdeal.irrelevant (quadGrading m)).toIdeal ≤ I`
- **`theorem quadricComplexPoint_cover (m) (p) (x) : ∃ j : Fin (2 * m + 2), quadQuotientMap m (MvPolynomial.X j) ∉ (quadricComplexPointImage m p x).asHomogeneousIdeal.toIdeal`**
- private `quadBasicOpen_of_avoids`
- **`theorem quadricComplexPoint_cover_basicOpen (m) (p) (x) : ∃ j : Fin (2 * m + 2), quadricComplexPointImage m p x ∈ Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))`**
- `def quadChartPointSpace (m : ℕ) (j) : Type := { h : HomogeneousLocalization.Away (quadGrading m) (quadQuotientMap m (MvPolynomial.X j)) →+* ℂ // ∀ c : ℂ, h (quadChartRingHom m j c) = c }`
- private `quadChartMap_C_eq (m) (j) (c) : quadChartMap m j (MvPolynomial.C c) = quadChartRingHom m j c`
- **`noncomputable def quadChartPointSpace_equiv (m : ℕ) (j) : quadChartPointSpace m j ≃ (quadFree m j → ℂ)`** — toFun `h e := h.val (quadChartMap m j (MvPolynomial.X e))`, invFun `f := ⟨(MvPolynomial.aeval f).toRingHom.comp (quadChartRetracts m j), …⟩` (the affine half of GATE-A)

### 1.6 GSTQuadricChartSections.lean (512 ln) — ns `GSTQuadricChartSections`. Imports: GSTQuadricRing, GSTQuadricWorldCarrier, GSTQuadricSmoothness, GSTQuadricWorld, GSTQuadricPointsGate, GSTGeometricRealizationStage2F.
**Role:** STRIKE 129 slice 3 — the honest chart sections + the readback (details in Section 2).
- §1 `quadChartEvalRingHom`, `quadChartEval_chartRingHom`, `quadChartPointSpaceEval`, `quadChartPointSpace_comp` (+ private `quadChartMap_C_eq` re-derived)
- §2 `quadChartPointHomOf`, `quadChartPointHomOf_section`, **`quadChartPointSection (m) (j) (f : quadFree m j → ℂ) : ComplexPoint (quadricWorld m)`**
- §3 `quadChartPointHomOf_mem_basicOpen`, `quadChartPointSection_mem_basicOpen`, `quadChartPointSection_preimage`, `quadChartPointSection_avoids` (+ privates `quadIsLocElem_self`, `quadAwayι_mem_basicOpen_self`, `complexBase_preimage_eq_top_of_mem`)
- §4 `quadChartLeg`, `quadChartLeg_awayι`, `quadChartReading`, `quadChartReading_mem`, `quadChartPointOfSection` (+ privates `sectionInto`, `sectionInto_ι`)
- §5 `quadChartLeg_eq_of_quadChartPointHomOf`, `quadChartReading_of_quadChartPointHomOf`, **`quadChartPointSection_readback`**

### 1.7 GSTQuadricAnalytification.lean (255 ln) — ns `GSTQuadricAnalytification`. Imports: GSTQuadricRing, GSTQuadricWorldCarrier, GSTQuadricWorld, GSTQuadricPointsGate, GSTQuadricChartSections, GSTFiniteLineAnalytification, GSTGeometricRealizationStage2F.
**Role:** WAVE3-GATE-A — the honest space (cone-quotient model) + the gate.
- `def quadricEZero (m) : Fin (2*m+2) → ℂ := fun j => if j = 0 then 1 else 0`; `quadricEZero_partner`; `quadricCone_eval_e_zero : MvPolynomial.aeval (quadricEZero m) (quadricForm m) = 0`
- `def quadricCone (m) : Type := {x : Fin (2*m+2) → ℂ // MvPolynomial.aeval x (quadricForm m) = 0 ∧ x ≠ 0}`; `quadricCone_nonempty`
- `def quadricScaling (m) (x y : quadricCone m) : Prop := ∃ c : ℂ, c ≠ 0 ∧ y.val = c • x.val`; `instance quadricConeSetoid`; `def QuadricSpace (m) : Type := Quotient (quadricConeSetoid m)`
- `instance quadricCone_topologicalSpace := instTopologicalSpaceSubtype`; `instance quadricSpace_topologicalSpace := TopologicalSpace.coinduced (Quotient.mk (quadricConeSetoid m)) inferInstance`; `def quadricSpace (m) : TopCat := TopCat.of (QuadricSpace m)`; `quadricSpace_coe (rfl)`; `quadricSpace_nonempty`
- **`abbrev QuadricPointsGate (m : ℕ) : Type _ := ComplexPoint (quadricWorld m) ≃ QuadricSpace m`** (the G0 gate)
- `noncomputable def quadricAnalytificationOfGate (m) (gate : QuadricPointsGate m) : AnalytificationData (quadricWorld m) where space := quadricSpace m; pointsEquiv := gate.trans (Equiv.cast (quadricSpace_coe m).symm)`; `quadricAnalytificationOfGate_space (rfl)`; `quadricAnalytificationOfGate_nonempty`

### 1.8 GSTQuadricClosedImmersion.lean (354 ln) — ns `GSTQuadricClosedImmersion`. Imports: GSTQuadricRing, GSTProjectiveOverC, GSTQuadricWorldCarrier.
**Role:** F2b — chartwise closed-immersion certification.
- `quadCoverHomogeneous (m) (j : Fin (2*m+1+1)) : ∃ n, MvPolynomial.X j ∈ ProjectiveGrading (2*m+1) n`; `quadCoverSpan`; `quadCover_iSup (m) : ⨆ j, Proj.basicOpen (ProjectiveGrading (2*m+1)) (MvPolynomial.X j) = ⊤`
- `quadAwayMap_surjective (m) (j) : Function.Surjective (HomogeneousLocalization.Away.map (quadGradedQuotientHom m) (MvPolynomial.X j))`
- `quadChart_closed (m) (j) : IsClosedImmersion (quadricEmbedding m ∣_ Proj.basicOpen (ProjectiveGrading (2*m+1)) (MvPolynomial.X j))`
- **`quadric_closedImmersion (m : ℕ) : IsClosedImmersion (quadricEmbedding m)`** (via `IsZariskiLocalAtTarget.of_iSup_eq_top`)

### 1.9 GSTQuadricClassScaffold.lean (368 ln) — ns `GSTQuadricClassScaffold`. Imports: GSTQuadricHodgeData, GSTSingularCohomologyMaps, GSTComponentCohomologyZero.
**Role:** GATE-B reduction lemmas (details in Section 6).

### 1.10 GSTQuadricMiddlePair.lean (271 ln) — ns `GSTQuadricMiddlePair`. Imports: GSTQuadricRing, GSTQuadricWorldCarrier, GSTQuadricWorld, GSTQuadricAnalytification, GSTNonzeroCohomologyOfHomology, GSTSingularCohomologyMaps, GSTQuadricClassScaffold, GSTQuadricHodgeData.
**Role:** ML-3 part 1 — the named gate + separator pair (details in Section 4).

### 1.11 GSTQuadricMiddlePairPart2.lean (363 ln) — ns `GSTQuadricMiddlePairPart2`. Imports: GSTQuadricAnalytification, GSTNonzeroCohomologyOfHomology, GSTSingularCohomologyMaps, GSTQuadricMiddlePair, GSTQuadricHodgeData.
**Role:** ML-3 part 2 — wrapped classes + independence (details in Section 4).

### 1.12 GSTQuadricRulingInvolution.lean (481 ln) — ns `GSTQuadricRulingInvolution`. Imports: GSTQuadricWorld, GSTClassicalHodgeAnalytificationFunctoriality.
**Role:** FARM-W — the ruling-swap involution's geometric carrier (details in Section 3).

### 1.13 GSTQuadricRulingAction.lean (400 ln) — ns `GSTQuadricRulingAction`. Imports: GSTQuadricRulingInvolution, GSTQuadricHodgeData, GSTClassicalHodgeProjectivePointTransport.
**Role:** WAVE2-WLINKS — three action links (details in Section 3).

### 1.14 GSTQuadricRulingWord.lean (115 ln) — ns `GSTQuadricRulingWord`. Imports: GSTQuadricRing, GSTQuadricWorldCarrier, GSTQuadricWorld, GSTQuadricSeeds, GSTQuadricClassScaffold, GSTQuadricRulingInvolution, GSTQuadricRulingAction, GSTQuadricHodgeData, GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra, GSTFiniteLineCycleCorrespondenceAction.
**Role:** WAVE3-GATE-W packaging + the SPINE-dependent route (dead, per MAP-W).
- `noncomputable def quadricOneLetterWord {V H p} (R : RealizedFiniteClosedCorrespondence V H p) : RealizedCorrespondenceWord V H p := [(1, R)]`
- `theorem quadricOneLetterWord_cohomologyOperator … : (realizedWordPair (quadricOneLetterWord R)).cohomologyOperator = R.cohomologyOperator`
- `noncomputable def quadricRulingWordOfSpine (m) [NeZero m] (A) (κ) (α β) (hαβ) (Z) (hZne) (Z_A Z_B) (hZAB) (G : GeometricCycleClassSpine (quadricWorld m) (quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB)) : RealizedCorrespondenceWord (quadricWorld m) (quadricHodgeData …) m := quadricOneLetterWord (RealizedFiniteClosedCorrespondence.graphRealized (p := m) G (quadricRulingInvolution m))` — requires a `GeometricCycleClassSpine` which the corpus does NOT provide (MAP-W verdict; superseded by Route C).

### 1.15 GSTQuadricRulingWordRouteC.lean (836 ln) — ns `GSTQuadricRulingWordRouteC`. **DRAFT — NOT COMPILED.** Imports: Mathlib, GSTQuadricRing, GSTQuadricWorldCarrier, GSTQuadricWorld, GSTQuadricSeeds, GSTQuadricClassScaffold, GSTQuadricRulingInvolution, GSTQuadricRulingAction, GSTQuadricHodgeData, GSTQuadricRulingWord, GSTClassicalHodgeProjectivePointTransport, GSTClassicalHodgeFiniteClosedCorrespondence, GSTClassicalHodgeFiniteClosedCorrespondenceOperator, GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.
**Role:** FRONT-W Route C — the σ-compatible middle-class redesign (details in Section 3).

### 1.16 GSTQuadricPrimitiveRulingGeometry.lean (558 ln) — ns `GSTQuadricPrimitiveRulingGeometry`. Imports: Mathlib ONLY.
**Role:** pure ℚ-coordinate algebra of the ruling basis (and blowup experiments). `RulingCycle := ℚ × ℚ` lives HERE; `rulingA` lives in `GSTHigherDimensionalStressTest.lean:336` (`def rulingA : RulingCycle := ((1:ℚ),(0:ℚ))`); **`rulingB` DOES NOT EXIST anywhere in the repo** (the second direction is spelled `(0,1)` / `rulingSwapLetter rulingA` inline). Details in Section 3.
- `abbrev RulingCycle := ℚ × ℚ`; `def intersection (m) (u v) : ℚ := if Even m then u.1*v.1 + u.2*v.2 else u.1*v.2 + u.2*v.1`; `ampleMiddle := (1,1)`; `primitiveRuling := (1,-1)`
- theorems: `primitive_orthogonal_to_ample`, `primitive_self_intersection (= if Even m then 2 else -2)`, `primitive_self_intersection_ne_zero`, `primitive_ruling_cycle_ne_zero`, `primitive_test_eq_coordinate_sum`, `primitive_iff_ruling_antisymmetry`, `constructPrimitiveRulingCycle` + `_correct` + `_primitive`, `every_middle_rational_class_from_two_rulings (w = ((w.1+w.2)/2) • ampleMiddle + ((w.1-w.2)/2) • primitiveRuling)`
- blowup families (beyond quadric closure proper): `BlowupMiddleCycle`, `liftedPrimitiveRuling`, `liftedRulingA`, `exceptionalParity`, `firstBlowupIntersection/BasePush/LefschetzCup`, `secondBlowupMixedTopPush/UnitReadout`, `mixedBirthPrimitiveProjector` (+ `_idempotent`, `second_blowup_mixed_push_is_negative_one (= -1)`, `mixed_birth_recovers_every_primitive_target`); `SecondWorldMiddle` (m=1 fivefold: `secondWorldCup/Pair/SourceU/SourceV/Source/Readout/MatrixUnit` + exact-Gram/recovery/exchange theorems); `ParallelBirthMiddle r` (`parallelBirthCup`, `constructParallelBirthCycle`, `parallel_birth_recovers_every_primitive_target`, `parallel_birth_exact_schur`).

### 1.17 GSTQuadricTruncationTower.lean (130 ln) — ns `GSTQuadricTruncationTower`. Imports: GSTQuadricRing, GSTQuadricWorldCarrier, GSTQuadricWorld, GSTQuadricSeeds, GSTHyperbolicPrimality, GSTQuadricRulingLattice, GSTFiniteLinePointAlgebra.
**Role:** WAVE3-TOWER — the linear sub-quadric family and the Z-cycles at low weights (details in Section 5).

### 1.18 GSTQuadricHodgeData.lean (1257 ln) — ns `GSTQuadricHodgeData`. Imports: GSTQuadricWorld, GSTRealizationWeld, GSTPositiveDimensionalLiveWeightLaw, GSTClassicalHodgeAtomicAnnihilator, GSTSingularCohomologyMaps.
**Role:** STRIKE 128 — F3 assembly + executed closure (details §0–§3 in Sections 4/6; §4 closure gate shape cross-referenced at :972–1001).

---

## SECTION 2 — THE G0 SEAM (CRITICAL)

The G0 gate is `QuadricPointsGate m := ComplexPoint (quadricWorld m) ≃ QuadricSpace m` (GSTQuadricAnalytification.lean:193). Its discharge route (per headers): cover (`quadricComplexPoint_cover_basicOpen`) → per-chart classification (`quadChartPointSpace_equiv`) → honest sections + readback (`quadChartPointSection`, `quadChartPointSection_readback`) → the assembled cell model. Three DRAFT-GAPs sit in this seam: (A) self-ratio `quadChartAssign m j j = 1`; (B) form isotropy `quadChartEval_isotropic`; (C) membership↔reading iff.

### 2.1 The exact chart spine (GSTQuadricSmoothness.lean)

**THE CHART ASSIGNMENT** (`:548`, §7):
```lean
noncomputable def quadChartAssign (m : ℕ) (j a : Fin (2 * m + 2)) :
    HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)) :=
  HomogeneousLocalization.Away.mk (quadGrading m)
    (quadCoverHomogeneousOneQ m j) 1
    (quadQuotientMap m (MvPolynomial.X a))
    (quadX_mem_smul_one m a)
```
I.e. the fraction `q (X a) / q (X j)` (degree 1 over degree 1, `Away.mk` with `f_deg := quadCoverHomogeneousOneQ m j`, numerator homogeneous of degree `1 • 1`).

**THE CHART MAP** (`:558`):
```lean
noncomputable def quadChartMap (m : ℕ) (j : Fin (2 * m + 2)) :
    MvPolynomial (quadFree m j) ℂ →ₐ[ℂ]
      HomogeneousLocalization.Away (quadGrading m)
        (quadQuotientMap m (MvPolynomial.X j)) :=
  MvPolynomial.aeval (fun e : quadFree m j =>
    quadChartAssign m j (e : Fin (2 * m + 2)))
```

**THE CHART EQUIVALENCE** (`:1239`, §8):
```lean
noncomputable def quadChartEquiv (m : ℕ) (j : Fin (2 * m + 2)) :
    MvPolynomial (quadFree m j) ℂ ≃ₐ[ℂ]
      HomogeneousLocalization.Away (quadGrading m)
        (quadQuotientMap m (MvPolynomial.X j)) :=
  AlgEquiv.ofBijective (quadChartMap m j)
    ⟨quadChartMap_injective m j, quadChartMap_surjective m j⟩
```

**quadChartReading** (GSTQuadricChartSections.lean:353):
```lean
noncomputable def quadChartReading (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)) →+* ℂ :=
  (Spec.homEquiv (R := CommRingCat.of (HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)))) (S := CommRingCat.of ℂ)
    (quadChartLeg m j p hpre)).hom
```

**Every lemma bearing on the seam, exact statements:**

Partner/cover layer:
- `quadPartner (m) (j) : Fin (2*m+2) := ⟨2*m+1 - j.val, _⟩`; `quadPartner_val` (rfl); `quadPartner_ne : quadPartner m j ≠ j`; `quadPartner_involution : quadPartner m (quadPartner m j) = j`; `quadPartner_castLE (m) (i) : quadPartner m (i.castLE …) = Fin.mk (2*m+1 - i) …`
- `quadCoverHomogeneousOneQ (m) (j) : quadQuotientMap m (MvPolynomial.X j) ∈ quadGrading m 1`; `quadCoverHomogeneousQ : ∃ n, … ∈ quadGrading m n`; `quadCoverAdjoin (m) : Algebra.adjoin ↥(quadGrading m 0) (Set.range fun j => quadQuotientMap m (MvPolynomial.X j)) = ⊤`
- `quadQuotientMap_mem_quadGrading_smul (m) (n) (t) (ht) : quadQuotientMap m t ∈ quadGrading m (n • 1)`; `quadX_mem_smul_one (m) (a) : quadQuotientMap m (MvPolynomial.X a) ∈ quadGrading m (1 • 1)`

Away-fraction arithmetic (all PRIVATE, §7.A): `away_mk_mul` (`mk n x * mk e y = mk (n+e) (x*y)`), `away_mk_add`, `away_mk_cast`, `away_mk_zero_two` (`mk 2 0 = 0`).

Evaluation layer (PRIVATE, §7.B–§7.C): `const_eval`, `mk_pow`, `monomial_eval`, `homogeneous_eval_aux`, and the key
- `homogeneous_eval (m) (j) (n) (s) (hs : s ∈ homogeneousSubmodule … n) : MvPolynomial.aeval (quadChartAssign m j) s = Away.mk (quadGrading m) (quadCoverHomogeneousOneQ m j) n (quadQuotientMap m s) (…)` — polynomial evaluation at the ratio assignment = single fraction `q s / f^n`.

Self-fraction + degree lift (PRIVATE, §7.D): **`mk_self_frac (m) (j) : Away.mk (quadGrading m) (quadCoverHomogeneousOneQ m j) 1 (quadQuotientMap m (MvPolynomial.X j)) (quadCoverHomogeneousOneQ m j) = 1`** (i.e. `f / f = 1`); `mk_one_lift` (`mk 1 x = mk 2 (x * f)`); `mk_two_cast`; `sum_mk_two`.

Sum split + core relation (PUBLIC, §7.E):
- `quadForm_sum_split (m) (j) : quadQuotientMap m (MvPolynomial.X j) * quadQuotientMap m (MvPolynomial.X (quadPartner m j)) + ∑ i ∈ univ.erase (quadPairIndex m j), (quadQuotientMap m (X (i.castLE …)) * quadQuotientMap m (X (Fin.mk (2*m+1-i) …))) = 0`
- **`quadPartner_relation (m) (j) : quadChartAssign m j (quadPartner m j) = -(quadChartMap m j (quadPairSum m j))`** — the partner ratio is the negative pair-sum polynomial.

Block identity + bijections (§7.F–§7.H): `quadChartMap_X` (private: `quadChartMap m j (X e) = quadChartAssign m j e`), `quadBlock_identity_var`/`quadBlock_identity` (private), `quadChartMap_surjective`, `quadChartRetracts` (`Localization.awayLift (quadBlockEvalQuot m j) …` with unit witness `quadBlockEvalQuot m j (q (X j)) = 1`), `quadChartRetracts_mk`, **`quadChart_retract (m) (j) (p) : quadChartRetracts m j (quadChartMap m j p) = p`**, `quadChartMap_injective`. Also `quadBlockEval_X_self : quadBlockEval m j (X j) = 1`, `quadBlockEval_X_partner : quadBlockEval m j (X (quadPartner m j)) = -(quadPairSum m j)`, `quadBlockEval_X_free`, `quadBlockEval_quadricForm : quadBlockEval m j (quadricForm m) = 0`, `quadBlockEvalQuot_mk (rfl)`.

### 2.2 The point-level cover + classification (GSTQuadricPointsGate.lean)
Exact statements (see §1.5 digest): `quadricComplexPointImage` (+`_eq`), `quadHomogeneous_pos_mem_span_X`, `quadIrrelevant_le_of_mem_variables`, `quadricComplexPoint_cover`, `quadricComplexPoint_cover_basicOpen`, `quadChartPointSpace` (def above), private `quadBasicOpen_of_avoids` (`hj : q (X j) ∉ y.asHomogeneousIdeal.toIdeal → y ∈ Proj.basicOpen (quadGrading m) (q (X j))`, via pinned `Proj.mem_basicOpen` + `HomogeneousIdeal.mem_iff`), `quadChartPointSpace_equiv`.

### 2.3 The chart sections + readback (GSTQuadricChartSections.lean)
- `quadChartPointSection (m) (j) (f : quadFree m j → ℂ) : ComplexPoint (quadricWorld m) := ⟨quadChartPointHomOf m j (quadChartPointSpaceEval m j f), quadChartPointHomOf_section …⟩` where `quadChartPointHomOf := Spec.map (ofHom h.val) ≫ Proj.awayι (quadGrading m) (q (X j)) (quadCoverHomogeneousOneQ m j) zero_lt_one`.
- **`quadChartPointSection_readback (m) (j) (f) : quadChartPointSpace_equiv m j (quadChartPointOfSection m j (quadChartPointSection m j f) (quadChartPointSection_preimage m j f)) = f`** — proof: `quadChartReading_of_quadChartPointHomOf` identifies the reading with `quadChartEvalRingHom m j f`, then `quadChart_retract` + `aeval_X` closes coordinatewise.
- Supporting: `quadChartPointSection_mem_basicOpen`, `quadChartPointSection_preimage`, `quadChartPointSection_avoids`, `quadChartLeg_awayι` (`quadChartLeg m j p hpre ≫ Proj.awayι … = p.1`), `quadChartReading_mem` (∀ c, reading (quadChartRingHom m j c) = c), `quadChartLeg_eq_of_quadChartPointHomOf` (mono-cancel on awayι).

### 2.4 The three DRAFT-GAPs — tool inventory per gap

**(A) `quadChartAssign m j j = 1` (self-ratio).**
Bearing lemmas:
- `mk_self_frac` (GSTQuadricSmoothness:832, PRIVATE) — is EXACTLY `q (X j)/q (X j) = 1` in `Away` form; `quadChartAssign m j j` is by definition `Away.mk (quadGrading m) (quadCoverHomogeneousOneQ m j) 1 (quadQuotientMap m (MvPolynomial.X j)) (quadX_mem_smul_one m j)`. The membership proofs differ (`quadCoverHomogeneousOneQ m j` vs `quadX_mem_smul_one m j`) — both prove `q (X j) ∈ quadGrading m (1 • 1)` where `1 = 1 • 1` needs `nsmul_one_eq` collapse — so the gap is discharged by `mk_self_frac` modulo a `away_mk_cast`/`mk_two_cast`-style membership transport (or by restating `mk_self_frac` at the `quadX_mem_smul_one` proof). No new math.
- `quadBlockEval_X_self` (`quadBlockEval m j (X j) = 1`) and `quadChartBlock_identity_var`'s `j`-branch (`map_one` + `mk_self_frac.symm`) — the composite identity already uses the self-ratio.
- `quadIsLocElem_self` (ChartSections:166, private) — the same `f/f = 1` law in `isLocalizationElem` clothing.
- VERDICT: gap (A) is a restatement/transport of the green `mk_self_frac`; zero new mathematics, a membership-proof-cast battle at most.

**(B) `quadChartEval_isotropic` (chart's form isotropy / the partner relation at the cone level).**
Bearing lemmas:
- `quadPartner_relation` (PUBLIC, smoothness:973): the chart-ring identity `q (X j')/q (X j) = -(chartMap (pair sum))`.
- `quadForm_sum_split` (PUBLIC): the quotient-level split of the form (the degree-2 identity `q(X j)q(X j') + ∑ free products = 0`).
- `quadBlockEval_quadricForm` / `quadBlockEval_mem_quadIdeal` / `quadBlockEval_pairIndex_product`: the retraction kills the form.
- `quadricCone_eval_e_zero` + `quadricEZero_partner` (Analytification:72–99): the witness-isotropy evaluation (`aeval e₀ (quadricForm m) = 0`, no case analysis).
- `quadricCone` membership (`MvPolynomial.aeval x (quadricForm m) = 0`) — the cone's defining isotropy.
- MISSING PIECE for G0: an "evaluation commutes with chart reading" bridge — i.e. that a chart point `h : quadChartPointSpace m j` evaluated on the partner/self fractions reproduces `quadricForm m = 0` as the isotropy constraint on the `quadFree` coordinates (the statement named `quadChartEval_isotropic` does NOT exist in any file read). The green ingredients (`quadPartner_relation` + `homogeneous_eval` + `quadChartPointSpace_equiv`) compose to it, but the composite lemma is unwritten. This is the substantive half of the gate-equiv assembly battle.
- VERDICT: gap (B) has NO direct tool; it needs a new lemma (expected shape: for `h : quadChartPointSpace m j` with coordinates `f = (quadChartPointSpace_equiv m j) h`, the induced `quadFree`-assignment satisfies the pair-sum relation, i.e. `f (partner slot) = -(aeval f (quadPairSum))` — the specialization of `quadPartner_relation` along `h`). Building blocks are green; the composition is the new battle.

**(C) membership↔reading iff (chart membership of a complex point ↔ the induced reading is a chart point / the section round-trip).**
Bearing lemmas:
- `quadChartReading_mem` (ChartSections:369): ∀ c, `quadChartReading m j p hpre (quadChartRingHom m j c) = c` — the READING side (every reading of a genuine section IS a chart point).
- `quadChartPointOfSection` (ChartSections:430): packages reading + `_mem` into `quadChartPointSpace m j`.
- `quadChartPointSection_readback` (ChartSections:487): the CONSTRUCTED direction round-trips (`ComplexPoint → chart point → quadFree → ℂ` is identity on constructed points).
- `quadChartPointSection_preimage` / `_mem_basicOpen` / `_avoids`: the constructed section lands in its own chart.
- `quadricComplexPoint_cover_basicOpen` (PointsGate:191): every point lies in SOME chart — the membership side's existence half.
- MISSING PIECE for G0: the CONVERSE readback — for an ARBITRARY `p : ComplexPoint (quadricWorld m)` with `hpre`, that `quadChartPointSection m j ((quadChartPointSpace_equiv m j) (quadChartPointOfSection m j p hpre))` equals `p` (point-level equality of complex points through the chart), plus chart-overlap coherence (`j`-vs-`j'` compatibility of the two readings). Neither exists in these files; the finite-line template (`GSTFiniteLinePointsGateDischarge*` / `GSTFiniteLineAnalytification`, CI-green, cited everywhere) is the transposition source, and the orchestrator-read `GSTQuadricPointsGateDischarge.lean` is presumably where this battle currently lives.
- VERDICT: gap (C) has the two halves of the iff separately (membership → reading: `quadChartReading_mem`+cover; constructed reading → point: `quadChartPointSection`), but the ARBITRARY-point round-trip and the overlap coherence are unwritten in the 18 files read here.

---

## SECTION 3 — THE W BATTLE (CRITICAL)

### 3.1 The involution (GSTQuadricRulingInvolution.lean) — ALL GREEN, kernel-stamped

Index level: `quadSwapFn (m) : Fin (2*m+2) → Fin (2*m+2) := fun a => ⟨2*m+1 - a.val, _⟩`; `quadSwapEquiv (m) : Fin (2*m+2) ≃ Fin (2*m+2)` (toFun = invFun = quadSwapFn); `quadSwapEquiv_sq : σ (σ a) = a`; `quadSwapEquiv_symm : σ⁻¹ = σ`; `quadSwapEquiv_castLE (i) : σ (i.castLE) = Fin.mk (2*m+1-i)`; `quadSwapEquiv_mk (i) : σ (Fin.mk (2*m+1-i)) = i.castLE`.

Ring level: `quadRingSwapHom (m) : quadRing m ≃ₐ[ℂ] quadRing m := MvPolynomial.renameEquiv ℂ (quadSwapEquiv m)`; `quadRingSwapHom_X : σ (X j) = X (σ j)`; `quadRingSwapHom_X_val : σ (X j) = X (Fin.mk (2*m+1 - j.val))`; `quadRingSwapHom_sq : σ (σ t) = t`; **`quadRingSwapHom_quadricForm (m) : quadRingSwapHom m (quadricForm m) = quadricForm m`** (pairwise invariance); `quadRingSwapHom_mem_homogeneousSubmodule`; `quadRingSwapHom_mem_quadIdeal`.

Quotient level: `quadQuotientSwapLift₀ := (quadQuotientMap m).comp (quadRingSwapHom m).toAlgHom`; `quadQuotientSwapLift := Ideal.Quotient.liftₐ (quadIdeal m) quadQuotientSwapLift₀ …`; `quadQuotientSwapLift_mk (rfl) : σ (class t) = class (σ t)`; `quadQuotientSwapLift_sq_apply : σ (σ x) = x`; `quadQuotientSwapHom (m) : quadQuotient m ≃+* quadQuotient m` (invFun = itself); `quadQuotientSwapHom_sq_apply`.

Graded level: `quadGradingSwapHomogeneous (m) (n) (hx : x ∈ quadGrading m n) : quadQuotientSwapHom m x ∈ quadGrading m n`;
```lean
noncomputable def quadSwapGraded (m : ℕ) : quadGrading m →+*ᵍ quadGrading m where
  toRingHom := (quadQuotientSwapLift m).toRingHom
  map_mem := fun {i x} hx => …
```
`quadSwapGraded_apply (m) (x) : quadSwapGraded m x = quadQuotientSwapHom m x := rfl`; **`quadSwapGraded_sq (m) : (quadSwapGraded m).comp (quadSwapGraded m) = GradedRingHom.id (quadGrading m)`**; `quadSwapGraded_surjective`; `quadSwap_irrelevant_le (m) : HomogeneousIdeal.irrelevant (quadGrading m) ≤ HomogeneousIdeal.map (quadSwapGraded m) (HomogeneousIdeal.irrelevant (quadGrading m))`; `quadSwapGraded_gradedZero_algebraMap` (constants fixed).

Scheme level: private `map_id_of_eq`; `quadricRulingInvolution_over_base (m) : Proj.map (quadSwapGraded m) (quadSwap_irrelevant_le m) ≫ quadricStructureMap m = quadricStructureMap m`; `quadricRulingInvolution_hom_sq (m) : Proj.map … ≫ Proj.map … = 𝟙 (quadricScheme m)`; **`noncomputable def quadricRulingInvolution (m : ℕ) : ComplexSchemeEndomorphism (quadricWorld m) where hom := Proj.map (quadSwapGraded m) (quadSwap_irrelevant_le m); over_base := quadricRulingInvolution_over_base m`**; **`quadricRulingInvolution_sq (m) : (quadricRulingInvolution m).hom ≫ (quadricRulingInvolution m).hom = 𝟙 (quadricWorld m).X`**; **`quadricRulingInvolution_isIso (m) : IsIso (quadricRulingInvolution m).hom`**.

### 3.2 The action links (GSTQuadricRulingAction.lean) — ALL GREEN
- LINK 1: `quadricRulingInvolution_mono` (continuity ⇒ specialization-monotone, local `specializationOrder` instance); `quadricRulingInvolution_apply_apply (m) (x) : σ (σ x) = x`; `quadricRulingInvolution_reflect`; `quadricRulingInvolution_strictMono`; `quadricRulingInvolution_strictReflect`; **`quadricRulingInvolution_coheight (m) (x) : Order.coheight ((quadricRulingInvolution m).hom x) = Order.coheight x`** (via pinned `Order.coheight_eq_of_strictMono`, witness `σ (σ b)`).
- LINK 2: `quadricRulingInvolution_residueFieldMap_bijective`; **`quadricRulingInvolution_pointResidueWeight (m) (x) : pointResidueWeight (quadricRulingInvolution m).hom x = 1`** (`finrank_eq_one_iff_of_nonzero'` on the surjective residue map).
- LINK 3 (dual-pair layer, generic): `quadricSwapOperatorOf (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X := LinearMap.smulRight g α + LinearMap.smulRight f β`; `quadricSwapOperatorOf_apply : T v = g v • α + f v • β`; `quadricSwapOperatorOf_α (hfa : f α = 1) (hga : g α = 0) : T α = β`; `quadricSwapOperatorOf_β (hfb : f β = 0) (hgb : g β = 1) : T β = α`; `quadricSwapOperatorOf_swap (…) (a b) : T (a • α + b • β) = b • α + a • β`; `quadricSwapOperatorOf_mem_span` (stability of `span ℚ (range ![α,β])`).
- LINK 3 (quadric layer): **`quadricSwapOperator (m) (A) (α β) (hαβ) : RationalSingularCohomology A (2*m) →ₗ[ℚ] RationalSingularCohomology A (2*m) := quadricSwapOperatorOf α β (Classical.choose (exists_pair_functionals hαβ)).1 (Classical.choose …).2`**; `quadricSwapOperator_functionals` (the chosen dual pair + defeq bridge); `quadricSwapOperator_α : T α = β`; `quadricSwapOperator_β : T β = α`; `quadricSwapOperator_swap (a b) : T (a • α + b • β) = b • α + a • β`; `quadricSwapOperator_mem_span` (middle-span stability).

### 3.3 Route C (GSTQuadricRulingWordRouteC.lean) — DRAFT, NOT COMPILED
The gates targeted: `(W : RealizedCorrespondenceWord …)`, `(W_hodge)`, `(hconj)` of `quadric_world_hodge_closure` (GSTQuadricHodgeData.lean:983–1001) / `quadric_world_hodge_closure_of_gates` (FinalAssembly:198–248).

**§0 gates + green reductions:**
- `private noncomputable def quadricRulingPush (m) : codimensionCycles (quadricWorld m).X m →ₗ[ℚ] … := smoothProjectiveNativePushforward (quadricWorld m) (quadricRulingInvolution m).hom m` (the σ_* shim; pushforward machinery from GSTClassicalHodgeProjectivePointTransport.lean:141/188/221).
- **`def QuadricRulingSeedSwap (m) (Z_A Z_B : codimensionCycles (quadricWorld m).X m) : Prop := quadricRulingPush m Z_A = Z_B ∧ quadricRulingPush m Z_B = Z_A`** — the redesign's single named gate.
- **`def QuadricRulingPointSwap (m) : Prop := (quadricRulingInvolution m).hom (quadricRulingPointA m) = quadricRulingPointB m ∧ (quadricRulingInvolution m).hom (quadricRulingPointB m) = quadricRulingPointA m`** — THE DRAFT-GAP (unproved; the route is mapped in the docstring: point-action receipt `((quadricRulingInvolution m).hom x).asHomogeneousIdeal = x.asHomogeneousIdeal.comap (quadSwapGraded m)` — the `finiteLineCycle_apply_ideal` rfl coe-chain at `Proj.map (quadSwapGraded m)`; the ideal exchange `comap (quadSwapGraded m) (A-side ideal) = B-side ideal` via the index exchange `j > m ↦ 2m+1-j ≤ m` + `quadSwapGraded_sq`; point determination via a quadric twin of `projectiveSpectrum_ext` (GSTFiniteLinePointAlgebra.lean:789-797), which also does not exist yet).
- `quadricRulingPush_pointCycle (m) (x : CodimensionPoint (quadricWorld m).X m) : quadricRulingPush m (codimensionPointCycle … x) = codimensionPointCycle … ⟨(quadricRulingInvolution m).hom x.1, (quadricRulingInvolution_coheight m x.1).trans x.2⟩` (consumes LINK 1 + LINK 2 + `nativePointPushforward_eq`).
- `quadricRulingPush_pointCycle_sq` (σ_* σ_* = id on point cycles; the identity half).
- **`quadricRulingSeedSwap_of_pointSwap (m) [NeZero m] (hlat : GSTQuadricSeeds.QuadricRulingLattice m) (hpt : QuadricRulingPointSwap m) : QuadricRulingSeedSwap m (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat)`** — GREEN-given-the-gate (each seed is `codimensionPointCycle` at its ruling generic point, Seeds:455-462).

**§1–§2 the C-class and C-data:** `quadricRulingOneFunctional (m) (Z_A Z_B) (hZAB) : … →ₗ[ℚ] ℚ := (exists_pair_functionals hZAB).choose.1` (φ; reads `1` on `Z_A`, `0` on `Z_B` — `quadricRulingOneFunctional_seedA/_seedB`); **`quadricMiddleCycleClassC (m) [NeZero m] (A) (α β) (Z_A Z_B) (hZAB) (hswap) : codimensionCycles (quadricWorld m).X m →ₗ[ℚ] RationalSingularCohomology A (2*m)`** with value `classC Z := φ Z • α + φ (σ_* Z) • β` (`quadricMiddleCycleClassC_apply`, rfl); `quadricMiddleCycleClassC_seedA : classC Z_A = α` (uses `hswap.1` + φ-seed equations); `quadricMiddleCycleClassC_seedB : classC Z_B = β` (uses `hswap.2`); `quadricHodgeDataC` (verbatim twin of `quadricHodgeData` with the C-class in the middle slot; bigrading UNCHANGED); `quadricHodgeDataC_cycleClass_middle`; `quadricHodgeDataC_middleFiber` (= span of ![α,β], verbatim twin).

**§3–§7 the word (all UNCONDITIONAL at the C-data):** `quadricRulingSwapLetter_realizes` (the pointwise class square `classC (σ_* Z_x) = T (classC Z_x)` is an IDENTITY — the historical blocker closed by the σ-conjugate second coordinate + `quadricRulingPush_pointCycle_sq` + `quadricSwapOperator_swap`); `quadricRulingSwapLetterC : RealizedFiniteClosedCorrespondence …` (geometry := `FiniteClosedCorrespondence.graphCorrespondence (quadricRulingInvolution m)`, cohomologyOperator := `quadricSwapOperator m A α β hαβ`, NO spine); `quadricRulingSwapWordC := quadricOneLetterWord (quadricRulingSwapLetterC …)`; `quadricRulingSwapWordC_operator` (word operator = swap operator); `quadricRulingSwapWordC_hodge` (W_hodge: middle-fiber stability); `rulingSwapLetter_coord` (u ↦ (u.2,u.1) by rfl, at `rulingSwapLetter : RulingCycle →ₗ[ℚ] RulingCycle := (LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)` from GSTHigherDimensionalStressTest.lean:327-331); `quadricRulingSwapWordC_hconj` (hconj: conjugation identity through `quadricMiddleAtlas`, closed via `quadricMiddleLine_surjective` + `LinearEquiv.symm_apply_apply`); `quadricRulingSwapWordC_gates` (the W-triple existential discharge).

**What remains in Route C:** ONLY `QuadricRulingPointSwap` (the ideal-exchange battle) and its green-given reduction `quadricRulingSeedSwap_of_pointSwap`. Plus the file itself is DRAFT-NOT-COMPILED (needs a CI lane at merge; receipts list at :772–808). The merge plan: replace `quadricMiddleCycleClass` by `quadricMiddleCycleClassC` inside `quadricHodgeData`'s cycleClass field, thread the `hswap` binder; the closure re-runs verbatim (its proof consumes only `quadricMiddleCycleClassC_seedA`).

### 3.4 Primitive ruling geometry (GSTQuadricPrimitiveRulingGeometry.lean)
- **`abbrev RulingCycle := ℚ × ℚ`** (HERE, :42).
- **`rulingA`/`rulingB`: `rulingA : RulingCycle := ((1 : ℚ), (0 : ℚ))` is defined in GSTHigherDimensionalStressTest.lean:336 (NOT in this file); `rulingB` DOES NOT EXIST in the repo** — the B-direction is always spelled inline as `(0,1)` or via `rulingSwapLetter rulingA`. (The middle-atlas seed theorem `quadricMiddleAtlas_seedA` reads α ↦ `rulingA`; the β seed equation `quadricMiddleAtlas` reading β ↦ `(0,1)` is implicit through the line's coordinates.)
- `def intersection (m) (u v) : ℚ := if Even m then u.1*v.1 + u.2*v.2 else u.1*v.2 + u.2*v.1`; `ampleMiddle := (1,1)`; `primitiveRuling := (1,-1)`; key theorems: `primitive_orthogonal_to_ample`, `primitive_self_intersection` (= 2 / −2), `primitive_self_intersection_ne_zero`, `primitive_test_eq_coordinate_sum` (`intersection m ampleMiddle w = w.1 + w.2`, parity-independent), `primitive_iff_ruling_antisymmetry` (`primitive ↔ w.2 = -w.1`), `constructPrimitiveRulingCycle` (+correct/primitive), `every_middle_rational_class_from_two_rulings`. Plus the blowup/mixed-birth/second-world/parallel-birth coordinate algebras (§1.16 digest) — these are the experimental sector, not consumed by the closure chain.

---

## SECTION 4 — THE MIDDLE PAIR

### 4.1 The gate (GSTQuadricMiddlePair.lean §1)
```lean
def QuadricMiddleHomology (m : ℕ) : Prop :=
  ∃ zA zB : (singularChainsOf (quadricSpace m)).X (2 * m),
    ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).g zA = 0 ∧
    ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).g zB = 0 ∧
    ∀ (r s : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • zA + s • zB → r = 0 ∧ s = 0
```
(zA zB closed degree-2m cycles of the honest cone-quotient space; NO rational combination is a boundary — the primitive rank-2 input.)

### 4.2 The separators (GSTQuadricMiddlePair.lean §2) — GREEN
```lean
theorem quadricMiddle_separatorA (m : ℕ)
    {zA zB : (chainShortComplex (quadricSpace m) (2 * m)).X₂}
    (hsep : ∀ (r s : ℚ) (w : (chainShortComplex (quadricSpace m) (2 * m)).X₁),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • zA + s • zB → r = 0 ∧ s = 0) :
    ∃ φA : (chainShortComplex (quadricSpace m) (2 * m)).X₂ →ₗ[ℚ] ℚ,
      (∀ w, φA (…f w) = 0) ∧ φA zA = 1 ∧ φA zB = 0
```
(`quadricMiddle_separatorB` the mirror: `φB zB = 1 ∧ φB zA = 0`.) Engine: `exists_linearFunctional_separating_submodule` on the boundary quotient `X₂ ⧸ range f`, pulled back along `Submodule.mkQ` and scaled; the pair law is consumed exactly once per separator at `(-1, t)` / `(t, -1)`.

### 4.3 The wrapped pair + independence (GSTQuadricMiddlePairPart2.lean) — GREEN
- §1 privates: `cochain_add_apply`, `cochain_smul_apply` (the Hom-module reading-linearity at the carrier's own operations — the ONE honest linear-algebra input ML-2 dodged).
- **`theorem quadricMiddlePair_of_middleHomology (m : ℕ) [NeZero m] (hM : QuadricMiddleHomology m) : ∃ α β : singularCohomologyOf (quadricSpace m) (2 * m), LinearIndependent ℚ ![α, β]`** — the wrapped classes are `(dualHomologyIso (quadricSpace m) (2*m)).inv.hom (Submodule.mkQ (range moduleCatToCycles) ⟨wrapCochain (quadricSpace m) (2*m) φA, hmemA⟩)` and the φB-mirror; independence assembly: relation `g 0 • α₀ + g 1 • β₀ = 0` pushed through the linear iso, reassembled as one quotient image, pulled back along `moduleCatToCycles`; coboundary reads 0 on cycles (`dual_eval` + closedness `hzA/hzB`); separator readings isolate both coefficients; `Fintype.linearIndependent_iff` closes. Consumes: `quadricMiddle_separatorA/B`, `wrapCochain`/`wrapCochain_cocycle`/`wrapCochain_hom`/`dualHomologyIso`/`dualSc_f`/`dualSc_g`/`sc_f`/`sc_g`/`upNext_eq_downPrev`/`upPrev_eq_downNext`/`dual_eval` (all from GSTNonzeroCohomologyOfHomology + GSTSingularCohomologyMaps).
- **`theorem quadricMiddlePair_gate (m : ℕ) [NeZero m] (G0 : QuadricPointsGate m) (hM : QuadricMiddleHomology m) : ∃ α β : RationalSingularCohomology (quadricAnalytificationOfGate m G0) (2 * m), LinearIndependent ℚ ![α, β]`** — the capstone's exact `(α β hαβ)` spelling, via the definitional carrier bridge (`singularCohomologyOf A.space n = RationalSingularCohomology A n`, rfl).

**Inputs needed:** exactly `QuadricMiddleHomology m` (+ `G0` for the gate form). The homology fact is the deep honest input — the corpus has NO quadric homology engine (council verdict, MiddlePair header :51-54); the G3/`QuadricLiveHomology` front (FinalAssembly:96) is the sibling named gate, discharged-to-none so far.

---

## SECTION 5 — THE Z FAMILY

### 5.1 GSTQuadricTruncationTower.lean (complete def/theorem list)
- `def quadLinearKept (m : ℕ) (p : ℕ) : Fin (2 * m + 2) → Prop := fun i => (i : ℕ) < p + 1` (+ DecidablePred instance) — the first `p+1` variables kept (isotropic head-side family).
- `theorem quadLinearKept_top (m) : quadLinearKept m m = quadSideA m := rfl` — the ruling side A is the top case.
- `theorem quadLinearKept_isotropic (m) {p} (hp : p ≤ m) : QuadSideIsotropic m (quadLinearKept m p)` (partner `2m+1-i` of a kept index is `> 2m-p ≥ m ≥ p`, outside).
- `noncomputable def quadLinearPoint (m) (p) (hp : p ≤ m) : quadricScheme m := quadSidePoint m (quadLinearKept m p) (quadLinearKept_isotropic m hp) ⟨0, by omega⟩ (by show (0:ℕ) < p + 1; omega)` — the generic point of the linear p-space `L_p ⊂ L_A ⊂ Q_{2m}` (consumes `quadSidePoint` from Seeds:325).
- **`def QuadricLinearLattice (m : ℕ) : Prop := ∀ p : ℕ, ∀ hp : p ≤ m, Order.coheight (quadLinearPoint m p hp) = p`** — THE GATE (the truncation lattice; "the same chain battle as the ruling lattice — the ruling is the p = m case; the upper bound is the isolated gate, the lower bound is the explicit comap chain of the ruling-lattice route").
- **`noncomputable def quadricZLinear (m) (Q : QuadricLinearLattice m) {p} (hp : p ≤ m) : codimensionCycles (quadricWorld m).X p := codimensionPointCycle (quadricWorld m).X p ⟨quadLinearPoint m p hp, Q p hp⟩`** — the unit cycle at the truncation point.
- **`theorem quadricZLinear_ne_zero (m) (Q : QuadricLinearLattice m) {p} (hp : p ≤ m) : quadricZLinear m Q hp ≠ 0`** — via green `GSTFiniteLinePointAlgebra.codimensionPointCycle_ne_zero`.

**GREEN vs GATED:** nonvanishing is GREEN-given-the-lattice; the lattice `QuadricLinearLattice` itself is a NAMED GATE (unproved). Note the coverage hole: this tower supplies Z only at `p ≤ m` (low weights). The closure needs `Z p ≠ 0` at ALL live weights `p ≤ 2m, p ≠ m`, i.e. also the mirror family `m < p ≤ 2m` (the `quadSideB`-side truncations, presumably by symmetry — not present in this file). Nothing here handles the top half.

### 5.2 The world objects (GSTQuadricWorld.lean + GSTQuadricRing.lean)
- `quadricWorld m : SmoothProjectiveComplexScheme := ⟨quadricScheme m, quadricStructureMap m, quadric_smoothness m, ⟨2*m+1, quadricEmbedding m, quadric_closedImmersion m, quadricEmbedding_over_base m⟩⟩` — quadricSpace per se is the ANALYTIFICATION's `quadricSpace m : TopCat := TopCat.of (QuadricSpace m)` (Analytification:168), NOT a scheme; the scheme is `quadricScheme m := Proj (quadGrading m)`.
- Ring layer (GSTQuadricRing): `quadRing m := MvPolynomial (Fin (2*m+2)) ℂ`; `quadQuotient m := quadRing m ⧸ quadIdeal m`; `quadQuotientMap m := Ideal.Quotient.mkₐ ℂ (quadIdeal m)`; `quadIdeal m := Ideal.span {quadricForm m}`; `quadricForm m := ∑ i : Fin (m+1), X (i.castLE …) * X (Fin.mk (2*m+1-i) …)`; `quadGrading m n := Submodule.map (quadQuotientMap m).toLinearMap (homogeneousSubmodule … n)` (exact terms in §1.1).
- GATE-B's Z-inputs at the final assembly (cross-ref FinalAssembly:196-203): `Z : ∀ p, codimensionCycles (quadricWorld m).X p`, `hZne : ∀ p ≤ 2m, p ≠ m → Z p ≠ 0` are FREE binders (any family works, e.g. the assembled truncation family + its mirror, or even a choice-based family — hZne is the honest content); `Z_A := quadricRulingSeedA m G5`, `Z_B := quadricRulingSeedB m G5` with `quadricRulingSeeds_independent m G5` (Seeds:455-483, from G5 = `QuadricRulingLattice m` := coheight of both ruling points = m, Seeds:441-443).

---

## SECTION 6 — THE SCAFFOLD (GSTQuadricClassScaffold.lean)

**§1 H⁰ monogenicity route:**
- `theorem subsingleton_zerothHomotopy_of_pathJoined {X} [TopologicalSpace X] (hpath : ∀ x y : X, Path x y) : Subsingleton (ZerothHomotopy X)`
- `theorem mono_of_pathJoined (m) (A : AnalytificationData (quadricWorld m)) (κ : ∀ p, RationalSingularCohomology A (2*p)) (hκ0 : κ 0 ≠ 0) (hpath : ∀ x y : ↥A.space, Path x y) : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0` — engine: `componentCohomologyZeroEquiv A` (GSTComponentCohomologyZero.lean:492) on the subsingleton component quotient; coefficient = ratio of the two readings.
- **`theorem mono₀_of_gates (m : ℕ) [NeZero m] (A) (κ) (hκne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → κ p ≠ 0) (hpath : ∀ x y : ↥A.space, Path x y) : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0`** — the G2-gate form: `hκne 0 (le) (0 ≠ m from NeZero)` supplies `κ 0 ≠ 0`. [Also `mono₀_of_pathConnectedSpace` — the type-class form via `PathConnectedSpace.somePath`; `span_kappa_zero_eq_top` — the weight-zero `hspan` form for the rank-one atlas.]

**§2 nonvanishing route:** `ne_zero_of_map_ne_zero (f c ≠ 0 → c ≠ 0)`; `ne_zero_of_reading_one (f c = 1 → c ≠ 0)`; `ne_zero_of_section (s.comp r = id → c ≠ 0 → r c ≠ 0)`; `kappa_ne_zero_of_reading (f (κ p) = 1 → κ p ≠ 0)`; **`hκne_of_readings (hread : ∀ p ≤ 2m, p ≠ m → ∃ f, f (κ p) = 1) : ∀ p ≤ 2m, p ≠ m → κ p ≠ 0`** — the wholesale hκne discharge from a reading family.

**§3 independence route:** **`theorem independent_of_pair_readings {X Y} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y] {α β : X} (f g : X →ₗ[ℚ] Y) (fα : f α ≠ 0) (fβ : f β = 0) (gβ : g β ≠ 0) : LinearIndependent ℚ ![α, β]`**; `independent_of_pair_functionals (m) (A) (α β) (f g) (hα : f α = 1) (hβ : f β = 0) (hg : g β = 1) : LinearIndependent ℚ ![α, β]`; **`theorem independent_iff_pair_functionals {X} {α β : X} : LinearIndependent ℚ ![α, β] ↔ ∃ f g : X →ₗ[ℚ] ℚ, f α = 1 ∧ f β = 0 ∧ g β = 1`** — forward is `exists_pair_functionals` (GSTQuadricHodgeData.lean:176-196, the §0 annihilator route through `exists_linearFunctional_separating_submodule`, GSTClassicalHodgeAtomicAnnihilator.lean:36), backward is the reading lemma.

**hαβ machinery chain (for the record):** `not_mem_span_singleton_of_pair` (HodgeData:133) + `linearIndependent_pair_swap` (HodgeData:151) → `exists_pair_functionals` (HodgeData:176) → consumed by: `independent_iff_pair_functionals` (Scaffold), `quadricSwapOperator` (RulingAction:291), `quadricRulingOneFunctional` (RouteC:263), the separators' engine (MiddlePair).

---

## SECTION 7 — TOOL INVENTORY VERDICT (ranked: which existing lemma discharges which DRAFT-GAP)

1. **GAP W·`QuadricRulingPointSwap` (RouteC:186) — NO COMPLETE TOOL; the front's #1 new battle.** Partial tools: `quadSwapGraded` + `quadSwapGraded_sq` (RulingInvolution:306/322 — the graded automorphism and its square, the comap engine), `quadricRulingPointA/_B` + `quadricRulingPointA_asIdeal/_B_asIdeal` (Seeds:396-409 — the points and their ideal readings), `quadricRulingIdealA/_B` (Seeds, the side ideals), `quadSwapEquiv_castLE/_mk` (the index exchange), `quadricRulingInvolution_apply_apply` (RulingAction:95). Missing: (i) the point-action receipt `((quadricRulingInvolution m).hom x).asHomogeneousIdeal = x.asHomogeneousIdeal.comap (quadSwapGraded m)` (finite-line twin `finiteLineCycle_apply_ideal` GSTFiniteLineCycleCorrespondenceAction.lean:164-168); (ii) the ideal exchange `comap (quadSwapGraded m) (ruling ideal A) = ruling ideal B` (twin of `lineGenericIdeal_le_comap_rotate/_rotateInv` :98-148); (iii) a quadric `projectiveSpectrum_ext` (twin of GSTFiniteLinePointAlgebra.lean:789-797). Once (i)–(iii) land, `quadricRulingSeedSwap_of_pointSwap` (RouteC:235, ALREADY WRITTEN green-given-the-gate) + `quadricRulingPush_pointCycle` (RouteC:197, green) discharge `QuadricRulingSeedSwap`, and then the ENTIRE W-triple (`quadricRulingSwapWordC_gates`, RouteC:734) is unconditional at the C-data.
2. **GAP G0·`quadChartEval_isotropic` (B) — NO DIRECT TOOL; composition battle.** Tools: `quadPartner_relation` (Smoothness:973, the chart-ring partner identity), `homogeneous_eval` (Smoothness:817, private, aeval at ratio assignment = single fraction), `quadChartPointSpace_equiv` (PointsGate:228), `quadricCone_eval_e_zero` + `quadricCone` (Analytification:87/103 — the isotropy statement at the cone level). New work: specialize `quadPartner_relation` along a chart point `h` to get the coordinate-level pair-sum constraint on `f = equiv h`, and package "cone membership ↔ chart-point coordinates satisfy the pair-sum relation" as the classification input.
3. **GAP G0·self-ratio `quadChartAssign m j j = 1` (A) — TOOL EXISTS (private): `mk_self_frac` (Smoothness:832).** Only a membership-proof transport is needed (`quadX_mem_smul_one` vs `quadCoverHomogeneousOneQ`, `nsmul_one_eq` collapse; the `away_mk_cast`/`mk_two_cast` pattern). Also `quadIsLocElem_self` (ChartSections:166) is the same law in `isLocalization_elem` form. Cheapest gap of the front.
4. **GAP G0·membership↔reading iff (C) — HALF-TOOLS EXIST.** Reading side: `quadChartReading_mem` (ChartSections:369) + `quadricComplexPoint_cover_basicOpen` (PointsGate:191). Constructed side: `quadChartPointSection` + `quadChartPointSection_readback` (ChartSections:156/487). Missing: arbitrary-point round-trip (`quadChartPointSection m j (equiv (quadChartPointOfSection m j p hpre)) = p`) and chart-overlap coherence; the finite-line discharge files (`GSTFiniteLinePointsGateDischarge*`, CI-green) are the named templates, and the orchestrator-read `GSTQuadricPointsGateDischarge.lean` is where this is being fought.
5. **GATE `QuadricLinearLattice` (TruncationTower:93) — NO TOOL.** Same chain battle as `QuadricRulingLattice` (G5, orchestrator-read, Seeds:441); no coheight engine for the linear points exists in these files. Additionally the tower covers only `p ≤ m`; the mirror family for `m < p ≤ 2m` is entirely absent.
6. **GATE `QuadricMiddleHomology` (MiddlePair:84) — NO TOOL (the deepest).** Corpus has no quadric homology engine; everything downstream (`quadricMiddlePair_of_middleHomology`, `quadricMiddlePair_gate`) is GREEN-given-this-gate. Sibling: `QuadricLiveHomology` (FinalAssembly:96, G3) — likewise undischarged; both need genuine topology of the cone-quotient space (cell decomposition / Morse theory on the quadric, unformalized).
7. **GATE G2 `QuadricSpacePathJoined` (FinalAssembly:88) — GREEN at strike 139 (per HEAD commit ff156f5a "G2 GREEN, kernel-stamped on the standard three"), via the scaffold's `mono₀_of_gates`.** No residual work in the 18 files read.
8. **`quadricRulingWordOfSpine` (RulingWord:86) — DEAD ROUTE, superseded.** Requires a `GeometricCycleClassSpine` instance that does not exist in the corpus (MAP-W verdict; only zero spine + two never-instantiated transports). Route C is the live design; do not invest in the spine.

**Cross-file warnings for the next strikes:** (a) `rulingB` does not exist — any planned statement naming it must use `(0,1) : RulingCycle` or extend the stress-test file; (b) `rulingA`/`rulingSwapLetter` live in `GSTHigherDimensionalStressTest.lean` (not a GSTQuadric* file) — import hygiene; (c) RouteC is DRAFT-NOT-COMPILED — every declaration needs its CI lane at merge; (d) the smoothness file's §7.A–§7.D arithmetic (`away_mk_*`, `mk_self_frac`, `homogeneous_eval`, `mk_one_lift`, `sum_mk_two`, `quadChartMap_X`, `quadBlock_identity*`) is PRIVATE — the G0 battle will need to either re-derive (the `quadChartMap_C_eq` precedent: re-derived verbatim in ChartSections:59) or de-privatize; (e) `quadricZLinear` needs `QuadricLinearLattice` PLUS a top-half mirror family to cover all live weights of `hZne`.
