# W4 — The one-word problem at the ruling projectors

Repo `kyo-oo/HC-PROOF`, branch `glm53/universal-gst-word`. I started at `4c2e4714`; during the task the branch moved to
`d3b23085` (three commits of another worker adding `GLMRulingFold.lean` and extending `GLMSingleWord.lean`). All file:line below are
at `d3b23085`. Of the files I cite, only `GLMSingleWord.lean` changed between the two commits (one `rw` list at :326, a new theorem
inserted at :385-399), so no cited line ≤ 383 moved. Nothing was compiled by me; "kernel-checked" below means the file's own
`#print axioms` / CI job says so.
Target (unchanged): `GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)` (GSTHodgeProofSpine.lean:15-16),
i.e. `∀ p, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (GSTHodgeSingleHypothesisOrbitCore.lean:29-34),
`IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` (KrylovFinale.lean:123-125).
Everything labelled GLM-PROPOSED below is not in the repo and has not been kernel-checked. Nothing here was compiled.

## 0. Verdict

**No.** The ruling letters generate a 4-dimensional algebra isomorphic to M₂(ℚ); every word in it acts through
ONE dual pair `(f, g)` of functionals on ONE pair `(α, β)` of classes and has range inside `span {α, β}`.

* The candidate word `rulingCompositePair` is the single matrix unit `E₁₀ = β ⊗ f`. It is not merely quadratic:
   its constant is `c = f β = 0`, so `W * W = 0` (nilpotent of index 2). Its orbit from `z` is `z, (f z) • β, 0, 0, …`.
* **Fibres served by the candidate word: exactly the rank-2 middle fibre of the quadric at weight `p = m`, from a
   seed whose `α`-coordinate is nonzero (the ruling seed `Z_A`, class `α`).** Not from `Z_B` (orbit `β, 0, 0, …`).
   That fibre is already served unconditionally by the swap word alone (§3, §5).
* On any fibre of rank ≥ 3 the candidate word is never cyclic: a certificate whose word operator is `LinearMap.smulRight f β`
  forces `finrank ℚ (ClassicalHodgeFiber V H p) ≤ 2` (`GLMRulingFold.rank_le_two_of_cyclic_rank_one`, GLMRulingFold.lean:59-66,
  in the repo at `d3b23085`; no finiteness premise on the fibre).
* No word assembled from the ruling letters escapes: on a rank-≥4 fibre never; on rank 3 only a word whose range
   reaches `span {α, β}` (the swap, not the rank-one letters) and only from a seed outside `span {α, β}` (§4.4).

The escape from rank ≤ 2 that the owner's routes use is a SUM of rank-one letters with *distinct* dual pairs
(`successorFold n b b.coord`, §3). At rank 2 that sum is the single ruling letter (`fold_two_eq`); at rank ≥ 3 it is
not a ruling-algebra word. `P₀ + P₁ = id` gives no larger orbit: it is quadratic with `c = 1` and its orbit is `z, z, z, …`.

## 1. Exact Lean statements

Abstract theorem (GLMSingleWord.lean:372-374), Mathlib-only, kernel-checked per the file's `#print axioms` at :441:
```lean
theorem smulRight_span_le (f : F →ₗ[ℚ] ℚ) (β : F) (z : F) :
    Submodule.span ℚ (Set.range (fun n => ((LinearMap.smulRight f β : Module.End ℚ F) ^ n) z)) ≤
      Submodule.span ℚ (Set.range (![z, β] : Fin 2 → F))
```
Feeders: `smulRight_sq` (:357-359) `(smulRight f β) * (smulRight f β) = f β • smulRight f β`;
`span_le_of_quadratic` (:365-368); `pow_mem_of_quadratic` (:330-331); `pow_apply_of_quadratic` (:318-319).
Negative template: `witness_not_cyclic` (:246-260) uses `finrank_span_le_card` + `Fintype.card_range_le` + `finrank_top`.
Contrapositive at `d3b23085`: `finrank_le_two_of_cyclic_smulRight [FiniteDimensional ℚ F] (f β z) (hcyc : span … = ⊤) :
Module.finrank ℚ F ≤ 2` (:386-399).
Mathlib v4.33.0-rc2: `abbrev Module.End R M := M →ₗ[R] M` (Mathlib/Algebra/Module/LinearMap/End.lean:32-33, defeq);
`def smulRight (f : M₁ →ₗ[R] S) (x : M) : M₁ →ₗ[R] M` with `toFun b := f b • x` (End.lean:316-319).

The fold operator and its dual pair (GSTQuadricRulingLetterSupply.lean):
```lean
theorem exists_pair_functionals {X : Type} [AddCommGroup X] [Module ℚ X]            -- GSTQuadricHodgeData.lean:203-206
    {a b : X} (hab : LinearIndependent ℚ ![a, b]) :
    ∃ fg : (X →ₗ[ℚ] ℚ) × (X →ₗ[ℚ] ℚ), fg.1 a = 1 ∧ fg.1 b = 0 ∧ fg.2 a = 0 ∧ fg.2 b = 1
noncomputable def quadricFoldOperatorOf (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X :=   -- :139-140
  LinearMap.smulRight f β
theorem quadricFoldOperatorOf_apply (α β : X) (f g : X →ₗ[ℚ] ℚ) (v : X) :            -- :144-145
    quadricFoldOperatorOf α β f g v = f v • β := rfl
noncomputable def quadricFoldOperator (m : ℕ) (A : AnalytificationData (quadricWorld m))   -- :274-279
    (α β : RationalSingularCohomology A (2 * m)) (hαβ : LinearIndependent ℚ ![α, β]) :
    RationalSingularCohomology A (2 * m) →ₗ[ℚ] RationalSingularCohomology A (2 * m) :=
  quadricFoldOperatorOf α β (Classical.choose (exists_pair_functionals hαβ)).1
    (Classical.choose (exists_pair_functionals hαβ)).2
theorem quadricFoldOperator_fold … (a b : ℚ) : quadricFoldOperator m A α β hαβ (a • α + b • β) = a • β   -- :298-301
theorem quadricFoldOperator_mem_span … (v : …) : quadricFoldOperator m A α β hαβ v ∈ Submodule.span ℚ (Set.range ![α, β])  -- :307-312
```
So the functional is `f := (Classical.choose (exists_pair_functionals hαβ)).1` (the first of the chosen pair; `α` and `g`
are unused by `quadricFoldOperatorOf`), and `f β = 0` is `(Classical.choose_spec (exists_pair_functionals hαβ)).2.1`.
Hence `c = f β = 0`: the ambient fold is nilpotent. Same chosen pair in `quadricProjOperator` (:316-321), `quadricDiagOperator`
(:358-363), `quadricSwapOperator` (GSTQuadricRulingAction.lean:291-296, `= quadricSwapOperatorOf α β f g`, :218-220
`LinearMap.smulRight g α + LinearMap.smulRight f β`).

Ruling projectors (GSTRulingProjectorsRealized.lean; `variable (m) [NeZero m] A κ α β hαβ Z Z_A Z_B hZne hZAB hswap`, :222-230):
```lean
theorem quadricFoldOperator_eq_projSwap_comp_diag (m : ℕ) (A : AnalytificationData (quadricWorld m))   -- :171-177
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :
    ((quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ)).comp
      (quadricDiagOperator m A α β hαβ) = quadricFoldOperator m A α β hαβ
noncomputable def rulingCompositePair (K₀ hK₀ : K₀.RealizesAmbientOnPoints … (quadricDiagOperator m A α β hαβ))   -- :332-347
    (K₁ hK₁ : K₁.RealizesAmbientOnPoints … (quadricProjOperator m A α β hαβ)) :
    CycleClassOperatorPair (quadricWorld m) (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  CycleClassOperatorPair.comp (CycleClassOperatorPair.comp
      (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).operatorPair
      (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).operatorPair)
    (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀).operatorPair
theorem rulingCompositePair_cohomologyOperator … :          -- :357-367
    (rulingCompositePair m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀ K₁ hK₁).cohomologyOperator =
      quadricFoldOperator m A α β hαβ
theorem rulingCompositePair_mem_fiber … (γ : ClassicalHodgeFiber … m) :    -- :377-390  (the `word_hodge` field)
    (rulingCompositePair …).cohomologyOperator γ.1 ∈ rationalHodgeSubspace (…).hodgeBigrading m
theorem rulingCompositePair_fiber … (x : ClassicalHodgeFiber … m) :       -- :406-422
    ((rulingCompositePair …).cohomologyOperator x.1 : …) =
      ((foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) x : …) : …)
theorem rulingProjectors_orthogonal (K₀ hK₀) (K₁ hK₁) :    -- :273-289
    (quadricDiagLetterC … K₀ hK₀).hodgeOperator (quadricDiagLetterC_hodgeCompatible …).comp
      (quadricProjLetterC … K₁ hK₁).hodgeOperator (quadricProjLetterC_hodgeCompatible …) = 0 ∧
    (quadricProjLetterC …).hodgeOperator (…).comp (quadricDiagLetterC …).hodgeOperator (…) = 0
theorem rulingProjectors_partitionOfUnity (K₀ hK₀) (K₁ hK₁) :   -- :303-317
    (quadricDiagLetterC …).hodgeOperator … + (quadricProjLetterC …).hodgeOperator … =
      (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (quadricWorld m) (quadricHodgeDataC …) m))
```
Single-letter realization (the only route into a `RealizedCorrespondenceWord`, see §2.3): `rulingCompositeLetter`
(:587-610) via `RealizedFiniteClosedCorrespondence.comp` (GSTCorrespondenceComp.lean:150-158), gated on the composite
geometries `K' hK'` and `K hK`; `rulingCompositeLetter_cohomologyOperator` (:615-635), `_hodgeCompatible` (:642-661),
`_hodgeOperator` (:673-695) `… .hodgeOperator … = foldLetter (quadricRulingBasis …)`, `_supply` (:713-732).

Letters and basis (GSTQuadricSupplyDischarge.lean):
```lean
def diagLetter (b : Module.Basis (Fin 2) ℚ B) (i : Fin 2) : Module.End ℚ B := (b.coord i).smulRight (b i)   -- :77
def foldLetter (b : Module.Basis (Fin 2) ℚ B) : Module.End ℚ B := (b.coord 0).smulRight (b 1)                  -- :79
def swapLetter (b : Module.Basis (Fin 2) ℚ B) : Module.End ℚ B :=                                              -- :81-82
  (b.coord 1).smulRight (b 0) + (b.coord 0).smulRight (b 1)
theorem basis_coord_dual (b) (i j : Fin 2) : b.coord i (b j) = if i = j then 1 else 0                          -- :84-86
theorem diagLetter_sum_eq_id (b) : diagLetter b 0 + diagLetter b 1 = LinearMap.id                              -- :99-107
theorem fold_two_eq (b) : successorFold 1 b b.coord = foldLetter b                                             -- :89-96
theorem foldLetter_not_mem_diagSwap_span (b) : foldLetter b ∉ Submodule.span ℚ (Set.range ![diagLetter b 0, diagLetter b 1, swapLetter b])  -- :113-152
noncomputable def rulingBasis (α β) (hαβ) (hspan : rationalHodgeSubspace (H.hodgeBigrading p) = Submodule.span ℚ (Set.range ![α, β])) :
    Module.Basis (Fin 2) ℚ (ClassicalHodgeFiber V H p)                                                         -- :209-215
theorem rulingBasis_apply … (i : Fin 2) : ((rulingBasis α β hαβ hspan i : ClassicalHodgeFiber V H p) : …) = (![α, β] : Fin 2 → …) i   -- :218-223
noncomputable def quadricRulingBasis : Module.Basis (Fin 2) ℚ (ClassicalHodgeFiber (quadricWorld m) quadricDatum m) :=
  rulingBasis (V := quadricWorld m) (H := quadricDatum) (p := m) α β hαβ (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap).symm   -- :280-282
```
(The assignment's "diagLetter / quadricBasis / Fin 2 basis": the names in the repo are `quadricRulingBasis` and
`rulingBasis`; there is no `quadricBasis`.)

The fibre and its rank. `abbrev ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)`
(GSTClassicalHodgeFiberedCosmology.lean:44-48; a `Submodule`, so fibre elements are subtypes of the ambient group).
```lean
theorem quadricHodgeDataC_middleFiber (m : ℕ) [NeZero m] … :                      -- GSTQuadricRulingWordRouteC.lean:458-476
    ClassicalHodgeFiber (quadricWorld m) (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m =
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
```
Rank: the fibre IS `span {α, β}`, a `Module.Basis (Fin 2) ℚ` of it is `quadricRulingBasis`, so its finrank is exactly 2
(it is ≥ 2 by `hαβ`, ≤ 2 by the basis). There is no repo lemma stating `finrank = 2`; the exact statement is the
span equality above plus the basis. Native seeds at this datum:
`quadricHodgeDataC_cycleClass_middle` (:424-451) `(quadricHodgeDataC …).cycleClass m = quadricMiddleCycleClassC …`;
`quadricMiddleCycleClassC_seedA` (:356-368) `quadricMiddleCycleClassC … Z_A = α`; `_seedB` (:371-383) `… Z_B = β`.
Other quadric weights (`quadricBigrading`, GSTQuadricHodgeData.lean:719-737): `p = m` rank 2; `0 < p ≤ 2m, p ≠ m` the
span of one class `κ p` (rank 1); `p = 0` and `p > 2m` the stash. The quadric has no fibre of rank ≥ 3.

Pulse words (GSTSPulseWord.lean, namespace `GSTPermanentDivision.S`, module-system file):
```lean
def past (x : ℕ → H) (i : ℕ) : Submodule ℚ H := Submodule.span ℚ {y | ∃ j ≤ i, x j = y}       -- :12-13
def respects (x : ℕ → H) (m : ℕ) (A : H →ₗ[ℚ] H) : Prop :=                                    -- :15-16
  ∀ i < m, ∃ q : ℚ, A (x i) - q • x (i+1) ∈ past x i
theorem respects.combine … (h : respects x m A) (g : respects x m B) (k : ℚ) : respects x m (A + k • B)   -- :56-58
theorem advance … (r : respects x m A) (live : ∀ i < m, A (x i) ∉ past x i) (P) (seed : x 0 ∈ P) (step : ∀ y ∈ P, A y ∈ P) :
    ∀ i ≤ m, x i ∈ P                                                                         -- :105-108
```

## 2. The instantiation

### 2.1 Ambient corollary — IN THE REPO at `d3b23085` (GLMRulingFold.lean:31-39, proof term `GLMSingleWord.smulRight_span_le _ β z`)
```lean
theorem quadricFoldOperator_span_le (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m)) (hαβ : LinearIndependent ℚ ![α, β])
    (z : RationalSingularCohomology A (2 * m)) :
    Submodule.span ℚ (Set.range (fun n => ((quadricFoldOperator m A α β hαβ) ^ n) z)) ≤
      Submodule.span ℚ (Set.range (![z, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
theorem hodgeOrbit_val_eq_pow (C : RealizedCorrespondenceKrylovCertificate V H p) (n : ℕ) :        -- :43-53
    (C.hodgeOrbit n).1 = ((realizedWordPair C.word).cohomologyOperator ^ n) (H.cycleClass p C.seedCycle)
theorem rank_le_two_of_cyclic_rank_one (C : RealizedCorrespondenceKrylovCertificate V H p) (f) (β)         -- :59-66
    (he : (realizedWordPair C.word).cohomologyOperator = LinearMap.smulRight f β) (hcyc : C.IsKrylovCyclic) :
    Module.finrank ℚ (ClassicalHodgeFiber V H p) ≤ 2
```
Combined with `rulingCompositePair_cohomologyOperator` (:357-367): the Krylov span of the candidate pair's cohomology operator
from any ambient seed lies in `span {z, β}`. Repo lemmas feeding it: `quadricFoldOperator`/`quadricFoldOperatorOf` (unfold to
`LinearMap.smulRight f β`), `exists_pair_functionals`, `GLMSingleWord.smulRight_sq`, `span_le_of_quadratic`, `pow_mem_of_quadratic`.
`rank_le_two_of_cyclic_rank_one` needs no finiteness premise: `FiniteDimensional.span_of_finite` is unconditional in Mathlib
(LinearAlgebra/FiniteDimensional/Defs.lean:191-201); the finiteness is that of the two-element set `{cycleClass p seedCycle, β}`.

Still GLM-PROPOSED (not in the repo, not kernel-checked) — the nilpotence, i.e. the value of the constant:
```lean
theorem GLM_quadricFoldOperator_sq (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m)) (hαβ : LinearIndependent ℚ ![α, β]) :
    (quadricFoldOperator m A α β hαβ : Module.End ℚ (RationalSingularCohomology A (2 * m))) *
      (quadricFoldOperator m A α β hαβ : Module.End ℚ (RationalSingularCohomology A (2 * m))) = 0
```
Proof plan: `GLMSingleWord.smulRight_sq f β` gives `f β • W`; rewrite `f β = 0` with `(Classical.choose_spec (exists_pair_functionals hαβ)).2.1`, `zero_smul`.
Not needed for the span bound.

### 2.2 Fibre corollary (the orbit the target actually uses)
On the fibre the word is `foldLetter b`, which is *by definition* `(b.coord 0).smulRight (b 1)`:
```lean
theorem GLM_foldLetter_span_le {B : Type*} [AddCommGroup B] [Module ℚ B] (b : Module.Basis (Fin 2) ℚ B) (z : B) :
    Submodule.span ℚ (Set.range (fun n => ((foldLetter b : Module.End ℚ B) ^ n) z)) ≤
      Submodule.span ℚ (Set.range (![z, b 1] : Fin 2 → B)) :=
  GLMSingleWord.smulRight_span_le (b.coord 0) (b 1) z
```
Here `c = (b.coord 0) (b 1) = 0` by `basis_coord_dual b 0 1`, so `foldLetter b * foldLetter b = 0` and the orbit is
`z, (b.coord 0 z) • b 1, 0, 0, …`. At `b := quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap`, `b 1` has value `β`
(`rulingBasis_apply … 1`), and `rulingCompositeLetter_hodgeOperator` (:673-695) identifies the realized single letter's
Hodge operator with `foldLetter b`.

### 2.3 Exactly what remains unproved to kernel-check
1. `quadricFoldOperator m A α β hαβ` must be recognized as `LinearMap.smulRight f β` by `exact`/`show` (delta-unfolding of two
   `noncomputable def`s, :274-279 and :139-140). Expected `rfl`; for `rw`-based proofs an explicit `show` is needed first.
2. `f β = 0` is NOT an open question: it is `(Classical.choose_spec (exists_pair_functionals hαβ)).2.1`. So `c = 0` and the
   word is nilpotent, stronger than the quadratic hypothesis. Which functional: the FIRST component of the chosen dual pair.
3. On the fibre, `b.coord 0` (a basis coordinate from `GSTFiniteLineChartBasis.spanEquiv`) is NOT definitionally the
   restriction of the ambient `f`. Their agreement on the fibre is the content of `foldLaw_apply` (LetterSupply.lean:425-437)
   and is already used by `rulingCompositeLetter_hodgeOperator`. Use §2.2, not §2.1, for the fibre.
4. Orbit bridge: in the repo in value form (`hodgeOrbit_val_eq_pow`, GLMRulingFold.lean:43-53, ambient operator applied to the seed's
   class). Not in the repo: the fibre-operator form `C.hodgeOrbit n = (C.hodgeOperator ^ n) C.seed`; it exists only for
   `OneSidedKrylovCertificate` (`hodgeOrbit_eq_pow`, GSTFieldLetterStrong.lean:244-251). Not needed for the ambient route.
5. **The candidate pair is not a certificate word.** `RealizedCorrespondenceWord V H p := List (ℚ × RealizedFiniteClosedCorrespondence V H p)`
   (Algebra.lean:204-208) and `realizedWordPair` (:256-262) SUMS weighted letters; composition exists only at the pair level
   (`CycleClassOperatorPair.comp`, :243-250). `rulingCompositePair : CycleClassOperatorPair` carries no geometry. The
   composite enters a certificate only as `quadricOneLetterWord (rulingCompositeLetter …)` (GSTQuadricRulingWord.lean:59-63),
   which needs the composite-geometry gates `K' hK'` and `K hK` (the G1/G2/G3 seam of GSTCorrespondenceComp.lean). This is the
   exact remaining hypothesis for the candidate word to serve the target at the quadric middle fibre.
6. Applying the repo obstruction to the candidate word needs exactly one thing: a certificate `C` whose word operator is the fold,
   `he : (realizedWordPair C.word).cohomologyOperator = LinearMap.smulRight f β`. With the word of item 5 this is
   `quadricOneLetterWord_cohomologyOperator` (GSTQuadricRulingWord.lean:67-72) + `rulingCompositeLetter_cohomologyOperator` (:615-635)
   + the unfolding of `quadricFoldOperator`. So the rank-≤2 bound for the candidate word at the target's certificate is gated by the
   same composite geometries as item 5; the rank-2 cyclicity of §3 is GLM-PROPOSED.

## 3. The cases

**Zero fibre (rank 0).** Cyclic for free, no word needed: `exists_cyclic_certificate_of_subsingleton_fiber (hsub : Subsingleton
(ClassicalHodgeFiber V H p)) : ∃ C, C.IsKrylovCyclic` (GSTHypothesisBBHSAssembler.lean:89-98, uses `GSTHodgeProofSpine.zeroWordCertificate`).
The ruling word is irrelevant here. At the quadric residue datum: `quadricResidueDatum_deadChart_certificate` (OrbitLawResidue.lean:469,
`2 * m < p`, via `quadricHodgeData_deadFiber` GSTQuadricHodgeData.lean:1056) and `_zeroChart_certificate` (:503).

**Rank 1 (monogenic).** `exists_cyclic_certificate_of_monogenic_chart (Z) (hZ) (hmono : ∀ x ∈ rationalHodgeSubspace …, ∃ r, x = r •
H.cycleClass p Z) : ∃ C, C.IsKrylovCyclic` (GSTUniversalGenuineClosure.lean:159-171) — the EMPTY word; `isKrylovCyclic_of_monogenic`
(:144-154). Also `emptyWordCertificate_cyclic` (GSTRealizationWeld.lean:192-222) through an atlas `e : fibre ≃ₗ[ℚ] ℚ`. The ruling word
is unnecessary — and cannot even be instantiated: a dual pair needs `LinearIndependent ℚ ![α, β]`, impossible on a rank-1 fibre.

**Rank 2 (the quadric middle fibre `p = m`).** Served twice over.
* Unconditionally in the repo, by the SWAP word alone: `quadricResidueDatum_middleChart_certificate` (OrbitLawResidue.lean:794-803)
  `∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m) (quadricResidueDatum m G3 α β G5 Z hZne) m, C.IsKrylovCyclic`,
  through `quadric_middle_swap_certificate` (GSTRealizationWeld.lean:234-254) and `span_rulingSwapOrbit_eq_top`
  (GSTHigherDimensionalStressTest.lean:370). Orbit `α, β, α, β, …` (`S * S = id`, `swapLetter_sq` CompositionSupply.lean:127-134).
* By the candidate word (GLM-PROPOSED, gated as in §2.3(5)): word `[(1, rulingCompositeLetter …)]`, seed `Z_A`, orbit `α, β, 0, 0, …`,
  span `span {α, β} = ⊤` by `quadricHodgeDataC_middleFiber`. Cyclic iff the seed's `α`-coordinate is nonzero: for `z = a α + b β`,
  `det [z, E₁₀ z] = a²`. From `Z_B`: not cyclic.
* Caveat of record: no file in the repo mentions both `quadricHodgeDataC` and `IsKrylovCyclic`. The repo's rank-2 certificate is at
  `quadricResidueDatum` (the quadric arm of `modelWorldFamily`); the ruling-projector module is stated at `quadricHodgeDataC`. Neither
  datum is `canonicalGenuineFamilyOf inp (quadricWorld m)` (GSTCanonicalGenuineFamily.lean:296-298), the family of the target.

**Rank ≥ 3.** The candidate word is never cyclic (`GLMRulingFold.rank_le_two_of_cyclic_rank_one`, GLMRulingFold.lean:59-66; §2.3(6)).
Owner's routes and what remains, exactly:
* hC2 live disjunct = `LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p` (GSTUniversalGenuineClosure.lean:194-209):
  `∃ S J n b U, (return law) ∧ 3 ^ n < Nat.card (recurrentLabels J.negligible b U) ∧ successorFold n b b.coord ∈ span (range hodgeOperator)`.
  At rank `r ≥ 3`, `n + 1 = r ≥ 3`. `successorFold n b b.coord = ∑ i : Fin (n+1), (b.coord i).smulRight (if i.val + 1 < n + 1 then b ⟨i+1,_⟩ else 0)`
  (GSTPersistentHilbertReturn.lean:20-23) is a sum of `n ≥ 2` rank-one letters with DISTINCT dual pairs `b.coord i`; its orbit from
  `b 0` is `b 0, b 1, …, b n, 0` (`successorFold_generator`, :32-37). It is not a word of the ruling algebra. Remaining: (i) the return
  law, (iii) the successor-fold supply; (ii) the capacity count is discharged generically (ledger R3, :529-533). C-1 supplies the basis `hb`.
* `originalX_cyclic_of_cardinal_capacity` (GSTCardinalTernaryGeometryReturn.lean:74-97) → `strictNativeFrame` (Return.lean:234-249),
  whose word is a linear combination of realized letters (`word_of_mem_realized_span`, GSTHodgeOrbitFrontier.lean:379-386).
* S-2 route: `CanonicalRealizedLetterSupply` (:463-472), `span ℚ (range (fun i => (R i).hodgeOperator (hR i))) = ⊤`.
* What the ruling word supplies toward (iii): only `n = 1`, since `successorFold 1 b b.coord = foldLetter b` (`fold_two_eq`). For `n ≥ 2`, nothing.
* In the owner's pulse language: a quadratic word `W * W = c • W` satisfies `respects x m W` (take `q = 1`) but is dead at the second
  link for every seed (`W (W z) = c • W z ∈ past x 1`), so `advance` yields at most two pulses. Liveness at `m ≥ 2` links needs
  `W^(i+1) z ∉ span {z, W z, …, W^i z}` — a Krylov rank the ruling algebra does not have.

## 4. The 2×2 letter algebra

Coordinates `v = a α + b β ↦ (a, b)`. `P₀ = E₀₀ = α ⊗ f`, `P₁ = E₁₁ = β ⊗ g`, `E₁₀ = β ⊗ f` (the ruling composite),
`E₀₁ = α ⊗ g`, `S = E₀₁ + E₁₀`. Composition is matrix product (outer on the left).

### 4.1 Products (hand-computed; checked symbolically in /tmp/w4/letter_algebra2.py)
`P₀² = P₀`, `P₁² = P₁`, `P₀P₁ = P₁P₀ = 0`, `E₁₀² = E₀₁² = 0`, `E₁₀E₀₁ = P₁`, `E₀₁E₁₀ = P₀`,
`S P₀ = E₁₀`, `P₀ S = E₀₁`, `S P₁ = E₀₁`, `P₁ S = E₁₀`, `S² = id`, `S P₀ S = P₁`,
`P₁ S P₀ = E₁₀` (repo: `offdiag_sandwich`, CompositionSupply.lean:141-148), `P₀ S P₁ = E₀₁`.
The strike's eigenprojector sandwich is `0`: `eigen_sandwich_zero` (:81-94). The algebra is `span {P₀, P₁, E₁₀, E₀₁}`, dimension 4 = M₂(ℚ).

### 4.2 Classification (hand proof; 28,561 words checked exactly, 0 counterexamples)
Write `W = a P₀ + b P₁ + c E₁₀ + d E₀₁` (matrix `[[a, d], [c, b]]`). Then
`W² = [[a² + dc, d(a+b)], [c(a+b), b² + cd]]` and
**`W * W = c • W` for some `c ∈ ℚ` ⟺ `det W = ab − cd = 0` (then `c = a + b = tr W`) OR `W = c • 1`.**
(⟸ direct substitution. ⟹: if `c ≠ 0` or `d ≠ 0`, the off-diagonal entries force `c = a + b`, and the diagonal gives `dc = ab`.
If `c = d = 0`: `a² = λa`, `b² = λb`; `a, b ≠ 0` forces `a = b = λ`.) Equivalently: `W` is a rational multiple of an idempotent.

Quadratic words (rank ≤ 1 or scalar): `0`, `P₀`, `P₁`, `E₁₀` (c = 0), `E₀₁` (c = 0), `k P₀`, `k E₁₀`, …, `P₀ + E₁₀`, `P₀ + E₀₁`,
`P₁ + E₁₀`, `P₁ + E₀₁` (each an idempotent, c = 1), `1 ± S` (c = 2, idempotent `(1 ± S)/2 = swapP₀/swapP₁`), `P₀ + P₁ = 1` (c = 1),
the eigen-sandwich `0`.

### 4.3 Words that are NOT quadratic (`det W ≠ 0`, `W` not scalar)
| word | det | `W²` |
|---|---|---|
| `S` (swap letter) | −1 | `1` |
| `P₀ − P₁` | −1 | `1` |
| `P₀ + S` = `P₀ + E₀₁ + E₁₀` | −1 | `W² − W − 1 = 0` type: `W² = W + 1` |
| `P₁ + S` | −1 | `W² = W + 1` |
| `1 + 2S`; generally `k·1 + S` for any `k ∉ {±1}` (`k = 0` is the `S` row) | `k² − 1` | `k·W + (1 − k²)·1` |
| `S + (P₀ − P₁)` | −2 | `2·1` |
| `1 + E₁₀`, `1 + E₀₁` | 1 | `(W − 1)² = 0` (unipotent; covered by `pow_mem_of_sub_sq`, not by `smulRight_span_le`) |
| `P₀ + 2 P₁`, any `diag(a, b)`, `a ≠ b`, `ab ≠ 0` | `ab` | diagonalizable, two eigenvalues |

General form: all `a P₀ + b P₁ + c E₁₀ + d E₀₁` with `ab − cd ≠ 0` except `a = b`, `c = d = 0`.

### 4.4 Can sums/products escape the rank ≤ 2 bound?
* `P₀ + P₁ = id` (`diagLetter_sum_eq_id`, `rulingProjectors_partitionOfUnity`): NO. It is quadratic with `c = 1`; its orbit from any
  seed is `z, z, z, …`, Krylov span `ℚ z` (rank 1) — the smallest orbit of all. The only invertible quadratic words are the scalars.
* On the rank-2 quadric middle fibre no word escapes, for a reason independent of the letters: every `W ∈ M₂(ℚ)` satisfies
  `W² = (tr W) W − (det W) 1`, so `Wⁿ z ∈ span {z, W z}` and the Krylov rank is ≤ 2. Cyclic iff `z, W z` are independent.
  Non-quadratic words can be cyclic there (`S` from `α`: orbit `α, β, α, …`); quadratic words can fail (`1`, or `E₁₀` from `β`).
  The bound is the fibre's rank, not an obstruction.
* On a fibre `F` of rank ≥ 3 containing independent `α, β` with a chosen dual pair: every word of the ruling algebra is
  `ι ∘ M_W ∘ π` with `π z = (f z, g z)`, `M_W ∈ M₂(ℚ)`, `ι (a, b) = a α + b β`. Its range is inside `span {α, β}`, so for `n ≥ 1`,
  `Wⁿ z ∈ span {α, β}` and the Krylov span is inside `span {z, α, β}` (rank ≤ 3). Rank-one words (`E₁₀`, `E₀₀`, `E₁₁`, the
  candidate word): range inside `ℚ β` or `ℚ α`, Krylov span inside `span {z, β}` (rank ≤ 2) — never cyclic for rank ≥ 3.
  Caveat: on such `F`, `P₀ + P₁ = f ⊗ α + g ⊗ β` is NOT the identity (it kills every `z` with `f z = g z = 0`); partition of unity
  holds only because the quadric middle fibre is exactly `span {α, β}`.
* The genuine escape is `successorFold n b b.coord`: `n` rank-one letters with distinct dual pairs, summed. `GSTSPulseWord.respects.combine`
  (`A + k • B`) and `realizedWordPair` both permit such sums; at `n = 1` the sum IS the ruling letter, at `n ≥ 2` it is not.
* `(W − c•1)² = 0` words (`pow_mem_of_sub_sq`, GLMSingleWord.lean:119-121) are also rank ≤ 2: e.g. `1 + E₁₀`.

## 5. Cyclicity or spanning supplied under another name

| file:line | name | what it supplies |
|---|---|---|
| GLMSingleWord.lean:372-374, 386-399 | `smulRight_span_le`, `finrank_le_two_of_cyclic_smulRight` | span bound; rank ≤ 2 obstruction |
| GLMRulingFold.lean:31-39, 43-53, 59-66 | `quadricFoldOperator_span_le`, `hodgeOrbit_val_eq_pow`, `rank_le_two_of_cyclic_rank_one` | repo-typed span bound, orbit bridge, rank ≤ 2 obstruction |
| GSTRulingProjectorsRealized.lean:377-390 | `rulingCompositePair_mem_fiber` | fibre stability (the certificate's `word_hodge` field) |
| GSTRulingProjectorsRealized.lean:406-422 | `rulingCompositePair_fiber` | fibre action `= foldLetter` |
| GSTRulingProjectorsRealized.lean:439-470 | `rulingProjectorsComposite_realized` | both projectors + composite realized |
| GSTRulingProjectorsRealized.lean:673-695 | `rulingCompositeLetter_hodgeOperator` | single letter `= foldLetter` |
| GSTRulingProjectorsRealized.lean:713-732 | `rulingCompositeLetter_supply` | discharges `QuadricRulingLetterSupply` from gates |
| GSTQuadricRulingLetterSupply.lean:169-171, 307-312 | `quadricFoldOperatorOf_mem_span`, `quadricFoldOperator_mem_span` | range ⊆ `span {α, β}` |
| GSTQuadricRulingLetterSupply.lean:740-746 | `quadric_supply_of_letterRealized` | `successorFold 1 … ∈ SupplySpan` |
| GSTQuadricRulingLetterSupply.lean:753-764 | `quadric_supplySpan_of_singleCompositeLetter` | same, via the S1 seam |
| GSTQuadricRulingLetterSupply.lean:799-806 | `quadric_offdiag_supply_of_projLetter` | `successorFold 1 … ∈ ComposedSupplySpan` |
| GSTQuadricRulingLetterSupply.lean:812-821 | `quadric_identity_supply_of_letters` | `id ∈ SupplySpan` |
| GSTQuadricSupplyDischarge.lean:44-48 | `SupplySpan` | span of realized Hodge operators |
| GSTQuadricSupplyDischarge.lean:89-96 | `fold_two_eq` | successor fold = fold letter (rank 2) |
| GSTQuadricSupplyDischarge.lean:314-316, 321-326 | `QuadricRulingLetterSupply`, `quadric_supply_of_rulingLetter` | the named letter gate and its supply row |
| GSTQuadricSupplyDischarge.lean:331-337 | `quadric_foldLetter_not_mem_diagSwap_span` | NEGATIVE: fold ∉ span of the three letters |
| GSTQuadricCompositionSupply.lean:141-148, 152-159 | `offdiag_sandwich`, `offdiag_projcomp` | `E₁₀` as a composition |
| GSTQuadricCompositionSupply.lean:171-176, 249-257 | `ComposedSupplySpan`, `quadric_offdiag_supply` | span of compositions |
| GSTSPulseWord.lean:15-16, 56-58 | `respects`, `respects.combine` | permitted words and their sums |
| GSTSPulseWord.lean:70-103 | `one_word` | "a single word reaches every link": `A (x i) ∉ past x i` |
| GSTSPulseWord.lean:105-108 | `advance` | invariant span containing the seed contains all pulses |
| GSTSPulseWord.lean:132-137 | `grow` | pulses grown from the words themselves |
| GSTPersistentHilbertReturn.lean:20-23, 234-249 | `successorFold`, `strictNativeFrame` | `C.IsKrylovCyclic ↔ span (range v) = ⊤` |
| GSTCardinalTernaryGeometryReturn.lean:74-97 | `originalX_cyclic_of_cardinal_capacity` | capacity ⇒ cyclic certificate |
| GSTRealizationWeld.lean:118-128 | `isKrylovCyclic_of_letter_conjugation` | cyclicity transported through an atlas |
| GSTRealizationWeld.lean:192-199 | `emptyWordCertificate_cyclic` | rank-1 cyclicity |
| GSTRealizationWeld.lean:234-250 | `quadric_middle_swap_certificate` | rank-2 cyclicity by the swap word |
| GSTHigherDimensionalStressTest.lean:370 | `span_rulingSwapOrbit_eq_top` | the swap orbit spans the ruling lattice |
| GSTQuadricOrbitLawResidue.lean:220, 469, 503, 631, 794 | `quadricResidueDatum_orbitLaw`, `_deadChart_`, `_zeroChart_`, `_liveChart_`, `_middleChart_certificate` | per-weight certificates at the quadric residue datum |
| GSTQuadricGateRecord.lean:360, 519-525 | `quadricRecordDatum_orbitLaw`, `quadricRecordDatum_middleChart_certificate` | same at the gate record |
| GSTUniversalGenuineClosure.lean:144-154, 159-171 | `isKrylovCyclic_of_monogenic`, `exists_cyclic_certificate_of_monogenic_chart` | rank-1 cyclicity |
| GSTUniversalGenuineClosure.lean:194-209, 277-287, 463-472 | `LiveCapacityChart`, `canonical_live_chart_discharge`, `CanonicalRealizedLetterSupply` | the owner's rank ≥ 2 routes (hypotheses) |
| GSTHypothesisBBHSAssembler.lean:89-98, 116-127 | `exists_cyclic_certificate_of_subsingleton_fiber`, `GSTHypothesis_of_bigradedBetti_and_letter_supply` | dead branch; assembler |
| GSTHodgeOrbitFrontier.lean:379-386 | `word_of_mem_realized_span` | operator in realized span ⇒ a word realizing it |
| GSTFieldLetterStrong.lean:244-251 | `hodgeOrbit_eq_pow` (one-sided certificate only) | orbit = power orbit |
