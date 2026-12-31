# W2-D attack — division / graph transport / N-hole route (Wave 2, pair D, attacker)

Repo `repos/HC-PROOF` at `d3b23085` (branch `glm53/universal-gst-word`); `git diff --stat 7b1d690a d3b23085` touches only GLMRulingFold.lean, GLMSingleWord.lean, lakefile.toml, the GLM workflow and the inventory, so the builder's route file:line references are unchanged. Read-only; nothing executed; import closures by a comment-aware text scan (`/tmp/w2d-atk/closure2.py`, `python3 -I`).

## 0. Verdict on the builder's verdict

1. **Upheld.** `encode (V,p) Z` and `every_packet_has_canonical_holes` produce a packet and its hole coordinates, functions of the cycle `Z` alone (§2). No definition of the route maps a hole operator (`successorFold`, `defectOperator`, `chartRead`, `coefficientFold`), a `Program` or a `CycleClassOperatorPair` to a `RealizedCorrespondenceWord` (§3). The discharge's native output is one cycle per target point with a target-dependent witness: not a word, not one orbit.
2. **Corrected.** The §4 statement printed at W2-D-build.md:231-241 is not the statement proven at GLMPairD.lean:220-246 and is not equivalent to the target: it spans the AMBIENT group `RationalSingularCohomology H.analytification (2*p)`, which forces `range (cycleClass p) = ⊤` (§1). The Lean theorem is correct in its fibre form.
3. **Corrected.** GLMPairD.lean:94 uses a lemma name absent from the pinned Mathlib; :98 rewrites a pattern that does not occur; :43 imports a module outside every lake root (§4).

## 1. The §4 equivalence

Target: `GSTHodgeProofSpine.lean:15-16` `def GSTHypothesis (data : HodgeDataFamily) : Prop := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)`;
`GSTHodgeSingleHypothesisOrbitCore.lean:29-34` `def NativeGSTSingleFoldOrbitLaw (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) : Prop := ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`.

Builder's §4 (GLMPairD.lean:220-234, GLM-PROPOSED, quoted):

```
theorem GSTHypothesis_iff_word_function_first (data : GSTHodgeProofSpine.HodgeDataFamily) :
  GSTHodgeProofSpine.GSTHypothesis data ↔
    ∃ (word : (V : SmoothProjectiveComplexScheme) → (p : ℕ) → RealizedCorrespondenceWord V (data V) p)
      (hword : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ) (alpha : ClassicalHodgeFiber V (data V) p),
        (realizedWordPair (word V p)).cohomologyOperator alpha.1 ∈
          rationalHodgeSubspace ((data V).hodgeBigrading p)),
      ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
        ∃ (Z : codimensionCycles V.X p) (hZ : (data V).cycleClass p Z ∈ rationalHodgeSubspace ((data V).hodgeBigrading p)),
          (⟨word V p, hword V p, Z, hZ⟩ : RealizedCorrespondenceKrylovCertificate V (data V) p).IsKrylovCyclic
```

Field inspection (GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean). The certificate is exactly four components:
`:55 word : RealizedCorrespondenceWord V H p`; `:56-58 word_hodge : ∀ alpha : ClassicalHodgeFiber V H p, (realizedWordPair word).cohomologyOperator alpha.1 ∈ rationalHodgeSubspace (H.hodgeBigrading p)`;
`:59 seedCycle : codimensionCycles V.X p`; `:60-62 seed_hodge : H.cycleClass p seedCycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)`.
`hodgeOperator` (:68-75) uses `word`, `word_hodge`; `seed` (:78-81) uses `seedCycle`, `seed_hodge`;
`:92-96 hodgeOrbit C : ℕ → ClassicalHodgeFiber V H p | 0 => C.seed | n + 1 => C.hodgeOperator (C.hodgeOrbit n)`;
`:123-125 def IsKrylovCyclic (C) : Prop := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤`. The span and the `⊤` live in
`ClassicalHodgeFiber V H p` (= `rationalHodgeSubspace (H.hodgeBigrading p)`, GSTClassicalHodgeFiberedCosmology.lean:44-48), the fibre.

- **⟸ is trivial**: the four components ARE the certificate; `⟨word V p, hword V p, Z, hZ⟩` rebuilt from them is the chosen certificate up to structure eta, so its `IsKrylovCyclic` is the same proposition.
- **⟹ is choice, nothing more**: `choose` one certificate per `(V,p)` and take `.word`, `.word_hodge`, `.seedCycle`, `.seed_hodge`. The word function is `fun V p => (Classical.choose (h V p)).word`: no Hodge class is an argument, but its value at `(V,p)` is the chosen certificate's word, a function of the fibre's Hodge classes in exactly the sense the owner excludes. The equivalence constrains nothing.
- Exact Lean of both directions: §6 `GSTHypothesis_iff_word_function_first_attacker` (first branch ⟹, second ⟸).

**The markdown form is a different proposition.** W2-D-build.md:239-240 closes with `Submodule.span ℚ (Set.range fun n : ℕ => ((realizedWordPair (W V p)).cohomologyOperator)^[n] ((data V).cycleClass p Z)) = ⊤`. Here `cohomologyOperator` is an endomorphism of `RationalSingularCohomology H.analytification (2 * p)` (GSTClassicalHodgeCycleOperatorNaturality.lean:56-58), so the span and `⊤` are AMBIENT. Every word preserves the algebraic range (`…ClosedCorrespondenceAlgebra.lean:265-271 realizedWord_range_stable`), so the ambient orbit lies in `range (H.cycleClass p)` and the ambient form forces `range (H.cycleClass p) = ⊤` (§6 `ambient_cyclic_forces_range_top`): every rational class of degree `2p` is algebraic at every `(V,p)`. That fails for the genuine cycle class of the canonical family (`GSTCanonicalGenuineFamily.lean:252-254`, the `inp.cycleClass` field) on any `V` with a non-algebraic even class (GLM remark, mathematics not a repo lemma: an abelian surface at `p = 1` has `dim H² = 6`, `rank NS ≤ 4`). The correct word-first form is the fibre form, `IsKrylovCyclic` of the rebuilt certificate: the orbit `(C.hodgeOrbit n)` whose underlying class is `((realizedWordPair C.word).cohomologyOperator ^ n) (H.cycleClass p C.seedCycle)` (GLMRulingFold.lean:43-47 `hodgeOrbit_val_eq_pow`). `GSTHypothesis data` does not imply the markdown form.

## 2. The permanent reserve on the ℚ³ witness world

Quotes (GSTPermanentGeometryReserve.lean):
- `:58-59` `def birth (k : Chart) : PermanentSigma →ₗ[ℚ] codimensionCycles k.1.X k.2 := Finsupp.linearCombination ℚ (source k)`
- `:64-68` `def encode (k : Chart) (Z : codimensionCycles k.1.X k.2) : PermanentSigma := by classical; letI : CompactSpace k.1.X := smoothProjectiveCompactSpace k.1; exact (presentationOfNativeCycle k.1.X k.2 Z).sum fun x q => Finsupp.single (some ⟨k,x⟩ : Address) q`
- `:70-71` `theorem birth_encode (k) (Z) : birth k (encode k Z) = Z`; `:84-86` `theorem every_native_cycle_has_permanent_packet : ∀ k : Chart, Function.Surjective (birth k) := fun k Z => ⟨encode k Z, birth_encode k Z⟩`
- `:159-161` `theorem permanent_class_range (k) (H : HodgeBigradedBettiData k.1) : LinearMap.range ((H.cycleClass k.2).comp (birth k)) = LinearMap.range (H.cycleClass k.2)`
- `:579-582` `theorem every_packet_has_canonical_holes {I : Type*} (s : Sigma I) : ∃ (n : ℕ) (label : Fin n → I) (c : HoleCoordinates (canonicalNShape n)), Function.Injective label ∧ Program.holePacket (canonicalNShape n) label c = s`, proved with `:584-589` `T := {i : I // i ∈ s.support}`, `n := Fintype.card T`, `e : T ≃ Fin n := Fintype.equivFin T`, `label j := (e.symm j).1`, `c j := s (label j)`; `:346-353` `canonicalNShape n := { holes := n, channel := fun j => 2*j.val, … }`.
- `GSTCompactNativeCyclePresentation.lean:35-40` `presentationOfNativeCycle X p Z := Finsupp.ofSupportFinite (fun x : CodimensionPoint X p => (Z.1 : AlgebraicCycle X ℚ) x.1) …` and `:61-65` `presentationOfNativeCycle X p (codimensionPointCycle X p x) = Finsupp.single x 1`.

Witness world (GLMSingleWord.lean): `:156 abbrev Wit := Fin 3 → ℚ`; letters `X : 1 ↦ x` (`:159`), `Y : 1 ↦ y` (`:165`), `cl = LinearMap.id` (`:171`). It has no scheme, so `encode` is run on its coordinate model: three codimension-p points `x₀ x₁ x₂` with `codimensionPointCycle xᵢ = Pi.single i 1`, i.e. the cycles `1 = e₀`, `x`, `y` of `:214-222`. Write `aᵢ := some ⟨k, xᵢ⟩ : Address` (`Address := Option GeometricAddress`, `:38-42`).

| cycle `Z` | `encode k Z` | `n` | `label` | hole coordinates `c` | `canonicalNShape n` channels |
|---|---|---|---|---|---|
| `e₀`, `x`, `y` | `Finsupp.single a₀ 1`, `Finsupp.single a₁ 1`, `Finsupp.single a₂ 1` | 1 | `![a₀]`, `![a₁]`, `![a₂]` | `![1]` each | `![0]` |
| `x + y` | `single a₁ 1 + single a₂ 1` | 2 | `(a₁,a₂)` as enumerated | `![1,1]` | `![0,2]` |
| `e₀ + x + y` | `single a₀ 1 + single a₁ 1 + single a₂ 1` | 3 | `(a₀,a₁,a₂)` as enumerated | `![1,1,1]` | `![0,2,4]`; `channelShift = 10·channel = ![0,20,40]` (GSTGraphV2WaveNShapeCompiler.lean:37); `coefficientFold` eigenvalues `2 + channelShift = ![2,22,42]` |
| `αe₀ + βx + γy` | `α • single a₀ + β • single a₁ + γ • single a₂` | `#{i | coeff ≠ 0}` | support, as enumerated | the nonzero coefficients, as enumerated | `![0,2,…,2(n-1)]` |
| `0` | `0` | 0 | `![]` | `![]` | — |

Row 1: `presentationOfNativeCycle e₀ = single x₀ 1` (`:61-65`), its `sum` is one term, `encode k e₀ = single a₀ 1` (§6 `encode_point_cycle`); the support is `{a₀}`, so `n = 1`, `c = fun _ => 1` and `holePacket (canonicalNShape 1) label c = ∑ j : Fin 1, single a₀ 1 = single a₀ 1` (§6 `canonical_holes_of_point_cycle`).

**Dependence.** `c j = (encode k Z) (label j) = (Z.1 : AlgebraicCycle X ℚ) (x_j).1`: the coefficient of `Z` at a codimension-p point. `encode` has no `H` argument (`:64`); `every_packet_has_canonical_holes` has no target argument at all (`{I : Type*}`, `:579`); `hodgeBigrading` and `cycleClass` occur in neither. The hole coordinates depend on the cycle only and are blind to the fibre: the identical `c = ![1]` is produced for `e₀`, for `x`, and for a point cycle on any `V`, whether or not its class spans anything. The hole ORDER is the enumeration `Fintype.equivFin T` (`:586`), not a geometric relation. The only reserve statements that see the fibre are `permanent_class_range` (`:159`, a range identity) and `strictPermanentProgram C` (`:1032`), whose fold is `C.word`.

## 3. The word one would need, and what the N-hole route does not produce

- `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:197-201` `abbrev WeightedRealizedCorrespondence (V) (H) (p) := ℚ × RealizedFiniteClosedCorrespondence V H p`; `:204-208` `abbrev RealizedCorrespondenceWord (V) (H) (p) := List (WeightedRealizedCorrespondence V H p)`.
- `:67-76` `structure RealizedFiniteClosedCorrespondence (V) (H) (p) where geometry : FiniteClosedCorrespondence V | cohomologyOperator : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p) | realizes_on_points : geometry.RealizesAmbientOnPoints (H := H) cohomologyOperator`.
- `GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78` `structure FiniteClosedCorrespondence (V) where carrier : Scheme | intoProduct : carrier ⟶ selfProduct V | closedImmersion : IsClosedImmersion intoProduct | leftFiber_finite : ∀ x : V.X, ({z : carrier | (intoProduct ≫ fst V) z = x} : Set carrier).Finite`.
- `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-237` `def RealizesAmbientOnPoints (K) (T) : Prop := ∀ x : CodimensionPoint V.X p, H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))`.
- `:256-262` `realizedWordPair : RealizedCorrespondenceWord V H p → CycleClassOperatorPair V H p | [] => zero | (q,R) :: W => add (smul q R.operatorPair) (realizedWordPair W)`.

The operators named in the task: `GSTCardinalDefectTermination.lean:119` `successorFold (k : ℕ) : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ)`;
`GSTExoticDefectOperator.lean:105` `defectOperator : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s := (navigationRead s κ).comp ((successorFold s.holes).comp (navigationRead s κ))`;
`GSTHZColumnsDivision.lean:170` `chartRead : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s`; `GSTHodgeWaveAllNHoleReadout.lean:103` `coefficientFold (s) : (Fin s.holes → ℚ) →ₗ[ℚ] (Fin s.holes → ℚ)`; with `HoleCoordinates s := Fin s.holes → ℚ` (waves/GSTNCohomologyV3.lean:27). All are endomorphisms of `Fin n → ℚ`.

| field of the word / certificate | what the N-hole route does not produce |
|---|---|
| `geometry.carrier`, `intoProduct`, `closedImmersion`, `leftFiber_finite` | no scheme over `V × V`; `source k a` (Reserve:48-52) produces point cycles on `V`, not correspondences |
| `cohomologyOperator` on the ambient `H^{2p}` | the hole operators act on `Fin n → ℚ`. Pushing one down as `birth (V,p) ∘ holePacket s label ∘ A ∘ (fun Z j => (Z.1 : AlgebraicCycle _ ℚ) (label j).2)` (definable from Reserve:58 and GSTPersistentDFoldCore.lean:121-123) yields a CYCLE operator whose range lies in `span {source (label j)}`, defined on no cohomology, and dependent on `label`, hence on `Z` |
| `realizes_on_points` | a pointwise identity for EVERY `x : CodimensionPoint V.X p`; the route touches only the finitely many `label j` |
| `word_hodge` (KrylovFinale:56-58) | preservation of `rationalHodgeSubspace (H.hodgeBigrading p)`; no object of the defect/transport/HZ files mentions `hodgeBigrading` |
| `seed_hodge` (KrylovFinale:60-62) | which native cycle has a Hodge class — the Hodge statement; the reserve encodes every cycle indiscriminately |
| `IsKrylovCyclic` (KrylovFinale:123-125) | spanning of the FIBRE by one orbit |

The strongest object the route builds on the original `X` is a `CycleClassOperatorPair`, not a word: `GSTHodgeWaveAllNGeometricLanding.lean:209-214` `OriginalXFrame.toCycleClassOperatorPair (F) : CycleClassOperatorPair V H p where cycleOperator := F.nativeFold | cohomologyOperator := F.bettiFold | cycleClass_natural := F.nativeFold_cycleClass_square`, from the supplied frame `atom`, `nativeDual`, `bettiDual` (:43-45). No repository lemma turns a `CycleClassOperatorPair` into a word (`git grep` for such a bridge: none). Words arise only from `RealizedFiniteClosedCorrespondence` letters via `List`, `++` and `scaleRealizedWord` (GSTHodgeOrbitFrontier.lean:346-374) and `word_of_mem_realized_span` (:379-386), which needs a letter family `R : ι → RealizedFiniteClosedCorrespondence V H p` with `hR : ∀ i, (R i).HodgeCompatible`.

Spanning, even if a word existed. The discharge concludes (GSTOwnerExoticNHole.lean:33-36) `∃ c i z, (∑ j, c j * independentHoleBasis s j i) ≠ 0 ∧ C z = 0 ∧ cl0 ((c i)⁻¹ • R i (Finsupp.linearCombination ℚ letters (packet z))) = x`: one cycle per `x`, the witness `z` depending on `x`. One orbit from one seed spans the fibre only if the fibre is spanned by the classes of that orbit, so the seed is a function of the fibre's Hodge classes — exactly the owner's assembler, `GSTHypothesisBBHSAssembler.lean:137` `rcases hbbh V p (b 0).2 with ⟨Z, hZ⟩` (the seed is a preimage of the first basis vector `b 0`). The reserve's own fold is the identity: Reserve:90-95 `program k H … := GatedPulses.program (cl := H.cycleClass k.2) (source k)` with `GSTPersistentDFoldGraph.lean:120` `nativeFold := fun _ => LinearMap.id`; an identity orbit is constant, so it is cyclic only on fibres of rank ≤ 1 (§6 `cyclic_of_id_operator_finrank_le_one`). The one mechanism in the repository that turns many letters into ONE cyclic word is `GSTHodgeOrbitFrontier.lean:452-488 weight_of_full_realized_span`: it consumes `hfull : span ℚ (range fun i => (R i).hodgeOperator (hR i)) = ⊤` in `Module.End ℚ (ClassicalHodgeFiber V H p)` and compiles the nilpotent shift `b.constr ℚ (fun i => if h : i.val + 1 < d + 1 then b ⟨i.val + 1, h⟩ else 0)` (:462-463) into a word. `successorFold` is the abstract shadow of that shift on `Fintype.equivFin` positions; nothing in the route realises it.

## 4. Name audit of glm/lean/GLMPairD.lean (file not edited)

Method: `git grep -n -E "^(noncomputable )?(def|theorem|abbrev|structure) +NAME"` at d3b23085; `rg` in /tmp/mathlib-src/mathlib4-4.33.0-rc2.

| line | name | result |
|---|---|---|
| 40-43 | imports `GSTHodgeProofSpine`, `GSTOwnerExoticGluing`, `GSTHZColumnsDivision`, `GSTHodgeWaveAllNGeometricLanding` | files exist; the first three are lake roots (lakefile.toml:2137, :2223, :2180). `GSTHodgeWaveAllNGeometricLanding` is in NO lake root's import closure (0 of the quoted roots reach it; its only importers GSTHodgeGSTGeometricGramSource.lean:1 and GSTHodgeGSTUnifiedPrimitiveWaveRank.lean:1 are not roots). Lake builds it on demand; CI has never compiled it |
| 72 | `GSTOwnerExoticGluing.source_birth_of_interface_collision` | GSTOwnerExoticGluing.lean:91-105; arguments `U W e r hr hδ F E B C hF hglue hreturn hwidth x` match; five conjuncts in the conclusion, so `⟨c, i, z, -, -, -, -, hx⟩` (:71) is correctly shaped |
| 69, 184, 196 | `top_unique`, `Submodule.span_le` | Mathlib/Order/BoundedOrder/Basic.lean:173; Mathlib/LinearAlgebra/Span/Defs.lean:82 |
| 85-86, 93, 98 | `GSTHZColumnsDivision.chartRead`, `.chartRead_apply` | GSTHZColumnsDivision.lean:170, :175-176 |
| 85, 89-92 | `GSTNCohomology.NShape`, `GSTNCohomologyV3.independentHoleBasis`, `GSTNCohomologyV3.HoleCoordinates` | waves/GSTNCohomology.lean:74; waves/GSTNCohomologyV3.lean:30, :27; module `waves.GSTNCohomologyV3` is in the closure of `GSTOwnerExoticGluing` and `GSTHZColumnsDivision` |
| **94** | **`ne_of_mul_eq_one_left`** | **WRONG: no such declaration in Mathlib 4.33.0-rc2** (`rg ne_of_mul_eq_one` returns only `Nat.eq_one_of_mul_eq_one_*` uses). Correction: `exact left_ne_zero_of_mul_eq_one hci` (Mathlib/Algebra/GroupWithZero/Basic.lean:136) |
| **98** | `mul_inv_cancel₀ (h i)` | name correct (Mathlib/Algebra/GroupWithZero/Defs.lean:239), but the pattern `κ i * (κ i)⁻¹` does NOT occur in the goal `κ i * ((κ i)⁻¹ * y i) = y i` left by `chartRead_apply`. Correction: `rw [GSTHZColumnsDivision.chartRead_apply s κ _ i, mul_assoc, mul_inv_cancel₀ (h i), one_mul]` |
| 113, 115-117, 127-132, 149, 167 | `GeometricWaveFrame`, `nativeFold`, `nativeCombination`, `nativeCoordinates`, `bettiFold`, `atom`, `nativeCoordinates_nativeCombination`, `nativeFold_cycleClass` | GSTHodgeWaveAllNGeometricLanding.lean:42, :126, :55, :76, :131, :43, :100, :136 |
| 117, 120, 129, 134, 138 | `GSTGraphV2WaveNShapeCompiler.channelShift`, `GSTHodgeWaveAllNHoleReadout.coefficientFold` | GSTGraphV2WaveNShapeCompiler.lean:37; GSTHodgeWaveAllNHoleReadout.lean:103 |
| 125, 127, 139, 153, 169, 172-174 | `pow_zero`, `pow_succ'`, `Module.End.one_apply`, `Module.End.mul_apply` | Mathlib/Algebra/Group/Defs.lean:692, :702; Mathlib/Algebra/Module/LinearMap/End.lean:56, :59 |
| 149, 155, 158, 187, 194, 198 | `LinearMap.range`, `LinearMap.mem_range` | Mathlib/Algebra/Module/Submodule/Range.lean:68 (`namespace LinearMap` at :40) |
| 190-194 | `map_sum`, `Submodule.sum_mem`, `map_smul`, `Submodule.smul_mem` | `map_sum`/`map_smul` resolve as in the compiled Reserve:597 and GSTActualXHodgeResidualProjection.lean:1061; `Submodule.sum_mem` Mathlib/Algebra/Module/Submodule/Basic.lean:73; `Submodule.smul_mem` …/Submodule/Defs.lean:214 |
| 221-234 | `GSTHodgeProofSpine.HodgeDataFamily`, `.GSTHypothesis`; `RealizedCorrespondenceWord`, `realizedWordPair`, `ClassicalHodgeFiber`, `rationalHodgeSubspace`, `codimensionCycles`, `RealizedCorrespondenceKrylovCertificate`, `IsKrylovCyclic`, `SmoothProjectiveComplexScheme`, `HodgeBigradedBettiData` | GSTHodgeProofSpine.lean:13, :15; …ClosedCorrespondenceAlgebra.lean:204, :256; GSTClassicalHodgeFiberedCosmology.lean:44; GSTGeometricRealizationStage2G.lean:103, :126; GSTGeometricRealizationStage2D.lean:42; …KrylovFinale.lean:51, :123; GSTProjectiveOverC.lean:75; all namespaces opened at :208-211 |

Proof-structure remarks (not names): `bettiFold_pow_cl` (:163-175) rewrites `← F.nativeFold_cycleClass` against the `F.bettiFold (cl …)` on the left, the only match, then `← h2`; sound. The §4 proof (:235-246) is sound by the field inspection of §1.

## 5. Where the N-hole route assumes a word, a letter supply or a spanning

| kind | file:line | name | what is assumed |
|---|---|---|---|
| word-analogue fold | GSTOwnerExoticPersistentWave.lean:24; GSTOwnerExoticGraphWave.lean:22, :59 | `P : Program J D A Y cl` | the fold `nativeFold : D → Module.End ℚ A` is a field of the supplied program (GSTPersistentDFoldCore.lean:47) |
| word-analogue fold | GSTOwnerExoticStage2G.lean:35-36 | `read`, `nativeRead` | the cohomological/native pair from which `T ∈ span (range fun zw => nativeRankOne (read.comp nativeClass) zw.1 zw.2)` is drawn at :151-155 |
| word | GSTPermanentGeometryReserve.lean:1032-1035 | `strictPermanentProgram (C : RealizedCorrespondenceKrylovCertificate V H p)` | the fold is `C.word` (`originalXProgram H p (fun _ => C.word) …`; GSTPersistentDFold.lean:175) |
| operator pair, not a word | GSTHodgeWaveAllNGeometricLanding.lean:43-45, :126-127, :209-214 | `atom`, `nativeDual`, `bettiDual`; `nativeFold`; `toCycleClassOperatorPair` | frame cycles and dual functionals; a `CycleClassOperatorPair` |
| letters | GSTOwnerExoticNHole.lean:22-23; GSTOwnerExoticGluing.lean:150-152; GSTOwnerExoticPersistentWave.lean:26; GSTOwnerExoticGraphWave.lean:62 | `letters : J → A`, `packet`, `tailPacket`, `nativeRead : I → A →ₗ[ℚ] A0` | abstract cycle letters and packet maps (cycles, not correspondences) |
| label supply | GSTExoticDefectOperator.lean:211-212 (header :45-49) | `L : Finset (Fin (n + 1) → ZMod 3)`, `χ : Fin s.holes ≃ {x // x ∈ L}` | label budget with surplus `3 ^ n < L.card`; "named population hypothesis … Nothing here asserts that any world supplies them" |
| support basis | GSTHZColumnsDivision.lean:250-252 | `P : H →+ (Fin s.holes → ℤ)`, `b : Fin s.holes → H` | "integralized Hodge projection", "landed support basis" |
| spanning (chart statement in disguise) | GSTOwnerExoticGluing.lean:95-101; GSTOwnerExoticNHole.lean:26-32 | `hnat`, `hr`, `hδ`, `hglue`, `hreturn`, `hwidth` | GLMPairD §1: together they force `U = ⊤` |
| spanning of the receipt | GSTOwnerExoticMixedReceipt.lean:112, :116; GSTOwnerExoticStage2G.lean:45-48 | `hM`, `hwidth : finrank K < finrank (range (receipt M))`; `gluing`, `terminal`, `narrow` | receipt rank exceeds the boundary width |
| dual separation | GSTOwnerNumericalStage2G.lean:89-90; GSTOwnerExoticStage2G.lean:149-150; GSTPermanentDivision.lean:226 | `read`, `hread : ∀ x ∈ range (nativeClass …), read x = 0 → x = 0`; `sep : ∀ y : H, (∀ i ∈ S, q i y = 0) → y = 0` | the pairing detects the algebraic image; the probes `q i`, `i ∈ S`, span the dual of `H` |
| chart matching | GSTNavigationDivisionReadTransport.lean:139-150, :159 | `DivisionChannelChart` (`ship`, `hnav`, `hdigit`, `hcarry`); `hchan`, `hgate` | two charts share gate and channel profiles |
| receipt hypotheses | GSTHZColumnsDivision.lean:257, :302 | `hsq`, `hbudget`, `hd`, `hdiag`, `htri`, `hcarry`, `hproj` | the owner's gate square and support receipts |
| rank separation | GSTOwnerExoticGraphWave.lean:67, :72, :74 | `hnav`, `htail`, `hwidth : finrank K < Fintype.card (Active shape κ)` | arithmetic width bound |

Every separation above is a rank inequality, a supplied pairing or a supplied chart matching; none is inferred from
a pulse. Outside the route, the owner's own bridge needs a second input: `GSTUniversalGenuineClosure.lean:463-472
CanonicalRealizedLetterSupply` (letters `R i` with `(R i).HodgeCompatible` whose `hodgeOperator`s span `Module.End` of
the fibre), consumed at :478-484; the route supplies neither those letters nor a word.

## 6. GLM-PROPOSED Lean (unchecked; no placeholder, no new axiom, target untouched)

```lean
import GSTHodgeProofSpine
import GSTPermanentGeometryReserve
namespace GLMPairDAttack
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2G
  GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
  GSTClassicalHodgeRealizedCorrespondenceKrylovFinale GSTPermanentGeometryReserve

/-- Both directions of §4. First branch: choice, the word function is `fun V p => (Classical.choose (h V p)).word`.
Second branch: the four components are the certificate (structure eta), so `hcyc` transfers by `exact`. -/
theorem GSTHypothesis_iff_word_function_first_attacker (data : GSTHodgeProofSpine.HodgeDataFamily) :
    GSTHodgeProofSpine.GSTHypothesis data ↔
      ∃ (word : (V : SmoothProjectiveComplexScheme) → (p : ℕ) → RealizedCorrespondenceWord V (data V) p)
        (hword : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ) (alpha : ClassicalHodgeFiber V (data V) p),
          (realizedWordPair (word V p)).cohomologyOperator alpha.1 ∈ rationalHodgeSubspace ((data V).hodgeBigrading p)),
        ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), ∃ (Z : codimensionCycles V.X p)
          (hZ : (data V).cycleClass p Z ∈ rationalHodgeSubspace ((data V).hodgeBigrading p)),
          (⟨word V p, hword V p, Z, hZ⟩ : RealizedCorrespondenceKrylovCertificate V (data V) p).IsKrylovCyclic := by
  constructor
  · intro h
    have h' : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
        ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) p, C.IsKrylovCyclic := h
    choose C hcyc using h'
    exact ⟨fun V p => (C V p).word, fun V p alpha => (C V p).word_hodge alpha,
      fun V p => ⟨(C V p).seedCycle, (C V p).seed_hodge, hcyc V p⟩⟩
  · intro h V p
    obtain ⟨word, hword, hseed⟩ := h
    obtain ⟨Z, hZ, hcyc⟩ := hseed V p
    exact ⟨⟨word V p, hword V p, Z, hZ⟩, hcyc⟩

/-- The W2-D-build.md:239-240 form (AMBIENT span) forces every degree-2p class to be algebraic. -/
theorem ambient_cyclic_forces_range_top
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (W : RealizedCorrespondenceWord V H p) (Z : codimensionCycles V.X p)
    (hspan : Submodule.span ℚ (Set.range fun n : ℕ =>
      ((realizedWordPair W).cohomologyOperator ^ n) (H.cycleClass p Z)) = ⊤) :
    LinearMap.range (H.cycleClass p) = ⊤ := by
  have hmem : ∀ n : ℕ, ((realizedWordPair W).cohomologyOperator ^ n) (H.cycleClass p Z) ∈
      LinearMap.range (H.cycleClass p) := by
    intro n
    induction n with
    | zero => exact ⟨Z, rfl⟩
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact realizedWord_range_stable W _ ih
  have hle := (Submodule.span_le.2 (Set.range_subset_iff.2 hmem) :
    Submodule.span ℚ (Set.range fun n : ℕ =>
      ((realizedWordPair W).cohomologyOperator ^ n) (H.cycleClass p Z)) ≤
      LinearMap.range (H.cycleClass p))
  rw [hspan] at hle
  exact top_le_iff.1 hle

/-- An operator equal to the identity (the reserve's own fold) is cyclic only in rank ≤ 1. -/
theorem cyclic_of_id_operator_finrank_le_one
    {F : Type*} [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F] (v : F)
    (hcyc : Submodule.span ℚ (Set.range fun n : ℕ =>
      ((LinearMap.id : F →ₗ[ℚ] F) ^ n) v) = ⊤) :
    Module.finrank ℚ F ≤ 1 := by
  classical
  have hid : ∀ n : ℕ, ((LinearMap.id : F →ₗ[ℚ] F) ^ n) v = v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.id_apply]
  have hrange : Set.range (fun n : ℕ => ((LinearMap.id : F →ₗ[ℚ] F) ^ n) v) =
      Set.range (fun _ : Fin 1 => v) := by
    rw [show (fun n : ℕ => ((LinearMap.id : F →ₗ[ℚ] F) ^ n) v) = (fun _ : ℕ => v) from funext hid,
      Set.range_const, Set.range_const]
  have hcard := finrank_span_le_card (R := ℚ) (Set.range fun _ : Fin 1 => v)
  have hcr : Fintype.card (Set.range fun _ : Fin 1 => v) ≤ 1 := by
    simpa using Fintype.card_range_le (fun _ : Fin 1 => v)
  rw [hrange] at hcyc
  rw [hcyc, finrank_top, Set.toFinset_card] at hcard
  omega

/-- The permanent code of one point cycle is one address with coefficient 1. -/
theorem encode_point_cycle (k : Chart) (x : CodimensionPoint k.1.X k.2) :
    encode k (codimensionPointCycle k.1.X k.2 x) = Finsupp.single (some ⟨k, x⟩ : Address) (1 : ℚ) := by
  classical
  letI : CompactSpace k.1.X := smoothProjectiveCompactSpace k.1
  change (presentationOfNativeCycle k.1.X k.2 (codimensionPointCycle k.1.X k.2 x)).sum
      (fun y q => Finsupp.single (some ⟨k, y⟩ : Address) q) = _
  rw [presentationOfNativeCycle_point]
  exact Finsupp.sum_single_index (Finsupp.single_zero (some ⟨k, x⟩ : Address))

/-- Its canonical hole data: one hole, one label, coordinate 1 — no Hodge class involved. -/
theorem canonical_holes_of_point_cycle (k : Chart) (x : CodimensionPoint k.1.X k.2) :
    ∃ (label : Fin (canonicalNShape 1).holes → Address)
      (c : GSTNCohomologyV3.HoleCoordinates (canonicalNShape 1)),
      Function.Injective label ∧ c = fun _ => (1 : ℚ) ∧
      Program.holePacket (canonicalNShape 1) label c = encode k (codimensionPointCycle k.1.X k.2 x) := by
  refine ⟨fun _ => some ⟨k, x⟩, fun _ => 1, fun a b _ => Subsingleton.elim a b, rfl, ?_⟩
  rw [encode_point_cycle]
  simp [Program.holePacket]

end GLMPairDAttack
```
