# W3-A-ATTACK — is `FinalPush` true on the owner's rank-2 quadric fibre?

Source (read-only): `repos/HC-PROOF` on `glm53/universal-gst-word`, head `d3b23085`. Labels: **[OWNER]** = quoted repo statement (file:line at that head). **[GLM]** = my computation or proposal. Target unchanged: `GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)` (GSTHodgeProofSpine.lean:15-16), `data = canonicalGenuineFamilyOf inp` (GSTCanonicalGenuineFamily.lean:296-298).
Script: `/tmp/w3a-atk/finalpush_rank2.py` (exact `fractions` arithmetic, `python3 -I`), output `/tmp/w3a-atk/out.txt`, last line `ALL CHECKS PASSED`. Lean: `glm/lean/GLMPairW3A-atk.lean`, GLM-PROPOSED, unchecked, no placeholder.

## 0. Verdict

1. **In the stipulated model — TRUE.** Fibre `U = span ℚ {α, β}`, pulses = all of `U`, licensed words = the ruling algebra `M₂(ℚ)` (plus scalars, which are already in it): `FinalPush` holds. Two facts drive it: at rank 2 `Quiet` is **vacuous** for every word, and the two letters `S` (swap) and `E₁₀` (fold) already move every nonzero pivot off its line. The word is explicit (§2.3).
2. **At the actual datum `quadricDatum` — NOT DERIVABLE from the unconditional words.** The only ruling letters the repo realises without a gate are the swap `S` (Route C σ-letter) and, via the diagonal letter, the scalars. For `Lic = span {1, S}` `FinalPush` is **false** at the exact tuple `(α₀, q, d, z) = (α, f − g, g, Z_A + Z_B)` (§2.5). The fold letter is gated by the constructor-free Prop `QuadricRulingLetterRealized`; under that gate `FinalPush` holds (Lean §2).
3. **The rank-2 lemma with rank-one words is false** (§4): `Lic = span {1, J}`, `J² = −1`, satisfies `FinalPush` and contains no rank-one operator. The true rank-2 equivalence is "no common eigeline".
4. None of this touches the target: `quadricDatum` is not `canonicalGenuineFamilyOf inp (quadricWorld m)`, and `FinalPush` is one of three unconstructed premises of `close_family` (Closure:168-171).

## 1. Exact definitions

```lean
GSTSOriginalWord.lean
19│def licensed (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p))) : Prop :=
20│  (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧
21│  ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p),
22│    A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)
24│theorem licensed_zero : licensed H p 0
25│theorem licensed_join : ∀ A B, licensed H p A → licensed H p B → ∀ q : ℚ, licensed H p (A + q • B)
GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean
67│structure RealizedFiniteClosedCorrespondence (V) (H) (p) where
71│  geometry : FiniteClosedCorrespondence V
72│  cohomologyOperator : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] …
75│  realizes_on_points : geometry.RealizesAmbientOnPoints (H := H) cohomologyOperator
204│abbrev RealizedCorrespondenceWord V H p := List (ℚ × RealizedFiniteClosedCorrespondence V H p)
256│noncomputable def realizedWordPair : RealizedCorrespondenceWord V H p → CycleClassOperatorPair V H p   -- sums weighted letters
GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean
231│def RealizesAmbientOnPoints (K : FiniteClosedCorrespondence V) (T : E →ₗ[ℚ] E) : Prop :=
235│  ∀ x : CodimensionPoint V.X p, H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))
GSTQuadricSupplyDischarge.lean
276│def quadricDatum : HodgeBigradedBettiData (quadricWorld m) := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap
280│noncomputable def quadricRulingBasis : Module.Basis (Fin 2) ℚ (ClassicalHodgeFiber (quadricWorld m) quadricDatum m)
77│def diagLetter (b : Module.Basis (Fin 2) ℚ B) (i : Fin 2) : Module.End ℚ B := (b.coord i).smulRight (b i)
79│def foldLetter (b : Module.Basis (Fin 2) ℚ B) : Module.End ℚ B := (b.coord 0).smulRight (b 1)
81│def swapLetter (b : Module.Basis (Fin 2) ℚ B) : Module.End ℚ B := (b.coord 1).smulRight (b 0) + (b.coord 0).smulRight (b 1)
314│def QuadricRulingLetterSupply : Prop := ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m) quadricDatum m, ∃ hR : R.HodgeCompatible,
315│    R.hodgeOperator hR = foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
GSTQuadricRulingWordRouteC.lean
395│noncomputable def quadricHodgeDataC (m : ℕ) [NeZero m] (A) (κ) (α β) (Z) (Z_A Z_B) (hZne) (hZAB) (hswap : QuadricRulingSeedSwap m Z_A Z_B) : HodgeBigradedBettiData (quadricWorld m)
407│  cycleClass := fun p => if hpnm : p = m then Eq.rec … (quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap) hpnm.symm else …
301│noncomputable def quadricMiddleCycleClassC … : codimensionCycles (quadricWorld m).X m →ₗ[ℚ] RationalSingularCohomology A (2 * m)
309│  { toFun := fun Wt => quadricRulingOneFunctional m Z_A Z_B hZAB Wt • α + quadricRulingOneFunctional m Z_A Z_B hZAB (quadricRulingPush m Wt) • β
168│def QuadricRulingSeedSwap (m : ℕ) (Z_A Z_B) : Prop := quadricRulingPush m Z_A = Z_B ∧ quadricRulingPush m Z_B = Z_A
458│theorem quadricHodgeDataC_middleFiber … : ClassicalHodgeFiber (quadricWorld m) (quadricHodgeDataC …) m = Submodule.span ℚ (Set.range (![α, β] : Fin 2 → …))
356│theorem quadricMiddleCycleClassC_seedA … : quadricMiddleCycleClassC … Z_A = α
371│theorem quadricMiddleCycleClassC_seedB … : quadricMiddleCycleClassC … Z_B = β
552│noncomputable def quadricRulingSwapLetterC … : RealizedFiniteClosedCorrespondence (quadricWorld m) (quadricHodgeDataC …) m where
564│  geometry := FiniteClosedCorrespondence.graphCorrespondence (quadricRulingInvolution m)
566│  cohomologyOperator := quadricSwapOperator m A α β hαβ
575│noncomputable def quadricRulingSwapWordC … : RealizedCorrespondenceWord (quadricWorld m) (quadricHodgeDataC …) m := quadricOneLetterWord (quadricRulingSwapLetterC …)
593│theorem quadricRulingSwapWordC_operator … : (realizedWordPair (quadricRulingSwapWordC …)).cohomologyOperator = quadricSwapOperator m A α β hαβ
GSTQuadricOrbitLawResidue.lean
195│noncomputable def quadricResidueDatum (m : ℕ) [NeZero m] (G3 : QuadricLiveHomology m) (α β) (G5 : QuadricRulingLattice m) (Z) (hZne) : HodgeBigradedBettiData (quadricWorld m) :=
203│  quadricHodgeData m (quadricAnalytificationUnconditional m) (quadricKappa m (quadricPointsGate m) G3) α β Z (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne …
GSTQuantaFluxClosure.lean
69│def Quiet (q d : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E) : Prop :=
70│  ∀ z : codimensionCycles V.X p, H.cycleClass p z ∈ U → q (H.cycleClass p z) = 0 → d (H.cycleClass p z) = 0 →
72│    ∃ c : ℚ, A (H.cycleClass p z) = c • H.cycleClass p z
141│def FinalPush : Prop :=
142│  ∀ (α : ClassicalHodgeFiber V H p) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p),
143│    q α.val ≠ 0 → H.cycleClass p z ∈ U → q (H.cycleClass p z) = 0 → d (H.cycleClass p z) ≠ 0 →
145│    ∃ A, licensed H p A ∧ Quiet H p q d A ∧ q (A (H.cycleClass p z)) ≠ 0
```
`E := RationalSingularCohomology H.analytification (2*p)`, `U := rationalHodgeSubspace (H.hodgeBigrading p)` (Closure:63-64); `abbrev ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)` (GSTClassicalHodgeFiberedCosmology.lean:44-48). `quadricDatum` and `quadricResidueDatum` both carry the same middle class: `quadricHodgeData` (GSTQuadricHodgeData.lean:865-887) uses `quadricMiddleCycleClassC` at weight `m` (:882); the old two-functional design is retired (:1399-1400).

**Pulses = all of U [OWNER + GLM arithmetic].** `quadricRulingPush` is a linear map (RouteC:157-161) and `hswap` gives `σ_* Z_A = Z_B`, `σ_* Z_B = Z_A`; with `φ Z_A = 1`, `φ Z_B = 0` (RouteC:282-292) the class map reads `cl (a Z_A + b Z_B) = a α + b β`. So every `u ∈ U` is `cl z` for a genuine cycle.

**Which words are realised at `quadricDatum`.**
| word | status | where |
|---|---|---|
| swap `S` (`quadricSwapOperator`, GSTQuadricRulingAction.lean:291-296; `S (a α + b β) = b α + a β`, :333-341) | **unconditional** (given the datum's own inputs, `hswap` discharged at the ruling seeds by `quadricRulingSeedSwap_of_pointSwap`, RouteC:248-266, and `GSTQuadricRulingPointSwap.quadricRulingPointSwap m`) | `quadricRulingSwapLetterC` :552-568, word :575-588, operator :593-607 |
| scalars `c • 1` | **unconditional**: `diagonalRealized` (GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:62-70, `cohomologyOperator := LinearMap.id`), `scaleRealizedWord` (GSTHodgeOrbitFrontier.lean:360-366), `licensed_join` | any `(V, H, p)` |
| fold `E₁₀` (`quadricFoldOperator`, GSTQuadricRulingLetterSupply.lean:274-279; `fold (a α + b β) = a β`, :298-301) | **gated**: `QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap := ∃ K : FiniteClosedCorrespondence (quadricWorld m), K.RealizesAmbientOnPoints (H := quadricHodgeDataC …) (quadricFoldOperator …)` (:545-549) → `quadricRulingLetterC` (:573-582) | no constructor: every occurrence in the repo is a hypothesis (`git grep`) |
| `E₁₁`, `E₀₀` | gated: `QuadricRulingProjLetterRealized` (:553-557), `QuadricRulingDiagLetterRealized` (:561-565) | no constructor |
| composite `P₁ ∘ S ∘ P₀` | gated on two `RealizesAmbientOnPoints` hypotheses and the composite geometries `K' hK'`, `K hK` (GSTRulingProjectorsRealized.lean:587-610, :794-813) | `QuadricRulingLetterSupply` is called "THE NAMED MISSING LEMMA" (SupplyDischarge:308-316); the only derivations need a spine `G : GeometricCycleClassSpine` plus `QuadricRulingGraphLetterOps` (GSTQuadricGraphLetters.lean:547-573) through `quadric_rulingLetterSupply_of_graphLetterOps` (:575-595), and no spine instance exists (RouteC:35-36) |
| ledger | "the SWAP letter LANDED; the off-diagonal ruling letter `E_{1,0}` is the NAMED MISSING LEMMA" | GSTSupplyLedger.lean:57 |

Hence the unconditionally licensed ruling operators are exactly `span {1, S}`; whatever else is licensed is whatever other correspondences exist on the quadric, which the repo does not enumerate.

## 2. The computation [GLM]

Model: `F = ℚ²` in coordinates `u = u₁ α + u₂ β`; words are 2×2 matrices; readings are rows. `Quiet(q,d,A) := ∀ u, q u = 0 → d u = 0 → ∃ c, A u = c u`; `FinalPush(Lic) := ∀ α₀ q d v, q α₀ ≠ 0 → q v = 0 → d v ≠ 0 → ∃ A ∈ Lic, Quiet ∧ q (A v) ≠ 0`. Letters: `P₀ = E₀₀`, `P₁ = E₁₁`, `E₁₀`, `E₀₁`, `S = E₀₁ + E₁₀`, `D = P₀ − P₁`, `J = [[0,−1],[1,0]]`. The ambient readings and operators enter only through their restrictions to `U` (licensed words preserve `U`).

**2.1 Quiet is vacuous at rank 2.** Let `v = cl z`. From `d v ≠ 0`, `v ≠ 0`; from `q α₀ ≠ 0`, `q v = 0`, the pair `(α₀, v)` is linearly independent, hence a basis of `U`. For `u ∈ U` with `q u = 0`, `d u = 0` write `u = s α₀ + t v`: `q u = s q α₀ = 0` gives `s = 0`; `d u = t d v = 0` gives `t = 0`; so `u = 0` and `A u = 0 = 0 • 0`. This holds for **every** operator `A`. Script PART 1: 576 configurations on the `{−1,0,1}`-grid and 33 344 on the `{−2..2}`-grid, silent set `= {0}` in all. (Rank-free form: `Quiet` is free whenever `q u = d u = 0` forces `u = 0`.)

**2.2 The GL₂ normalisation and why it is WLOG.** `g := [α₀ | v]` (columns), `det g ≠ 0`. Map `(α₀, v, q, d, A) ↦ (e₁, e₂, q ∘ g, d ∘ g, g⁻¹ A g)`. Then `q' = (q α₀, 0)`, `d' = (d α₀, d v)`, `q' (A' e₂) = q (A v)`, and `A' u' ∥ u' ↔ A u ∥ u`. It is WLOG exactly when the licensed set is conjugation-invariant: `g⁻¹ M₂(ℚ) g = M₂(ℚ)`, and `Quiet` is transported because pulses fill `U`. The shape of a configuration is the single modulus `δ = d(α₀)/d(v) ∈ ℚ` (after rescaling `q' ↦ (1,0)`, `d' ↦ (δ,1)`). **It is not WLOG for a proper licensed subset** such as `span {1, S, E₁₀}`: GL₂ does not preserve that span, so for the letters the case split is done in the ruling coordinates (2.3).

**2.3 The words, as exact functions of the readings.**
* Normalised, one case: `A' = E₁₂ = [[0,1],[0,0]]`; `q' (A' e₂) = q' e₁ = q α₀ ≠ 0`, independent of `δ`. Pulled back, `A = α₀ ⊗ d̃` with `d̃ v = 1`, `d̃ α₀ = 0`; equivalently the canonical rank-one word `A_d : u ↦ d(u) • α₀`, with `q (A_d v) = d(v) · q(α₀) ≠ 0` (normalised form `[[δ,1],[0,0]]`). In letters, with `α₀ = r α + s β`, `d_α = d(α)`, `d_β = d(β)`: `A_d = r d_α E₀₀ + r d_β E₁₀ + s d_α E₀₁ + s d_β E₁₁`. Script PART 2: 3 840 configurations, 17 values of `δ`.
* Ruling letters, two cases, pivot `v = a α + b β` (`a = f v`, `b = g v` for the chosen dual pair `f α = 1, f β = 0, g α = 0, g β = 1`), independent of `α₀, q, d`:
  * `a ≠ 0`: `A = E₁₀`, `A v = a β`, hit value `q (A v) = a · q(β) ≠ 0` (if `q β = 0` then `q v = a q α = 0` forces `q α = 0`, so `q |_{U} = 0`, against `q α₀ ≠ 0`).
  * `a = 0` (so `b ≠ 0`): `A = S`, `A v = b α`, hit value `q (A v) = b · q(α) ≠ 0` (now `q β = 0`, hence `q α ≠ 0`).
  Script PART 3: 1 312 + 320 cases, hit verified exactly in each. Either word is quiet by 2.1 (witness `c = 0` at `u = 0`).
* Minimal supply (script PART 4, exact criterion "no common eigeline", scan of all 1-, 2-, 3-letter spans): no single letter suffices; the sufficient pairs are `{S, E₁₀}`, `{S, E₀₁}`, `{S, P₀}`, `{S, P₁}`, `{S, D}`, `{E₁₀, E₀₁}`. FinalPush grid failures: `M₂` 0/576, `span {1,S,E₁₀}` 0/576, `span {1,S}` 288/576, `span {S}` 288/576.

**2.4 Why `span {1, S}` is not enough.** `S` has exactly two eigelines, `ℚ(α + β)` (`S v = v`) and `ℚ(α − β)` (`S v = −v`); scalars fix every line. On those two lines every word `c • 1 + s • S` keeps the pivot on its own line, so `q (A v) = 0` whenever `q v = 0`.

**2.5 The counterexample tuple at `quadricDatum` [GLM].** `(α₀, q, d, z) := (α, f − g, g, Z_A + Z_B)` with `(f, g)` the chosen dual pair (`quadricSwapOperator_functionals`, RulingAction:300-311). Premises: `q α = 1 − 0 ≠ 0`; `cl z = α + β ∈ U`; `q (α + β) = 1 − 0 + 0 − 1 = 0`; `d (α + β) = 0 + 1 ≠ 0`. For every `c, s`: `(c • 1 + s • S)(α + β) = (c + s)(α + β)`, so `Quiet` holds (vacuous) and `q (A v) = (c + s) · 0 = 0`. Every such `A` is licensed (`diagonalRealized`, the σ-letter, `licensed_join`). Sibling: `(α, f + g, g, Z_A − Z_B)`. With the gated fold: `q (E₁₀ (α ± β)) = ∓1 ≠ 0`. Script PART 5 (16 words checked). This is a `Blocked`-shaped witness against `span {1, S}`; whether it blocks at `quadricDatum` itself depends on the unenumerated licensed words.

**2.6 Rank 3 (script PART 6).** `F = ℚ³`, `α = e₁`, `β = e₂`. (i) At `(e₁, e₁*, e₃*, e₃)` every ruling word `W = ι M π` kills the pivot `e₃` (`f e₃ = g e₃ = 0`): no hit. (ii) At `(e₁, e₁* + e₂*, e₃*, e₃)` the silent set is `ℚ(e₁ − e₂)` and `E₁₀ (e₁ − e₂) = e₂` is off that line: `E₁₀` is not quiet. (iii) `Lic = span {E₁₂, E₂₃, E₃₁}` moves every nonzero vector off its line (124 grid vectors) yet every quiet word `a E₂₃ + b E₃₁` has `q (A e₃) = 0` at (i).

**2.7 The `J` example (script PART 7).** `Lic = span {1, J}`: FinalPush failures 0/576, no bad line; every nonzero `c • 1 + s • J` has `det = c² + s² ≠ 0`, so no element is rank one.

## 3. Lean statement (GLM-PROPOSED, unchecked) — `glm/lean/GLMPairW3A-atk.lean`

§1 Mathlib-only (`F` with a basis `b : Module.Basis (Fin 2) ℚ F`, pulses = `F`): `ModelQuiet`, `ModelFinalPush`, `modelQuiet_of_forced`, `pair_basis`, `ker_eq_line_of_rank_two`, `forced_zero_of_rank_two`, `hit_fold_or_swap` (`q (foldLetter b v) ≠ 0 ∨ q (swapLetter b v) ≠ 0`), `modelFinalPush_of_two_letters`, `modelFinalPush_iff` (`ModelFinalPush Lic ↔ ∀ v ≠ 0, ∃ A ∈ Lic, ∀ t, A v ≠ t • v`), `swap_and_scalars_miss`, `rotation`, `rotation_has_no_rank_one_word`.
§2 repo-typed:
```lean
theorem finalPush_quadricMiddle_of_foldGate
    (hgate : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    FinalPush (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m
theorem swap_and_scalars_miss_quadric : ∃ α₀ q d z, q α₀.val ≠ 0 ∧ cl z ∈ U ∧ q (cl z) = 0 ∧ d (cl z) ≠ 0 ∧
    ∀ c s, licensed H m (c • 1 + s • quadricSwapOperator m A α β hαβ) ∧ Quiet H m q d (…) ∧ q ((…) (cl z)) = 0
```
plus `licensed_smul`, `licensed_swap_quadric`, `licensed_id_quadric`, `quiet_vacuous_quadric`. Repo lemmas needed: `quadricHodgeDataC_middleFiber`, `quadricHodgeDataC_cycleClass_middle`, `quadricMiddleCycleClassC_seedA/_seedB`, `quadricRulingSwapWordC(_operator)`, `QuadricRulingLetterRealized`, `quadricRulingLetterC`, `quadricFoldOperator_fold/_mem_span`, `quadricSwapOperator_swap/_functionals/_mem_span`, `quadricRulingBasis`, `basis_coord_dual`, `quadricOneLetterWord(_cohomologyOperator)`, `diagonalRealized(_cohomologyOperator)`, `scaleRealizedWord_cohomology`, `licensed(_zero/_join)`, `Quiet`, `FinalPush`. Mathlib: `LinearIndependent.pair_iff'`, `basisOfLinearIndependentOfCardEqFinrank`, `coe_basisOfLinearIndependentOfCardEqFinrank`, `Module.finrank_eq_card_basis`, `Module.Basis.finiteDimensional_of_finite`, `Module.Basis.sum_repr`, `Submodule.mem_span_range_iff_exists_fun`, `Submodule.mem_span_pair`, `Fin.sum_univ_two`. Residual risk: `simp only` lists on `Module.Basis.coord_apply` and the defeq `quadricDatum ≡ quadricHodgeDataC`.

## 4. Does it generalise?

**Abstract 2-dimensional lemma [GLM, true].** Let `F` be a ℚ-space with a basis `b : Fin 2 → F` (two independent pulses spanning the fibre; every fibre vector a pulse) and `Lic ⊆ End ℚ F`. Then
`FinalPush(Lic) ⇔ (∀ v ≠ 0, ∃ A ∈ Lic, ∀ t, A v ≠ t • v)` (no nonzero fibre vector is a common eigenvector).
*Proof.* (⇐) Given `(α₀, q, d, v)`: `v ≠ 0`. Quiet is vacuous by 2.1 (`(α₀, v)` is a basis). `ker (q|_F) = ℚ v`: if `q w = 0` write `w = s α₀ + t v` in that basis, `s q α₀ = 0`. So `A v ∉ ℚ v` gives `q (A v) ≠ 0`. (⇒) Given `v ≠ 0` pick `i` with `b.coord i v ≠ 0`, put `d := b.coord i`, `q := (b.coord 1 v) • b.coord 0 − (b.coord 0 v) • b.coord 1` (`q v = 0`, and `q (b 1) = −b.coord 0 v`, `q (b 0) = b.coord 1 v`, one of them nonzero) and `α₀` accordingly. The push returns `A` with `q (A v) ≠ 0`; `A v = t • v` would give `q (A v) = t · 0 = 0`. ∎ (Lean `modelFinalPush_iff`.)

**The lemma as posed — "FinalPush holds iff for every pair of distinct readings there is a licensed word acting as `v ↦ e v • α` with `q α ≠ 0`" — is FALSE in the ⇐ direction** (rank-one supply ⇒ push is true at every rank: take `e = d`; the pair `(q, d)` of a push configuration is always independent on the fibre since `d v ≠ 0 = q v`). Counterexample `F = ℚ²`, `Lic = span {1, J}`, `J (b 0) = b 1`, `J (b 1) = − b 0`. *FinalPush holds:* for `v = x b 0 + y b 1` and `J v = t v` the coordinates give `−y = t x` and `x = t y`, hence `(1 + t²) x = 0`, so `x = y = 0`; so `J` moves every nonzero `v` off its line and the true lemma applies. *No rank-one word:* if `(c • 1 + s • J) w = 0` then, composing with `c • 1 − s • J` (which squares with it to `c² + s²`), `(c² + s²) w = 0`, so every nonzero element is injective, while `u ↦ e(u) α` kills the line `ker e`; and the zero word is not of that form with `q α ≠ 0`: at `(q, e) = (b.coord 0, b.coord 1)`, `A (b 0) = 0 = e (b 0) α` is vacuous, but `A (b 1) = 0 = e (b 1) α = α` gives `q α = 0`. Over ℚ, `c² + s² = 0` has only the trivial solution; over a field containing `√−1` the example collapses to `span {1, J} = M₂` of two diagonal lines. The corrected statement keeps only the sufficient direction; the necessary one is "moved off the line".

**What fails at rank 3.** (i) `Quiet` is no longer vacuous: `ker q ∩ ker d ∩ F` is a line and every quiet word must preserve it (2.6 ii). (ii) "Moved off its line" no longer implies the hit: `ker q` has rank 2 (`E₂₃ e₃ = e₂` is off the line but unseen), and the true lemma's ⇐ fails (`span {E₁₂, E₂₃, E₃₁}`, 2.6 iii). (iii) Two pulses no longer span the fibre: the ruling algebra has range in `span {α, β}` and kills every pivot with vanishing ruling coordinates (2.6 i). (iv) The GL₂ normalisation is unavailable: the configuration carries a third direction `(α₀, v, w)` and the ruling algebra is not GL₃-stable.

## 5. Hits, commutators, separations assumed in GSTQuantaFluxClosure.lean and GSTQuantaFluxEscape.lean

| file:line | name | status |
|---|---|---|
| Closure:69-72 | `Quiet` | conclusion `∃ c, A (cl z) = c • cl z` (rescaling only; no hit) |
| Closure:75-79 | `Blocked` | `q α.val ≠ 0` (:77), `d (cl z) ≠ 0` (:78), universal miss `∀ A, licensed → Quiet → q (A (cl z)) = 0` (:79); all **produced** in `word_or_blocked` |
| Closure:118 | `exists_linearFunctional_separating_submodule P α.val out` | separation `q` constructed from `α.val ∉ P` (arithmetic; no pulse comparison) |
| Closure:121 | `last_read x n live fresh` | reading `d` constructed |
| Closure:141-145 | `FinalPush` | the hit `q (A (cl z)) ≠ 0` as a conclusion under `∃ A`; **hypothesis** of `close_weight` (:154) and `close_family` (:171); unconstructed |
| Closure:165-166 | `hit (block A hA quiet)` | the push's hit used only to refute `Blocked` |
| Closure:186-201 | `transfer_hit` | **assumes** `quiet`, `hit : q (A (cl w)) ≠ 0` (:191), `dz`; transfers the hit from `w` to `z` |
| Closure:208-219 | `read_atom` | **assumes** `h : f (cl z) ≠ 0` |
| Closure:223-226 | `PairSignal` | defines a two-atom hit |
| Closure:230-249 | `pair_of_hit` | **assumes** `lic`, `qz`, `hit` |
| Closure:253-269 | `hit_of_pair` | **assumes** `quiet`, `dz`, purity of two atoms, `signal` |
| Closure:273-282 | `hit_iff_pair` | **assumes** `lic`, `quiet`, `dz`, `pureAtoms : ∀ x, atomRead H p x ∈ U` |
| Escape:17 | `Across T U := ∀ a, U (T a) = T (U a)` | commutation defined |
| Escape:21-24 | `central_read` | assumes `step`, `hy : y ∈ span (range x)`; produces `R` with `R (x 0) = y` commuting with every `U` across `T` |
| Escape:48-52 | `order_escape` | **assumes** `f : Across T F`, `g : Across T G` (two whole-space commutations), `live : F (G (x 0)) ≠ G (F (x 0))` (:50, nonzero commutator at the seed), `step` |
| Escape:76-87 | `native_escape` | **assumes** `f`, `g : Across C.hodgeOperator _` (:77-78), `live` (:79-80); produces `fresh` (:84), `∀ n, ¬ MatchAt` (:85), and the separating `q` (:86-87) via `exists_linearFunctional_separating_submodule` (:94-95) |

No separation in either file is inferred from a different pulse: every `q` is the annihilator of a subspace modulo a vector outside it. Every `live`, `hit`, `signal` is a hypothesis wherever it occurs; none is constructed. No variety is enumerated and no infinite sum is used (`MatchAt` uses a finite `score n : List (ℕ × ℚ)`).

## 6. Gaps

1. `glm/lean/GLMPairW3A-atk.lean` is not kernel-checked.
2. `FinalPush` at `quadricDatum` is proved only under `QuadricRulingLetterRealized`; the gate has no constructor in the repo, and the licensed set at `quadricDatum` beyond `span {1, S}` is not enumerated, so neither `FinalPush` nor its negation is established at the datum itself.
3. `quadricDatum`/`quadricResidueDatum` are not the family of the target; `Start` and `fin` remain unconstructed (W3-A-build §1).
