# W5-1 — The canonical bigrading (G0-B): what "independently justified canonical genuine family" requires, and whether the repo constructs it

Branch `glm53/universal-gst-word`, head `d3b23085`. All paths relative to `repos/HC-PROOF/`. Mathlib = `/tmp/mathlib-src/mathlib4-4.33.0-rc2`. No Lean was run; every line reference was read from the tree.

## 0. Verdict

**No.** Nowhere in the repo is there a construction of `HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p)` whose `ppComponent p` is *proved* to be the true `H^{p,p}` — not at general `V`, not at `ℙⁿ`. Every `HodgeBigrading` term in the repo is one of four carrier-blind lattice shapes (pure / stash / span-of-supplied-classes / filtration-gate), none of which reads the complex structure of `V`. At `ℙⁿ` the installed term is `purePPBigrading _ p` (diagonal `⊤`, everything else `⊥`); it coincides with the true decomposition *iff* the classical purity of `ℙⁿ` holds, and that identification is graded `classical-unimplemented` by the owner (`GSTProjectiveHodgeBigrading.lean:44-57`, `GSTG0DebtPn.lean:164-172`). The type of the field is trivially inhabited at every `V` (`pureAfterGAGABField`, `GSTG0BArbitraryWorld.lean:138-141`), so "a term exists" carries no content; the content is the specification, and the specification is prose.

The one piece of Hodge structure the repo *does* construct canonically is the conjugation `κ : ℂ ⊗_ℚ H → ℂ ⊗_ℚ H` (`lineTensorConjugation`, `GSTG0BLineGate.lean:379-403`; rigidity `HodgeConjugation_map_unique`, `GSTG0BArbitraryWorld.lean:329-340`). The filtration `F` — the half that encodes the complex structure — is never constructed except as the pure step function.

## 1. Exact definitions

`GSTGeometricRealizationStage2G.lean`:
- `:77-85` the structure — three fields only:
  ```lean
  structure HodgeBigrading (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] (n : Nat) where
    component : Fin (n + 1) → Submodule ℂ (Complexification VQ)
    independent : iSupIndep component
    spans : (⨆ a, component a) = ⊤
  ```
- `:54-56` `abbrev Complexification VQ := TensorProduct ℚ ℂ VQ`.
- `:60-63` `complexificationMapQ VQ : VQ →ₗ[ℚ] Complexification VQ := TensorProduct.mk ℚ ℂ VQ 1` (injective: `GSTPositiveDimensionalLiveCoreKit.lean:144`).
- `:88-89` `ppIndex p : Fin (2 * p + 1) := ⟨p, by omega⟩`.
- `:92-97` `HodgeBigrading.ppComponent (D : HodgeBigrading VQ (2 * p)) := D.component (ppIndex p)`.
- `:103-109` `rationalHodgeSubspace D := ((D.ppComponent).restrictScalars ℚ).comap (complexificationMapQ VQ)`.
- `:126-137` `HodgeBigradedBettiData V` := `analytification`, `hodgeBigrading : ∀ p, HodgeBigrading (RationalSingularCohomology analytification (2 * p)) (2 * p)`, `cycleClass`.
- Module header `:30-36`: "this file formalizes the algebraic shape of a Hodge decomposition; it does not yet construct the decomposition analytically".

The field and its docstring, `GSTCanonicalGenuineFamily.lean`:
- `:230-231` the field: `hodgeBigrading : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), HodgeBigrading (RationalSingularCohomology (analytification V) (2 * p)) (2 * p)`.
- `:219-229` the prose pin: "`HodgeDecompositionOfSmoothProjectiveComplexScheme` — the Hodge decomposition theorem for smooth projective complex varieties: singular ↔ de Rham comparison (GAGA + the de Rham theorem), the hypercohomology of the holomorphic de Rham complex with its Hodge filtration, and the `E_1`-degeneration for smooth projective carriers; packaged as a `HodgeBigrading` over the ACTUAL rational singular cohomology groups, so that `ppComponent p` IS the true `H^(p,p)` and `rationalHodgeSubspace` IS the true space of rational `(p,p)` classes."
- **The pin is prose only.** `ClassicalG0Inputs` (`:189-284`) has no field mentioning `ppComponent`, `H^{p,p}`, a filtration, or conjugation; `HodgeBigrading` has no conjugation-symmetry field (`Stage2G.lean:33-34`, repeated at `:228-229`). Any term of the field type, in particular `purePPBigrading`, satisfies the Lean type.

Owner's ledger, `:64-73` (quoted in full for the model-world verdict): "G0-B (Hodge bigrading), grade classical-unimplemented: OPEN at arbitrary `V` … CLOSED AT ℙⁿ UNDER THE NAMED GATE `AmbientProjectiveCohomologyData` … At the model worlds the per-world assemblies (e.g. `quadricHodgeData`, `GSTQuadricHodgeData.lean:865-887`) synthesize the bigrading from SUPPLIED seed functionals and ruling classes — not the true decomposition."

## 2. Every constructor of a `HodgeBigrading` in the repo

`git grep -n "HodgeBigrading" -- '*.lean'` returns 420 lines in 72 files; filtering out `open`/`import`/binders leaves the construction sites below (found via `component :=`, `independent :=`, `spans :=`, `where`, `Eq.rec`).

**A. Generic lattice engines (any rational carrier, no geometry read).**

| # | Term | file:line | components | derived from the complex structure? |
|---|---|---|---|---|
| 1 | `purePPBigrading VQ p` | `GSTProjectiveHodgeBigrading.lean:130-134` (components `:87-89`) | `if j = ppIndex p then ⊤ else ⊥` | No. "Legal for EVERY rational vector space, at every weight, with NO condition on the carrier" (`:126-129`). Fibre law `rationalHodgeSubspace = ⊤` (`:162-166`). |
| 2 | `stashBigrading VQ n` | `GSTPositiveDimensionalLiveCoreKit.lean:216-220` (`:180-182`) | `if j = 0 then ⊤ else ⊥` | No. `ppComponent = ⊥` for `p > 0` (`:225-234`); `rationalHodgeSubspace = ⊥` (`:239-252`). |
| 3 | `spanBigrading c p hp` | `GSTPositiveDimensionalLiveCoreKit.lean:361-365` (`:283-286`) | `(p,p)`-slot := `Submodule.span ℂ (range (c ⊗ 1))` for a SUPPLIED family `c : Fin M → VQ`; slot 0 := a `Classical.choose`d complement; others `⊥` | No. `rationalHodgeSubspace (spanBigrading c p hp) = span ℚ (range c)` (`:383-386`): the fibre IS the rational span of the supplied classes. |
| 4 | `hodgeBigradingOfGate G` | `GSTG0BArbitraryWorld.lean:520-524` (`gateComponents :393-396`) | `G.F a ⊓ conjugateSpan G.κ (G.F (n - a))` | Only if `G : HodgeFiltrationGate VQ n` (`:374-390`: `κ`, `F : ℕ → Submodule ℂ (Complexification VQ)`, antitone, `F 0 = ⊤`, `F (n+1) = ⊥`, `disj`, `split`) is the true filtration. Receipts: `hodgeBigradingOfGate_ppComponent : ppComponent = F p ⊓ κ̄(F p)` (`:536-542`), `rationalHodgeSubspace_ofGate` (`:547-553`). |

**B. Terms of `HodgeFiltrationGate` — every one is a pure step function.**

| # | Term | file:line | `F` |
|---|---|---|---|
| 5 | `pureFiltrationGate VQ κ p` | `GSTG0BProjective.lean:361-369` (steps `:281-283`) | `fun a => if a ≤ p then ⊤ else ⊥` — "at EVERY rational carrier, for EVERY conjugation interface" (`:353-360`); `hodgeBigradingOfGate (pureFiltrationGate VQ κ p) = purePPBigrading VQ p` (`:390-392`). |
| 6 | `pureStepGate VQ κ p` | `GSTPureStepBigrading.lean:278` | same steps, re-minted. |
| 7 | `lineTwoStepGate VQ` | `GSTG0BLineGate.lean:552-553` (steps `:533-535`) | `fun a => if a ≤ 1 then ⊤ else ⊥` — #5 at `p = 1`. |
| 8 | one-step gate at weight 0; dead gates on subsingleton carriers | `GSTG0BLineGate.lean:479, 615`; `GSTG0BTwelvePointGate.lean:508, 566`; `GSTG0BFinitePointGate.lean:495, 553` | forced shapes (weight-0 and dead-carrier rigidity, `GSTG0BArbitraryWorld.lean:238-252, 258-282`). |

**C. Gate families (terms of `ArbitraryHodgeFiltrationData`, `GSTG0BArbitraryWorld.lean:561-564`) and field installations.**

| # | Term | file:line | value of the B-field |
|---|---|---|---|
| 9 | `arbitraryFiltrationOfConjugations κF` | `GSTG0BProjective.lean:460-464` | `gate V A p := pureFiltrationGate _ (κF V A p) p`; `g0B_field_of_pureGates` (`:473-479`): output `= purePPBigrading` at every world. |
| 10 | `hodgeConjFiltrationData` | `GSTHodgeConjArbitraryV.lean:276-277` | `:= arbitraryFiltrationOfConjugations hodgeConjFamily`; `hodgeConjFiltrationData_field` (`:301-305`) `= purePPBigrading`. Header `:75`: "HB-FIL — the TRUE Hodge filtration at every `(V, A, p)` … the identification with the TRUE filtration stays the named classical residue … This module manufactures the SHAPE and never claims the content." |
| 11 | `projectiveHodgeBigrading n p`, `theProjectiveHodgeBigrading.bigrading n p` | `GSTProjectiveHodgeBigrading.lean:326-330`, `:354-358` | `purePPBigrading _ p` over `projectiveWorldAnalytification n`; record fields `pure : ppComponent = ⊤`, `degenerate` (`:338-348`); fibre `= ⊤` (`:370-373`). The honesty of this value is the classical input of the module (`:44-57`). |
| 12 | `pureAfterGAGABField`, `pureG0BField` | `GSTG0BArbitraryWorld.lean:138-141`, `:144-147` | `fun V A p => purePPBigrading _ p` — "the DEGENERATE reading at every world carrying a non-algebraic even class" (`:132-137`). |
| 13 | `pureStepHodgeBigradingFamily`; `pureStepG0Inputs D spine : ClassicalG0Inputs` | `GSTPureStepBigrading.lean:573-578`, `:595-601` | `fun V p => purePPBigrading _ p` at the honest analytification; a FULL `ClassicalG0Inputs` record whose B-field is pure at every chart (`:607-615`), fibre `= ⊤` (`:620-629`). |
| 14 | `classicalG0InputsOfFundamentalClassData D hbig spine` | `GSTG0CArbitraryWorld.lean:460-473` | `hodgeBigrading := hbig` (supplied). |
| 15 | `classicalG0InputsOfDischarge D` | `GSTG0GateDischargeGAGA.lean:394-402` | `D.hodgeBigrading` — a field of `ClassicalG0InputsAfterGAGA` (`:359-387`). |
| 16 | `classicalG0Inputs_of_G0B D` | `GSTG0BArbitraryWorld.lean:621-623` | `hodgeBigradingOfGate (D.filtration.gate V A p)`; the only terms of `ArbitraryHodgeFiltrationData` in the repo are #9/#10. |
| 17 | `toModelRecordInputs`, `toClassicalG0InputsAtModelWorlds` | `GSTRecordAtModelWorlds.lean:664-670`, `GSTRecordAtModelWorldsAssembly.lean:339-346` | dispatch over the model worlds; off-worlds read the supplied field `ArbitraryBCInputs.hodgeBigrading` (`GSTG0DArbitraryWorld.lean:87-97`). |

**D. Model-world assemblies (`HodgeBigradedBettiData`).**

| # | Term | file:line | components |
|---|---|---|---|
| 18 | `quadricBigrading m A κ α β p`, `quadricHodgeData` | `GSTQuadricHodgeData.lean:719-737`, `:865-887` | `p = m`: `spanBigrading ![α, β]`; `p = 0`: `stashBigrading`; `0 < p ≤ 2m, p ≠ m`: `spanBigrading (fun _ => κ p)`; else `stashBigrading`. `κ α β` are SUPPLIED classes (`:719-722`); the cycle-class map is a SUPPLIED functional reading `Z_A ↦ α`, `Z_B ↦ β` (`:684-712`). Assembled from supplied functionals and ruling classes — the ledger's verdict. |
| 19 | `zeroBigrading` (×2), `finitePointZeroBigrading` | `GSTFinitePointHodgeData.lean:135-146`, `GSTTwelvePointHodgeData.lean:110-121`, `GSTG0BFinitePoint.lean:289-305` | `fun _ => ⊤` on `Fin 1` — forced by `spans` at weight 0 (`bigrading_weightZero_unique`, `GSTG0BArbitraryWorld.lean:238-252`). Honest, and independent of the assembly. |
| 20 | `deadBigrading p hp` (×2) | `GSTFinitePointHodgeData.lean:154-205`, `GSTTwelvePointHodgeData.lean:129-176` | `fun _ => ⊥` on a subsingleton carrier — forced (`bigrading_eq_of_subsingleton`, `GSTG0BArbitraryWorld.lean:258-282`). |
| 21 | `sevenAxisGrading p` | `GSTSevenAxisReadSpace.lean:285-288` | `if slotSpace p j = Space.altMinus then ⊥ else ⊤` on `ReadSpace` — not a cohomology carrier. |
| 22 | `hodgeBigradingAlong D hA p` | `GSTCanonicalOrbitLaws.lean:123-129` | transport of `D.hodgeBigrading p` along `A = D.analytification`. |

**Summary.** Sites 1–3, 5–7 are shapes legal at every carrier and blind to `V`. Site 4 is the only engine that *could* produce the true decomposition, and it consumes a `HodgeFiltrationGate` for which the repo has no non-pure term. Sites 19–20 are the two forced faces (weight 0; dead carrier) where the shape is the truth regardless of construction. Sites 11 and 13 install the pure reading as the B-field at `ℙⁿ` and at every world respectively.

## 3. What Mathlib v4.33.0-rc2 offers toward the true bigrading

| Search | Result in `/tmp/mathlib-src/mathlib4-4.33.0-rc2` |
|---|---|
| `HodgeTheory`, `Hodge` | No Hodge theory. Only hits: `Mathlib/RingTheory/Perfectoid/BDeRham.lean:41,44` and `FontaineTheta.lean:35` (p-adic Hodge theory, the ring `B_dR`); `Mathlib/ModelTheory/Fraisse.lean` (unrelated). |
| `CompactKähler`, `Kähler` | No complex geometry. `Kähler` occurs only as Kähler differentials: `Mathlib/RingTheory/Kaehler/{Basic,Polynomial,TensorProduct,JacobiZariski}.lean`. |
| `Dolbeault` | Nothing. |
| `HodgeFiltration`, `de Rham` | Nothing for varieties; `de Rham` only inside `BDeRham.lean`. |
| `coherentCohomology`, quasi-coherent | Nothing. No `QuasiCoherent` class anywhere under `Mathlib/AlgebraicGeometry/`; only `Scheme.Modules := SheafOfModules X.ringCatSheaf` (`Mathlib/AlgebraicGeometry/Modules/Sheaf.lean:39`), `pushforward`/`pullback` (`:166`, `:183`), `Tilde.lean`. |
| `ProjectiveSpace` cohomology | Nothing. `Mathlib/AlgebraicGeometry/ProjectiveSpectrum/{Basic,Functor,Proper,Scheme,StructureSheaf,Topology}.lean` contain no "cohomolog" token. No computation of `H^{2p}(ℙⁿ)` exists; the repo gates it as `AmbientProjectiveCohomologyData` (`GSTG0DebtPn.lean:164-172`, classical-unimplemented). |
| `Sheaf.cohomology` | `Mathlib/CategoryTheory/Sites/SheafCohomology/{Basic,Cech,MayerVietoris}.lean`: `Sheaf.H F n` = Ext from the constant sheaf (`Basic.lean:59`) for `Sheaf J AddCommGrpCat` with `[HasSheafify] [HasExt]`; `functorH` (`:155`). Abelian sheaves on a site only — no `Module ℚ`-sheaf of coherent modules, no hypercohomology of a complex of sheaves. Scheme sites exist (`Mathlib/AlgebraicGeometry/Sites/Small*.lean`). |
| `GAGA` | Nothing. No complex-analytic spaces. `Mathlib/Geometry/Manifold/Complex.lean` proves two theorems about holomorphic functions on smooth complex manifolds and lists sheaf theory as TODO. `Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean:73` defines `extDeriv` on a normed space, not on a manifold — no de Rham complex. |
| singular (co)homology | `Mathlib/AlgebraicTopology/SingularHomology/Basic.lean` — the base of the repo's `RationalSingularCohomology` (`GSTGeometricRealizationStage2F.lean:71-99`, `linearYonedaObj` + `homology`). No Hodge-theoretic statement on it. |

**Which `HodgeBigrading` fields could be built from Mathlib today.**
- `component` / `independent` / `spans`: for ANY supplied family of submodules, Mathlib's lattice API proves `iSupIndep` and the supremum law — the repo already does this at sites 1–3, 5. For the TRUE decomposition, `component a` must first be *defined* as `H^{a,2p-a}` of `V(ℂ)`; Mathlib offers no object from which to define it. So: the three fields are verifiable for supplied components, not constructible from the complex structure.
- `ppComponent`: not a field; it is `component (ppIndex p)` (`Stage2G.lean:92-97`). Nothing to build beyond `component`.
- Missing at every step of the owner's stated route (`GSTCanonicalGenuineFamily.lean:220-225`): singular ↔ de Rham comparison; the holomorphic de Rham / Dolbeault complex; hypercohomology of a complex of sheaves; `E_1`-degeneration for smooth projective carriers; even the Betti numbers of `ℙⁿ`. None is in this Mathlib tree.

## 4. The dependency: which parts of `GSTHypothesis (canonicalGenuineFamilyOf inp)` need the TRUE bigrading

The target (`GSTHodgeProofSpine.lean:15-16`) is `∀ V, NativeGSTSingleFoldOrbitLaw V (data V)`, i.e. `∀ V p, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`). Three definitions consume `hodgeBigrading`, and all three are monotone in the same direction:

1. `ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)` (`GSTClassicalHodgeFiberedCosmology.lean:44-47`) — the fibre IS the supplied subspace; a smaller `ppComponent` gives a smaller fibre.
2. `IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` (`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:123-125`) — `⊤` is taken INSIDE the fibre, so a smaller fibre is a weaker cyclicity demand. The certificate's `seed_hodge` and `word_hodge` (`:59-62`) also only ask membership in `rationalHodgeSubspace (H.hodgeBigrading p)`.
3. The conclusion `EveryHodgeClassIsRationalAlgebraic H := ∀ p, ∀ alpha, alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ∃ Z, H.cycleClass p Z = alpha` (`GSTClassicalHodgeExactClayStatement.lean:49-54`) and `BigradedBettiHodgeStatement V H := ∀ p, rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)` (`GSTGeometricRealizationStage2G.lean:152-157`).

**The place where a smaller subspace makes the conclusion true by construction.** `Stage2G.lean:156-157` (`rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`) is an inequality with the supplied subspace on the left; `bot_le` proves it at the zero subspace. The owner's span engine makes this explicit: `rationalHodgeSubspace (spanBigrading c p hp) = Submodule.span ℚ (Set.range c)` (`GSTPositiveDimensionalLiveCoreKit.lean:383-386`). Feed `c` = the classes the supplied cycle-class functionals read out, and the Hodge statement holds by construction: `quadricBigrading` puts `spanBigrading ![α, β]` at the middle weight while `quadricMiddleCycleClassC` sends `Z_A ↦ α`, `Z_B ↦ β` (`GSTQuadricHodgeData.lean:728-730`, `:684-712`). Fibre := span of supplied classes; cycle map := functionals onto them. Nothing geometric separates the result from the true statement.

**Exact Lean mechanism.** If `D₁.ppComponent ≤ D₂.ppComponent` then `rationalHodgeSubspace D₁ ≤ rationalHodgeSubspace D₂` (`Submodule.comap` is monotone in its argument), so `ClassicalHodgeFiber V H p` shrinks by that inclusion, and the Hodge statement at weight `p` for `D₂` implies the one for `D₁` by transitivity of `≤`. Cyclicity is `span ℚ (range C.hodgeOrbit) = ⊤` with `⊤` taken inside the fibre, so a certificate built against the smaller bigrading has to span fewer elements; at the zero fibre every certificate spans (`GLMW5 §3`). The two extremes the repo itself certifies:
- `ppComponent = ⊥` (sites 2, 20): `rationalHodgeSubspace = ⊥` (`GSTPositiveDimensionalLiveCoreKit.lean:239-252`); cyclicity is free (`exists_cyclic_certificate_of_subsingleton_fiber`, `GSTHypothesisBBHSAssembler.lean:89-98`); the Hodge statement is `bot_le`.
- `ppComponent = ⊤` (sites 1, 11, 13): `rationalHodgeSubspace = ⊤` (`rationalHodgeSubspace_of_top`, `GSTFinitePointHodgeData.lean:348-352`); the chart Hodge statement becomes FULL surjectivity of the cycle-class map (`chartHodgeStatement_of_fiberTop_iff`, `GSTG0BArbitraryWorld.lean:165-183`), and one non-algebraic class refutes it (`chartHodgeStatement_pure_kill`, `:190-198`). Since the Hodge conclusion is a theorem of `GSTHypothesis` (`exactHodge_of_one_GST_fold_orbit`, `GSTHodgeSingleHypothesisOrbitCore.lean:40-45`), `GSTHypothesis` itself is FALSE at any world where the pure reading meets a non-algebraic even class.

So the dependency is not on the bigrading being "large" or "small" but on it being the TRUE one: the family of statements `{S ≤ range (cl)}` and `{span orbit = ⊤ in S}` over all submodules `S` is indexed by the bigrading, and the target statement is the one member with `S = H^{p,p} ∩ H^{2p}(ℂ,ℚ)`. The partial pinning the repo proves: at weight 0 any two bigradings agree (`bigrading_weightZero_unique`, `GSTG0BArbitraryWorld.lean:238-252`); on a vanishing carrier any two agree (`:258-282`); any bigrading with fibre `⊤` is the pure one (`ppComponent_of_rationalHodgeSubspace_top`, `GSTG0IdentificationSeam.lean:234-236`; `hodgeBigrading_eq_of_pure`, `:217`). At a general live positive weight nothing pins `ppComponent` — `purePPBigrading`, `stashBigrading` and `spanBigrading c` for every `c` are all terms of the same type.

**What "independently justified canonical" therefore requires of `hodgeBigrading` (GLM reading).**
- (R1) `ppComponent p = F^p ⊓ κ̄(F^p)` for the TRUE Hodge filtration `F` of `V(ℂ)` — the shape `hodgeBigradingOfGate_ppComponent` (`GSTG0BArbitraryWorld.lean:536-542`) already pins, with `G.F` the true filtration. The repo has no term of `HodgeFiltrationGate` with `F` other than the pure steps.
- (R2) Independence: `F` must be built from `V` (GAGA + de Rham), not from the same functionals/classes that define `cycleClass`. Sites 3 and 18 fail (R2) by construction.
- (R3) Canonicity at every live positive weight: a uniqueness theorem for the true decomposition. The repo proves uniqueness only on the three forced faces above.

## 5. GLM-PROPOSED Lean statement (file: `glm/lean/GLMW5-1.lean`, unchecked)

The degenerate-bigrading fact, and its dual, are TRUE; the file proves them (repo-typed; no placeholder, no new axiom, no changed target):

- `rationalHodgeSubspace_eq_bot_of_ppComponent_eq_bot (D) (hbot : D.ppComponent = ⊥) : rationalHodgeSubspace D = ⊥` — generalises the owner's `rationalHodgeSubspace_stash_eq_bot` from the stash engine to any bigrading, at any weight (the proof body is the owner's, `GSTPositiveDimensionalLiveCoreKit.lean:243-252`).
- `chartHodge_of_ppComponent_eq_bot`, `exists_cycle_of_ppComponent_eq_bot` — the chart Hodge statement holds by `bot_le`; the zero cycle represents every class of the fibre.
- `subsingleton_hodgeFiber_of_ppComponent_eq_bot`, `isKrylovCyclic_of_subsingleton_hodgeFiber (C)` — EVERY certificate is cyclic on a zero fibre (the owner's body `GSTHypothesisBBHSAssembler.lean:93-98` for an arbitrary `C`).
- `zeroWordCertificate_isKrylovCyclic_of_ppComponent_eq_bot`, `emptyWordSeedCertificate_isKrylovCyclic_of_ppComponent_eq_bot` — the empty word is cyclic.
- `exists_cyclic_certificate_canonical_of_ppComponent_eq_bot (inp) (hbot : (inp.hodgeBigrading V p).ppComponent = ⊥)` — the weight-`p` chart of the orbit law holds for the canonical family at any zero-diagonal weight. This is the exact dual of the owner's inflation certificate, and it is why the docstring pin (`GSTCanonicalGenuineFamily.lean:225-226`) is load-bearing: nothing in the Lean record excludes `inp.hodgeBigrading V p := stashBigrading _ (2 * p)` at positive weights.
- `subsingleton_cohomology_zero_of_ppComponent_eq_bot` — the reading is unavailable at weight 0 unless `H^0` vanishes (the owner's `rationalHodgeSubspace_eq_top_of_degree_zero` forces the weight-0 fibre to be `⊤`).

Consequence for the ℙⁿ row: `purePPBigrading` (diagonal `⊤`) and the true decomposition agree at `ℙⁿ` exactly when every rational degree-`2p` class is of type `(p,p)`; that premise is not proved in the repo or in Mathlib.

## 6. Exact gaps

1. No Lean definition of "true `H^{p,p}`" exists in the repo or Mathlib; the pin at `GSTCanonicalGenuineFamily.lean:225-226` has no formal counterpart.
2. No term of `HodgeFiltrationGate (RationalSingularCohomology A (2 * p)) (2 * p)` with a non-pure `F`; the only gate families (`arbitraryFiltrationOfConjugations`, `hodgeConjFiltrationData`) produce `purePPBigrading` (`GSTG0BProjective.lean:473-479`, `GSTHodgeConjArbitraryV.lean:301-305`).
3. No construction of the Hodge filtration, Dolbeault cohomology, holomorphic de Rham complex, hypercohomology, `E_1`-degeneration, GAGA, or `H^{2p}(ℙⁿ)` in Mathlib 4.33.0-rc2.
4. At `ℙⁿ` the value `purePPBigrading` is identified with the truth only under `AmbientProjectiveCohomologyData` + the purity fibre law, both classical-unimplemented (`GSTG0DebtPn.lean:164-172`; `GSTG0BProjective.lean:116, 121`).
5. The model-world bigradings (sites 3, 18) are definitional functions of the supplied seed classes that also define the cycle-class map; the ledger says so (`GSTCanonicalGenuineFamily.lean:71-73`).
