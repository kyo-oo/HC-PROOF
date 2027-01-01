# W34 (E.34) — Monogenic and boundary grades

Labels: OWNER (quoted, file:line at HEAD `136ef5b9`, branch `glm53/universal-gst-word`) / GLM-PROVED / GLM-PROPOSED (Lean, unchecked) /
GLM-INFERENCE (paper) / OPEN. Notation of W01: `E := RationalSingularCohomology H.analytification (2*p)`,
`U := rationalHodgeSubspace (H.hodgeBigrading p)`, `ClassicalHodgeFiber V H p := ↥U`, `cl := H.cycleClass p`.
No Lean was run (rule 1). `W33-live-seeds.md` is not present in this directory at the time of writing.

## 0. Verdict

1. The owner already PROVED the monogenic payment for arbitrary `(V, H, p)`: `MonogenicStratum V H p →
   ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (`GSTStratificationGate.lean:232-241`),
   with the explicit certificate `C = emptyWordSeedCertificate Z hZ` (`:187-199`). It is the `p`-SLICE of the law only.
2. The hypothesis of the monogenic stratum is exactly two facts: (i) the fibre is a line `U = ℚ·cl Z` (pure Hodge theory) and
   (ii) its generator is a native class (`Z` native, `cl Z ∈ U`) — the Hodge statement on the line `ℚ·u`.
3. Of the boundary grades, only `p = 0` is an owner theorem for arbitrary `V` (given connectedness, nonemptiness and the
   supplied augmentation). `p = dim X` is paid by the same engine given the supplied degree-trace structure `D` and the
   classical reading of the top fibre (not an owner theorem). `p = 1` is as open as the general case in this repository.
4. `p > dim X` is NOT free in Lean: the vanishing of `RationalSingularCohomology` above degree `2·dim X` is not an owner
   theorem for arbitrary `V`; the chart is free iff the SUPPLIED bigrading has `ppComponent = ⊥` (GLMW51 §1-§3).
5. The empty word is cyclic exactly on fibres of rank ≤ 1 (dead or monogenic); any rank-one word exactly on fibres of rank ≤ 2
   (GLM-PROVED). Neither can pay a live chart of rank ≥ 3.

## 1. Target statement

At a chart `(V, H, p)` the target (W01 §1) is `∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`, the
`p`-instance of OWNER `NativeGSTSingleFoldOrbitLaw V H := ∀ p, ∃ C, C.IsKrylovCyclic`
(`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`), with
`IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤`
(`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:123-125`), `⊤` inside `ClassicalHodgeFiber V H p`.

## 2. (a) The owner's strata and theorems, verbatim

OWNER `GSTStratificationGate.lean` (variables `{V} {H} {p}` at `:104-105`; no typeclass assumptions anywhere in §1-§3):
```lean
def ChartHodgeStatement (V) (H) (p : ℕ) : Prop :=                               -- :115-118
  rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)
def DeadStratum (V) (H) (p : ℕ) : Prop := Subsingleton (ClassicalHodgeFiber V H p)   -- :123-125
def MonogenicStratum (V) (H) (p : ℕ) : Prop :=                                   -- :130-135
  ∃ Z : codimensionCycles V.X p,
    ∃ hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p),
      ∀ x : ClassicalHodgeFiber V H p, ∃ r : ℚ, x = r • (⟨H.cycleClass p Z, hZ⟩ : ClassicalHodgeFiber V H p)
def LiveSupplyStratum (V) (H) (p : ℕ) : Prop :=                                  -- :143-150 (THE GENERAL STRATUM)
  ∃ (d : ℕ) (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) (ι : Type)
    (R : ι → RealizedFiniteClosedCorrespondence V H p) (hR : ∀ i, (R i).HodgeCompatible),
    Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤
def LiveSeedSupplyStratum (V) (H) (p : ℕ) : Prop :=                              -- :159-169 (supply + seed)
```
The general stratum's name is `LiveSupplyStratum`; its HC-grade refinement is `LiveSeedSupplyStratum`, and OWNER
`liveSeedSupplyStratum_iff` (`:388-392`) says `LiveSeedSupplyStratum V H p ↔ LiveSupplyStratum V H p ∧ ChartHodgeStatement V H p`.
`MonogenicStratum` does NOT require `cl Z ≠ 0`; hence `DeadStratum → MonogenicStratum` (take `Z = 0`, `r = 0` with
`Subsingleton.elim x 0`) — GLM-INFERENCE. The owner's trichotomy hypothesis is `DeadStratum ∨ MonogenicStratum ∨ LiveSupplyStratum`
at every `(V, p)` (`GSTHypothesis_of_trichotomy_seed_supply`, `:413-417`; iff-form `:494-503`).

Owner theorems proving the law on the dead / monogenic strata (search `Monogenic` over owner files; each is for ARBITRARY `V`, `H`, `p`):
| Theorem | file:line | Statement | Scope |
|---|---|---|---|
| `isKrylovCyclic_of_monogenic (C) (hgen : ∀ x, ∃ r, x = r • C.hodgeOrbit 0) : C.IsKrylovCyclic` | `GSTStratificationGate.lean:215-224` | cyclicity from one-generator spanning | arbitrary `C` |
| `exists_cyclic_certificate_of_monogenic_stratum (hmono : MonogenicStratum V H p) : ∃ C, C.IsKrylovCyclic` | `:232-241` | the monogenic payment, certificate `emptyWordSeedCertificate Z hZ` | arbitrary `V H p`, ONE weight |
| `exists_cyclic_certificate_of_monogenic_chart (Z) (hZ) (hmono : ∀ x ∈ U, ∃ r, x = r • cl Z)` | `GSTUniversalGenuineClosure.lean:159-171`; root-only twin `GSTUniversalClosure.lean:361-373` | same, unpacked hypothesis | arbitrary `V H p` |
| `native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights (h : ∀ q, Subsingleton fiber q ∨ ∃ Z q, cl Z ∈ U ∧ ∀ x ∈ U, ∃ r, x = r • cl Z) : NativeGSTSingleFoldOrbitLaw V H` | `GSTNativeSingleFoldOrbitLawLanding.lean:241-262`; twin `GSTUniversalClosure.lean:380-392` | the FULL law (all weights) for dead-or-monogenic data | arbitrary `V H`, hypothesis at EVERY `q` |
| `native_GST_single_fold_orbit_law_of_subsingleton_weights (hsub : ∀ q, Subsingleton fiber q)` | `GSTNativeSingleFoldOrbitLawLanding.lean:227-233` | all-dead worlds | arbitrary `V H` |
| `exists_cyclic_certificate_of_subsingleton_fiber (hsub)` | `GSTHypothesisBBHSAssembler.lean:89-98` | dead chart paid with `GSTHodgeProofSpine.zeroWordCertificate V H p` | arbitrary `V H p` |
| `chartHodgeStatement_of_monogenic_stratum (hmono) : ChartHodgeStatement V H p` | `GSTStratificationGate.lean:322-326` (algebraic form `:309-317`) | HC is free on the monogenic stratum | arbitrary `V H p` |
| `chartHodgeStatement_of_dead_stratum (hdead)` | `:299-303` | HC is free on the dead stratum | arbitrary `V H p` |
`GSTUniversalClosure` is root-only (imports `GSTDegenerateFamilyRefutation`; gate header `:66-72`), so the importable names are the
`GSTStratificationGate` and `GSTUniversalGenuineClosure` / `GSTNativeSingleFoldOrbitLawLanding` ones. Monogenicity is a real
hypothesis: OWNER `GSTStratificationModelWorlds.lean:370,401` proves it for `projectiveWorld n` at `p = 0` and `p = q+1`, and
`:597,619` proves `¬ MonogenicStratum V (offWorldDatum V) 0`.

## 3. (b) The monogenic proof on paper, in the owner's names

Given `Z : codimensionCycles V.X p`, `hZ : cl Z ∈ U`, `hgen : ∀ x : ↥U, ∃ r, x = r • ⟨cl Z, hZ⟩`.
The certificate is exactly
```lean
⟨word := [], word_hodge := _, seedCycle := Z, seed_hodge := hZ⟩ = GSTStratificationGate.emptyWordSeedCertificate Z hZ   -- OWNER :187-199
```
`word_hodge` is the owner's proof: `(realizedWordPair []).cohomologyOperator = 0` by `rfl` (`:194-196`), so the word operator is `0`
and `0 • alpha.1 = 0 ∈ U`. The orbit (W01: `(C.hodgeOrbit n).val = T^[n] (cl a)`): OWNER `emptyWordSeedCertificate_hodgeOrbit_zero`
(`:204-209`, by `rfl`): `C.hodgeOrbit 0 = ⟨cl Z, hZ⟩`; and for `n ≥ 1`, `T = 0` gives `T^[n] (cl Z) = 0`, so
`C.hodgeOrbit (n+1) = ⟨0, _⟩ = 0` (GLM-INFERENCE; GLM-PROPOSED Lean below). Hence the orbit is `cl Z, 0, 0, …` and
`span ℚ (range C.hodgeOrbit) = span ℚ {⟨cl Z, hZ⟩}` (a span is unchanged by adjoining `0`). `IsKrylovCyclic` for the empty word is
therefore EQUIVALENT to `hgen`: (⟸) is the owner's `isKrylovCyclic_of_monogenic` (`:215-224`, `top_unique` + `Submodule.smul_mem`
+ `Submodule.subset_span ⟨0, rfl⟩`); (⟹) if the span of one vector is `⊤`, every `x ∈ ↥U` is in `span ℚ {⟨cl Z, hZ⟩}`, i.e.
`∃ r, r • ⟨cl Z, hZ⟩ = x` (`Submodule.mem_span_singleton`). So the empty word is cyclic IFF the chart is monogenic (or dead with `Z = 0`).
The zero-word twin is `GSTHodgeProofSpine.zeroWordCertificate V H p` — defined in the namespace `GSTHodgeProofSpine` of
`GSTHodgeTriangularDischarge.lean:56-71` (namespace `:19-107`; the file `GSTHodgeProofSpine.lean` itself, 40 lines, defines no such term),
with `word := []`, `seedCycle := 0`; it is cyclic iff the chart is dead (`GSTHypothesisBBHSAssembler.lean:89-98`, GLMW51 `:134-139`).

The theorem, in the owner's correct form (the `p`-slice; the full law needs the hypothesis at every weight, table above):
```lean
theorem MonogenicStratum.orbitLaw_slice (hmono : MonogenicStratum V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic   -- = OWNER exists_cyclic_certificate_of_monogenic_stratum
theorem MonogenicStratum.chartHodge (hmono : MonogenicStratum V H p) : ChartHodgeStatement V H p
                                                                                 -- = OWNER chartHodgeStatement_of_monogenic_stratum
```
`MonogenicStratum V H p → NativeGSTSingleFoldOrbitLaw V H` is FALSE as stated (`NativeGSTSingleFoldOrbitLaw` quantifies over all `p`):
counter-model — `E = ℚ²` at weight 0 with `U = E` and `cl` surjective at weight 0, `U₁ = ℚ·e₁` at weight 1 monogenic; weight 0 is not
monogenic and the licence algebra is `{0}` (no licensed operator moves `e₁`), so no certificate is cyclic at weight 0.

Hypothesis identified as the Hodge statement on the line `ℚ·u` (`u := cl Z`): `hgen` splits into
(i) `U = ℚ·u` — a pure Hodge-theoretic rank statement (`finrank ℚ ↥U ≤ 1` and `u ≠ 0`, or `U = ⊥`); it says nothing about cycles;
(ii) `u = cl Z`, `u ∈ U` — "the single rational Hodge class of the line, up to scalars, is algebraic", i.e. the Hodge statement
restricted to the line; for the canonical family `hZ` is OWNER `canonical_algebraic_is_hodge` (`GSTCanonicalGenuineFamily.lean:321-326`,
per W01 §4, conditional on the supplied spine `inp.spine V`).
So the monogenic stratum is PAID as soon as the generator is algebraic — and (ii) is not derivable from (i): §7 M1.

## 4. (c) The boundary grades

* `p = 0` (codim-0 cycles: the components). OWNER `canonical_weight_zero_chart_of_augmentation` (`GSTWeightZeroGateDischarge.lean:361-372`,
  conclusion at `:370`):
  ```lean
  theorem canonical_weight_zero_chart_of_augmentation (inp : ClassicalG0Inputs)
      (haug : ∀ V, componentCohomologyZeroEquiv (inp.analytification V)
          ((canonicalGenuineFamilyOf inp V).cycleClass 0 (codimensionZeroFundamentalCycle V)) = fun _ => 1)
      (V) (hconn : Subsingleton (ZerothHomotopy ↥(inp.analytification V).space)) (hne : Nonempty ↥(inp.analytification V).space) :
      ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) 0, C.IsKrylovCyclic
  ```
  proved through OWNER `canonical_weight_zero_free` (`GSTUniversalGenuineClosure.lean:327-335`, hypothesis
  `canonical_weight_zero_generator inp`, `:312`) and `canonical_weight_zero_generator_of_augmentation` (`GSTWeightZeroGateDischarge.lean:334`).
  Status: PROVED for arbitrary `V` given `hconn`, `hne` and the SUPPLIED augmentation `haug` ("NOT derivable from the G0-D spine laws",
  `:376-380`). Nonvanishing of the point class, OWNER `codimensionZeroPoint_cycleClass_ne_zero [Nonempty V.X] (D : ProjectiveDegreeTraceSemantics V H) :
  H.cycleClass 0 (codimensionPointCycle V.X 0 (someCodimensionZeroPoint V)) ≠ 0` (`GSTClassicalHodgeZeroWeightLocalSeed.lean:93-103`),
  conditional on the SUPPLIED structure `ProjectiveDegreeTraceSemantics V H` (`GSTClassicalHodgeProjectiveDegreeTrace.lean:74-84`: `trace`,
  `pointDegree`, `pointDegree_pos : 0 < pointDegree q x`, `trace_point_cycleClass : trace q (cl q (pt x)) = pointDegree q x`).
  Its 6-line proof (`:98-103`: `trace q` of a zero class is `0`, but equals `pointDegree q x > 0`) uses nothing about `q = 0`.
* `p = dim X =: n` (0-cycles). Classically `H^{2n}(X,ℚ)` is purely of type `(n,n)`, so `U_n = H^{2n}(X,ℚ)`, of rank the number of
  connected components, generated by the class of any closed point. In owner Lean the only nonvanishing theorem is the weight-0 one above;
  the identical proof gives (GLM-PROPOSED) `H.cycleClass q (codimensionPointCycle V.X q x) ≠ 0` for ANY `q` and
  `x : CodimensionPoint V.X q`, given `D`. The generating statement `∀ x ∈ U_n, ∃ r, x = r • cl n (pt)` is the classical
  Poincaré/Hodge reading of the supplied bigrading ("so that `ppComponent p` IS the true `H^(p,p)`", `GSTCanonicalGenuineFamily.lean:219-231`,
  MISSING INPUT G0-B) — NOT an owner Lean theorem. Status: SUPPLIED (G0-B) + supplied `D`; paid by the monogenic engine once supplied.
* `p = 1` (divisors). Classically `U₁ = NS(X) ⊗ ℚ` by the Lefschetz (1,1) theorem. In this repository Lefschetz (1,1) appears only in prose
  (`GSTLefschetzCrown.lean:17,50`, `GSTHodgeAssault.lean:22`, `GSTUniversalCodimensionTwoPrimitiveExtraction.lean:9,71`, ...) or for
  model-world operator (`lefschetzOp` on integer `WaveCoef` arrays, `GSTLefschetzCrown.lean:255`) or as a NAMED HYPOTHESIS (`bareLefschetz`:
  `bigradedBettiHodge_of_conservedCharge_and_bareLefschetz`, `GSTClassicalHodgeBareLefschetzSpineFinale.lean:109,176`). There is no owner
  theorem `ChartHodgeStatement V H 1` for arbitrary `V`, and a classical theorem may not be used as an acquisition (rule 2).
  Mathlib is not on disk in this clone: "absent from Mathlib" is GLM-INFERENCE, not grep-verified. Moreover `finrank U₁ = ρ(X)` is typically ≥ 2, so the monogenic engine does not apply either.
  Status: OPEN — `p = 1` is exactly as open as the general case here (classically it is a theorem).
* `p > dim X`. Classically `H^{2p}(X,ℚ) = 0`, so `U_p = ⊥` and the chart is dead. In owner Lean the vanishing of
  `RationalSingularCohomology (analytification V) (2*p)` for `p > dim V` is NOT available for arbitrary `V`: it is recorded as
  "finrank 1 for `p ≤ n`, vanishing above — classical-unimplemented" for ℙⁿ under the named gate `AmbientProjectiveCohomologyData`
  (`GSTCanonicalGenuineFamily.lean:64-73`, `GSTG0DebtPn.lean:141-149`) and as model-world vanishing receipts (`GSTC1Finiteness.lean:221,296`).
  The fibre is whatever the supplied bigrading `inp.hodgeBigrading V p` says. The chart is free IFF `(H.hodgeBigrading p).ppComponent = ⊥`
  (GLM-PROPOSED `GLMW51.lean:49-60`, `:101-119`, `:134-139`, `:155-161`); the owner's own gate already covers this case as `DeadStratum`.
  Status: SUPPLIED (G0-B vanishing); NOT free without it.

## 5. (d) Summary table

| Grade | Owner status | What is needed |
|---|---|---|
| `DeadStratum` (any `p`) | PROVED, arbitrary `V H p` (`GSTStratificationGate.lean:232-241` via `Z = 0`; assembler `:89-98`) | nothing |
| `MonogenicStratum` (any `p`) | PROVED, arbitrary `V H p` (`:232-241`, `:322-326`) | a native `Z` with `cl Z ∈ U` generating `U` |
| `p = 0` | PROVED given `hconn`, `hne`, SUPPLIED augmentation (`GSTWeightZeroGateDischarge.lean:361-372`) | constructor of the augmentation / `D` for the canonical family |
| `p = dim X` | SUPPLIED (classical top fibre) + supplied `D`; no owner theorem | the G0-B reading of the top fibre; point nonvanishing (GLM-PROPOSED copy of `:93-103`) |
| `p = 1` | OPEN in the repository (classical: Lefschetz (1,1)) | `ChartHodgeStatement V H 1` from owner-native data; no rank-one shortcut |
| `p > dim X` | SUPPLIED (vanishing is G0-B, classical-unimplemented) | `(inp.hodgeBigrading V p).ppComponent = ⊥`, then GLMW51 §3 |
| general `LiveSupplyStratum`, `0 < p ≤ dim X` | OPEN | live seed + licensed letters with no trapped pivot (W01 §7) |

## 6. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

```lean
import GSTStratificationGate
import GSTClassicalHodgeProjectiveDegreeTrace

/-- Monogenic payment, explicit certificate (the owner's `exists_cyclic_certificate_of_monogenic_stratum` with its term). -/
theorem glm_isKrylovCyclic_emptyWordSeed {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (Z : codimensionCycles V.X p) (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hgen : ∀ x : ClassicalHodgeFiber V H p,
      ∃ r : ℚ, x = r • (⟨H.cycleClass p Z, hZ⟩ : ClassicalHodgeFiber V H p)) :
    (GSTStratificationGate.emptyWordSeedCertificate Z hZ).IsKrylovCyclic :=
  GSTStratificationGate.isKrylovCyclic_of_monogenic _ hgen

/-- The orbit of the empty-word certificate is the seed followed by zeros (owner `rfl` at `GSTStratificationGate.lean:194-196`). -/
theorem glm_emptyWordSeed_hodgeOrbit_succ (Z hZ) (n : ℕ) :
    (GSTStratificationGate.emptyWordSeedCertificate Z hZ).hodgeOrbit (n + 1) = 0

/-- Rank-one bridge: a fibre of rank ≤ 1 carrying a nonzero native class is monogenic (hence paid, `:232-241`). -/
theorem glm_monogenicStratum_of_rank_le_one
    [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)) (hne : H.cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) ≤ 1) : MonogenicStratum V H p

/-- Point nonvanishing at every grade: verbatim copy of the owner's weight-0 proof (`GSTClassicalHodgeZeroWeightLocalSeed.lean:98-103`). -/
theorem glm_pointCycleClass_ne_zero [Nonempty V.X] (D : ProjectiveDegreeTraceSemantics V H)
    (q : ℕ) (x : CodimensionPoint V.X q) : H.cycleClass q (codimensionPointCycle V.X q x) ≠ 0
```
Paper proofs: `glm_emptyWordSeed_hodgeOrbit_succ` — the word operator is `0`, `0^[n+1] = 0`, `0 (cl Z) = 0`, and the fibre element
with value `0` is the subtype zero. `glm_monogenicStratum_of_rank_le_one` — let `u := ⟨cl Z, hZ⟩ ≠ 0` (`Subtype.ne_of_val_ne hne`);
`W := span ℚ {u} ≠ ⊥`; `finrank W ≤ finrank ↥U ≤ 1` (`Submodule.finrank_mono`, `finrank_top`) and `finrank W ≠ 0`, so `W = ⊤`
(Mathlib `Submodule.eq_top_of_finrank_eq`; the Mathlib names in this paragraph — also `Submodule.mem_span_singleton`,
`Subtype.ne_of_val_ne`, `Submodule.finrank_mono`, `finrank_top` — are from memory: Mathlib is not on disk in this clone and the
integrator must confirm them); for `x`, `Submodule.mem_span_singleton` applied to `x ∈ W` gives `r` with `r • u = x`.
`glm_pointCycleClass_ne_zero` — copy of the owner's six lines with `0` replaced by `q` and `someCodimensionZeroPoint V` by `x`.

Dead-stratum certificate: already GLM-PROPOSED in `GLMProposed/GLMW51.lean` (`zeroWordCertificate_isKrylovCyclic_of_ppComponent_eq_bot`,
`:134-139`; `exists_cyclic_certificate_of_ppComponent_eq_bot`, `:155-161`) and OWNER in `GSTHypothesisBBHSAssembler.lean:89-98`.

Abstract warning (GLM-PROVED, `GLMSingleWord.lean:386-399`, axioms printed at `:442`):
```lean
theorem finrank_le_two_of_cyclic_smulRight [FiniteDimensional ℚ F] (f : F →ₗ[ℚ] ℚ) (β : F) (z : F)
    (hcyc : Submodule.span ℚ (Set.range (fun n => ((LinearMap.smulRight f β : Module.End ℚ F) ^ n) z)) = ⊤) :
    Module.finrank ℚ F ≤ 2
```
with `smulRight_span_le` (`:372-383`: the orbit of `g ⊗ β` from `z` lies in `span {z, β}`). A rank-one word cannot pay a fibre of
rank ≥ 3; the empty word (`f = 0` or `β = 0`) has orbit span `ℚ·z` and cannot pay a fibre of rank ≥ 2. So on a live chart of rank
≥ 3 the only payments are Astra's fused words (W01 §2) — never a single rank-one letter and never the empty word.

## 7. Counter-models

* M1 (hypothesis (ii) is not derivable from (i); blocks "rank one ⟹ paid"): `H := zeroCycleClassData H₀` on any `X` with
  `H^{2p} ≠ 0` and a true bigrading: `U` is a line, `cl = 0`, so no `Z` generates `U`, `MonogenicStratum` FAILS, and the target fails
  (W01 §4, `noOrbitLawForZeroCycleClass`, `GSTHodgeProofScope.lean:14-21`). Next definition needed: a nonzero native class on the line.
* M2 (the empty word on rank 2): `E = U = ℚ²`, `cl Z = e₁` (algebraic generator present), licence `{0}`; `emptyWordSeedCertificate Z hZ`
  has orbit span `ℚ·e₁ ≠ ⊤`; `MonogenicStratum` fails, the target fails. So "generator algebraic" pays only the line it generates.
* M3 (rank-one word on rank 3): GLM-PROVED `witness_not_cyclic` (`GLMSingleWord.lean:246`) and `finrank_le_two_of_cyclic_smulRight`.
* M4 (`p > dim X` is not free without vanishing): any supplied bigrading with `ppComponent p ≠ ⊥` at `p > dim X` makes the chart live
  by GLMW51 §1 (contrapositive), and the target there is the general open problem. The honest reading is G0-B's, not a Lean field.

## 8. Paid / assumed / open

* PAID (OWNER, arbitrary `V H p`): monogenic and dead payments and chart-HC (`GSTStratificationGate.lean:232-241, 299-303, 322-326`);
  weight-0 payment given the named hypotheses (`GSTWeightZeroGateDischarge.lean:361-372`).
* ASSUMED (supplied, no constructor for the honest family): G0-B bigrading (hence the top-fibre and vanishing statements),
  `ProjectiveDegreeTraceSemantics`, the weight-0 augmentation, `[FiniteDimensional ℚ ↥U]`.
* OPEN: `ChartHodgeStatement V H 1` and every live chart of rank ≥ 2; a Lean constructor of `D`; the classical top-fibre statement.
