# W38 — Independent audit of circularity in source-acquisition statements (GLM session 037)

## Assignment
Task E.38: quote each named statement (file:line), list its hypotheses, decide `CIRCULAR` / `NOT CIRCULAR` /
`TRICHOTOMY`; write the abstract telescope-debt law in Mathlib-only Lean; audit slice S02. No toolchain
exists: every Lean judgement below is made by reading, not compiling.

## Answer in one sentence
Every audited theorem concluding `Function.Surjective cl` (owner landing, mod-3 worldtrace) assumes a
bank of genuine columns with prescribed reads (`hZ`, `hP`) and/or partial surjectivity (`hW`) — CIRCULAR
at the supply level; `global_cyclic_with_seed`'s `hit` is the cyclic-word conclusion renamed; `chart` is a
genuine trichotomy that discharges nothing; `native_escape` is not circular but needs an unproduced nonzero
commutator; the hypothesis-free equivalences `source_iff_span` and `actual_source_iff_hodge` show
`SourceLaw H (PulseCollection V)` IS the Hodge statement. No non-circular source acquisition for
arbitrary `X` was found.   Label: HODGE-STRENGTH / OPEN.

## Exact statements relied on (file:line, quoted) and Part 1 audit
Boss's definition: CIRCULAR = a hypothesis already gives `q (H.cycleClass p Z) ≠ 0` for the wanted
detector `q`, or a cycle class equal to a prescribed Hodge class, under another name.
`GPS H P` is the acceptance target for pulse set `P` (GSTGlobalPulseSeparation.lean:22-26):
`∀ (p) (ell : E →ₗ[ℚ] ℚ) (alpha : E), alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
ell alpha ≠ 0 → ∃ Z ∈ P p, ell (H.cycleClass p Z) ≠ 0`.

**1. `GSTQuantaFluxSourceLaw.source_iff_span`** (GSTQuantaFluxSourceLaw.lean:86-89)
```lean
theorem source_iff_span (P : ∀ p : Nat, Set (codimensionCycles V.X p)) :
    SourceLaw H P ↔
      (∀ p, rationalHodgeSubspace (H.hodgeBigrading p) ≤
          Submodule.span ℚ ((H.cycleClass p) '' P p)) := by
```
with `abbrev SourceLaw (P) : Prop := GPS H P` (:25-26). Hypotheses: none (section variables `V`, `H`).
Verdict: **NOT CIRCULAR** — zero hypotheses, and it constructs no `P`; both sides are Hodge-strength
statements about the given `P`, so `SourceLaw H P` fed in as a *hypothesis* is a Hodge-strength premise.

**2. `GSTQuantaFluxActualPulseSource.actual_source_iff_hodge`, `SourceLaw`** (:37-40)
```lean
theorem actual_source_iff_hodge (H : HodgeBigradedBettiData V) :
    SourceLaw H (PulseCollection V) ↔ EveryHodgeClassIsRationalAlgebraic H :=
```
`EveryHodgeClassIsRationalAlgebraic` (GSTClassicalHodgeExactClayStatement.lean:49-54) is
`∀ p ∀ alpha, alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ∃ Z : codimensionCycles V.X p,
H.cycleClass p Z = alpha`, the single-cycle chart Hodge statement at every `p`. `PulseCollection`
(:23-25) and Astra's `pulseSet` (GSTNativeActualPulseRange.lean:24-26) are the same predicate.
Hypotheses: none (besides section `V`, `H`). Verdict: **NOT CIRCULAR** (an equivalence) — but
**HODGE-STRENGTH**: proving the "actual source law" for `PulseCollection V` is literally proving Hodge.
The file header (:3-5, "no Hodge source is assumed") is true and does not change this.

**3. `GSTOwnerNativeSourceConstruction.owner_native_source_landing`, `hZ`, `OwnerExactnessGap`**
(GSTOwnerNativeSourceConstruction.lean:86-96, :109-111)
```lean
theorem owner_native_source_landing {A : Type u} {H : Type v} [AddCommGroup A] [Module ℚ A] [AddCommGroup H]
    (ell c v : ℕ) [Fact ell.Prime] (D : OwnerSourceDatum A H c)
    (hbudget : ∀ j, D.t j + v < D.ν j) (hd : (D.d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (D.R i i : ZMod ell) = 1) (htri : ∀ i j, j < i → (D.R i j : ZMod ell) = 0)
    (hcarry : ∀ j, D.b j = ((ell : ℤ) ^ D.t j) • D.x j + ((ell : ℤ) ^ D.ν j) • D.e j)
    (hproj : ∀ i j, D.P (D.x j) i = (ell : ℤ) ^ v * D.d * D.R i j)
    (hZ : ∀ i j, D.cl (D.Z j) i = (D.P (D.b j) i : ℚ)) :
    Function.Surjective D.cl
def OwnerExactnessGap … (ownerRead : A →+ B) (ownerCharge : B →+ T) : Prop :=
  ∀ b : B, ownerCharge b = 0 → ∃ a : A, ownerRead a = b
```
Hypotheses: the datum `D` (its field `Z : Fin c → A`, :64, is the source columns) and the seven laws
listed. `hZ` prescribes the read of every column; the engine `source_of_prime_power_budget`
(GSTOwnerBottSupportLanding.lean:103-112) consumes `cl (Z j) i = ((ℓ^t j * d * R i j + ℓ^ν j * E i j : ℤ) : ℚ)`,
a mod-ℓ unit-triangular matrix, hence a ℚ-basis of `Fin c → ℚ` inside the image of `cl`. Verdict:
**CIRCULAR (supply)** — the columns are a datum field whose reads are *assumed to match* the receipt
matrix; correct linear algebra that acquires no column (SUCCESS-CONTRACT §3: "a bank whose columns are
assumed to match"). `OwnerExactnessGap`, an unproved `def` naming exactness = surjectivity onto
`ker ownerCharge`, is **CIRCULAR** whenever used as a hypothesis; the file says so (:107-108).

**4. `GSTNativeForcedTwoWorldtrace.actual_source_of_mod3_span`** (:95-104)
```lean
theorem actual_source_of_mod3_span (cl : A →ₗ[ℚ] M) (W : Submodule ℚ M) (hW : W ≤ LinearMap.range cl)
    (b : Module.Basis ι ℚ (M ⧸ W)) (c : BitAddress n → ι → ℤ) (P : BitAddress n → A)
    (hP : ∀ s, W.mkQ (cl (P s)) = decode b (fun i => tensorRead (pulseKernel (R := ℤ)) (fun t => c t i) s))
    (hspan : Submodule.span (ZMod 3) (Set.range (fun t i => (c t i : ZMod 3))) = ⊤) :
    Function.Surjective cl
```
Hypotheses: `hW` (a partial form of the conclusion), `b`, the pulse family `P` with `hP` (the quotient reads
of all `2^n` pulses are prescribed as tensor-mask decodes of latent digits `c`), `hspan`. Verdict: **CIRCULAR**
— `hP` is a bank whose columns are assumed to match; with `hspan` those reads span `M ⧸ W`
(`native_branch_of_whole_reads`, :36-51), so the hypotheses already say "range `cl` contains a spanning
set". `P` is an input, never built.

**5. `GSTSOriginalWord.global_cyclic_with_seed` and `hit`** (GSTSOriginalWord.lean:172-185; `E` =
`RationalSingularCohomology H.analytification (2*p)`)
```lean
theorem global_cyclic_with_seed [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (read : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)) → E →ₗ[ℚ] ℚ)
    (S : Set (Module.End ℚ E)) (hs : ∀ A ∈ S, licensed H p A)
    (hit : ∃ A ∈ Submodule.span ℚ S, Global.receipt (H.cycleClass p a) read A ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic
```
`Global.receipt z read A` is the period determinant `(Matrix.of fun i j : Fin r => read i (A^[j.val] z)).det`
(GSTSPulseGlobalMax.lean:202-203). Hypotheses: finiteness, a genuine seed cycle `a` with Hodge class,
`read`, `S` all licensed (`licensed`, :19-22: realized by a word, preserving the Hodge subspace), `hit`.
Verdict: **CIRCULAR (renamed completeness premise)** — `hit` is exactly the left side of the iff
`global_original` (:94-104) whose right side is a certificate with seed `a` and nonzero receipt, and
`cyclic_read` (:127-132) turns a nonzero receipt into `IsKrylovCyclic`; the nonzero detector reading
on genuine cycle classes is assumed, not found (docstring :169-171: "No realized word is supplied").

**6. Astra's `GSTSUniversalRead.lean`** (180 lines, read fully). `chart` (:128-131):
```lean
theorem chart [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (hz : Bank H p z) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ∨
    (∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (H.cycleClass p)) ∨
    ∃ (b c : Z) (g : E →ₗ[ℚ] ℚ) (F : (Fin n → E) →ₗ[ℚ] ℚ), Blocked H p z b c g F
```
`whole_chart` (:169-176) adds `[FiniteDimensional ℚ (LinearMap.range (H.cycleClass p))]`, builds the bank by
`build` (:33-51, via hypothesis-free `saturate`, GSTSNativeFlux.lean:312-318) and returns the same trichotomy.
Hypotheses: `hz : Bank H p z` (:28-31: each `z i` is an actual pulse that is `0`, a point, or two points;
`determines`: any submodule containing the bank classes contains `LinearMap.range (H.cycleClass p)`) and the
finiteness instance. **No disjunct is the wanted conclusion supplied as a hypothesis**: disjunct 1 is the
conclusion as a *conclusion*; disjunct 2 is `¬ ChartHodgeStatement V H p`; disjunct 3 (`Blocked`, :113-123)
obstructs the cyclic *word* only (F3) and itself *contains* cycles `b`, `c` with nonzero Hodge classes
(:114-115) as conclusions. Verdict: **TRICHOTOMY (discharges nothing by itself)**. Flags:
`set_option maxHeartbeats 8000000` (:18) is a BRIEF §0.5-forbidden token; `Bank.determines` concerns the
image of `cycleClass`, not Hodge classes.

**7. `GSTQuantaFluxEscape.native_escape`** (GSTQuantaFluxEscape.lean:76-98; section variables
`C F G : RealizedCorrespondenceKrylovCertificate V H p`, :71-72). The commutator at the old seed is
assumed **nonzero**: `(live : F.hodgeOperator (G.hodgeOperator C.seed) ≠ G.hodgeOperator (F.hodgeOperator C.seed))`
(:79-80), together with `f`, `g` (:77-78): both challengers commute with the old word on ALL of
cohomology (`Across T U := ∀ a, U (T a) = T (U a)`, :17). Verdict: **NOT CIRCULAR** — the separating
detector `q (W.hodgeOperator C.seed) ≠ 0 ∧ ∀ i, q (C.hodgeOrbit i) = 0` is *derived*
(`exists_linearFunctional_separating_submodule`, :94-95) from non-membership in the old orbit span.
But `live` is an undischarged supply (three realized certificates, nonzero commutator at the old
seed) that nothing in the cone produces (F6). Conditional on `live`, the conclusion delivers a genuine
cycle `(realizedWordPair W.word).cycleOperator C.seedCycle` (:82-83) with Hodge class outside that span.

**8. Theorems concluding `Function.Surjective cl`**: item 3 (`D.cl`), `actual_source_of_full_digit_mask`
(:56-64), item 4, and the engine `actual_source_of_residual_unit_digit_sources` (GSTNativeWorldtraceSourceReturn.lean:252-258:
`(hW : W ≤ LinearMap.range cl) … (hunit : ∀ j, ∃ Z d, W.mkQ (cl Z) = b j + 3 • decode b d)`). About the
pulse family they assume: `P : BitAddress n → A` is given; `hP` prescribes its quotient reads; `hW` puts
the old subspace inside the image. Verdict: **CIRCULAR** (matching bank + partial surjectivity).
Same-shaped, found by grep but NOT audited: `source_of_scaled_triangular_reads`, `source_of_variable_unit_reads`
(GSTOwnerBottSupportLanding.lean:73, :189), `native_surjective_of_coprime_mixed_seed`, `native_surjective_of_detected_cyclic_sectors` (GSTCoprimeWaveFusion.lean:235, :320).

## Result (mathematics)
If `q` vanishes on the native image then `q (α − ∑_{i<n} cl (Z i)) = q α − ∑_{i<n} q (cl (Z i)) = q α`
for every `n`: subtracting old packets never changes the reading, so "the residual goes extinct" is
`q α = 0`, contradicting `q α ≠ 0`; and `∃ c, q (cl c) ≠ 0` is the acceptance conclusion itself for
every `α` with `q α ≠ 0`, being the negation of blindness. So no escape by telescope subtraction exists
for a blind detector, and any chain assuming a nonzero reading of a genuine cycle class (items 3, 4, 5,
8) has assumed its conclusion; items 1, 2, 6, 7 discharge nothing (equivalences, trichotomy, `live`).

## Lean file
`GLMProposed/GLMS37W38.lean` (78 lines, `import Mathlib` only). Theorems: `blind_subtraction_seq`
(a), `blind_telescope_step`, `extinction_iff_blind` (b), `residual_never_extinct`,
`supply_is_conclusion` (c, exactly the requested statement), `blind_has_no_supply`; six `#print axioms`.
Label: **ABSTRACT-LEAN-UNCHECKED**. Identifiers verified by grep in owner files: `map_sum` (237 files;
`simp only [map_sum, map_smul]` GSTGeometricRealizationStage2.lean:326), `map_sub` (213), `Finset.sum_const_zero`
(15), `Finset.range_zero` (2), `Finset.sum_empty` (10), `sub_zero` (92); `∑` with only `import Mathlib`
(GSTGeometricRealizationStage2.lean:53). Expected axioms: subset of `[propext, Classical.choice, Quot.sound]` (unverified).

## Places that supply the wanted cycle under another name
- GSTGeometricRealizationStage2.lean:72-75 — `basisCycle : Fin N → CycleQ` with `basisCycle_address :
  … encode (cycleClass (basisCycle i)) = addressBasis i` for every Hodge-support coordinate: a genuine
  cycle behind each basis vector of the Hodge sector; `hodge_class_has_cycle_witness` (:106-112) then
  "derives" `∃ Z, cycleClass Z = alpha`. Same file :151-156: `hodgeCycleSelector` takes
  `HodgeCycleSurjectivity` (:142-145, the Hodge statement verbatim) as hypothesis `h`.
- GSTOwnerNativeSourceConstruction.lean:64, :95 — datum field `Z : Fin c → A` with `hZ`. GSTNativeForcedTwoWorldtrace.lean:57-61 — `hW` and pulse family `P` with `hP`.
- GSTSOriginalWord.lean:179 — `hit`. GSTGlobalPulseSeparation.lean:22-26 — `GPS H P` is the acceptance
  target itself; `source_span`, `source_to_hodge`, `universal_source_to_hodge` (GSTQuantaFluxSourceLaw.lean:28-46)
  take it as a hypothesis in the honest direction source ⇒ Hodge.

## Slice audit (S02, 11 modules, 1813 lines; all read in full)
All 11 lie inside the transitive repo-import cone of `GSTHodgeProofSpine` / `GSTCanonicalGenuineFamily` /
`GSTUniversalGenuineClosure` (210 / 211 / 271 modules); `GSTQuadraticBlockOrbit` and
`GSTTriangularNativeOrbit` only via `GSTUniversalGenuineClosure`. No `sorry`/`admit`/`native_decide`/
`axiom`/`opaque`/`unsafe`/`implemented_by` token in any of the 11 (grep). Axiom sets are NOT verifiable
here (no toolchain; `#print axioms` outputs unrecorded); no `axiom` declaration exists.

| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTGeometricRealizationStage2 | 347 | finite/compact "Hodge realization" criterion; `hodge_class_has_cycle_witness`, `HodgeCycleSurjectivity`, `hodgeCycleSelector` | in cone; criterion referenced only by Stage2B/2E/2G-assembly/HCProof/HodgeConjecture | **Hodge statement as hypothesis**: `basisCycle_address` + `encode_injective` + `hodge_supported` (:68-75) = genuine cycle behind each Hodge-support basis vector; header's "NON-CIRCULAR" (:25) holds only literally. `maxHeartbeats`/`maxRecDepth` (:37-38) |
| GSTGraphV2CoupledUFlux | 232 | pure ℤ/ℕ carry-flux telescope identities | in cone via GSTGraphV2CoupledUPhysicalBridge; no target declaration uses it | no Hodge/cycle content; `maxHeartbeats`/`maxRecDepth` (:3-4); header notes a RED obligation in `ErdosTernary2` elsewhere (:11-12) |
| GSTProjectiveOverC | 134 | `complexBase`, `projectiveSpace n := Proj …`, `ProjectiveOverC`, `SmoothProjectiveComplexScheme` | **yes** — defines the variety type `V` of the target (34 direct importers) | none; no forbidden tokens; no Hodge/cycle content |
| GSTQuadraticBlockOrbit | 212 | abstract linear algebra: eigenline + quadratic channel ⇒ cyclic orbit / surjectivity | only in closure's cone (via GSTHodgeWeilForwardOrbit, GSTWeilSeedDiscriminator) | `hcover : span {b, e, T e} = ⊤` assumed (:25, :73, :100, :149) — rank-≤3 channel world; `push_pull_eq_degree_of_top_pairing` assumes injective pairing, adjointness, similitude (:124-128); no forbidden tokens |
| GSTTactic | 160 | ℕ case lemmas; `gst_omega`, `gst_carry_cases`, `gst_end` tactics | in cone via GSTInfiniteFourPowerNavigation; no target declaration uses it | `simp_all (config := { maxSteps := 1000000 })` with trailing `skip` (:107-110) leaves an unclosed branch as an error (nothing hidden); no forbidden tokens |
| GSTTriangularNativeOrbit | 75 | channel family ⇒ orbit spans | only in closure's cone (via GSTHodgeTriangularDischarge, GSTNativeCurvaturePath) | `hcover : channelPrefix v r = ⊤` assumed (:62) — completeness of the channel family; not a source statement; no forbidden tokens |
| GSTV2InfiniteCore | 162 | pure ℕ ternary past/future conservation, cocycle | in cone via GSTInfiniteCollision; no target declaration uses it | no Hodge/cycle content; `maxRecDepth`/`maxHeartbeats` (:3-4) |
| GST2DMixedEmergenceUpgrade | 91 | pure ℕ carry identities (x2/x4, base 3) | in cone via GSTRadixWorldDynamics, HCProof; no target declaration uses it | no Hodge/cycle content; `maxHeartbeats`/`maxRecDepth` (:15-16) |
| GSTCanonicalCarryDynamics | 71 | pure ℕ carry4 regeneration laws | in cone via GSTFourPowerOntologicalAdapter; no target declaration uses it | no Hodge/cycle content; `maxRecDepth`/`maxHeartbeats` (:3-4) |
| GSTClassicalHodgeProjectiveHyperplaneSection | 211 | scheme geometry: coordinate hyperplane of `Proj`, reduced subscheme, pullback to `V` = closed hyperplane section | in cone via GSTClassicalHodgeProjectivePrincipalSection, GSTSmoothProjectiveNoetherian; supplies closed subschemes, no cycle class | honest (header :14-17); `maxHeartbeats 30000000`, `maxRecDepth` (:20-21); `trace.Meta.synthInstance` on one instance (:82) |
| GSTFourPowerAffineOrbit | 118 | pure ℕ affine orbit `K ↦ 4K+1`, cocycle | in cone via GSTFourPowerAffineExponentPeel; no target declaration uses it | no Hodge/cycle content; `maxRecDepth`/`maxHeartbeats` (:4-5) |

Slice summary: 1 module (Stage2) carries the Hodge statement as a structure field; 1 (ProjectiveOverC) feeds
the target's types; 1 (HyperplaneSection) feeds geometry without cycle classes; 2 are abstract linear algebra
with assumed spanning premises; 6 are pure arithmetic/tactics. None constructs a cycle with a prescribed or
detected class on arbitrary `X`. No repair was assigned to W38.

## What remains
A non-circular source acquisition on arbitrary `X` would be a term of
`∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) (q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) (α : _), α ∈ rationalHodgeSubspace (H.hodgeBigrading p) → q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0`
whose hypotheses contain none of: a bank of cycles/columns with prescribed reads; `SourceLaw`/`GPS`;
`ChartHodgeStatement`/`EveryHodgeClassIsRationalAlgebraic`/`HodgeCycleSurjectivity`; a nonzero receipt or
detector reading on cycle classes; partial surjectivity `W ≤ LinearMap.range cl`. No such term was found;
by F1 the statement is equivalent to `ChartHodgeStatement V H p` — **OPEN / HODGE-STRENGTH**. Open: compile `GLMS37W38.lean` on CI; audit the four grep-found `Surjective` theorems; record `#print axioms` for S02.
