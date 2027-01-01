# W05 — Realize the selected factors over the original scheme (task A.5)  (GLM session 037)

## Assignment
Question: what is a "selected factor"/"prescribed closure" in Lean; what does the "licence" assume; is the
bank prescribed; and does any of the Astra modules produce an element of `codimensionCycles V.X p` for the
original `V : SmoothProjectiveComplexScheme`? Files: the three Astra commits and the six named modules.

Housekeeping fact for the coordinator: the three commits `f5537d2c`, `e8f64908`, `37346575` touched ONLY
`GSTAstraProjection.lean` (+ `research/proof-assembly/*`, `scripts/gst-proof/import-map.py`); they did not
touch the six `GSTNative*` modules named in the task. Those six are the suppliers of `GSTAstraProjection.lean`.

## Answer in one sentence
A "selected factor" is a PRESCRIBED POINT `x b : Y` of coheight `p` of the original scheme and its "closure"
is the topological set `closure ({x b} : Set Y)` — not a closed subscheme, an ideal, or an element of
`codimensionCycles V.X p`; no module of this group produces a cycle for `V : SmoothProjectiveComplexScheme`
or reads it through `cycleClass`, and by the selection law such cycles can only pay for Hodge classes in the
span of the prescribed family.   Label: **REDUCED** (to "bank prescribed + fundamental-cycle adapter") with
**HODGE-STRENGTH** for every Hodge class outside the span of the prescribed family.

## Exact statements relied on (file:line, quoted)
* `GSTAstraProjection.lean:255-260` (`homogeneous_masks`, hypotheses) — the bank is an INPUT:
  `(x : B → X) (hx : ∀ b, x b ∈ embeddedU X e a) … (hc : ∀ b, x b ∈ globalCut e G)` and
  `(mask : Masks (cutIdeal e a ha N G hG) (fun b => chartPrime … ⟨x b,hx b⟩))`.
* `GSTAstraProjection.lean:263-266` — what a "selected closure" is:
  `∀ T : Finset B, closure {y : X | y ∈ globalCut e G ∧ y ∈ embeddedU X e a ∧ (∑ b ∈ T, H b) ∉ (e y).asHomogeneousIdeal} = ⋃ b ∈ T, closure ({x b} : Set X)`
  — a closed SUBSET of the topological space of the original `X`.
* `GSTAstraProjection.lean:334-339` (`finite_branch_bank`, hypotheses):
  `(f : Y ⟶ Spec (.of L)) [Smooth f] (n p : ℕ) (hp : 0 < p) (hpn : p ≤ n) (hbound : ∀ y : Y, Order.coheight y ≤ n) (x : B → Y) (hx : Function.Injective x) (hgrade : ∀ b, Order.coheight (x b) = p)`
  with context `:327-329`: `{S L : Type} [Field L] [CharZero L] [Infinite L] [Finite S] {Y : Scheme.{0}} [IsNoetherian Y] (m : Y ⟶ Proj (grade (σ:=S) (K:=L))) [IsClosedImmersion m]`.
* `GSTAstraProjection.lean:362-369` — per-branch receipts: `x b` is a generic point of `globalCut m G`,
  `Q b ∈ J.minimalPrimes`, and a local ideal `I` with `I = maximalIdeal (Localization.AtPrime (Q b))` and
  `Module.length … ((Localization.AtPrime (Q b)) ⧸ I) = 1`.
* `GSTNativeFiniteProjectionLicense.lean:41-47` (`finite_of_actual_projection`): hypotheses
  `[Finite σ] [Finite τ] [Infinite K]`, `(e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]`,
  `(f : X ⟶ Proj (grade (σ:=τ) (K:=K)))`, `(F : τ → MvPolynomial σ K) (N : ℕ) (hN : 0 < N) (hF : ∀ i,(F i).IsHomogeneous N)`,
  `(hbase : f ≫ projectiveBase (σ:=τ) (K:=K) = e ≫ projectiveBase (σ:=σ) (K:=K))`,
  `(hpre : ∀ i, f ⁻¹ᵘ Proj.basicOpen _ (MvPolynomial.X i) = e ⁻¹ᵘ Proj.basicOpen _ (F i))` → `IsFinite f`.
* `GSTNativeActualFiniteProjection.lean:83-86`: `projection_finite … : IsFinite (projection e N F hF hbf) :=
  finite_of_actual_projection e _ F N hN hF (projection_base e N F hF hbf hN) (projection_preimage e N F hF hbf hN)`.
* `GSTNativeProjectionEquationBank.lean:21-26` (`actual_projection_equation_bank`, the bank supplier):
  `(x : B → X) (hx : Function.Injective x) (hgrade : ∀ b, Order.coheight (x b) = p)` — inputs.
* `GSTNativeActualMixedBranchBank.lean:65-69` (`actual_select`): `(T : Finset X) (hT : T ⊆ mixedBank I)` →
  `∃ A : X.IdealSheafData, ((destroy I A).support : Set X) = ⋃ x ∈ T, closure ({x}:Set X)`.
* `GSTGeometricRealizationStage2D.lean:42-46`: `codimensionCycles (X) (p) : Submodule ℚ (AlgebraicCycle X ℚ)`
  with `carrier := {Z | Z.support ⊆ {x : X | Order.coheight x = p}}`.
* `GSTProjectiveOverC.lean:75-79`: `structure SmoothProjectiveComplexScheme where X : Scheme; structureMap : X ⟶ complexBase; smooth : Smooth structureMap; projective : ProjectiveOverC X structureMap`.
* Detector call shape `GSTRelativeGramTrace.lean:102-103`: `obtain ⟨f, hfx, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance`; `GLMProposed/GLMS37W08.lean:80-82` (`fixed_bank_cannot_pay`).
* Negative evidence (grep, all seven files): `codimensionCycles|AlgebraicCycle|SmoothProjectiveComplexScheme|cycleClass|rationalHodgeSubspace|RealizesAmbientOnPoints` — 0 hits.

## Result
**Q1 — what the objects are.** The "factors" are the finitely many prescribed points `x : B → Y` of the ORIGINAL
closed scheme `Y` (`Scheme.{0}`, the same universe as `V.X`), each of coheight `p`; a "selected closure" for a
subset `T : Finset B` is the closed set `⋃ b ∈ T, closure ({x b} : Set Y)` (`GSTAstraProjection.lean:263-266`),
realised as the locus cut out by ONE form `∑ b ∈ T, H b` of common degree `D`. The work is done in the chart
`embeddedU Y m a` and in the local rings `Localization.AtPrime (Q b)` (`:365-369`) — i.e. in charts AT points of
the original scheme, not in an abstract index. Nothing here is an `AlgebraicCycle`, an ideal of `V.X` standing
for a subscheme with its cycle, or an element of `codimensionCycles V.X p`; the base field is an abstract
`[Field L] [CharZero L] [Infinite L]`, never `ℂ`, and `finite_branch_bank`, `homogeneous_masks`,
`conic_selector` have NO caller outside `GSTAstraProjection.lean` (only `GLMProposed/GLMJanW12.lean` imports the
module). So: no `codimensionCycles V.X p` element for the original `V` is produced.

**Q2 — the licence.** `RealizesAmbientOnPoints` does not occur in any of these files (it lives in
`GSTClassicalHodge*` modules). The licence here is `GSTNativeFiniteProjectionLicense`, two theorems:
`projectiveBase_proper [Finite σ] : IsProper (projective (σ:=σ) (K:=K))` (`:13-14`, no hypothesis, PROVED
`:14-37`) and `finite_of_actual_projection` (`:41-47`), whose two non-typeclass hypotheses are SUPPLIED in
general but PROVED for the constructed projection: `hbase` by `projection_base` (`GSTNativeActualFiniteProjection.lean:70-81`),
`hpre` by `projection_preimage` (`:45-56`); `projection_finite` (`:83-86`) wires them. For `finite_branch_bank`
itself every hypothesis is SUPPLIED: `[Smooth f]`, `hp`, `hpn`, `hbound` (dimension bound), the bank
`(x : B → Y) (hx : Function.Injective x)`, `hgrade`, and the projective presentation `(m : Y ⟶ Proj …) [IsClosedImmersion m]`
with `[Finite S]`. PROVED inside: the existence of `a, ha, N₀`, the forms `G, F, H`, finiteness of `π`, the
inverse-plane identity, coheight `p` on the mixed bank, `Masks J Q` (via `exact_masks`, `:395-400`), the closure
identity and the multiplicity-one local ideal. No Hodge-theoretic assumption is made — and none is concluded.

**Q3 — the bank is prescribed.** Yes, it is a hypothesis at every level: `GSTAstraProjection.lean:338-339`
`(x : B → Y) (hx : Function.Injective x) (hgrade : ∀ b, Order.coheight (x b) = p)`; `:256` for `homogeneous_masks`;
`GSTNativeProjectionEquationBank.lean:25-26`; `GSTNativeGlobalProperCutAvoidance.lean:88` "retaining the
prescribed second-order bank" with `(z : B → PS …) (hz : ∀ b, z b ∉ closure t)` (`:60`); the subset `T` of
`actual_select` is supplied (`:66-67`). Docstring `:252-254`: "The original cut and these polynomials are fixed
before choosing any subset."

**The selection law (Lean, `GLMProposed/GLMS37W05.lean`).** For ℚ-spaces `C`, `F`, `cl : C →ₗ[ℚ] F`, a family
`Z : ι → C` and `σ : κ → ι`:
(a) `span ℚ (range (cl ∘ Z ∘ σ)) ≤ span ℚ (range (cl ∘ Z))` — proof: `Submodule.span_le.mpr`, each generator
`cl (Z (σ k))` is `Submodule.subset_span ⟨σ k, rfl⟩`;
(b) `α ∉ span ℚ (range (cl ∘ Z)) → ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ k, q (cl (Z (σ k))) = 0` — proof: (a) gives
`α ∉` the selection span, then `Submodule.exists_dual_map_eq_bot_of_notMem` (owner call shape) and the
map-image step, exactly the body of `GLMS37W08.fixed_bank_cannot_pay`;
(c) `Z (σ k) ∈ (⊤ : Submodule ℚ C)` (one line) and `Z (σ k) ∈ K` for any prescribed `K` — selection preserves
the TYPE of the object, nothing more.
Consequence: `selection_answers_force_mem_family_span`: if every detector `q` with `q α ≠ 0` is answered by some
selected cycle, then `α ∈ span ℚ (range (cl ∘ Z))`.

**Status of A.5.** The Astra commits DO realise the selected factors over the original scheme — as closures of
prescribed coheight-`p` points and as multiplicity-one local ideals. Two adapters are still absent: (i) an
instantiation of `finite_branch_bank` at `Y := V.X` (no caller; `ProjectiveOverC` → a literal
`IsClosedImmersion V.X ⟶ Proj (grade S ℂ)` with `Finite S` is not produced here); (ii) a map from a prescribed
point `x b` to the fundamental cycle in `codimensionCycles V.X p` (an `AlgebraicCycle V.X ℚ` supported on
`{coheight = p}`). Granting both, the resulting cycles are the generators of the PRESCRIBED family, so by (b)
every Hodge class outside `span ℚ {cl ([x b]) | b ∈ B}` has a detector blind on all of them. To make the
prescription pay for such a class one must choose the bank so that the class lies in its span — which is the
chart Hodge statement at `(V, p)` (BRIEF F1). Hence: **REDUCED**, and **HODGE-STRENGTH** outside the span.

## Lean file
`GLMProposed/GLMS37W05.lean` (Mathlib only, `import Mathlib`): `selection_span_le`,
`selection_cannot_enlarge`, `selection_membership`, `selection_preserves_genus`,
`selection_answers_force_mem_family_span`; `#print axioms` for each. Label: ABSTRACT-LEAN-UNCHECKED.
Identifiers verified by repo occurrence (no toolchain here): `Submodule.span_le`, `Submodule.subset_span`,
`Submodule.exists_dual_map_eq_bot_of_notMem` (owner call shape with the trailing `inferInstance`),
`Submodule.mem_map_of_mem`, `Submodule.mem_bot`, `Submodule.mem_top` (used without argument in repo),
`Set.mem_range`. `GLMS37W08` is reported CI-green in the task text; not re-verified here.

## Places that supply the wanted cycle under another name
* `GSTAstraProjection.lean:263-266` — closed subsets `⋃ b ∈ T, closure ({x b} : Set Y)` of the original scheme.
* `GSTAstraProjection.lean:365-369` — local multiplicity-one ideal at a prescribed point (chart local ring).
* `GSTAstraProjection.lean:351-353` — a finite projection `π` on the original `Y` with inverse plane `= globalCut m G`.
* `GSTNativeActualMixedBranchBank.lean:65-69` — an `X.IdealSheafData` whose SUPPORT is a union of closures.
* No place supplies an `AlgebraicCycle`, a `codimensionCycles V.X p` element, or a `cycleClass` value.

## Slice audit (S13, 2223 lines) — none of the seven imports any Native/ClassicalHodge/Spine module; zero target vocabulary
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTRadixWorldDynamics | 269 | ℕ-coded base-4/base-3 state transitions; `mixed_radix_world_crown` (:233) | No | none hidden; purely combinatorial |
| GSTTailFProof | 466 | conditional derivation of `hTailF` | No | `theorem hTailF (hClimb : …four_power_happy_climb) : four_power_omega_shadow_wave_tailF` (:218-220): the climb is a HYPOTHESIS; the title "THE 4TH-DIMENSIONAL PROOF OF hTailF" is conditional |
| GSTWorldCrownBridge | 172 | cup laws on `WaveCoef` digits; `crown_laws_absorbed` (:146) | No | digit-carrying combinatorics, not a cohomology cup product |
| GSTClimbTruthValue | 218 | meta: `climb_implies_erdos` (:57-63): climb ⇒ `∀ K, 8 ≤ K → noTernaryTwo (4^K) = false` | No | honest record that the climb is open-strength |
| GSTUniversalLefschetzDynamics | 251 | `worldLefschetz` shift on `WorldCell`, `L^6 = 0`, `universal_lefschetz_crown` (:214) | No | "Lefschetz" is a ℕ-index shift; no geometric Lefschetz content |
| GSTWorldPoincareDuality | 325 | formal pairing on degree functions; `cosmicPairing_nondegenerate_left/right` (:302, :308) | No | title says "DIMENSION-FREE" but `complementFin {n : Nat} (i : Fin n)` (:33) is on a fixed `Fin n`; not cohomology |
| GSTWorldRecoordinationGroupoid | 522 | `GSTWorldShape`, `worldRecoordinate` code equivalences; `world_recoordination_groupoid_crown` (:442) | No | relabelling of rectangular ℕ-worlds; no geometry |
Downstream: eight owner modules import S13 modules (`GSTClassicalHodgeFiberedNativeSpectralProjectors`,
`GSTClassicalHodgeIntegralLiveSupport`, `GSTSquarePureHodgeDuality`, `GSTUniversalAddressBridge`, …), so the slice
feeds `GSTClassicalHodge*` combinatorics; nothing in it reaches `codimensionCycles` or `cycleClass`.

## Repair notes
None assigned. No existing file was edited.

## What remains
For every `V : SmoothProjectiveComplexScheme`, every `p : ℕ` and every `α ∈ rationalHodgeSubspace
(H.hodgeBigrading p)`: exhibit `Z : codimensionCycles V.X p` with `H.cycleClass p Z = α` (equivalently, for every
`q` with `q α ≠ 0` some `Z` with `q (H.cycleClass p Z) ≠ 0`), where the family producing `Z` may not be prescribed
independently of `α`. Realising prescribed factors over the original scheme supplies, at best, the span of one
prescribed family — OPEN for every class outside it, and the two adapters (i), (ii) above are LEAN work not yet done.
