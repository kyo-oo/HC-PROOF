# W19 — Mixed u by lower-grade descent (task C.19)  (GLM session 037)

## Assignment
Handle a mixed class `u` by lower-grade descent "without assuming grade p": read DOT's paragraph
(`research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md` §1), formalise the descent law abstractly
in Mathlib-only Lean, make its hidden hypothesis exact, and audit slice S07 (`research/glm/session-037/SLICES.md`).

## Answer in one sentence
The descent is a true equivalence — if every lower component `g j` is actual then
`u = u₀ + ∑ j ∈ s, g j` is actual **iff** `u₀` is actual — but it is an equivalence *under* the hypothesis that the
lower components are actual, which is exactly the chart Hodge statement at the lower grades `p − j` on the same `X`
(plus the law that `L^j` of an actual class stays actual); the hypothesis is not removable (explicit counterexample
`descent_needs_lower_grades`), so task C.19 does not acquire anything at grade `p`.   Label: `REDUCED`

## Exact statements relied on (file:line, quoted)
* `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md:15` (DOT), sentences 3–5 of the paragraph:
  > "More generally if LOWER Hodge grades j<p already actual on same X (or enough lower primitive components of u),
  > write u=ΣH^j u_j with primitive rational u_j of grade p−j. Then all lower u_j actual, u0 actual by subtraction,
  > choose θ=Σ signs H^j u_j giving nonzero cup pairing."
  and the next sentence: "Strict compiler yields rank one θ⊗v for EVERY actual v." Closing words of the same paragraph:
  "Without this, genuine algebraic pairing radical may exist; no claim complementary probe for arbitrary u."
* Same file, closing line (BRIEF F6): "Universal target acquisition still unproved".
* `GSTStratificationGate.lean:115-118` (BRIEF §2): `ChartHodgeStatement V H p :=
  rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
* `GSTCanonicalGenuineFamily.lean:246-248` (owner ledger, BRIEF §2): the cycle-class map's
  "surjectivity onto the rational (p,p) classes is the Hodge conjecture"; `:213`, `:233`, `:256`: G0-B, G0-C, G0-D are
  `classical-unimplemented`.
* `GSTUniversalGenuineClosure.lean:499`: G0-D's four justification laws, among them `GradedLefschetzRealization` and
  `CycleClassPushforwardNaturality` (needed below for the primitive decomposition and for `L^j A_{p−j} ⊆ A_p`).
* `research/glm/january-closure/W-A-acceptance-reduction.md` (BRIEF F1): the acceptance target at `(X, p)` is
  equivalent to `ChartHodgeStatement V H p`.

## Result
**Setting (symbols).** `X` smooth projective, `H : HodgeBigradedBettiData V`, `A_q := LinearMap.range (H.cycleClass q)`
(the actual classes of grade `q`), `L` = cup product with the hyperplane class (`H^j` in DOT's notation). Fix `p`. By the
primitive (Lefschetz) decomposition a rational Hodge class `u` of grade `p` is
`u = u₀ + ∑_{j=1}^{p} g_j`, `g_j := L^j u_j`, `u_j` primitive of grade `p − j`, `u₀` primitive of grade `p`.
Write `s := {1, …, p}` and `u := u₀ + ∑_{j ∈ s} g_j` (all in one ℚ-space `F := H^{2p}(X(ℂ), ℚ)`).

**Descent law (abstract, proved in Lean below).** For a ℚ-space `F`, a submodule `A`, `s : Finset ι`, `g : ι → F`, `u₀ : F`:
```
(L)   (∀ j ∈ s, g j ∈ A)  →  ( u₀ + ∑ j ∈ s, g j ∈ A  ↔  u₀ ∈ A ).
```
Proof: `t := ∑ j ∈ s, g j ∈ A` by `Submodule.sum_mem`; `→`: `u₀ = (u₀ + t) − t ∈ A` (`Submodule.sub_mem`);
`←`: `u₀ + t ∈ A` (`Submodule.add_mem`). DOT's "u₀ actual by subtraction" is the `→` direction (it needs `u` actual);
the direction that *acquires* `u` is `←`.

**The hidden hypothesis (c).** `(L)` without its premise is false. `F = ℚ × ℚ`, `A = span ℚ {(1,0)}`, `s = {0}` (one lower
component), `g 0 = −(0,1)`, `u₀ = (0,1)`: then `u = 0 ∈ A` while `u₀ ∉ A` and `g 0 ∉ A` (`descent_needs_lower_grades`).
So "lower components actual" is not decoration: a non-actual lower component can hide a non-actual top component.

**What the premise of (L) is.** `g_j = L^j u_j ∈ A_p` needs two things:
(R2) `u_j ∈ A_{p−j}` for every `j ∈ s` — the chart Hodge statement for the lower grades on the SAME `X`
     (`ChartHodgeStatement V H (p−j)` restricted to the classes `u_j`);
(R3) `L^j A_{p−j} ⊆ A_p` — the class of `h^j · Z_j` is `h^j · cl(Z_j)`, i.e. cycle-class naturality under multiplication
     by hyperplanes (a G0-D-type law, `classical-unimplemented` in the owner ledger).
Plus the decomposition itself (R4: `GradedLefschetzRealization`, G0-D). The abstract Lean states (L) with a single `A`;
(R2)+(R3) are what identify "lower component ∈ A" with "lower grade is Hodge-actual".

**Exact reduction (task C.19).** For every rational Hodge class `u` of grade `p` on `X`:
```
(R2) ∧ (R3) ∧ (R4)   ⟹   [ u ∈ A_p  ⟺  u₀ ∈ A_p ].
```
So grade-`p` acquisition of the mixed `u` is REDUCED to
(R1) grade-`p` acquisition of the primitive top component `u₀`, and (R2)–(R4).
Since `u₀` is itself a rational Hodge class of grade `p`, (R1) for all primitive `u₀` is `ChartHodgeStatement V H p` on the
primitive summand; when `s = ∅` (lowest grade, or primitive `u`) the reduction is vacuous. Hence the descent moves no part
of grade `p` to a lower grade: `HODGE-STRENGTH` is preserved, not removed. This is consistent with BRIEF F1/F2 and with
DOT's own closing line.

**The pairing half is not covered.** DOT's "choose θ = Σ ± H^j u_j giving nonzero cup pairing … rank one θ⊗v for EVERY actual
v" uses primitive definiteness (Hodge–Riemann bilinear relation). Nothing here formalises it; Mathlib v4.33.0-rc2 has no
Hodge theory (BRIEF F5) and the repo marks the input `classical-unimplemented`. Label for that half: `OPEN`.

**Lower-grade receipt in the repo's Lean (grep).**
* `GSTSWordFusion.lean` (682 lines): `lower` — 0 hits (case-insensitive); `grade` — 2 hits (`:204`, `:473`, both the
  `variable … (H : HodgeBigradedBettiData V) (p : ℕ)` lines); `receipt` — 14 lines (`:22–171`), all the functional
  `receipt z read A := (Matrix.of fun i j => read i (A^[j] z)).det`
  defined at `GSTSPulseGlobalMax.lean:200-204` (namespace `GSTPermanentDivision.S.Global`, opened at `GSTSWordFusion.lean:11`):
  the determinant of probe-reads along the Krylov orbit of `z` at ONE grade. It is not a lower-grade receipt.
* `GSTUniversalGenuineClosure.lean` (596 lines): `lower` — 0 hits; `grade` — 38 hits (e.g. `:27, :31, :216, :220, :243, :246,
  :248, :256, :264, :289, :372, :374, :433–:507`), all labels of hypotheses by grade ("HC-grade", "operator-grade",
  "classical-unimplemented") or the type name `HodgeBigradedBettiData`; no quantifier over grades `p − j`; `receipt` — 6 lines:
  `:71-72` ("lane receipt"), the section header `:536` "Receipts (hypothesis form …)" and `:565`, i.e. a list of
  `#check` / `#print axioms` lines and prose about it.
* Conclusion: the repo's Lean expresses NO lower-grade receipt. The premise of (L) is not a named hypothesis anywhere.

## Lean file
`GLMProposed/GLMS37W19.lean` (109 lines, `import Mathlib` only). Label: ABSTRACT-LEAN-UNCHECKED.
* `GLMS37W19.mixed u₀ s g := u₀ + ∑ j ∈ s, g j`
* `descent_iff (A) (u₀) (s) (g) (hl : ∀ j ∈ s, g j ∈ A) : mixed u₀ s g ∈ A ↔ u₀ ∈ A`  — (a)
* `descent_contrapositive (A) (u₀) (s) (g) (hl) (h₀ : u₀ ∉ A) : mixed u₀ s g ∉ A`  — (b)
* `not_mem_span_e0 {c d : ℚ} (hd : d ≠ 0) : (c, d) ∉ Submodule.span ℚ ({(1, 0)} : Set (ℚ × ℚ))`  — auxiliary
* `descent_needs_lower_grades : ∃ A s g u₀, mixed u₀ s g ∈ A ∧ u₀ ∉ A ∧ ¬ (∀ j ∈ s, g j ∈ A)`  — (c)
* `lowerGradesActual A s g : Prop := ∀ j ∈ s, g j ∈ A`  — (d), a docstring only: the premise is the Hodge statement at
  the lower grades `p − j`; the descent reduces grade-`p` acquisition of `u` to (i) grade-`p` acquisition of `u₀` and
  (ii) the lower-grade Hodge statement, and does not remove Hodge-strength.
* `#print axioms` for the four theorems. No `sorry`/`admit`/`native_decide`/`axiom`/`opaque`/`maxHeartbeats`.
Identifiers used and where each was checked: `Submodule.sum_mem` (`Mathlib/Algebra/Module/Submodule/Basic.lean:73` at the
pin; repo `GSTQuadricSmoothness.lean:902`), `Submodule.mem_span_singleton` (`Mathlib/LinearAlgebra/Span/Defs.lean:449`;
repo `GSTIntegralCycleBirth.lean:44`), `Submodule.add_mem`/`sub_mem`/`zero_mem`/`neg_mem` (repo `GLMRulingFold.lean:82`,
`GSTFiniteLinePointAlgebra.lean:1007`, `:293`, `GSTRecycledCycleBirth.lean:222`), `Prod.smul_mk` (repo
`GSTHigherDimensionalStressTest.lean:416`, in `rw`), `Fin.sum_univ_one` (repo `GSTPointWorldOrbitLaw.lean:152`),
`abel` (33 repo files), `add_neg_cancel` (repo `GSTGraphV2GeneralSpaceRealization.lean:138`), `Finset.mem_univ`,
`smul_eq_mul`, `mul_zero`, `neg_neg`, `one_ne_zero` (core / 238+ repo files).
Residual risk (not compilable here): the step `rw [Prod.smul_mk] at h2` followed by the definitional
`have h3 : a • (0:ℚ) = d := h2` (projection of a constructor); if CI rejects it, replace the two lines by
`simp only [Prod.smul_mk, smul_eq_mul, mul_zero] at h2` and finish with `exact hd h2.symm`.

## Places that supply the wanted cycle under another name
None found. In `GSTSWordFusion.lean` and `GSTUniversalGenuineClosure.lean` no `codimensionCycles` value is produced for
arbitrary `V` at grade `p`; `canonical_live_chart_discharge` (docstring `GSTUniversalGenuineClosure.lean:243-276`, def
`:277`) is a named HC-grade hypothesis consumed as `hC2` by `universal_GSTHypothesis_of_inputs` (`:387`), not a supply.

## Slice audit (S07, 1912 lines, 8 modules)
Import status: all 8 modules lie in the import cone of `GSTHodgeProofSpine` (246 modules) through the chain
`GSTHodgeProofSpine → … → GSTHodgeSingleSheetCrown → GSTHodgeAssaultV2 → GSTHodgeAssault → GSTCoherentCosmology →
GSTClimbInfiniteFamily → GSTFourPowerHappyProvider → …`. The edges `GSTHodgeAssault → GSTCoherentCosmology`,
`GSTCoherentCosmology → GSTClimbInfiniteFamily`, `GSTClimbInfiniteFamily → GSTFourPowerHappyProvider` carry 0 declaration
uses (import-only). Of the 110 declarations in S07, 0 are referenced in `GSTHodgeProofSpine`, `GSTHypothesisBBHSAssembler`,
`GSTSWordFusion`, `GSTUniversalGenuineClosure`, `GSTHodgeSingleHypothesisOrbitCore`,
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale`, `GSTCanonicalGenuineFamily`, `GSTStratificationGate`.

| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| waves/CardinalWorldsPostulateLaw | 238 | "Postulate III": `ControlledTower`, `controlledLimit`, `emergentDimension`, `postulate_three_law` — ℕ tower combinatorics | No. In cone only via `GSTCoherentCosmology.lean:3`; `ControlledTower` used once as a hypothesis type (`GSTCoherentCosmology.lean:69`); that module's 73 decls are used 0× by `GSTHodgeAssault` | No forbidden token ("admitted" in prose `:32,40,77,95,215` only); `set_option maxHeartbeats 10000000` (`:70`); 3 `#print axioms` |
| GSTFourPowerDirectChat2Application | 224 | mod-9 residue equivalences: `chat2_fourPowerDirectExistence_iff_no_bad_affine_channel_one` etc. | No. Used only by `GSTFourPowerDirectExistenceProviderPipeline`; 0 uses in target modules | `maxRecDepth 1000000`, `maxHeartbeats 20000000`; 12 `#print axioms` |
| GSTFourPowerDirectHappyBridge | 200 | bridges `commonTwo`/`directExistence` to `physical happy` rows (`four_power_happy_propagates`, `:127`) | No. Used by 2 Digit-World modules only | same options; 10 `#print axioms` |
| GSTGraphV2UnifiedVerticalTelescope | 213 | exact window sums `verticalFluxWindow`, `unified_equationIII_vertical_telescope` (`:117`) over ℤ | No. Used by 5 Digit-World modules | same options; only "cocycle" prose (`:144,170,172,188`), no cohomology; 3 `#print axioms` |
| GSTFourPowerHappyProvider | 277 | `commonTwoGeThree_iff_prefixHitGeThree` (`:217`); names the four-powers target `FourPowerHappyGeThreeFromMonolith : Prop` (`:203`) | No. Imported by `GSTClimbInfiniteFamily`, which uses 0 of its 17 decls | named unproved `Prop` target (`:203-208`, four-powers roadmap, not the GST target); same options; 13 `#print axioms` |
| GSTGraphV2InfiniteControllerBridge | 249 | `graphCoupledState`, `graphCoupledOrbit_exact`, `graph_infinite_bad_control`, `graph_child_happy_latent_transfer` | No. Used by 8 Digit-World modules | same options; only 1 `#print axioms` for 13 decls (`:247`) |
| GSTGraphV2PerfectPowerBlockProbe | 302 | `canonicalEnergy := 4^(3^(s+1)·n)`, `canonicalWidth := 3^s`, `graphPhaseWindow` sign laws | No. Used by 14 Digit-World modules | same options; 4 `#print axioms` for 17 decls (`:297-300`) |
| GSTGraphV2HandwrittenOmegaUBlock | 208 | `originTrit`, `originTail`, `residualEnergy`, two-trit factorisation `residual_energy_two_trit_exact` | No. Used by 4 Digit-World modules | "admits" in prose (`:182`) only; same options; 4 `#print axioms` for 16 decls (`:203-206`) |

Slice verdict: S07 is pure ℕ/ℤ arithmetic of the "four powers / digit-world" lane (0 occurrences of `cycleClass`,
`codimensionCycles`, `ChartHodgeStatement`, `Hodge`). It reaches the spine through import-only edges and cannot supply a
cycle, a lower-grade receipt, or any part of (R1)–(R4). The repeated `maxHeartbeats`/`maxRecDepth` options are legal in
owner files but would violate BRIEF §0.5 in new GLM Lean.

## Repair notes
None assigned.

## What remains
For arbitrary smooth projective `X`, every `HodgeBigradedBettiData V H` and every `p : ℕ`:
```
(R1) ∀ u₀ ∈ rationalHodgeSubspace (H.hodgeBigrading p) primitive,  u₀ ∈ LinearMap.range (H.cycleClass p)
(R2) ∀ j ∈ {1,…,p}, ∀ u_j primitive of grade p − j,  u_j ∈ LinearMap.range (H.cycleClass (p − j))
(R3) ∀ j, ∀ Z ∈ codimensionCycles V.X (p − j),  (hyperplane^j) · (H.cycleClass (p − j) Z) ∈ LinearMap.range (H.cycleClass p)
(R4) the primitive decomposition u = u₀ + ∑_j L^j u_j (GradedLefschetzRealization)
```
together imply, for every rational Hodge class `u` of grade `p`: `u ∈ range (H.cycleClass p) ↔ u₀ ∈ range (H.cycleClass p)`.
(R1) is the grade-`p` Hodge statement on the primitive summand; (R2) is the Hodge statement at the lower grades; (R3), (R4)
are `classical-unimplemented` G0-D laws. None of (R1)–(R4) is proved in the repo or in Mathlib; so the surviving statement is
exactly the grade-`p` acquisition of the primitive top component — unchanged by the descent. The pairing construction
(`θ = Σ ± H^j u_j`, "rank one θ⊗v") is `OPEN` and was not formalised here.
