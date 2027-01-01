# W02 — A.2: Independent detector q from a residual Hodge direction (GLM, 2027-01-01)

Pins: Astra `d1aaaedf` (`GSTSWordFusion.lean`), HEAD `3be37040` for `GLMProposed/GLMJanAcceptance.lean`
(GLM-PROPOSED) and `GLMSingleWord.lean` (GLM-PROVED, CI green at `d3b23085`). Mathlib names checked against
the pinned source `v4.33.0-rc2`. Arithmetic checks: standalone `python3 -I` (checks, not proofs).
Labels: OWNER / GLM-PROVED / GLM-PROPOSED / GLM-INFERENCE / OPEN.

## 0. Verdict

1. A detector that kills the prior span `P`, sees `α ∉ P`, AND is computed from the Hodge bigrading alone does
   not exist once the rational `(p,p)` fibre has two independent classes (Lemma B1; GLM-INFERENCE, Lean statement
   D1). It exists exactly when `finrank U ≤ 1` (B4).
2. A detector killing `P ∪ range (H.cycleClass p)` and seeing `α` exists exactly when `α ∉ range (H.cycleClass p)`
   (B3). It is the owner's atomic separator. It is independent of every cycle and dependent on the cycle-class map.
3. Astra's `q` (`GSTSWordFusion.lean:545`) is a function of `(P, α)`; the cycle `c` is then chosen with
   `cl c = α` (`:649`) and `g` is built from `cl b`, `cl c` (`:653-656`). It fails the owner's rule.
4. Next definition: the chart detector `q ∈ (range cl)ᗮ`, fixed by the chart before any seed. Its existence on
   `U` is equivalent to `¬ ChartHodgeStatement V H p` (D4). The independent detector is a reductio witness, not a
   construction step.

## 1. (a) Exact owner types and the independence proposition

**Separator** — OWNER, `GSTClassicalHodgeAtomicAnnihilator.lean:36-42` (namespace `GSTClassicalHodgeAtomicAnnihilator`):
```lean
theorem exists_linearFunctional_separating_submodule
    {M : Type u} [AddCommGroup M] [Module ℚ M] (W : Submodule ℚ M) (x : M) (hx : x ∉ W) :
    ∃ ell : M →ₗ[ℚ] ℚ, (∀ w : M, w ∈ W → ell w = 0) ∧ ell x ≠ 0
```
Construction `:43-71`: basis `Module.Free.chooseBasis ℚ (M ⧸ W)`, one coordinate, precomposed with
`Submodule.mkQ W`. The output is a function of `(M, W, x)` through `Classical.choice` on `M ⧸ W`. Nothing else.

**License** — OWNER, `GSTSOriginalWord.lean:17-22` (namespace `GSTPermanentDivision.S`, variables
`{V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)`):
```lean
def licensed (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p))) : Prop :=
  (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧
  ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p), A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)
```
So `licensed H p : Module.End ℚ E → Prop`. First conjunct: the source alphabet. Second: only `H.hodgeBigrading p`.

**Astra's detector** — OWNER (Astra `d1aaaedf`): `P := Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).val))`
(`GSTSWordFusion.lean:497`); `α` from `α.val ∉ P` (`:531-544`); `q` from the separator at `(P, α.val)` (`:545`).
`P ≤ LinearMap.range (H.cycleClass p)` (`:526-529`, via `nativeOrbit_cycleClass`,
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:99-110`).

**Independence, in the owner's names.** Three predicates; the owner's rule is the conjunction of (I2) with "sees α".
```lean
/-- (I1) computed from the Hodge bigrading alone: `Φ` has no cycle, no cycle-class map, no seed, no word. -/
def DetectorOfBigrading (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
    (Φ : (A : AnalytificationData V) →
          HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) →
          (RationalSingularCohomology A (2 * p) →ₗ[ℚ] ℚ))
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) : Prop :=
  q = Φ H.analytification (H.hodgeBigrading p)
```
(I2) range-blind — OWNER `AnnihilatesPointCycleClasses p (H.cycleClass p) q`
(`GSTClassicalHodgeAtomicAnnihilator.lean:75-82`); equivalent to `LinearMap.range (H.cycleClass p) ≤ LinearMap.ker q`
by `annihilatesPointCycles_iff_atomicSpan_le_ker` (`:86-93`) and `smoothProjective_cycleClass_range_eq_atomic_span`
(`GSTClassicalHodgeAtomicSpan.lean:129-134`). (I3) prior-blind: `P ≤ LinearMap.ker q`.

January form (GLM-PROPOSED, `GLMProposed/GLMJanAcceptance.lean:83-87`): `AcceptanceTarget V H p` binds `q` for
ALL functionals with `q α ≠ 0` BEFORE `Z`. Independence there is the quantifier order. Lemma D5 shows the reversed
order is free of content.

## 2. (b) Construction from a residual Hodge direction; which of (i)(ii)(iii) is possible

Setting: `E` a ℚ-space, `U P : Submodule ℚ E`, `P ≤ U`, `α ∈ U`, `α ∉ P`, `cl : C →ₗ[ℚ] E`, `P ≤ range cl`.

**Lemma B1 (no bigrading-determined prior-blind detector).** GLM-INFERENCE; Lean D1 (Mathlib-only).
Let `α₀ α₁ ∈ U` with `α₁ ∉ ℚ·α₀` and `α₀ ∉ ℚ·α₁`. For every `q ∈ E*` some `(P ≤ U, α ∈ U \ P)` breaks (i) or (ii).
*Proof.* If `q α₀ = 0`: `P = ⊥`, `α = α₀` breaks (ii). If `q α₀ ≠ 0`: `P = ℚ·α₀`, `α = α₁` breaks (i). ∎
Consequence: no `Φ` as in (I1) satisfies (i)+(ii) for all priors and tickets at a chart whose fibre contains two
independent classes. The refutation needs no cycle-class map and no word.

**Lemma B2 (residual detector through the fibre quotient).** GLM-PROPOSED, Lean D2 (Mathlib-only; proof by
`exists_functional_vanishing_on`, `GLMProposed/GLMJanAcceptance.lean:60-74`, through `U ⧸ (P.comap U.subtype)`, then
`Subspace.dualLift`, Mathlib `LinearAlgebra/Dual/Lemmas.lean:445,454`). There are `φ : U →ₗ[ℚ] ℚ` and
`q := Subspace.dualLift U φ` with `φ` zero on `P`, `q α ≠ 0`. The residual direction is
`(Submodule.Quotient.mk _ ⟨α, _⟩ : U ⧸ P.comap U.subtype) ≠ 0`. Dependencies of `q`: `(U, P, α)`. Not `cl`, not the
seed except through `P`. The owner's separator applied to `(P, α)` in `E` (`:36-42`) gives the same (i)+(ii) with a
basis of `E ⧸ P`; both are prior-blind, both are source-dependent through `P`.

**Lemma B3 (kill `P ∪ range cl`).** GLM-INFERENCE from OWNER; Lean D3. Since `P ≤ range cl`,
`(∃ q, P ≤ ker q ∧ range cl ≤ ker q ∧ q α ≠ 0) ↔ α ∉ range cl`.
*Proof.* (⇐) owner's separator at `(range cl, α)`. (⇒) `α = cl z` forces `q α = 0`. ∎
In the native branch of `failure_split` (`α.val ∈ range cl`, `:647-677`) this is impossible: a detector seeing `α`
there sees a native class. In the other branch (`:678`) it is the owner's atomic separator
(`not_bigradedBettiHodgeStatement_iff_exists_atomic_separator`, `GSTClassicalHodgeAtomicAnnihilator.lean:162-172`).

**Lemma B4 (the only exception).** GLM-INFERENCE. If `U = ℚ·u₀ ≠ 0` then every `P ≤ U` with `U \ P ≠ ∅` is `P = ⊥`,
and any `q` with `q u₀ ≠ 0` (`exists_functional_ne_zero`, `GLMJanAcceptance.lean:47-57`) satisfies (i)+(ii) for all
`(P, α)`; `u₀` is a basis vector of `U = rationalHodgeSubspace (H.hodgeBigrading p)`, so `q` is of the form (I1).

| required of one `q` | exists iff | `q` depends on | status |
|---|---|---|---|
| (i) kill `P`, (ii) see `α` | `α ∉ P` | `P, α` | OWNER `:36-42` |
| (i), (ii), kill `range cl` | `α ∉ range cl` | `cl, α` | OWNER `:162-172`, B3 |
| (i), (ii), (iii) for all `P, α` | `finrank U ≤ 1` | — | refuted, B1 |
| (i) for `P`, (ii) for all `α ∈ U \ P`, from `(U, P)` | `finrank (U ⧸ P) ≤ 1` | `U, P` | GLM-INFERENCE |

Row 4: a functional zero on `P` seeing two classes independent mod `P` is zero on their combination
`q(α₂)·α₁ − q(α₁)·α₂ ∉ P`. A family covering all residual directions needs `finrank (U ⧸ P)` members and is still
`P`-dependent.

**Blocked definition and the next one.** Blocked: `DetectorOfBigrading` + (I3) + sees a residual class, for
`finrank U ≥ 2`. Next: drop `P`, keep the chart. `ChartDetector V H p := (LinearMap.range (H.cycleClass p)).dualAnnihilator`
(Mathlib `LinearAlgebra/Dual/Defs.lean:338-343`). It is fixed by `(V, H, p)` before any seed. Every orbit span lies
in `AlgebraicHodgeSubspace V H p = U ∩ range cl` (`GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:164-181`), so
`range cl` is the largest seed-free prior: blindness to it implies blindness to every orbit span at once.

## 3. (c) Independence audit in the ℚ³ witness world

World (`GLMSingleWord.lean`): `Wit := Fin 3 → ℚ` (`:156`), `e₀ := ![1,0,0]`, `x := ![0,1,0]`, `y := ![0,0,1]`
(`:214-222`), `X : e₀ ↦ x`, `Y : e₀ ↦ y` (`:159-168`), all products zero (`:185-203`),
`word c a b = c•1 + a•X + b•Y` (`:225`), cycle space `Wit`, `cl = id` (`:170-179`), Hodge holds (`:272`).
Bigrading `D₁`: `component = ![⊥, ⊤, ⊥]`, so `U = Wit` (legal in Stage 2G, `GSTGeometricRealizationStage2G.lean:77-85`:
no conjugation field). The alternative `H^{1,1} = ℂ⊗e₀` gives `U = ℚe₀`, the case B4.

**Seed `z = x`.** `word c a b x = c • x` (`witness_push_fails`, `:277-278`), so the orbit span is `P = ℚ·x` for every
word (CHECK 1). Separating `q = (q₀,q₁,q₂)`: exactly `q₁ = 0` and `q₀α₀ + q₂α₂ ≠ 0`. For `α = e₀`:
`(q₀,0,q₂)`, `q₀ ≠ 0`, e.g. `LinearMap.proj 0` (the `q` of `witness_no_push`, `:296-307`). For `α = y`: `q₂ ≠ 0`.

**Licensed rank-one letters.** `word c a b` has columns `(c,a,b), (0,c,0), (0,0,c)`, determinant `c³`; rank ≤ 1 iff
`c = 0`, and then `word 0 a b = (LinearMap.proj 0).smulRight (a•x + b•y)` (exhaustive check, `c,a,b ∈ {0,1,2}`).
GLM-INFERENCE: "licensed" is modelled as membership in the word algebra (the reading of `GLMSingleWord.lean:290-291`).

**Finding 1 — Astra's trap is live where Hodge holds.** At seed `x` the trap of `GSTSWordFusion.lean:487-488` reads
`q (g (cl b) • y) = g(x)·q(y) = 0` for every licensed rank-one letter: each is a scalar multiple of
`(LinearMap.proj 0).smulRight v`, and `proj 0 x = 0`. It holds for
every prior-blind `q` (Lean W3). The native branch of `failure_split` is then realised with `α = e₀`, `b = x`,
`c = e₀`, `r = proj 1`, `g = proj 1`: `g(cl b) = 1`, `g(cl c) = 0`, and `w ↦ w₁•e₀` is no word (CHECK 7; Lean W4).
So the trap detector certifies failure of the single-word orbit, not a Hodge defect. GLM-INFERENCE.

**Finding 2 — same bigrading, same `cl`, two seeds, disjoint detectors.** Seed `e₀`, word `X`: orbit
`e₀, x, 0, …`, `P = ℚ⟨e₀,x⟩`, residual `y`, detectors `(0,0,c)`, `c ≠ 0`. Seed `e₀`, word `Y`: `P = ℚ⟨e₀,y⟩`,
residual `x`, detectors `(0,b,0)`, `b ≠ 0` (CHECK 4; Lean W5). Both priors are genuine orbit spans. No value of a
procedure `Φ(A, D₁)` serves both. This is B1 with realisable priors.

**Finding 3 — same bigrading, two cycle-class maps, disjoint range-blind detectors.** `H₃ := (A, D₁, cl₃)`,
`cl₃ w = ![w 0, w 1, 0]`, `range cl₃ = ℚ⟨e₀,x⟩`. `H₄ := (A, D₁, cl₄)`, `cl₄ w = ![0, w 1, w 2]`,
`range cl₄ = ℚ⟨x,y⟩`. Ticket `α = e₀ + y`: outside both ranges (CHECK 5). Range-blind detectors seeing `α`:
at `H₃` exactly `(0,0,c)`, `c ≠ 0`; at `H₄` exactly `(a,0,0)`, `a ≠ 0`; intersection empty (CHECK 5; Lean W6).
Both charts fail `ChartHodgeStatement`; the owner's `:162-172` produces a separator at each, and they differ.

**What this proves about independence.** GLM-INFERENCE:
* I1. Independence from cycles is not independence from the cycle-class map (Finding 3). The range-blind detector
  is independent of every chosen cycle — it reads `0` on all of them — and depends on `range cl`.
* I2. The prior-blind detector depends on the seed and the word through `P`, with `D` and `cl` fixed (Finding 2).
* I3. "Determined by `U` and the bigrading alone" is satisfiable only for `finrank U ≤ 1` (B1, B4, Finding 2).
* I4. A detector that is prior-blind and sees a residual class exists at Hodge-true worlds (Finding 1). Its
  existence is not evidence against Hodge. A range-blind detector seeing a Hodge class exists exactly when Hodge
  fails at the chart (B3). It sees no native class, so it cannot be "built from an exhibited cycle".
* I5. The owner's rule is satisfiable only in the range-blind form, and then it is a reductio: the January
  obligation `∃ Z, q (cl Z) ≠ 0` fails for that `q`, and `ChartHodgeStatement` is the statement that no such `q`
  sees a Hodge class (D4).

Dependency chain of Astra's `g` (OWNER lines): seed `a` → train → `C` → `P` (`:497`) → `α` (`:544`) → `q` (`:545`) →
`c` with `cl c = α.val` (`:649`) → `r` from `cl b` (`:653`) → `g` from `r(cl b)`, `r(cl c)`, `q(cl c)` (`:655-656`) →
`(transferPair H p g c).cycleOperator b = c` (`:664`). The exhibited identity `g (cl b) = 1` holds by construction
of `g` from `b`. Under the owner's rule this is not an independent detection.

## 4. Paid / assumed / open

* OWNER (paid): separator `:36-42`; `licensed` `GSTSOriginalWord.lean:19-22`; `P ≤ range cl`
  `GSTSWordFusion.lean:526-529`; atomic separator `:141-172`; `range cl = pointCycleClassSpan`
  `GSTClassicalHodgeAtomicSpan.lean:129-134`; `ChartHodgeStatement` `GSTStratificationGate.lean:115-118`.
* GLM-PROVED: `witness_push_fails`, `witness_no_push`, `witness_hodge` (`GLMSingleWord.lean:272-307`).
* GLM-PROPOSED: `exists_functional_vanishing_on`, `AcceptanceTarget`, `acceptanceTarget_iff_chartHodgeStatement`.
* GLM-INFERENCE (this item): B1, B3, B4, row 4 of the table, Findings 1-3, I1-I5. Lean statements D1-D6, W3-W6 are
  written but unchecked.
* Assumed: the witness world is abstract; no `SmoothProjectiveComplexScheme` carries it. "Licensed = word algebra"
  there is a modelling choice.
* Open: whether any owner chart with `finrank U ≥ 2` has a seed-free detector other than the chart detector;
  whether a range-blind detector can be produced without `Classical.choice` on a basis of `range cl`.

## 5. Counter-model (smallest)

`E = U = ℚ²`, `cl = id`, `x, e₀` the basis, seed `x`: `P = ℚ·x`, `α = e₀`. For any `q`: if `q e₀ = 0` it
fails (ii) at `(⊥, e₀)`; if `q e₀ ≠ 0` it fails (i) at `(ℚ·e₀, x)`, since `x ∉ ℚ·e₀`. No single `q` is
prior-blind for all priors. The ℚ³ world adds realisability of both priors as orbit spans (Finding 2).

## 6. (d) Candidate Lean statements for the integrator (no Lean file written)

```lean
-- D1 (B1). Mathlib only.
theorem no_prior_blind_detector_serves_all {E : Type*} [AddCommGroup E] [Module ℚ E]
    (U : Submodule ℚ E) (α₀ α₁ : E) (h₀ : α₀ ∈ U) (h₁ : α₁ ∈ U)
    (h₀₁ : α₁ ∉ Submodule.span ℚ {α₀}) (h₁₀ : α₀ ∉ Submodule.span ℚ {α₁}) (q : E →ₗ[ℚ] ℚ) :
    ¬ (∀ P : Submodule ℚ E, P ≤ U → ∀ α : E, α ∈ U → α ∉ P → (∀ w ∈ P, q w = 0) ∧ q α ≠ 0) := by
  intro h
  have hline : ∀ v ∈ U, Submodule.span ℚ {v} ≤ U := by
    intro v hv; apply Submodule.span_le.mpr; rintro w hw
    rcases Set.mem_singleton_iff.mp hw with rfl; exact hv
  by_cases hq₀ : q α₀ = 0
  · by_cases hq₁ : q α₁ = 0
    · have hne : α₀ ∉ (⊥ : Submodule ℚ E) := fun hm => h₁₀ (by
        rw [Submodule.mem_bot.mp hm]; exact Submodule.zero_mem _)
      exact hq₀ (h ⊥ Submodule.bot_le α₀ h₀ hne).2
    · exact hq₁ (h (Submodule.span ℚ {α₁}) (hline α₁ h₁) α₀ h₀ h₁₀).1 α₁
        (Submodule.subset_span ⟨α₁, rfl⟩)
  · exact hq₀ (h (Submodule.span ℚ {α₀}) (hline α₀ h₀) α₁ h₁ h₀₁).1 α₀
      (Submodule.subset_span ⟨α₀, rfl⟩)

-- D2 (B2). Residual direction in the fibre quotient, lifted to E.
theorem exists_residual_detector_lifted {E : Type*} [AddCommGroup E] [Module ℚ E]
    (U P : Submodule ℚ E) (hPU : P ≤ U) {α : E} (hαU : α ∈ U) (hαP : α ∉ P) :
    ∃ (φ : U →ₗ[ℚ] ℚ) (q : E →ₗ[ℚ] ℚ), (∀ w : U, (w : E) ∈ P → φ w = 0) ∧ φ ⟨α, hαU⟩ ≠ 0 ∧
      q = Subspace.dualLift (W := U) φ ∧ (∀ w ∈ P, q w = 0) ∧ q α ≠ 0 := by
  classical
  obtain ⟨φ, hφK, hφα⟩ := exists_functional_vanishing_on (P.comap U.subtype)
    (α := (⟨α, hαU⟩ : U)) (fun hm => hαP (Submodule.mem_comap.mp hm))
  refine ⟨φ, Subspace.dualLift (W := U) φ, fun w hw => hφK w (Submodule.mem_comap.mpr hw), hφα, rfl, ?_, ?_⟩
  · intro w hw
    rw [Subspace.dualLift_of_mem (W := U) (φ := φ) (hPU hw)]
    exact hφK _ (Submodule.mem_comap.mpr hw)
  · rw [Subspace.dualLift_of_mem (W := U) (φ := φ) hαU]; exact hφα

-- D3 (B3).
theorem range_blind_residual_detector_iff {E C : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup C] [Module ℚ C] (cl : C →ₗ[ℚ] E) (P : Submodule ℚ E)
    (hP : P ≤ LinearMap.range cl) {α : E} :
    (∃ q : E →ₗ[ℚ] ℚ, (∀ w ∈ P, q w = 0) ∧ (∀ z : C, q (cl z) = 0) ∧ q α ≠ 0) ↔
      α ∉ LinearMap.range cl := by
  constructor
  · rintro ⟨q, -, hz, hα⟩ hmem; obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hmem; exact hα (hz z)
  · intro hα
    obtain ⟨q, hq, hqα⟩ := exists_linearFunctional_separating_submodule (LinearMap.range cl) α hα
    exact ⟨q, fun w hw => hq w (hP hw), fun z => hq _ ⟨z, rfl⟩, hqα⟩

-- D4. The chart detector is the independent detector; it exists on U exactly when Hodge fails at the chart.
theorem chartHodge_iff_no_chart_detector (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) :
    ChartHodgeStatement V H p ↔
      ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
        LinearMap.range (H.cycleClass p) ≤ LinearMap.ker q →
        ∀ α : RationalSingularCohomology H.analytification (2 * p),
          α ∈ rationalHodgeSubspace (H.hodgeBigrading p) → q α = 0 := by
  rw [ChartHodgeStatement, smoothProjective_cycleClass_range_eq_atomic_span V H p]
  constructor
  · intro h q hq
    exact (hodgeSubspace_le_atomicSpan_iff_annihilator V H p).mp h q
      ((annihilatesPointCycles_iff_atomicSpan_le_ker p (H.cycleClass p) q).mpr hq)
  · intro h
    exact (hodgeSubspace_le_atomicSpan_iff_annihilator V H p).mpr fun ell hell => h ell
      ((annihilatesPointCycles_iff_atomicSpan_le_ker p (H.cycleClass p) ell).mp hell)

-- D5. Choosing the atom first and the detector second is free: it carries no information.
theorem circular_detector_is_vacuous {E C : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup C] [Module ℚ C] (cl : C →ₗ[ℚ] E) {Z : C} (hZ : cl Z ≠ 0) :
    ∃ q : E →ₗ[ℚ] ℚ, q (cl Z) ≠ 0 := exists_functional_ne_zero hZ

-- D6. Owner-typed refutation: at a chart with two independent Hodge classes the value of a bigrading
-- procedure `Φ H.analytification (H.hodgeBigrading p)` (which is `DetectorOfBigrading V H p Φ _` by `rfl`)
-- is prior-blind and residual-seeing for no prior and ticket at all.
theorem no_detector_of_bigrading_serves_all (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) (Φ : (A : AnalytificationData V) →
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) →
      (RationalSingularCohomology A (2 * p) →ₗ[ℚ] ℚ))
    (α₀ α₁ : ClassicalHodgeFiber V H p) (h₀₁ : α₁.val ∉ Submodule.span ℚ {α₀.val})
    (h₁₀ : α₀.val ∉ Submodule.span ℚ {α₁.val}) :
    ¬ (∀ P : Submodule ℚ (RationalSingularCohomology H.analytification (2 * p)),
        P ≤ rationalHodgeSubspace (H.hodgeBigrading p) →
        ∀ α : ClassicalHodgeFiber V H p, α.val ∉ P →
          (∀ w ∈ P, Φ H.analytification (H.hodgeBigrading p) w = 0) ∧
          Φ H.analytification (H.hodgeBigrading p) α.val ≠ 0) :=
  no_prior_blind_detector_serves_all _ α₀.val α₁.val α₀.property α₁.property h₀₁ h₁₀ _
```

Witness-world statements (abstract, Mathlib-only; `W3-W6` are the Lean forms of Findings 1-3):
```lean
-- W3  trap is automatic at seed x for every prior-blind q.
theorem witness_trap_automatic (q : Wit →ₗ[ℚ] ℚ) (hq : q (![0,1,0] : Wit) = 0) (g : Wit →ₗ[ℚ] ℚ) (y : Wit)
    (hl : ∃ c a b, (g.smulRight y : Module.End ℚ Wit) = word c a b) :
    q ((g.smulRight y) (![0,1,0] : Wit)) = 0
-- W4  the native branch of failure_split is live at a Hodge-true world.
theorem witness_transfer_not_a_word :
    (LinearMap.proj 1 : Wit →ₗ[ℚ] ℚ) (![0,1,0] : Wit) = 1 ∧ (LinearMap.proj 1) (![1,0,0]) = 0 ∧
    ¬ ∃ c a b, ∀ w, (LinearMap.proj 1) w • (![1,0,0] : Wit) = word c a b w
-- W5  two seeds, same D and cl: no common nonzero prior-blind detector.
theorem witness_two_priors_disjoint (q : Wit →ₗ[ℚ] ℚ)
    (h1 : ∀ w ∈ Submodule.span ℚ {(![1,0,0] : Wit), ![0,1,0]}, q w = 0)
    (h2 : ∀ w ∈ Submodule.span ℚ {(![1,0,0] : Wit), ![0,0,1]}, q w = 0) : q = 0
-- W6  two cycle-class maps, same D: no common range-blind detector sees the ticket e₀ + y.
theorem witness_two_cl_disjoint (q : Wit →ₗ[ℚ] ℚ)
    (h3 : ∀ w, q (![w 0, w 1, 0] : Wit) = 0) (h4 : ∀ w, q (![0, w 1, w 2] : Wit) = 0) :
    q (![1,0,1] : Wit) = 0
```
