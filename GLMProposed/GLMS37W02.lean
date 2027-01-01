/-
GLM-PROPOSED — PROVED-CI (session 037, W02): elaborated by GitHub Actions, run 53108040899 on
136ef5b9, job verify-glm-proposed-mathlib (GLMS37W02); axioms [propext, Classical.choice, Quot.sound]
GLMS37W02.lean — the independent detector from a residual Hodge direction, and the
equivalence it forces (Boss's task A.2, abstract form).

Self-contained: `import Mathlib` only (Mathlib v4.33.0-rc2), no repository import.
Written in a sandbox without a Lean toolchain, then elaborated on GitHub Actions (see above).
Label: PROVED-CI (abstract content); the reduction it carries is HODGE-STRENGTH by itself. No placeholders, no decision procedures, no new axiom.

Abstract content. `F` is a ℚ-vector space (the rational cohomology of one chart), `C` a
ℚ-vector space (the genuine codimension-p cycles), `cl : C →ₗ[ℚ] F` the cycle-class map of
genuine cycles, `U : Submodule ℚ F` the rational Hodge classes.

* `AcceptanceTarget U cl` — the January 5 acceptance target at one chart: for every Hodge
  ticket `α ∈ U` and every independent detector `q` with `q α ≠ 0`, a genuine cycle `c`
  read by `q`, i.e. `q (cl c) ≠ 0`. It mirrors `AcceptanceTarget V H p`
  (`GLMProposed/GLMJanAcceptance.lean:67-71`, the repo-typed formalisation of the work order
  `research/proof-assembly/gst-january-5-closure-work-order.md`).
* `HodgeSlice U cl` — the p-slice of the rational Hodge statement: every Hodge class is a
  cycle class. It mirrors the OWNER definition `ChartHodgeStatement V H p`
  (`GSTStratificationGate.lean:115-118`):
      rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p).
* `exists_detector_of_notMem_range` — the separation lemma: a residual Hodge direction
  `α ∉ range cl` yields a detector `q` with `q (cl c) = 0` for every genuine cycle and
  `q α ≠ 0`.
* `acceptance_iff_hodge_slice` (MAIN) — the acceptance target is EQUIVALENT to the Hodge
  slice: neither weaker nor stronger. Hence any construction which, for ARBITRARY smooth
  projective `X`, returns a genuine codimension-p cycle read by every detector `q` with
  `q α ≠ 0`, is exactly the rational Hodge statement at `(X, p)`.
-/
import Mathlib

/-!
# The detector from a residual Hodge direction (abstract form)

Everything below is pure linear algebra over ℚ; the geometric meaning is in the
docstrings. The only external engine is the Mathlib lemma
`Submodule.exists_dual_map_eq_bot_of_notMem`, which the repository already uses
(`GSTRelativeGramTrace.lean:103`, `GSTNativeComplexAxisContact.lean:34`).
-/

namespace GLMS37W02

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- **The acceptance target at one chart (abstract form).** For every rational Hodge
ticket `α ∈ U` and every independent detector `q : F →ₗ[ℚ] ℚ` with `q α ≠ 0`, a genuine
cycle `c : C` whose class is read by `q`: `q (cl c) ≠ 0`. Mirrors `AcceptanceTarget V H p`
(`GLMProposed/GLMJanAcceptance.lean:67-71`): with `cl := H.cycleClass p` (a linear map on
the free ℚ-space of genuine cycles) the clause `∃ Z, q (H.cycleClass p Z) ≠ 0` is exactly
`∃ c, q (cl c) ≠ 0`. -/
def AcceptanceTarget (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) : Prop :=
  ∀ α : F, α ∈ U → ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c : C, q (cl c) ≠ 0

/-- **The p-slice of the rational Hodge statement (abstract form):** every Hodge class is
the class of a genuine cycle. Mirrors the owner definition `ChartHodgeStatement V H p`
(`GSTStratificationGate.lean:115-118`),
`rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`. -/
def HodgeSlice (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) : Prop := U ≤ LinearMap.range cl

/-- **Separation lemma (the independent detector from a residual direction).** If `α` is
not a cycle class, there is a detector `q : F →ₗ[ℚ] ℚ` that reads `0` on every genuine
cycle class and `q α ≠ 0`.

Proof. `Submodule.exists_dual_map_eq_bot_of_notMem` (Mathlib,
`Mathlib/LinearAlgebra/Dual/Lemmas.lean`, v4.33.0-rc2) gives `q` with `q α ≠ 0` and
`(range cl).map q = ⊥`. Each value `q (cl c)` lies in that image, hence in `⊥`, hence is
`0`. (A ℚ-vector space quotient is projective, which is the instance the lemma asks for.) -/
theorem exists_detector_of_notMem_range (cl : C →ₗ[ℚ] F) {α : F}
    (hα : α ∉ LinearMap.range cl) :
    ∃ q : F →ₗ[ℚ] ℚ, (∀ c : C, q (cl c) = 0) ∧ q α ≠ 0 := by
  obtain ⟨q, hqα, hqmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance
  refine ⟨q, ?_, hqα⟩
  intro c
  have hmem : q (cl c) ∈ (LinearMap.range cl).map q :=
    ⟨cl c, LinearMap.mem_range.mpr ⟨c, rfl⟩, rfl⟩
  rw [hqmap] at hmem
  exact (Submodule.mem_bot ℚ).mp hmem

/-- **MAIN. The acceptance target is exactly the Hodge slice** (fully explicit form of
`AcceptanceTarget U cl ↔ HodgeSlice U cl`).

* `←` (Hodge ⇒ acceptance): if `cl c = α` then `q (cl c) = q α ≠ 0` for every detector.
* `→` (acceptance ⇒ Hodge, by contraposition): if some `α ∈ U` were not a cycle class,
  `exists_detector_of_notMem_range` would give a detector `q` reading `0` on every
  genuine cycle with `q α ≠ 0`; the target would then supply a cycle `c` with
  `q (cl c) ≠ 0` — a contradiction.

Consequence for the campaign: a construction that, for ARBITRARY smooth projective `X`,
returns a genuine codimension-`p` cycle read by every detector `q` with `q α ≠ 0` IS the
rational Hodge statement at `(X, p)` (the owner's `ChartHodgeStatement`); it cannot be
weaker, and nothing weaker than that statement can pay the target. -/
theorem acceptance_iff_hodge_slice (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) :
    (∀ α : F, α ∈ U → ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c : C, q (cl c) ≠ 0) ↔
      U ≤ LinearMap.range cl := by
  constructor
  · intro hacc α hαU
    by_contra hα
    obtain ⟨q, hq0, hqα⟩ := exists_detector_of_notMem_range cl hα
    obtain ⟨c, hc⟩ := hacc α hαU q hqα
    exact hc (hq0 c)
  · intro hcl α hαU q hq
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (hcl hαU)
    exact ⟨c, by rw [hc]; exact hq⟩

/-- The Hodge slice pays the acceptance target: the cycle representing `α` is read by
every detector `q` with `q α ≠ 0`. -/
theorem acceptance_of_hodge_slice (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F)
    (h : U ≤ LinearMap.range cl) :
    ∀ α : F, α ∈ U → ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c : C, q (cl c) ≠ 0 :=
  (acceptance_iff_hodge_slice U cl).mpr h

/-- The acceptance target forces the Hodge slice: no construction whatsoever can pay the
acceptance target at a chart where some Hodge class is not a cycle class. -/
theorem hodge_slice_of_acceptance (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F)
    (h : ∀ α : F, α ∈ U → ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c : C, q (cl c) ≠ 0) :
    U ≤ LinearMap.range cl :=
  (acceptance_iff_hodge_slice U cl).mp h

/-- The named form of the main theorem: `AcceptanceTarget U cl ↔ HodgeSlice U cl`
(the abstract mirror of `AcceptanceTarget V H p ↔ ChartHodgeStatement V H p`). -/
theorem acceptanceTarget_iff_hodgeSlice (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) :
    AcceptanceTarget U cl ↔ HodgeSlice U cl :=
  acceptance_iff_hodge_slice U cl

/-- **Blind-detector form (Hahn–Banach separation).** The acceptance target holds at
`(U, cl)` if and only if every detector that is blind to all genuine cycle classes
(`∀ c, q (cl c) = 0`) is blind to all Hodge classes (`∀ α ∈ U, q α = 0`). -/
theorem acceptance_iff_blind_detectors (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) :
    (∀ q : F →ₗ[ℚ] ℚ, (∀ c : C, q (cl c) = 0) → ∀ α : F, α ∈ U → q α = 0) ↔
      U ≤ LinearMap.range cl := by
  constructor
  · intro h α hαU
    by_contra hα
    obtain ⟨q, hq0, hqα⟩ := exists_detector_of_notMem_range cl hα
    exact hqα (h q hq0 α hαU)
  · intro hcl q hq0 α hαU
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp (hcl hαU)
    rw [← hc]
    exact hq0 c

#print axioms exists_detector_of_notMem_range
#print axioms acceptance_iff_hodge_slice
#print axioms acceptance_of_hodge_slice
#print axioms hodge_slice_of_acceptance
#print axioms acceptanceTarget_iff_hodgeSlice
#print axioms acceptance_iff_blind_detectors
