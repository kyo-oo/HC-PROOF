/-
GLMJanAcceptance.lean — GLM-PROPOSED (January closure: the reduction of the January 5
acceptance target to the owner's chart-level Hodge statement).

The January 5 work order (`research/proof-assembly/gst-january-5-closure-work-order.md`,
integration `cf52e068`) fixes this acceptance target:

    "For arbitrary honest original smooth projective X, positive grade p, prescribed
     rational Hodge ticket α and independent q with q(α)≠0, return a genuine native
     codim-p cycle Z on that very X with q(cl_X Z)≠0."

This file states that target in the owner's own definitions and proves what it is.
No new map, no new axiom, no `sorry`, no changed target; every owner name is imported.

* `AcceptanceTarget V H p`                  — the target at one chart `(V, H, p)`.
* `acceptanceTarget_iff_chartHodgeStatement` —
      `AcceptanceTarget V H p ↔ ChartHodgeStatement V H p`.
  `ChartHodgeStatement V H p` (`GSTStratificationGate.lean:115`) is the owner's p-slice
  of the rational Hodge statement: the rational `(p,p)` fibre lies in the range of the
  cycle-class map. Hence the January target, quantified over every ticket `α` and every
  independent reading `q`, is EXACTLY the rational Hodge conjecture at `(X, p)` in the
  owner's vocabulary: neither weaker nor stronger. A single native cycle with
  `q (cl Z) ≠ 0` for ONE reading says nothing; the force lies in "for all `q`".
* `acceptanceTarget_of_orbitLaw`, `acceptanceTarget_of_GSTHypothesis` — the owner's
  single-fold orbit law (hence `GSTHypothesis`) pays the target, through the owner's
  `exactHodge_of_one_GST_fold_orbit`.
* `universal_acceptance_iff_universal_hodge` — over the canonical genuine family of
  every record `inp : ClassicalG0Inputs`, the target at all weights is equivalent to
  `EveryHodgeClassIsRationalAlgebraic` at every world.
-/
import GSTHodgeProofSpine
import GSTHodgeSingleHypothesisOrbitCore
import GSTStratificationGate
import GSTCanonicalGenuineFamily
import GSTGeometricRealizationStage2G

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeExactClayStatement GSTStratificationGate GSTCanonicalGenuineFamily
open GSTHodgeProofSpine GSTHodgeSingleHypothesisConditional

namespace GLMJanAcceptance

/-! ## Separating functionals (Mathlib only) -/

/-- A nonzero vector of a rational vector space is seen by some linear functional. -/
theorem exists_functional_ne_zero {M : Type*} [AddCommGroup M] [Module ℚ M] {z : M}
    (hz : z ≠ 0) : ∃ φ : M →ₗ[ℚ] ℚ, φ z ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis ℚ M
  have hr : b.repr z ≠ 0 := fun h => hz (b.repr.map_eq_zero_iff.mp h)
  have hs : (b.repr z).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr
  let i := hs.choose
  have hi : (b.repr z) i ≠ 0 := Finsupp.mem_support_iff.mp hs.choose_spec
  refine ⟨(Finsupp.lapply i).comp b.repr.toLinearMap, ?_⟩
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply]
  exact hi

/-- A vector outside a rational submodule `K` is seen by a functional that kills `K`. -/
theorem exists_functional_vanishing_on {M : Type*} [AddCommGroup M] [Module ℚ M]
    (K : Submodule ℚ M) {α : M} (hα : α ∉ K) :
    ∃ q : M →ₗ[ℚ] ℚ, (∀ z ∈ K, q z = 0) ∧ q α ≠ 0 := by
  classical
  have h0 : (Submodule.Quotient.mk K α : M ⧸ K) ≠ 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact hα
  obtain ⟨φ, hφ⟩ := exists_functional_ne_zero (M := M ⧸ K) h0
  refine ⟨φ.comp (Submodule.mkQ K), ?_, ?_⟩
  · intro z hz
    have hz0 : (Submodule.Quotient.mk K z : M ⧸ K) = 0 :=
      Submodule.Quotient.mk_eq_zero.mpr hz
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, hz0, map_zero]
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply]
    exact hφ

/-! ## The January 5 acceptance target at one chart -/

variable (V : SmoothProjectiveComplexScheme)

/-- The January 5 acceptance target at one chart, in the owner's definitions: for the
prescribed rational Hodge ticket `α` and the independent reading `q` with `q α ≠ 0`,
a genuine native codimension-`p` cycle `Z` on that very `V` with `q (cl Z) ≠ 0`. -/
def AcceptanceTarget (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ α : RationalSingularCohomology H.analytification (2 * p),
    α ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
        q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0

/-- MAIN. The acceptance target at `(V, H, p)` is the owner's chart-level Hodge
statement. Forward: if some Hodge ticket `α` were outside the range of the cycle-class
map, a reading `q` killing that range would have `q α ≠ 0` and would read `0` on every
native cycle, contradicting the target. Backward: a cycle with `cl Z = α` satisfies
`q (cl Z) = q α ≠ 0` for every admissible reading. -/
theorem acceptanceTarget_iff_chartHodgeStatement (H : HodgeBigradedBettiData V) (p : ℕ) :
    AcceptanceTarget V H p ↔ ChartHodgeStatement V H p := by
  constructor
  · intro hacc α hα
    show α ∈ LinearMap.range (H.cycleClass p)
    by_contra hαK
    obtain ⟨q, hqK, hqα⟩ :=
      exists_functional_vanishing_on (LinearMap.range (H.cycleClass p)) hαK
    obtain ⟨Z, hZ⟩ := hacc α hα q hqα
    exact hZ (hqK (H.cycleClass p Z) (LinearMap.mem_range.mpr ⟨Z, rfl⟩))
  · intro hcl α hα q hq
    obtain ⟨Z, hZ⟩ := LinearMap.mem_range.mp (hcl hα)
    exact ⟨Z, by rw [hZ]; exact hq⟩

/-- The owner's orbit law pays the acceptance target (the owner's
`exactHodge_of_one_GST_fold_orbit` returns the cycle itself). -/
theorem acceptanceTarget_of_orbitLaw (H : HodgeBigradedBettiData V)
    (h : NativeGSTSingleFoldOrbitLaw V H) (p : ℕ) : AcceptanceTarget V H p := by
  intro α hα q hq
  obtain ⟨Z, hZ⟩ := exactHodge_of_one_GST_fold_orbit h p α hα
  exact ⟨Z, by rw [hZ]; exact hq⟩

/-- `GSTHypothesis` for a family pays the acceptance target of every world and weight. -/
theorem acceptanceTarget_of_GSTHypothesis {data : HodgeDataFamily} (p : ℕ)
    (h : GSTHypothesis data) : AcceptanceTarget V (data V) p :=
  acceptanceTarget_of_orbitLaw V (data V) (h V) p

/-! ## The target over the canonical genuine family -/

/-- Over the canonical genuine family of every input record, the acceptance target at
all weights and worlds is equivalent to the owner's literal elementwise rational Hodge
statement at every world. -/
theorem universal_acceptance_iff_universal_hodge :
    (∀ inp : ClassicalG0Inputs, ∀ p : ℕ, ∀ W : SmoothProjectiveComplexScheme,
        AcceptanceTarget W (canonicalGenuineFamilyOf inp W) p) ↔
      (∀ inp : ClassicalG0Inputs, ∀ W : SmoothProjectiveComplexScheme,
        EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp W)) := by
  constructor
  · intro h inp W p α hα
    have hle := (acceptanceTarget_iff_chartHodgeStatement W _ p).mp (h inp p W)
    exact LinearMap.mem_range.mp (hle hα)
  · intro h inp p W
    rw [acceptanceTarget_iff_chartHodgeStatement]
    intro α hα
    exact LinearMap.mem_range.mpr (h inp W p α hα)

/-- Every input record whose canonical family satisfies `GSTHypothesis` satisfies the
literal rational Hodge statement at every world (the owner's implication, restated on
the canonical family). -/
theorem hodge_of_GSTHypothesis_canonical (inp : ClassicalG0Inputs)
    (h : GSTHypothesis (canonicalGenuineFamilyOf inp))
    (W : SmoothProjectiveComplexScheme) :
    EveryHodgeClassIsRationalAlgebraic (canonicalGenuineFamilyOf inp W) := fun p α hα =>
  exactHodge_of_one_GST_fold_orbit (h W) p α hα

end GLMJanAcceptance

#print axioms GLMJanAcceptance.exists_functional_ne_zero
#print axioms GLMJanAcceptance.exists_functional_vanishing_on
#print axioms GLMJanAcceptance.acceptanceTarget_iff_chartHodgeStatement
#print axioms GLMJanAcceptance.acceptanceTarget_of_orbitLaw
#print axioms GLMJanAcceptance.acceptanceTarget_of_GSTHypothesis
#print axioms GLMJanAcceptance.universal_acceptance_iff_universal_hodge
#print axioms GLMJanAcceptance.hodge_of_GSTHypothesis_canonical
