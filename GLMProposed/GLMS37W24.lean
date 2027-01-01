/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W24)
Task C.24 audit: point agreement versus an arbitrary off-range extension.

Abstract content of `GSTSWordFusion.lean:557-682` (`transferPair`, `point_adjust`,
`point_gap`, `failure_split`) and of the letter field
`RealizedFiniteClosedCorrespondence.realizes_on_points`
(`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76`, defined at
`GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-236`):

* `cl` is the cycle-class map `H.cycleClass p : codimensionCycles V.X p →ₗ[ℚ] E`,
* `LinearMap.range cl` is the native image.  By
  `smoothProjective_cycleClass_range_eq_atomic_span` (`GSTClassicalHodgeAtomicSpan.lean:129-134`)
  it is the span of the codimension-p point classes, so agreeing on `range cl` IS agreeing on
  every codimension-p point (`codimensionCycles`, `GSTGeometricRealizationStage2D.lean:42-46`),
* `α` is a Hodge class off the native image, `q` a detector with `q α ≠ 0`,
* the off-range extension chosen by `point_adjust` is `D - A` (`GSTSWordFusion.lean:583`).

POINT-GAP LAW.  Point agreement between two cohomology operators never determines their
fibre action on a class outside the native image; it does so exactly for algebraic classes.
-/
import Mathlib

namespace GLMS37W24

variable {C F : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup F] [Module ℚ F]

/-- POINT AGREEMENT.  Two cohomology operators `T T'` are point-agreeing when they coincide on
the native image `LinearMap.range cl`; since that range is spanned by the codimension-p point
classes, this is exactly: they agree on every codimension-p point (`matchOn`,
`GSTSWordFusion.lean:575-577`). -/
def PointAgreeing (cl : C →ₗ[ℚ] F) (T T' : F →ₗ[ℚ] F) : Prop :=
  ∀ x ∈ LinearMap.range cl, T x = T' x

/-- Step 1.  A detector vanishing on the whole native range that reads a class `α` off the
range.  Owner call shape: `GSTRelativeGramTrace.lean:102-109`
(`Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance`, finite-free ℚ-context). -/
theorem exists_detector_vanishing_on_range (cl : C →ₗ[ℚ] F) {α : F}
    (hα : α ∉ LinearMap.range cl) :
    ∃ f : F →ₗ[ℚ] ℚ, (∀ x ∈ LinearMap.range cl, f x = 0) ∧ f α ≠ 0 := by
  obtain ⟨f, hmap, hfα⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance
  refine ⟨f, fun x hx => ?_, hfα⟩
  have hmem : f x ∈ (LinearMap.range cl).map f := ⟨x, hx, rfl⟩
  rw [hmap] at hmem
  exact (Submodule.mem_bot ℚ).mp hmem

/-- The gap of a point-agreeing pair is read off the range by the extension `T - T'`: this is
the free datum `D - A` of `point_adjust` (`GSTSWordFusion.lean:581-583`). -/
theorem gap_is_off_range (cl : C →ₗ[ℚ] F) (T T' : F →ₗ[ℚ] F)
    (hag : PointAgreeing cl T T') (q : F →ₗ[ℚ] ℚ) (α : F) :
    (∀ x ∈ LinearMap.range cl, (T - T') x = 0) ∧
      q (T α) - q (T' α) = q ((T - T') α) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [LinearMap.sub_apply, hag x hx, sub_self]
  · simp only [LinearMap.sub_apply, map_sub]

/-- (a) POINT-GAP LAW.  For a Hodge class `α` off the native image and a detector `q` with
`q α ≠ 0` there are point-agreeing operators whose `q`-readings at `α` differ.  The operator
`T = f.smulRight α` is the owner's rank-one shape `(g.comp (H.cycleClass p)).smulRight c` /
`g.smulRight (H.cycleClass p c)` of `transferPair` (`GSTSWordFusion.lean:559-560`). -/
theorem point_gap (cl : C →ₗ[ℚ] F) {α : F} (q : F →ₗ[ℚ] ℚ)
    (hα : α ∉ LinearMap.range cl) (hqα : q α ≠ 0) :
    ∃ T T' : F →ₗ[ℚ] F,
      PointAgreeing cl T T' ∧ q (T α) ≠ q (T' α) := by
  obtain ⟨f, hf, hfα⟩ := exists_detector_vanishing_on_range cl hα
  refine ⟨f.smulRight α, 0, ?_, ?_⟩
  · intro x hx
    simp only [LinearMap.smulRight_apply, hf x hx, zero_smul, LinearMap.zero_apply]
  · have hread : q (f.smulRight α α) = f α * q α := by
      simp only [LinearMap.smulRight_apply, map_smul, smul_eq_mul]
    rw [hread, LinearMap.zero_apply, map_zero]
    exact mul_ne_zero hfα hqα

/-- (b) OFF-RANGE UNDETERMINED.  Native point agreement of two cohomology extensions never
determines their detector readings on a Hodge class outside the native image: the proposed
implication is FALSE, as witnessed by (a). -/
theorem off_range_undetermined (cl : C →ₗ[ℚ] F) {α : F} (q : F →ₗ[ℚ] ℚ)
    (hα : α ∉ LinearMap.range cl) (hqα : q α ≠ 0) :
    ¬ ∀ T T' : F →ₗ[ℚ] F, PointAgreeing cl T T' → q (T α) = q (T' α) := by
  intro h
  obtain ⟨T, T', hag, hne⟩ := point_gap cl q hα hqα
  exact hne (h T T' hag)

/-- Detector-free form of (b): point agreement never determines the VALUE at an off-range class. -/
theorem off_range_value_undetermined (cl : C →ₗ[ℚ] F) {α : F} (q : F →ₗ[ℚ] ℚ)
    (hα : α ∉ LinearMap.range cl) (hqα : q α ≠ 0) :
    ∃ T T' : F →ₗ[ℚ] F, PointAgreeing cl T T' ∧ T α ≠ T' α := by
  obtain ⟨T, T', hag, hne⟩ := point_gap cl q hα hqα
  exact ⟨T, T', hag, fun h => hne (by rw [h])⟩

/-- (c) THE GAP CLOSES EXACTLY FOR ALGEBRAIC CLASSES.  For a detector reading `α`, "every
point-agreeing pair reads the same at `α`" iff `α` is a cycle class.  For Hodge `α` the right
side is the chart Hodge statement at `α` (BRIEF F1). -/
theorem gap_closes_iff_algebraic (cl : C →ₗ[ℚ] F) {α : F} (q : F →ₗ[ℚ] ℚ)
    (hqα : q α ≠ 0) :
    (∀ T T' : F →ₗ[ℚ] F, PointAgreeing cl T T' → q (T α) = q (T' α))
      ↔ α ∈ LinearMap.range cl := by
  constructor
  · intro h
    by_contra hα
    exact off_range_undetermined cl q hα hqα h
  · intro hα T T' hag
    rw [hag α hα]

/-- Value form of (c): "the chosen extension does not matter at `α`" iff `α` is a cycle class. -/
theorem value_determined_iff_algebraic (cl : C →ₗ[ℚ] F) {α : F} (q : F →ₗ[ℚ] ℚ)
    (hqα : q α ≠ 0) :
    (∀ T T' : F →ₗ[ℚ] F, PointAgreeing cl T T' → T α = T' α)
      ↔ α ∈ LinearMap.range cl := by
  constructor
  · intro h
    by_contra hα
    obtain ⟨T, T', hag, hne⟩ := off_range_value_undetermined cl q hα hqα
    exact hne (h T T' hag)
  · intro hα T T' hag
    exact hag α hα

/-- (d) EXTENSION IS FREE DATA.  An operator vanishing on the native range is not determined by
its point values: with the identity-reading detector `f` from Step 1, `D := f.smulRight α`
vanishes on every point class and still has `f (D α) = f α * f α ≠ 0`, so `D α ≠ 0`. -/
theorem extension_is_free_data (cl : C →ₗ[ℚ] F) {α : F}
    (hα : α ∉ LinearMap.range cl) :
    ∃ D : F →ₗ[ℚ] F, (∀ x ∈ LinearMap.range cl, D x = 0) ∧ D α ≠ 0 := by
  obtain ⟨f, hf, hfα⟩ := exists_detector_vanishing_on_range cl hα
  refine ⟨f.smulRight α, ?_, ?_⟩
  · intro x hx
    simp only [LinearMap.smulRight_apply, hf x hx, zero_smul]
  · intro h
    have hread : f (f.smulRight α α) = f α * f α := by
      simp only [LinearMap.smulRight_apply, map_smul, smul_eq_mul]
    rw [h, map_zero] at hread
    exact (mul_ne_zero hfα hfα hread.symm).elim

#print axioms exists_detector_vanishing_on_range
#print axioms gap_is_off_range
#print axioms point_gap
#print axioms off_range_undetermined
#print axioms off_range_value_undetermined
#print axioms gap_closes_iff_algebraic
#print axioms value_determined_iff_algebraic
#print axioms extension_is_free_data

end GLMS37W24
