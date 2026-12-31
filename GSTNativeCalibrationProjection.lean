import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Field.Rat

/-! # Detector-blind projection audit
For a fixed nonzero Hodge direction and detector, a rank-one projection
preserves every previously calibrated silent read and the whole Hodge
subspace membership, yet makes ALL cycle reads silent. This is an audit
of unconstrained formal class records, not a counterexample to honest
geometric Hodge theory or to genuine analytification.
-/
noncomputable section
namespace GSTNativeCalibrationProjection
variable {A H : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup H] [Module ℚ H]

def projection (q : H →ₗ[ℚ] ℚ) (α : H) : H →ₗ[ℚ] H :=
  LinearMap.id - q.smulRight ((q α)⁻¹ • α)

@[simp]
theorem projection_apply (q : H →ₗ[ℚ] ℚ) (α x : H) :
    projection q α x = x - q x • ((q α)⁻¹ • α) := rfl

theorem projection_silent (q : H →ₗ[ℚ] ℚ) (α x : H)
    (hα : q α ≠ 0) : q (projection q α x) = 0 := by
  rw [projection_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel₀ hα, mul_one, sub_self]

theorem projection_fixes (q : H →ₗ[ℚ] ℚ) (α x : H)
    (hx : q x = 0) : projection q α x = x := by
  rw [projection_apply, hx, zero_smul, sub_zero]

theorem projection_preserves_subspace (q : H →ₗ[ℚ] ℚ) (U : Submodule ℚ H)
    (α x : H) (ha : α ∈ U) (hx : x ∈ U) : projection q α x ∈ U := by
  exact U.sub_mem hx (U.smul_mem _ (U.smul_mem _ ha))

/-- A known calibrated native submodule survives exactly, including
every already proved nonzero cycle class in that submodule. -/
theorem calibrated_submodule_preserved (cl : A →ₗ[ℚ] H) (B : Submodule ℚ A)
    (q : H →ₗ[ℚ] ℚ) (α : H) (hB : ∀ z ∈ B, q (cl z) = 0) :
    ∀ z ∈ B, ((projection q α).comp cl) z = cl z := by
  intro z hz
  exact projection_fixes q α (cl z) (hB z hz)

/-- Any finite or infinite collection of q-silent calibration values,
combined with purity for all classes, is insufficient to identify a
q-visible source unless independently measured class rules rule out
the modified map. -/
theorem silent_calibration_countermodel
    (cl : A →ₗ[ℚ] H) (B : Submodule ℚ A) (U : Submodule ℚ H)
    (q : H →ₗ[ℚ] ℚ) (α : H) (ha : α ∈ U) (hα : q α ≠ 0)
    (hB : ∀ z ∈ B, q (cl z) = 0) (hpure : ∀ z : A, cl z ∈ U) :
    ∃ cl' : A →ₗ[ℚ] H,
      (∀ z ∈ B, cl' z = cl z) ∧
      (∀ z : A, cl' z ∈ U) ∧ (∀ z : A, q (cl' z) = 0) := by
  refine ⟨(projection q α).comp cl, calibrated_submodule_preserved cl B q α hB,
    ?_, ?_⟩
  · intro z
    exact projection_preserves_subspace q U α (cl z) ha (hpure z)
  · intro z
    exact projection_silent q α (cl z) hα

#print axioms projection_silent
#print axioms calibrated_submodule_preserved
#print axioms silent_calibration_countermodel
end GSTNativeCalibrationProjection
