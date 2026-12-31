import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

/-! The genuine finite chart parameter incidence at an actual normal-coordinate
hit has derivative (A,B), with A supplied by the parameter-submersive local
GST perturbation. The following gives the exact critical parameter criterion
and the smaller-stratum dimension gap, with no Hodge or genericity assumption.
The analytic measure-zero proof is separate. -/
namespace GSTNativeTransverseParameterIncidence

variable {R P D N : Type*} [Field R]
    [AddCommGroup P] [Module R P]
    [AddCommGroup D] [Module R D]
    [AddCommGroup N] [Module R N]

def incidence (A : P →ₗ[R] N) (B : D →ₗ[R] N) : Submodule R (P × D) :=
  LinearMap.ker (A.coprod B)

def parameterProjection (A : P →ₗ[R] N) (B : D →ₗ[R] N) :
    incidence A B →ₗ[R] P :=
  (LinearMap.fst R P D).comp (incidence A B).subtype

theorem mem_incidence (A : P →ₗ[R] N) (B : D →ₗ[R] N)
    (q : P × D) : q ∈ incidence A B ↔ A q.1 + B q.2 = 0 := by
  rfl

theorem incidenceDerivative_surjective (A : P →ₗ[R] N) (B : D →ₗ[R] N)
    (hA : Function.Surjective A) : Function.Surjective (A.coprod B) := by
  intro n
  obtain ⟨a, ha⟩ := hA n
  exact ⟨(a,0), by simp [LinearMap.coprod_apply, ha]⟩

/-- On any actual parameter incidence chart, failure of the detector normal
derivative to be surjective is exactly failure of the parameter projection
derivative. This is the elementary critical-value correspondence. -/
theorem projection_surjective_iff_normal (A : P →ₗ[R] N)
    (B : D →ₗ[R] N) (hA : Function.Surjective A) :
    Function.Surjective (parameterProjection A B) ↔ Function.Surjective B := by
  constructor
  · intro h n
    obtain ⟨a, ha⟩ := hA (-n)
    obtain ⟨q, hq⟩ := h a
    change q.val.1 = a at hq
    have he := (mem_incidence A B q.val).mp q.property
    rw [hq, ha] at he
    exact ⟨q.val.2, calc
      B q.val.2 = n + (-n + B q.val.2) := by rw [← add_assoc, add_neg_cancel, zero_add]
      _ = n := by rw [he, add_zero]⟩
  · intro h a
    obtain ⟨d, hd⟩ := h (-(A a))
    exact ⟨⟨(a,d), (mem_incidence A B _).mpr (by simp [hd])⟩, rfl⟩

theorem incidence_finrank_add_normal (A : P →ₗ[R] N) (B : D →ₗ[R] N)
    [FiniteDimensional R P] [FiniteDimensional R D] [FiniteDimensional R N]
    (hA : Function.Surjective A) :
    Module.finrank R (incidence A B) + Module.finrank R N =
      Module.finrank R P + Module.finrank R D := by
  have h := (A.coprod B).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (incidenceDerivative_surjective A B hA),
      finrank_top, Module.finrank_prod] at h
  change Module.finrank R (LinearMap.ker (A.coprod B)) + Module.finrank R N = _
  exact (add_comm _ _).trans h

/-- A genuine boundary face, or a higher-codimension singular stratum,
has strictly lower incidence dimension than the parameter bank. -/
theorem incidence_dimension_lt_parameter (A : P →ₗ[R] N)
    (B : D →ₗ[R] N) [FiniteDimensional R P] [FiniteDimensional R D]
    [FiniteDimensional R N] (hA : Function.Surjective A)
    (hgap : Module.finrank R D < Module.finrank R N) :
    Module.finrank R (incidence A B) < Module.finrank R P := by
  have h := incidence_finrank_add_normal A B hA
  omega

/-- Equal-dimensional regular contacts reduce to exactly the equal-dimensional
critical-value null problem; this is not a disguised lower-dimension claim. -/
theorem incidence_dimension_eq_parameter (A : P →ₗ[R] N)
    (B : D →ₗ[R] N) [FiniteDimensional R P] [FiniteDimensional R D]
    [FiniteDimensional R N] (hA : Function.Surjective A)
    (hgrade : Module.finrank R D = Module.finrank R N) :
    Module.finrank R (incidence A B) = Module.finrank R P := by
  have h := incidence_finrank_add_normal A B hA
  omega

#print axioms incidenceDerivative_surjective
#print axioms projection_surjective_iff_normal
#print axioms incidence_finrank_add_normal
#print axioms incidence_dimension_lt_parameter
#print axioms incidence_dimension_eq_parameter

end GSTNativeTransverseParameterIncidence
