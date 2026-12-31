import Mathlib.Tactic
import Mathlib.LinearAlgebra.Quotient.Basic
namespace GSTNativeSharedReadKernel
variable {V W K : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
/-- Exact probe applicability: an actual detector descends to the genuine
probe quotient iff it annihilates actual probe-null classes. -/
theorem factor_through_kernel (P : V →ₗ[K] W) (q : V →ₗ[K] K)
    (h : LinearMap.ker P ≤ LinearMap.ker q) :
    ∃ r : V ⧸ LinearMap.ker P →ₗ[K] K, ∀ v, r ((LinearMap.ker P).mkQ v)=q v := by
  classical
  exact ⟨(LinearMap.ker P).liftQ q h, fun v => rfl⟩
theorem factor_kernel_necessary (P : V →ₗ[K] W) (q : V →ₗ[K] K)
    (r : V ⧸ LinearMap.ker P →ₗ[K] K)
    (h : ∀ v, r ((LinearMap.ker P).mkQ v)=q v) :
    LinearMap.ker P ≤ LinearMap.ker q := by
  intro v hv
  rw [LinearMap.mem_ker, ← h]
  have hv' : (LinearMap.ker P).mkQ v=0 := by
    change Submodule.Quotient.mk v = (0 : V ⧸ LinearMap.ker P)
    rw [Submodule.Quotient.mk_eq_zero]
    exact hv
  rw [hv',map_zero]
end GSTNativeSharedReadKernel
