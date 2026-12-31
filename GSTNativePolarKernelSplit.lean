import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A nondegenerate independently calibrated rational polarization
restricted to the actual kernel yields an actual rational complement.
This is finite linear algebra only, and does not supply polarization. -/
noncomputable section
namespace GSTNativePolarKernelSplit
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem polar_kernel_split (K : Submodule ℚ V)
    [FiniteDimensional ℚ K]
    (form : V →ₗ[ℚ] Module.Dual ℚ K)
    (hnd : Function.Injective (form.comp K.subtype)) :
    K ⊔ LinearMap.ker form = ⊤ := by
  have hdim : Module.finrank ℚ K = Module.finrank ℚ (Module.Dual ℚ K) :=
    (Subspace.dual_finrank_eq).symm
  have hsurj : Function.Surjective (form.comp K.subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hnd
  apply top_unique
  intro x _
  obtain ⟨k,hk⟩ := hsurj (form x)
  change form (k : V) = form x at hk
  refine Submodule.mem_sup.mpr ⟨k, k.property,x-(k:V),?_,?_⟩
  · change form (x-(k:V))=0
    rw [map_sub,hk,sub_self]
  · rw [add_comm,sub_add_cancel]

theorem polar_kernel_disjoint (K : Submodule ℚ V)
    (form : V →ₗ[ℚ] Module.Dual ℚ K)
    (hnd : Function.Injective (form.comp K.subtype)) :
    Disjoint K (LinearMap.ker form) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have h0 : (form.comp K.subtype) (⟨x,hx⟩:K)= (form.comp K.subtype) 0 := by
    change form x=form 0
    rw [map_zero]
    exact hy
  exact congrArg Subtype.val (hnd h0)

#print axioms polar_kernel_split
#print axioms polar_kernel_disjoint
end GSTNativePolarKernelSplit
