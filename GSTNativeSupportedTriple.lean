import GSTNativeDetectorCyclePairing
namespace GSTNativeSupportedTriple
variable {B C D : Type*} [AddCommGroup B] [Module ℚ B]
 [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]

/-- Exactness glues through a nested actual relative pair at the chain
level. This is the algebraic induction step for the finite stratum tower. -/
theorem relative_exact_trans (b : B →ₗ[ℚ] C) (d : C →ₗ[ℚ] D)
 (U₀ V₀ : Submodule ℚ D) (U₁ V₁ : Submodule ℚ C)
 (V₂ : Submodule ℚ B) (hUV : U₀ ≤ V₀) (hdb : d.comp b = 0)
 (hA : ∀ x, d x ∈ V₀ → ∃ y, x-b y ∈ V₁)
 (hB : ∀ x ∈ V₁, d x ∈ U₀ → ∃ y ∈ V₂, x-b y ∈ U₁) :
 ∀ x, d x ∈ U₀ → ∃ y, x-b y ∈ U₁ := by
  intro x hx
  obtain ⟨y,hy⟩ := hA x (hUV hx)
  have hdy : d (b y) = 0 := LinearMap.congr_fun hdb y
  have hz : d (x-b y) ∈ U₀ := by rw [map_sub,hdy,sub_zero]; exact hx
  obtain ⟨z,_,hz'⟩ := hB (x-b y) hy hz
  refine ⟨y+z,?_⟩
  rw [map_add, ← sub_sub]
  exact hz'
#print axioms relative_exact_trans
end GSTNativeSupportedTriple
