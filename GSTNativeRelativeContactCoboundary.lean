import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! An elementary local relative connecting cocycle. The source normalized
boundary evaluation must come from an honest oriented punctured normal
chart. This coboundary does not assert global ambient class exactness. -/
namespace GSTNativeRelativeContactCoboundary

theorem contact_coboundary {A B C D E : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]
    (i₁ : A →ₗ[ℚ] C) (i₂ : B →ₗ[ℚ] D) (dA : B →ₗ[ℚ] A)
    (dU : D →ₗ[ℚ] C) (dnext : E →ₗ[ℚ] D) (hi : Function.Injective i₁)
    (hcomm : dU.comp i₂ = i₁.comp dA) (hdd : dU.comp dnext = 0)
    (ψ : A →ₗ[ℚ] ℚ) (hψ : ψ.comp dA = 0)
    (z : A) (w : D) (hw : dU w = i₁ z) (hz : ψ z = 1) :
    ∃ φ : D →ₗ[ℚ] ℚ, φ.comp dnext = 0 ∧ φ.comp i₂ = 0 ∧ φ w = 1 := by
  let e := LinearEquiv.ofInjective i₁ hi
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (ψ.comp e.symm.toLinearMap)
  have he (a : A) : f (i₁ a) = ψ a := by
    have hh := LinearMap.congr_fun hf (e a)
    simpa [e] using hh
  refine ⟨f.comp dU, ?_, ?_, ?_⟩
  · ext x; change f (dU (dnext x)) = 0
    rw [show dU (dnext x) = 0 from LinearMap.congr_fun hdd x, map_zero]
  · ext x; change f (dU (i₂ x)) = 0
    rw [show dU (i₂ x) = i₁ (dA x) from LinearMap.congr_fun hcomm x, he]
    exact LinearMap.congr_fun hψ x
  · change f (dU w) = 1
    rw [hw,he,hz]

#print axioms contact_coboundary
end GSTNativeRelativeContactCoboundary
