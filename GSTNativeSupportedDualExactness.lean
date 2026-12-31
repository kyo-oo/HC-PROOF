import GSTNativeDetectorCyclePairing
import Mathlib.Tactic
noncomputable section
namespace GSTNativeSupportedDualExactness
variable {B C D : Type*} [AddCommGroup B] [Module ℚ B]
 [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]

/-- Exactness of the actual relative chain complex gives a supported
primitive, not merely an ambient primitive. -/
theorem supported_coboundary (b : B →ₗ[ℚ] C) (d : C →ₗ[ℚ] D)
 (U : Submodule ℚ C) (V : Submodule ℚ D) (φ : C →ₗ[ℚ] ℚ)
 (hU : ∀ x ∈ U, φ x = 0) (hφ : φ.comp b = 0)
 (hex : ∀ x, d x ∈ V → ∃ y, x-b y ∈ U) :
 ∃ ψ : D →ₗ[ℚ] ℚ, (∀ x ∈ V, ψ x = 0) ∧ ψ.comp d = φ := by
  let g := V.mkQ.comp d
  have hz : ∀ x ∈ LinearMap.ker g, φ x = 0 := by
    intro x hx
    have hdx : d x ∈ V := by
      have he : g x = 0 := LinearMap.mem_ker.mp hx
      change V.mkQ (d x) = 0 at he
      exact (Submodule.Quotient.mk_eq_zero V).mp he
    obtain ⟨y,hy⟩ := hex x hdx
    have h1 := hU (x-b y) hy
    have h2 : φ (b y)=0 := LinearMap.congr_fun hφ y
    rw [map_sub,h2,sub_zero] at h1
    exact h1
  obtain ⟨ψ,hψ⟩ := GSTNativeDetectorCyclePairing.factor_through_boundary g φ hz
  refine ⟨ψ.comp V.mkQ,?_,?_⟩
  · intro x hx
    change ψ (V.mkQ x)=0
    rw [show V.mkQ x=0 from (Submodule.Quotient.mk_eq_zero V).mpr hx,map_zero]
  · ext x
    exact LinearMap.congr_fun hψ x
variable {A : Type*} [AddCommGroup A] [Module ℚ A]

/-- From actual relative exactness in the next degree, a cocycle on the
complement of the discarded locus extends with its original support. -/
theorem extend_supported_cocycle
 (b : C →ₗ[ℚ] B) (d : B →ₗ[ℚ] A)
 (V : Submodule ℚ B) (U W : Submodule ℚ A)
 (hWU : W ≤ U) (hVU : ∀ y ∈ V, d y ∈ U)
 (hdb : d.comp b = 0) (φU : U →ₗ[ℚ] ℚ)
 (hW : ∀ x (hx : x ∈ W), φU ⟨x,hWU hx⟩ = 0)
 (hclosed : ∀ y (hy : y ∈ V), φU ⟨d y,hVU y hy⟩ = 0)
 (hex : ∀ x, d x ∈ U → ∃ y, x-b y ∈ V) :
 ∃ φ : A →ₗ[ℚ] ℚ, φ.comp d = 0 ∧
   (∀ x ∈ W, φ x = 0) ∧ φ.comp U.subtype = φU := by
  obtain ⟨F,hF⟩ := LinearMap.exists_extend φU
  have hηV : ∀ y ∈ V, (F.comp d) y = 0 := by
    intro y hy
    change F (d y) = 0
    have hr := LinearMap.congr_fun hF (⟨d y,hVU y hy⟩ : U)
    exact hr.trans (hclosed y hy)
  have hηclosed : (F.comp d).comp b = 0 := by
    ext y
    change F (d (b y)) = 0
    rw [show d (b y)=0 from LinearMap.congr_fun hdb y,map_zero]
  obtain ⟨ψ,hψU,hψd⟩ := supported_coboundary b d V U (F.comp d) hηV hηclosed hex
  refine ⟨F-ψ,?_,?_,?_⟩
  · ext y
    change F (d y)-ψ (d y)=0
    exact sub_eq_zero.mpr ((LinearMap.congr_fun hψd y).symm)
  · intro x hx
    change F x-ψ x=0
    have hh := LinearMap.congr_fun hF (⟨x,hWU hx⟩ : U)
    change F x = φU ⟨x,hWU hx⟩ at hh
    rw [hh,hW x hx,hψU x (hWU hx),sub_zero]
  · ext x
    change F x-ψ x=φU x
    have hh := LinearMap.congr_fun hF x
    change F x=φU x at hh
    rw [hh,hψU x x.property,sub_zero]

/-- Relative exactness in the current degree makes supported extensions
unique as classes, including when restrictions differ by a coboundary. -/
theorem supported_extension_unique
 (b : B →ₗ[ℚ] C) (d : C →ₗ[ℚ] D)
 (U : Submodule ℚ C) (V W : Submodule ℚ D)
 (hWV : W ≤ V) (hUV : ∀ x ∈ U, d x ∈ V)
 (hdb : d.comp b = 0) (φ₁ φ₂ : C →ₗ[ℚ] ℚ)
 (hc₁ : φ₁.comp b = 0) (hc₂ : φ₂.comp b = 0)
 (ψV : V →ₗ[ℚ] ℚ)
 (hW : ∀ x (hx : x ∈ W), ψV ⟨x,hWV hx⟩ = 0)
 (hres : ∀ x (hx : x ∈ U), φ₁ x-φ₂ x = ψV ⟨d x,hUV x hx⟩)
 (hex : ∀ x, d x ∈ V → ∃ y, x-b y ∈ U) :
 ∃ ψ : D →ₗ[ℚ] ℚ, (∀ x ∈ W, ψ x = 0) ∧ ψ.comp d = φ₁-φ₂ := by
  obtain ⟨F,hF⟩ := LinearMap.exists_extend ψV
  let η := φ₁-φ₂-F.comp d
  have hηU : ∀ x ∈ U, η x = 0 := by
    intro x hx
    change φ₁ x-φ₂ x-F (d x)=0
    have he := LinearMap.congr_fun hF (⟨d x,hUV x hx⟩ : V)
    change F (d x) = ψV ⟨d x,hUV x hx⟩ at he
    rw [hres x hx,he,sub_self]
  have hηc : η.comp b = 0 := by
    ext y
    change φ₁ (b y)-φ₂ (b y)-F (d (b y))=0
    rw [show φ₁ (b y)=0 from LinearMap.congr_fun hc₁ y,
        show φ₂ (b y)=0 from LinearMap.congr_fun hc₂ y,
        show d (b y)=0 from LinearMap.congr_fun hdb y,map_zero,sub_zero,sub_zero]
  obtain ⟨ψ,hψV,hψd⟩ := supported_coboundary b d U V η hηU hηc hex
  refine ⟨F+ψ,?_,?_⟩
  · intro x hx
    change F x+ψ x=0
    have hh := LinearMap.congr_fun hF (⟨x,hWV hx⟩ : V)
    change F x = ψV ⟨x,hWV hx⟩ at hh
    rw [hh,hW x hx,hψV x (hWV hx),zero_add]
  · ext x
    change F (d x)+ψ (d x)=φ₁ x-φ₂ x
    have he := LinearMap.congr_fun hψd x
    change ψ (d x)=φ₁ x-φ₂ x-F (d x) at he
    rw [he]
    abel
#print axioms extend_supported_cocycle
#print axioms supported_extension_unique
#print axioms supported_coboundary
end GSTNativeSupportedDualExactness
