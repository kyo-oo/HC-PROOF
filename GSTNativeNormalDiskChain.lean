import GSTNativeDetectorCyclePairing
import Mathlib.Tactic
noncomputable section
namespace GSTNativeNormalDiskChain
open GSTNativeDetectorCyclePairing
variable {S T C D B : Type*}
 [AddCommGroup S] [Module ℚ S] [AddCommGroup T] [Module ℚ T]
 [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
 [AddCommGroup B] [Module ℚ B]
/-- The native normal-sphere functional extends and differentiates to
an actual supported normal-disk cocycle; no arbitrary desired class read. -/
theorem disk_cocycle (i : S →ₗ[ℚ] C) (j : T →ₗ[ℚ] D)
    (d : D →ₗ[ℚ] C) (b : B →ₗ[ℚ] D) (e : T →ₗ[ℚ] S)
    (hi : Function.Injective i) (hdb : d.comp b = 0) (hdj : d.comp j = i.comp e)
    (χ : S →ₗ[ℚ] ℚ) (hχ : χ.comp e = 0)
    (s : S) (δ : D) (hδ : d δ = i s) (hs : χ s = 1) :
    ∃ ψ : D →ₗ[ℚ] ℚ, ψ.comp b=0 ∧ ψ.comp j=0 ∧ ψ δ=1 ∧
      ∀ (c : D) (u : S), d c=i u → ψ c=χ u := by
  obtain ⟨ell,hell⟩ := factor_through_boundary i χ (fun x hx => by
    have hx0 : x=0 := hi (hx.trans (map_zero i).symm)
    rw [hx0,map_zero])
  refine ⟨ell.comp d,?_,?_,?_,?_⟩
  · ext w
    change ell (d (b w))=0
    rw [show d (b w)=0 from LinearMap.congr_fun hdb w,map_zero]
  · ext v
    change ell (d (j v))=0
    rw [show d (j v)=i (e v) from LinearMap.congr_fun hdj v]
    exact (LinearMap.congr_fun hell (e v)).trans (LinearMap.congr_fun hχ v)
  · change ell (d δ)=1
    rw [hδ]
    exact (LinearMap.congr_fun hell s).trans hs
  · intro c u hu
    change ell (d c)=χ u
    rw [hu]
    exact LinearMap.congr_fun hell u

/-- The relative chain reduction on the actual sphere and tube. The
measured rank-one sphere homology and vanishing tube homology are the
only topological receipts; the coefficient is independently read by χ. -/
theorem disk_relative_reduction (i : S →ₗ[ℚ] C) (j : T →ₗ[ℚ] D)
    (d : D →ₗ[ℚ] C) (b : B →ₗ[ℚ] D) (e : T →ₗ[ℚ] S)
    (hdj : d.comp j=i.comp e) (χ : S →ₗ[ℚ] ℚ) (s u : S) (δ c : D)
    (hδ : d δ=i s) (hc : d c=i u)
    (v : T) (hv : e v=u-(χ u) • s)
    (hfill : ∀ z : D,d z=0 → ∃ w : B,b w=z) :
    ∃ w : B,c=(χ u) • δ+j v+b w := by
  have hzero : d (c-(χ u) • δ-j v)=0 := by
    rw [map_sub,map_sub,map_smul,hc,hδ,show d (j v)=i (e v) from LinearMap.congr_fun hdj v,hv,map_sub,map_smul,sub_self]
  obtain ⟨w,hw⟩ := hfill _ hzero
  exact ⟨w,by rw [hw]; abel⟩
#print axioms disk_cocycle
#print axioms disk_relative_reduction
end GSTNativeNormalDiskChain
