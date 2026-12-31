import GSTNativeDetectorCyclePairing
import HamSandwich.SphereOddDegree.AlgebraicTopology.CoordinateProjection
noncomputable section
namespace GSTNativeLocalSupportedCocycle
open CategoryTheory AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open Classical

/-- A small cocycle annihilating every ambient boundary in its domain
extends exactly to an ambient closed cocycle, not a guessed class. -/
theorem extend_small_cocycle {C : Type} [AddCommGroup C] [Module ℚ C]
    (S B : Submodule ℚ C) (φ : S →ₗ[ℚ] ℚ)
    (h : ∀ c : S, (c:C) ∈ B → φ c=0) :
    ∃ ψ : C →ₗ[ℚ] ℚ, ψ.comp S.subtype = φ ∧ ∀ c ∈ B, ψ c=0 := by
  let f : S →ₗ[ℚ] (C ⧸ B) := B.mkQ.comp S.subtype
  have hf : ∀ c ∈ LinearMap.ker f, φ c=0 := by
    intro c hc
    apply h c
    have he := LinearMap.mem_ker.mp hc
    change B.mkQ (c:C)=0 at he
    exact (Submodule.Quotient.mk_eq_zero B).mp he
  obtain ⟨g,hg⟩ := GSTNativeDetectorCyclePairing.factor_through_boundary f φ hf
  refine ⟨g.comp B.mkQ, ?_, ?_⟩
  · exact hg
  · intro c hc
    change g (B.mkQ c)=0
    rw [show B.mkQ c=0 from (Submodule.Quotient.mk_eq_zero B).mpr hc,map_zero]

/-- If the chosen actual tube meets any other cover member only off
the support, routing by its real subordinate simplex basis preserves
closedness on that cover member. -/
theorem kept_relative_boundary {X : TopCat.{0}} {n : ℕ}
    (U V T : Set X) (ψ : singularChainGroup ℚ X n →ₗ[ℚ] ℚ)
    (hclosed : ∀ c ∈ subChainSubmodule ℚ X U (n+1), ψ ((singularBoundary ℚ X n).hom c)=0)
    (hzero : ∀ c ∈ subChainSubmodule ℚ X (U ∩ V) n, ψ c=0)
    (hT : T=U ∨ U∩T ⊆ V) (c : singularChainGroup ℚ X (n+1))
    (hc : c∈subChainSubmodule ℚ X T (n+1)) :
    ψ ((keepHom ℚ X (IsSubordinate U)).hom ((singularBoundary ℚ X n).hom c))=0 := by
  classical
  have hd : (singularBoundary ℚ X n).hom c ∈ subChainSubmodule ℚ X T n :=
    singularBoundary_maps_subChainSubmodule n c hc
  rcases hT with rfl | hTV
  · rw [keepHom_eq_self_of_mem hd]
    exact hclosed c hc
  · apply hzero
    apply subChainSubmodule_mono (S := U ∩ T) (T := U ∩ V) (fun _ hx => ⟨hx.1,hTV hx⟩) n
    exact keepHom_mem_subChainSubmodule hd

#print axioms extend_small_cocycle
#print axioms kept_relative_boundary
end GSTNativeLocalSupportedCocycle
