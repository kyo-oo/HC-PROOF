import GSTNativeLocalSupportedCocycle
import HamSandwich.SphereOddDegree.AlgebraicTopology.SmallChainsHomologyInjectivity
import HamSandwich.SphereOddDegree.AlgebraicTopology.CoordinateProjection
noncomputable section
namespace GSTNativeSmallSupportedCocycle
open CategoryTheory AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open Classical

/-- Genuine full supported extension of a closed small-chain cochain.
The owner's actual small boundary witness supplies the entire
boundary-annihilation comparison; no relative homology LES required. -/
theorem actual_extend_small_cocycle (X : TopCat) (𝒰 : OpenCoverData X) (n : ℕ)
    (φ : smallChainSubmodule ℚ X 𝒰 n →ₗ[ℚ] ℚ)
    (hφ : ∀ b : singularChainGroup ℚ X (n+1), ∀ hb : b ∈ smallChainSubmodule ℚ X 𝒰 (n+1),
      ∀ hd : (singularBoundary ℚ X n).hom b ∈ smallChainSubmodule ℚ X 𝒰 n,
        φ ⟨(singularBoundary ℚ X n).hom b,hd⟩=0) :
    ∃ ψ : singularChainGroup ℚ X n →ₗ[ℚ] ℚ,
      ψ.comp (smallChainSubmodule ℚ X 𝒰 n).subtype = φ ∧
      ∀ b : singularChainGroup ℚ X (n+1), ψ ((singularBoundary ℚ X n).hom b)=0 := by
  let S := smallChainSubmodule ℚ X 𝒰 n
  let B := LinearMap.range (singularBoundary ℚ X n).hom
  have h : ∀ c : S, (c:singularChainGroup ℚ X n) ∈ B → φ c=0 := by
    intro c hc
    obtain ⟨b,hb⟩ := hc
    have hd : (singularBoundary ℚ X n).hom b ∈ S := by rw [hb]; exact c.property
    obtain ⟨b',hb',he⟩ := exists_small_boundary_witness 𝒰 ℚ n b hd
    have hd' : (singularBoundary ℚ X n).hom b' ∈ S := by rw [he]; exact hd
    have hval := hφ b' hb' hd'
    have hEq : (⟨(singularBoundary ℚ X n).hom b',hd'⟩ : S) = c :=
      Subtype.ext (he.trans hb)
    rwa [hEq] at hval
  obtain ⟨ψ,hψ,hB⟩ := GSTNativeLocalSupportedCocycle.extend_small_cocycle S B φ h
  exact ⟨ψ,hψ,fun b => hB _ (LinearMap.mem_range_self _ b)⟩

#print axioms actual_extend_small_cocycle
end GSTNativeSmallSupportedCocycle
