import GSTNativeIteratedSubdivisionNaturality
import HamSandwich.SphereOddDegree.AlgebraicTopology.IteratedSubdivisionSmallChains
import GSTNativeSafeBallCoverBridge
open CategoryTheory AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
namespace GSTNativeCommonSubdivisionBank
variable {X Y:TopCat.{0}}

theorem common_small (𝒰:OpenCoverData X) (𝒱:OpenCoverData Y) (n m:ℕ)
    (c:singularChainGroup ℚ X n) (a:singularChainGroup ℚ Y m) :
    ∃ N, barycentricSubdivisionIterLinearMap ℚ X N n c ∈ smallChainSubmodule ℚ X 𝒰 n ∧
      barycentricSubdivisionIterLinearMap ℚ Y N m a ∈ smallChainSubmodule ℚ Y 𝒱 m := by
  obtain ⟨Nc,hc⟩:=exists_iteratedSubdivision_chain_mem_smallChains 𝒰 ℚ n c
  obtain ⟨Na,ha⟩:=exists_iteratedSubdivision_chain_mem_smallChains 𝒱 ℚ m a
  exact ⟨max Nc Na,sdIter_mem_smallChainSubmodule_mono ℚ _ (le_max_left _ _) hc,
    sdIter_mem_smallChainSubmodule_mono ℚ _ (le_max_right _ _) ha⟩

theorem finite_small_bank (𝒰:OpenCoverData X) (n:ℕ) (c:singularChainGroup ℚ X n)
    (hc:c∈smallChainSubmodule ℚ X 𝒰 n) :
    ∃ T:Finset (singularChainGroup ℚ X n),
      (∀ z∈T,∃ σ:singularSimplices X n, IsSmallSimplex 𝒰 σ ∧ chainGenerator ℚ X n σ=z) ∧
      c∈Submodule.span ℚ (T:Set _) := by
  classical
  unfold smallChainSubmodule at hc
  obtain ⟨T,hT,hcT⟩:=Submodule.mem_span_finite_of_mem_span hc
  exact ⟨T,fun z hz=>hT hz,hcT⟩

#print axioms common_small
#print axioms finite_small_bank
end GSTNativeCommonSubdivisionBank
