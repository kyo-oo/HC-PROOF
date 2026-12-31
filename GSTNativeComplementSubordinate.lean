import GSTNativeActualSupportedInclusion
import GSTNativeSmallOrientationGlue
noncomputable section
namespace GSTNativeComplementSubordinate
open CategoryTheory CategoryTheory.Limits AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open GSTNativeActualSupportedInclusion GSTNativeRelativeDetectorDecomposition GSTNativeSingularDetectorChain

/-- Every generator of the true complement singular-chain map is actually
subordinate to the complement, at the original simplex level. -/
theorem included_simplex_subordinate (X : TopCat) (S : Set X) (n : ℕ)
    (τ : singularSimplices (TopCat.of S) n) :
    IsSubordinate S (pushSimplex (sInclusion S) n τ) := by
  simp [IsSubordinate,singularSimplexAsContinuousMap,pushSimplex_continuousMap]
  exact Set.range_subset_iff.mpr (fun x => by simp [sInclusion])

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem complement_subordinate (X : TopCat) (W : Set X) (n : ℕ)
    (c : Ch (TopCat.of ↥Wᶜ) n) :
    complementChain X W n c ∈ subChainSubmodule ℚ X Wᶜ n := by
  let Q := subChainSubmodule ℚ X Wᶜ n
  let f : Ch (TopCat.of ↥Wᶜ) n ⟶ ModuleCat.of ℚ ((Ch X n) ⧸ Q) :=
    complementChain X W n ≫ ModuleCat.ofHom Q.mkQ
  have hf : f=0 := by
    apply Sigma.hom_ext
    intro τ
    have he : (Sigma.ι (fun (_ : singularSimplices (TopCat.of ↥Wᶜ) n) => ModuleCat.of ℚ ℚ) τ ≫ f).hom (1:ℚ)=0 := by
      change Q.mkQ (complementChain X W n (chainGenerator ℚ (TopCat.of ↥Wᶜ) n τ))=0
      apply (Submodule.Quotient.mk_eq_zero Q).mpr
      change (singularChainMap ℚ (sInclusion Wᶜ) n).hom (chainGenerator ℚ (TopCat.of ↥Wᶜ) n τ) ∈ Q
      rw [singularChainMap_generator]
      exact chainGenerator_mem_subChainSubmodule (included_simplex_subordinate X Wᶜ n τ)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (Sigma.ι (fun (_ : singularSimplices (TopCat.of ↥Wᶜ) n) => ModuleCat.of ℚ ℚ) τ ≫ f).hom r = 0
    have hr : r = r • (1:ℚ) := by simp
    conv_lhs => rw [hr,map_smul,he,smul_zero]
  apply (Submodule.Quotient.mk_eq_zero Q).mp
  exact congrArg (fun g : Ch (TopCat.of ↥Wᶜ) n ⟶ ModuleCat.of ℚ ((Ch X n) ⧸ Q) => g.hom c) hf

#print axioms included_simplex_subordinate
#print axioms complement_subordinate
end GSTNativeComplementSubordinate
