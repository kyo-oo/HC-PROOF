import GSTNativeComplementSubordinate
noncomputable section
namespace GSTNativeGlobalOrientationCocycle
open CategoryTheory AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open GSTNativeSingularDetectorChain GSTNativeRelativeDetectorDecomposition
open GSTNativeActualSupportedInclusion GSTNativeComplementSubordinate GSTNativeSmallOrientationGlue
open scoped BigOperators
variable {X : TopCat.{0}} {n : ℕ}
/- When geometric descent has supplied strictly compatible independent
local orientation reads, glue them to an authentic absolute singular
cocycle that annihilates every actual complement chain. -/
set_option backward.isDefEq.respectTransparency false in
theorem actual_global_orientation (𝒰 : OpenCoverData X) (W : Set X) (hW : Wᶜ ∈ 𝒰.sets)
    (v : Set X → singularSimplices X n → ℚ)
    (hagree : ∀ U∈𝒰.sets,∀ V∈𝒰.sets,∀ σ,IsSubordinate U σ→IsSubordinate V σ→v U σ=v V σ)
    (hclosed : ∀ U∈𝒰.sets,∀ σ : singularSimplices X (n+1),IsSubordinate U σ→
      (∑ i : Fin (n+2),(-1:ℚ)^i.val * v U (AlexanderWhitney.faceSimplex X n i σ))=0)
    (hzero : ∀ σ,IsSubordinate Wᶜ σ→v Wᶜ σ=0) :
    ∃ φ : cocycles X n,
      (∀ U∈𝒰.sets,∀ σ,IsSubordinate U σ→φ.val.hom (chainGenerator ℚ X n σ)=v U σ) ∧
      ∀ c : Ch (TopCat.of ↥Wᶜ) n,φ.val.hom (complementChain X W n c)=0 := by
  obtain ⟨ψ,hψ,hread,hcomp⟩ := actual_glue 𝒰 W hW v hagree hclosed hzero
  let φ := wrapCochain X n ψ
  have hc : φ ∈ cocycles X n := by
    change ModuleCat.Hom.hom ((dualShortComplex X n).g) φ=0
    change (singularCochainsOf X).d n ((ComplexShape.up ℕ).next n) φ=0
    rw [CochainComplex.next ℕ n]
    apply ModuleCat.hom_injective
    ext z
    change ModuleCat.Hom.hom ((singularCochainsOf X).d n (n+1) φ) z=0
    exact (dual_eval X n (n+1) φ z).trans (hψ z)
  refine ⟨⟨φ,hc⟩,hread,?_⟩
  intro c
  exact hcomp _ (complement_subordinate X W n c)
#print axioms actual_global_orientation
end GSTNativeGlobalOrientationCocycle
