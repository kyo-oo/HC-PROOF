import GSTNativeSmallSupportedCocycle
noncomputable section
namespace GSTNativeSmallOrientationGlue
open CategoryTheory CategoryTheory.Limits AlgebraicTopology SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open scoped BigOperators

variable {X : TopCat.{0}} {n : ℕ}
noncomputable def readHom (r : singularSimplices X n → ℚ) : singularChainGroup ℚ X n →ₗ[ℚ] ℚ :=
  (Sigma.desc (fun σ : singularSimplices X n => ModuleCat.ofHom
    ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (r σ)))).hom

theorem readHom_generator (r : singularSimplices X n → ℚ) (σ : singularSimplices X n) :
    readHom r (chainGenerator ℚ X n σ)=r σ := by
  unfold readHom chainGenerator
  have hh : Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of ℚ ℚ) σ ≫
      Sigma.desc (fun τ : singularSimplices X n => ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (r τ))) =
      ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (r σ)) := Sigma.ι_desc _ _
  have hv := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1:ℚ)) hh
  exact hv.trans (by simp)

noncomputable def chosenRead (𝒰 : OpenCoverData X) (v : Set X → singularSimplices X n → ℚ)
    (σ : singularSimplices X n) : ℚ := by
  classical
  exact if h : IsSmallSimplex 𝒰 σ then v (Classical.choose h) σ else 0

theorem chosenRead_eq (𝒰 : OpenCoverData X) (v : Set X → singularSimplices X n → ℚ)
    (hagree : ∀ U∈𝒰.sets,∀ V∈𝒰.sets,∀ σ,IsSubordinate U σ→IsSubordinate V σ→v U σ=v V σ)
    (U:Set X) (hU:U∈𝒰.sets) (σ:singularSimplices X n) (hσ:IsSubordinate U σ) :
    chosenRead 𝒰 v σ=v U σ := by
  classical
  have hs : IsSmallSimplex 𝒰 σ := ⟨U,hU,hσ⟩
  unfold chosenRead
  rw [dif_pos hs]
  exact hagree _ (Classical.choose_spec hs).1 U hU σ (Classical.choose_spec hs).2 hσ

/-- Glue strict local orientation reads by actual subordinate singular
simplex bases. The owner small-boundary witness extends this read to
all chains, preserving every complement chain when Wᶜ is a cover member.
Strict agreement is a geometric input: cohomology agreement alone
requires the Čech correction proved at paper level in the checkpoint. -/
theorem actual_glue (𝒰 : OpenCoverData X) (W : Set X) (hW : Wᶜ ∈ 𝒰.sets)
    (v : Set X → singularSimplices X n → ℚ)
    (hagree : ∀ U∈𝒰.sets,∀ V∈𝒰.sets,∀ σ,IsSubordinate U σ→IsSubordinate V σ→v U σ=v V σ)
    (hclosed : ∀ U∈𝒰.sets,∀ σ : singularSimplices X (n+1),IsSubordinate U σ→
      (∑ i : Fin (n+2), (-1:ℚ)^i.val * v U (AlexanderWhitney.faceSimplex X n i σ))=0)
    (hzero : ∀ σ,IsSubordinate Wᶜ σ→v Wᶜ σ=0) :
    ∃ ψ : singularChainGroup ℚ X n →ₗ[ℚ] ℚ,
      (∀ b : singularChainGroup ℚ X (n+1), ψ ((singularBoundary ℚ X n).hom b)=0) ∧
      (∀ U∈𝒰.sets,∀ σ,IsSubordinate U σ→ψ (chainGenerator ℚ X n σ)=v U σ) ∧
      (∀ c∈subChainSubmodule ℚ X Wᶜ n,ψ c=0) := by
  classical
  let R := readHom (chosenRead 𝒰 v)
  have hread : ∀ U∈𝒰.sets,∀ σ,IsSubordinate U σ→R (chainGenerator ℚ X n σ)=v U σ := by
    intro U hU σ hσ
    exact (readHom_generator _ _).trans (chosenRead_eq 𝒰 v hagree U hU σ hσ)
  have hbzero : ∀ b∈smallChainSubmodule ℚ X 𝒰 (n+1),R ((singularBoundary ℚ X n).hom b)=0 := by
    intro b hb
    refine smallChainSubmodule_induction (p:=fun c => R ((singularBoundary ℚ X n).hom c)=0) ?_ ?_ ?_ ?_ hb
    · intro σ hσ
      obtain ⟨U,hU,hσU⟩ := hσ
      rw [singularBoundary_chainGenerator_formula,map_sum]
      calc
        _ = ∑ i : Fin (n+2), (-1:ℚ)^i.val * v U (AlexanderWhitney.faceSimplex X n i σ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [map_smul,hread U hU _ (IsSubordinate.face hσU i)]
          rfl
        _ = 0 := hclosed U hU σ hσU
    · simp
    · intro x y hx hy; rw [map_add,map_add,hx,hy,add_zero]
    · intro a x hx; rw [map_smul,map_smul,hx,smul_zero]
  let S := smallChainSubmodule ℚ X 𝒰 n
  let φ := R.comp S.subtype
  obtain ⟨ψ,hψ,hψclosed⟩ := GSTNativeSmallSupportedCocycle.actual_extend_small_cocycle X 𝒰 n φ
    (fun b hb hd => hbzero b hb)
  have hψread : ∀ U∈𝒰.sets,∀ σ,IsSubordinate U σ→ψ (chainGenerator ℚ X n σ)=v U σ := by
    intro U hU σ hσ
    have hm : chainGenerator ℚ X n σ∈S := chainGenerator_mem_smallChainSubmodule ⟨U,hU,hσ⟩
    exact (LinearMap.congr_fun hψ (⟨_,hm⟩:S)).trans (hread U hU σ hσ)
  refine ⟨ψ,hψclosed,hψread,?_⟩
  intro c hc
  exact subChainSubmodule_induction (p:=fun a => ψ a=0)
    (fun σ hσ => (hψread _ hW σ hσ).trans (hzero σ hσ)) (map_zero ψ)
    (fun x y hx hy => by rw [map_add,hx,hy,add_zero])
    (fun a x hx=>by rw [map_smul,hx,smul_zero]) hc
#print axioms readHom_generator
#print axioms chosenRead_eq
#print axioms actual_glue
end GSTNativeSmallOrientationGlue
