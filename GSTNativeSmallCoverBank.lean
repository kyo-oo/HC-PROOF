import GSTNativeTopologicalCechIntersection
import GSTNativeCoordinateSupport
import GSTNativeCommonSubdivisionBank
open CategoryTheory Simplicial Limits AlgebraicTopology SSet SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open GSTNativeTopologicalContained GSTNativeCechTrueIntersection
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift GSTNativeChainCoordinates
noncomputable section
namespace GSTNativeSmallCoverBank
variable (X:TopCat.{0}) {L:Type} (V:L→Set X)
def cover (hV:∀ i,IsOpen (V i)) (hcover:∀ x:X,∃ i,x∈V i) : OpenCoverData X where
  sets:=Set.range V
  isOpen_mem:=by rintro S ⟨i,rfl⟩; exact hV i
  covers:=by intro x; obtain ⟨i,hi⟩:=hcover x; exact ⟨V i,⟨i,rfl⟩,hi⟩

def restrictCover (D:Set X) (hV:∀ i,IsOpen (V i)) (hcover:∀ x:X,∃ i,x∈V i) : OpenCoverData (TopCat.of ↥Dᶜ) :=
  cover (TopCat.of ↥Dᶜ) (fun i=>Subtype.val ⁻¹' V i)
    (fun i=>(hV i).preimage continuous_subtype_val) (fun x=>hcover x.val)

abbrev A := tupleIntersection (fun i=>inside X (V i)) []
abbrev Acomp (D:Set X):=A X V ⊓ inside X Dᶜ

set_option backward.isDefEq.respectTransparency false in
theorem small_lift (hV:∀ i,IsOpen (V i)) (hcover:∀ x:X,∃ i,x∈V i) (n:ℕ)
    (c:singularChainGroup ℚ X n) (hc:c∈smallChainSubmodule ℚ X (cover X V hV hcover) n) :
    ∃ b:GSTNativeChainCoordinates.C (A X V).toFunctor n,
      ((rationalChains.map (A X V).ι).f n).hom b=c := by
  apply bank_lifts
  have hsub : smallChainSubmodule ℚ X (cover X V hV hcover) n ≤ bankSpan (A X V) n := by
    unfold smallChainSubmodule
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨U,⟨i,rfl⟩,hs⟩:=hσ
    change gen (TopCat.toSSet.obj X) n σ ∈ bankSpan (A X V) n
    apply Submodule.subset_span
    refine ⟨σ,⟨⟨i,fun w=>hs (Set.mem_range_self w)⟩,by simp⟩,rfl⟩
  exact hsub hc

set_option backward.isDefEq.respectTransparency false in
theorem complement_small_lift (D:Set X) (hV:∀ i,IsOpen (V i)) (hcover:∀ x:X,∃ i,x∈V i) (n:ℕ)
    (c:singularChainGroup ℚ (TopCat.of ↥Dᶜ) n)
    (hc:c∈smallChainSubmodule ℚ (TopCat.of ↥Dᶜ) (restrictCover X V D hV hcover) n) :
    ∃ b:GSTNativeChainCoordinates.C (Acomp X V D).toFunctor n,
      ((rationalChains.map (Acomp X V D).ι).f n).hom b=
        (singularChainMap ℚ (TopCat.ofHom ⟨(Subtype.val : ↥Dᶜ→X),continuous_subtype_val⟩) n).hom c := by
  let f:TopCat.of ↥Dᶜ⟶X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  change ∃ b:GSTNativeChainCoordinates.C (Acomp X V D).toFunctor n,
      ((rationalChains.map (Acomp X V D).ι).f n).hom b=(singularChainMap ℚ f n).hom c
  apply bank_lifts
  have hh : smallChainSubmodule ℚ (TopCat.of ↥Dᶜ) (restrictCover X V D hV hcover) n ≤
    (bankSpan (Acomp X V D) n).comap (singularChainMap ℚ f n).hom := by
    unfold smallChainSubmodule
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,hσ,rfl⟩
    obtain ⟨U,⟨i,rfl⟩,hs⟩:=hσ
    change (singularChainMap ℚ f n).hom (chainGenerator ℚ (TopCat.of ↥Dᶜ) n σ)∈bankSpan (Acomp X V D) n
    rw [singularChainMap_generator]
    apply Submodule.subset_span
    refine ⟨pushSimplex f n σ,⟨⟨⟨i,?_⟩,by simp⟩,?_⟩,rfl⟩
    · intro w
      change (singularSimplexAsContinuousMap X n (pushSimplex f n σ)) w∈V i
      rw [pushSimplex_continuousMap]
      exact hs (Set.mem_range_self w)
    · intro w
      change (singularSimplexAsContinuousMap X n (pushSimplex f n σ)) w∈Dᶜ
      rw [pushSimplex_continuousMap]
      exact ((singularSimplexAsContinuousMap (TopCat.of ↥Dᶜ) n σ) w).property
  exact hh hc

#print axioms small_lift
#print axioms complement_small_lift
end GSTNativeSmallCoverBank
