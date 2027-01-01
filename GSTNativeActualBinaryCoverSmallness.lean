import GSTNativeActualComplementIntersection
import HamSandwich.SphereOddDegree.AlgebraicTopology.IteratedSubdivisionSmallChains

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GSTNativeActualBinaryCoverSmallness
open CategoryTheory AlgebraicTopology
open GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration
open GSTNativeActualCapNaturality GSTNativeActualComplementIntersection
open GSTNativeFixedActualSeamRead GSTNativeRelativeDetectorDecomposition
open SphereOddDegree SphereOddDegree.AffineBarycentricSubdivision

def binaryCover (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) : OpenCoverData X where
  sets := {U,V}
  isOpen_mem := by
    intro W hw
    rcases Set.mem_insert_iff.mp hw with rfl | h
    · exact hU
    · have he : W = V := Set.mem_singleton_iff.mp h
      rwa [he]
  covers := by
    intro x
    have hx : x ∈ U ∪ V := hcover.symm ▸ Set.mem_univ x
    rcases hx with hu | hv
    · exact ⟨U, by simp, hu⟩
    · exact ⟨V, by simp, hv⟩

theorem small_iff_carrier (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (n : ℕ) (s : Simplex X n) :
    IsSmallSimplex (binaryCover X U V hU hV hcover) s ↔
      s ∈ inCarrier X n U ∨ s ∈ inCarrier X n V := by
  have same (W : Set X) : Set.range (mvSimplexMap s) ⊆ W ↔ s ∈ inCarrier X n W := by
    constructor
    · intro h x
      exact h ⟨x.down,rfl⟩
    · intro h x hx
      obtain ⟨y,rfl⟩ := hx
      exact h (ULift.up y)
  constructor
  · rintro ⟨W,hW,hs⟩
    rcases Set.mem_insert_iff.mp hW with rfl | hh
    · exact Or.inl ((same W).mp hs)
    · have he : W = V := Set.mem_singleton_iff.mp hh
      subst W
      exact Or.inr ((same V).mp hs)
  · rintro (hs|hs)
    · exact ⟨U, by simp [binaryCover], (same U).mpr hs⟩
    · exact ⟨V, by simp [binaryCover], (same V).mpr hs⟩

theorem chainGenerator_actual (X : TopCat.{0}) (n : ℕ) (s : Simplex X n) :
    chainGenerator ℚ X n s = simplexChain X n s :=
  (simplexChain_ι X n s).symm

theorem carrier_generator_mem_range (X : TopCat.{0}) (n : ℕ) (W : Set X)
    (s : Simplex X n) (hs : s ∈ inCarrier X n Wᶜ) :
    simplexChain X n s ∈ LinearMap.range (complementChain X W n).hom := by
  rw [← range_pushS_incl] at hs
  obtain ⟨t,rfl⟩ := hs
  exact ⟨simplexChain (TopCat.of ↥Wᶜ) n t, push_simplexChain (incl X Wᶜ) n t⟩

theorem range_complement_le_small (X : TopCat.{0}) (n : ℕ) (W : Set X) (C : OpenCoverData X)
    (h : Wᶜ ∈ C.sets) :
    LinearMap.range (complementChain X W n).hom ≤ smallChainSubmodule ℚ X C n := by
  rintro z ⟨a,rfl⟩
  obtain ⟨v,hv⟩ := chain_expansion (TopCat.of ↥Wᶜ) n a
  rw [hv,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul]
  apply Submodule.smul_mem
  change push (incl X Wᶜ) n (simplexChain (TopCat.of ↥Wᶜ) n s) ∈ _
  rw [push_simplexChain,← chainGenerator_actual]
  apply chainGenerator_mem_smallChainSubmodule
  refine ⟨Wᶜ,h,?_⟩
  rintro x ⟨y,rfl⟩
  have hs' : pushS (incl X Wᶜ) n s ∈ inCarrier X n Wᶜ := by
    rw [← range_pushS_incl]
    exact ⟨s,rfl⟩
  exact hs' (ULift.up y)

theorem actual_binary_small_eq (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = Set.univ) (n : ℕ) :
    smallChainSubmodule ℚ X (binaryCover X U V hU hV hcover) n =
      LinearMap.range (complementChain X Uᶜ n).hom ⊔
      LinearMap.range (complementChain X Vᶜ n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨s,hs,rfl⟩
    rw [chainGenerator_actual]
    rcases (small_iff_carrier X U V hU hV hcover n s).mp hs with hu | hv
    · refine Submodule.mem_sup_left ?_
      apply carrier_generator_mem_range
      simpa only [compl_compl] using hu
    · refine Submodule.mem_sup_right ?_
      apply carrier_generator_mem_range
      simpa only [compl_compl] using hv
  · apply sup_le
    · apply range_complement_le_small
      simp [binaryCover]
    · apply range_complement_le_small
      simp [binaryCover]

theorem automatic_actual_binary_smallness (X : TopCat.{0}) (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ) (c : (singularChainsOf X).X n) :
    ∃ N : ℕ, barycentricSubdivisionIterLinearMap ℚ X N n c ∈
      LinearMap.range (complementChain X Uᶜ n).hom ⊔
      LinearMap.range (complementChain X Vᶜ n).hom := by
  rw [← actual_binary_small_eq X U V hU hV hcover n]
  exact exists_iteratedSubdivision_chain_mem_smallChains (binaryCover X U V hU hV hcover) ℚ n c

#print axioms actual_binary_small_eq
#print axioms automatic_actual_binary_smallness
end GSTNativeActualBinaryCoverSmallness
