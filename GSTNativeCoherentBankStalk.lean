import GSTNativeCoherentBankPulse
import GSTNativeForcedCellSupport
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Length

/-! Actual reduced bank ideal on an affine chart. At a selected prime of
common finite height, all other factors vanish from the localized ideal. -/
noncomputable section
open AlgebraicGeometry TopologicalSpace
open scoped BigOperators
namespace GSTNativeCoherentIdealBankStalk
attribute [local instance] Classical.decEq
open GSTNativeCoherentIdealPulse GSTNativeForcedCellSupport
variable {R : Type*} [CommRing R]

theorem affine_bank_stalk_unit (s : Finset (PrimeSpectrum R)) (P : PrimeSpectrum R)
    (hP : P ∈ s) (hf : ∀ a ∈ s, a.asIdeal.FiniteHeight)
    (hh : ∀ a ∈ s, P.asIdeal.height ≤ a.asIdeal.height) :
    Ideal.map (algebraMap R (Localization.AtPrime P.asIdeal))
      (PrimeSpectrum.vanishingIdeal (s : Set (PrimeSpectrum R))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) := by
  classical
  let J : Ideal R := PrimeSpectrum.vanishingIdeal (s : Set (PrimeSpectrum R))
  have hlow : (∏ a ∈ s, a.asIdeal) ≤ J := by
    intro x hx
    apply (PrimeSpectrum.mem_vanishingIdeal _ _).mpr
    intro a ha
    exact (Finset.inf_le (f := fun a : PrimeSpectrum R => a.asIdeal) ha)
      (Ideal.prod_le_inf hx)
  have hhigh : J ≤ P.asIdeal := by
    intro x hx
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hx P hP
  have he := same_height_selected_actual_stalk s (fun a => a.asIdeal) (fun a => a.asIdeal) P hP
    (fun a _ => a.isPrime) hf (fun a _ => a.isPrime.radical) hh
    (fun a _ hne heq => hne (PrimeSpectrum.ext heq))
  change Ideal.map (algebraMap R (Localization.AtPrime P.asIdeal)) J = _
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal]
  apply le_antisymm
  · exact Ideal.map_mono hhigh
  · rw [← he]
    exact Ideal.map_mono hlow

set_option backward.isDefEq.respectTransparency false in
theorem chart_bank_ideal (X : Scheme) (U : X.affineOpens)
    (s : Finset (PrimeSpectrum Γ(X,U))) :
    (finiteBankPulse X (s.image U.2.fromSpec)).ideal U =
      PrimeSpectrum.vanishingIdeal (s : Set (PrimeSpectrum Γ(X,U))) := by
  classical
  rw [finiteBankPulse, Scheme.IdealSheafData.vanishingIdeal_ideal]
  change PrimeSpectrum.vanishingIdeal
    (U.2.fromSpec ⁻¹' (⋃ x ∈ s.image U.2.fromSpec, closure ({x} : Set X))) = _
  have he : (⋃ x ∈ s.image U.2.fromSpec, closure ({x} : Set X)) =
      closure (U.2.fromSpec '' (s : Set (PrimeSpectrum Γ(X,U)))) := by
    apply le_antisymm
    · intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨x,hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hx,hy⟩
      have hs : ({x} : Set X) ⊆ U.2.fromSpec '' (s : Set (PrimeSpectrum Γ(X,U))) := by
        rw [Set.singleton_subset_iff]
        simpa only [← Finset.coe_image, Finset.mem_coe] using hx
      exact closure_mono hs hy
    · apply closure_minimal
      · rintro y ⟨x,hx,rfl⟩
        exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
          ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,subset_closure (Set.mem_singleton _)⟩⟩
      · exact isClosed_biUnion_finset (fun _ _ => isClosed_closure)
  rw [he, U.2.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      U.2.fromSpec.continuous, Set.preimage_image_eq _ U.2.fromSpec.isOpenEmbedding.injective,
    PrimeSpectrum.vanishingIdeal_closure]

set_option backward.isDefEq.respectTransparency false in
theorem chart_bank_stalk_unit (X : Scheme) (U : X.affineOpens)
    (s : Finset (PrimeSpectrum Γ(X,U))) (P : PrimeSpectrum Γ(X,U))
    (hP : P ∈ s) (hf : ∀ a ∈ s, a.asIdeal.FiniteHeight)
    (hh : ∀ a ∈ s, P.asIdeal.height ≤ a.asIdeal.height) :
    Ideal.map (algebraMap _ (Localization.AtPrime P.asIdeal))
      ((finiteBankPulse X (s.image U.2.fromSpec)).ideal U) =
    IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) := by
  rw [chart_bank_ideal]
  exact affine_bank_stalk_unit s P hP hf hh

set_option backward.isDefEq.respectTransparency false in
theorem chart_bank_stalk_length_one (X : Scheme) (U : X.affineOpens)
    (s : Finset (PrimeSpectrum Γ(X,U))) (P : PrimeSpectrum Γ(X,U))
    (hP : P ∈ s) (hf : ∀ a ∈ s, a.asIdeal.FiniteHeight)
    (hh : ∀ a ∈ s, P.asIdeal.height ≤ a.asIdeal.height) :
    Module.length (Localization.AtPrime P.asIdeal)
      ((Localization.AtPrime P.asIdeal) ⧸
        Ideal.map (algebraMap _ (Localization.AtPrime P.asIdeal))
          ((finiteBankPulse X (s.image U.2.fromSpec)).ideal U)) = 1 := by
  rw [chart_bank_stalk_unit X U s P hP hf hh]
  apply Module.length_eq_one_iff.mpr
  exact isSimpleModule_iff_quot_maximal.mpr
    ⟨IsLocalRing.maximalIdeal _, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩

end GSTNativeCoherentIdealBankStalk
