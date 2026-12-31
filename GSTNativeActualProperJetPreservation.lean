import GSTNativeNormalizedGenerator
import GSTNativeGlobalProperCutAvoidance

/-! Genuine chart-local second-order preservation for a homogeneous
global bank ideal. This prevents proper-cut perturbations from destroying
the independently prepared generic normal rows. -/
noncomputable section
namespace GSTNativeActualProperJetPreservation
open CategoryTheory AlgebraicGeometry MvPolynomial IsLocalRing
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeNormalizedGenerator
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K] [Finite σ]
variable {X : Scheme.{u}}
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

theorem homogeneous_ideal_maps_to_local
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hU : IsAffineOpen (embeddedU X e a))
    (x : X) (hx : x ∈ embeddedU X e a)
    (J : HomogeneousIdeal (grade (σ:=σ) (K:=K)))
    (hJ : J.toIdeal ≤ (e x).asHomogeneousIdeal.toIdeal) :
    let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
    let ρ := (algebraMap (embeddedA X e a) (Localization.AtPrime P)).comp
        ((actualChartMap X e a ha).comp (chartEval a ha))
    J.toIdeal.map ρ ≤ maximalIdeal (Localization.AtPrime P) := by
  let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  let ρ := (algebraMap (embeddedA X e a) (Localization.AtPrime P)).comp
        ((actualChartMap X e a ha).comp (chartEval a ha))
  change J.toIdeal.map ρ ≤ maximalIdeal (Localization.AtPrime P)
  obtain ⟨s,hs,hhom⟩ := GSTNativeProjectiveBankGenerators.finite_homogeneous_generators J.toIdeal J.isHomogeneous
  rw [← hs,Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨d,hd⟩ := hhom g hg
  have hm : g ∈ (e x).asHomogeneousIdeal :=
    hJ (hs ▸ Ideal.subset_span hg)
  have he : ρ g = algebraMap (embeddedA X e a) (Localization.AtPrime P)
      (actualFrac X e a ha d g hd) := by
    simp only [ρ,RingHom.comp_apply,actualFrac,chartEval_homogeneous a ha d g hd]
  rw [he]
  exact actual_frac_local_mem_maximal X e a ha hU x hx d g hd hm

theorem homogeneous_perturb_preserves_normal
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hU : IsAffineOpen (embeddedU X e a))
    (x : X) (hx : x ∈ embeddedU X e a)
    (J : HomogeneousIdeal (grade (σ:=σ) (K:=K)))
    (hJ : J.toIdeal ≤ (e x).asHomogeneousIdeal.toIdeal)
    (N : ℕ) (F H : MvPolynomial σ K) (hF : F.IsHomogeneous N) (hH : H.IsHomogeneous N)
    (hpert : H-F ∈ J.toIdeal^2) :
    let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
    let L := algebraMap (embeddedA X e a) (Localization.AtPrime P)
    L (actualFrac X e a ha N H hH) - L (actualFrac X e a ha N F hF) ∈
      (maximalIdeal (Localization.AtPrime P))^2 := by
  let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  let L := algebraMap (embeddedA X e a) (Localization.AtPrime P)
  let ρ := L.comp ((actualChartMap X e a ha).comp (chartEval a ha))
  have hm : J.toIdeal.map ρ ≤ maximalIdeal (Localization.AtPrime P) :=
    homogeneous_ideal_maps_to_local e a ha hU x hx J hJ
  have hmap : ρ (H-F) ∈ (J.toIdeal.map ρ)^2 := by
    have he : (J.toIdeal.map ρ)^2 = (J.toIdeal^2).map ρ :=
      (map_pow (Ideal.mapHom ρ) J.toIdeal 2).symm
    rw [he]
    exact Ideal.mem_map_of_mem _ hpert
  have hle : (J.toIdeal.map ρ)^2 ≤ (maximalIdeal (Localization.AtPrime P))^2 := by
    rw [pow_two,pow_two]
    exact Ideal.mul_mono hm hm
  have hlocal : ρ (H-F) ∈ (maximalIdeal (Localization.AtPrime P))^2 := hle hmap
  rw [map_sub] at hlocal
  have eh : ρ H = L (actualFrac X e a ha N H hH) := by
    simp only [ρ,RingHom.comp_apply,actualFrac,chartEval_homogeneous a ha N H hH]
  have ef : ρ F = L (actualFrac X e a ha N F hF) := by
    simp only [ρ,RingHom.comp_apply,actualFrac,chartEval_homogeneous a ha N F hF]
  rw [eh,ef] at hlocal
  exact hlocal

#print axioms homogeneous_ideal_maps_to_local
#print axioms homogeneous_perturb_preserves_normal
end GSTNativeActualProperJetPreservation
