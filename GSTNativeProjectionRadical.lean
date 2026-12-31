import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.MvPolynomial.Homogeneous
noncomputable section
namespace GSTNativeProjectionRadical
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K ι : Type*} [Field K]

/-- Actual basepoint-freeness on the closed embedded original space
forces each irrelevant coordinate power into the combined ideal of
the original embedded geometry and the projection equations. -/
theorem bpf_powers
 (E : Set (ProjectiveSpectrum (homogeneousSubmodule σ K))) (hE : IsClosed E)
 (F : ι→MvPolynomial σ K) (d : ℕ) (hF : ∀ i,(F i).IsHomogeneous d)
 (hbf : ∀ z∈E, ∃ i,F i ∉ z.asHomogeneousIdeal) :
 ∃ e : σ→ℕ, ∀ j,(X j : MvPolynomial σ K)^e j ∈
   (ProjectiveSpectrum.vanishingIdeal E).toIdeal ⊔ Ideal.span (Set.range F) := by
  classical
  let gr := homogeneousSubmodule σ K
  let I := ProjectiveSpectrum.vanishingIdeal E
  let J := I.toIdeal ⊔ Ideal.span (Set.range F)
  have hJ : J.IsHomogeneous gr := I.isHomogeneous.sup
     (Ideal.homogeneous_span gr _ (by rintro _ ⟨i,rfl⟩; exact ⟨d,hF i⟩))
  have hrad : (HomogeneousIdeal.irrelevant gr).toIdeal ≤ J.radical := by
    rw [hJ.radical_eq]
    apply le_sInf
    intro P hP
    by_contra hh
    let z : ProjectiveSpectrum gr := ⟨⟨P,hP.1⟩,hP.2.2,hh⟩
    have hIle : I.toIdeal ≤ P := (le_sup_left : I.toIdeal ≤ J).trans hP.2.1
    have hz : z∈E := by
      rw [← hE.closure_eq, ← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure gr E]
      exact (ProjectiveSpectrum.mem_zeroLocus _ _ _).2 hIle
    obtain ⟨i,hi⟩ := hbf z hz
    have hle : Ideal.span (Set.range F) ≤ J := le_sup_right
    exact hi (hP.2.1 (hle (Ideal.subset_span ⟨i,rfl⟩)))
  have hx (j : σ) : (X j : MvPolynomial σ K)∈J.radical := hrad
    (HomogeneousIdeal.mem_irrelevant_of_mem gr (show 0<1 by decide) (isHomogeneous_X K j))
  choose e he using (fun j => Ideal.mem_radical_iff.mp (hx j))
  exact ⟨e,he⟩
#print axioms bpf_powers
end GSTNativeProjectionRadical
