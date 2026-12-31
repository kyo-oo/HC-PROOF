import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Maps.Basic

/-! Finite actual homogeneous generators of projective point/finite-bank
closures. These are polynomial equations, not postulated cohomology.
The embedding theorem applies to the actual underlying closed embedding. -/
namespace GSTNativeProjectiveBankGenerators
open Set SetLike Topology
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K : Type*} [Finite σ] [Field K]
abbrev grade := MvPolynomial.homogeneousSubmodule σ K

theorem finite_homogeneous_generators (I : Ideal (MvPolynomial σ K))
    (hI : I.IsHomogeneous (grade (σ:=σ) (K:=K))) :
    ∃ s : Finset (MvPolynomial σ K),
      Ideal.span (s : Set (MvPolynomial σ K)) = I ∧
      ∀ f ∈ s, ∃ d : ℕ, f.IsHomogeneous d := by
  classical
  obtain ⟨S,hS⟩ := (Ideal.IsHomogeneous.iff_exists _ I).mp hI
  obtain ⟨t,ht⟩ := I.fg_of_isNoetherianRing
  have ht' : (t : Set (MvPolynomial σ K)) ⊆
      Ideal.span ((fun a : homogeneousSubmonoid (grade (σ:=σ) (K:=K)) => (a : MvPolynomial σ K)) '' S) := by
    rw [← hS,← ht]
    exact Ideal.subset_span
  obtain ⟨s,hs,hsub⟩ := Submodule.subset_span_finite_of_subset_span
    (R := MvPolynomial σ K) ht'
  refine ⟨s,le_antisymm ?_ ?_,?_⟩
  · rw [hS]
    exact Ideal.span_mono hs
  · rw [← ht]
    exact Ideal.span_le.mpr hsub
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := hs hf
    exact a.property

theorem projective_bank_generators
    (t : Set (ProjectiveSpectrum (grade (σ:=σ) (K:=K)))) :
    ∃ s : Finset (MvPolynomial σ K),
      Ideal.span (s : Set (MvPolynomial σ K)) =
        (ProjectiveSpectrum.vanishingIdeal t).toIdeal ∧
      (∀ f ∈ s, ∃ d : ℕ, f.IsHomogeneous d) ∧
      ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K)) = closure t := by
  obtain ⟨s,hs,h⟩ := finite_homogeneous_generators
    (ProjectiveSpectrum.vanishingIdeal t).toIdeal
    (ProjectiveSpectrum.vanishingIdeal t).isHomogeneous
  refine ⟨s,hs,h,?_⟩
  rw [← ProjectiveSpectrum.zeroLocus_span,hs]
  exact ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure _ t

theorem projective_point_generators
    (x : ProjectiveSpectrum (grade (σ:=σ) (K:=K))) :
    ∃ s : Finset (MvPolynomial σ K),
      Ideal.span (s : Set (MvPolynomial σ K)) = x.asHomogeneousIdeal.toIdeal ∧
      (∀ f ∈ s, ∃ d : ℕ, f.IsHomogeneous d) ∧
      ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K)) = closure ({x} : Set _) := by
  obtain ⟨s,hs,h,ht⟩ := projective_bank_generators ({x} : Set _)
  exact ⟨s,by simpa only [ProjectiveSpectrum.vanishingIdeal_singleton] using hs,h,ht⟩

theorem projective_bank_off_support
    (t : Set (ProjectiveSpectrum (grade (σ:=σ) (K:=K)))) :
    ∃ s : Finset (MvPolynomial σ K),
      (∀ f ∈ s, ∃ d : ℕ, f.IsHomogeneous d) ∧
      (∀ x ∈ closure t, ∀ f ∈ s, f ∈ x.asHomogeneousIdeal) ∧
      ∀ x ∉ closure t, ∃ f ∈ s, f ∉ x.asHomogeneousIdeal := by
  classical
  obtain ⟨s,_,h,ht⟩ := projective_bank_generators t
  refine ⟨s,h,?_,?_⟩
  · intro x hx
    rw [← ht] at hx
    exact (ProjectiveSpectrum.mem_zeroLocus _ _ _).1 hx
  · intro x hx
    rw [← ht] at hx
    by_contra hn
    apply hx
    apply (ProjectiveSpectrum.mem_zeroLocus _ _ _).2
    intro f hf
    by_contra hnf
    exact hn ⟨f,hf,hnf⟩

/-- Use an actual underlying projective embedding of the original space.
The finite equations cut its bank closure even after pulling back, with
a genuine nonvanishing generator at every point outside the bank. -/
theorem embedded_bank_generators {X : Type*} [TopologicalSpace X]
    (e : X → ProjectiveSpectrum (grade (σ:=σ) (K:=K))) (he : IsEmbedding e)
    (t : Set X) :
    ∃ s : Finset (MvPolynomial σ K),
      (∀ f ∈ s, ∃ d : ℕ, f.IsHomogeneous d) ∧
      e ⁻¹' ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K)) = closure t ∧
      (∀ x ∈ closure t, ∀ f ∈ s, f ∈ (e x).asHomogeneousIdeal) ∧
      ∀ x ∉ closure t, ∃ f ∈ s, f ∉ (e x).asHomogeneousIdeal := by
  classical
  obtain ⟨s,_,h,ht⟩ := projective_bank_generators (e '' t)
  have hc : e ⁻¹' ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K)) = closure t := by
    rw [ht]
    exact (he.closure_eq_preimage_closure_image t).symm
  refine ⟨s,h,hc,?_,?_⟩
  · intro x hx
    have hm : e x ∈ ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K)) := by
      change x ∈ e ⁻¹' ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K))
      rwa [hc]
    exact (ProjectiveSpectrum.mem_zeroLocus _ _ _).1 hm
  · intro x hx
    have hn : e x ∉ ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K)) := by
      change x ∉ e ⁻¹' ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K))
      rwa [hc]
    by_contra h
    apply hn
    apply (ProjectiveSpectrum.mem_zeroLocus _ _ _).2
    intro f hf
    by_contra hnf
    exact h ⟨f,hf,hnf⟩

open CategoryTheory AlgebraicGeometry

/-- A genuine morphism of schemes, with no assumed equation bank:
finite homogeneous equations of its original-X bank follow from closed
immersion and the actual homogeneous prime ideal data. -/
theorem actual_scheme_bank_generators (X : Scheme)
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (t : Set X) :
    ∃ s : Finset (MvPolynomial σ K),
      (∀ f ∈ s, ∃ d : ℕ, f.IsHomogeneous d) ∧
      (fun x : X => e x) ⁻¹' ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K)) = closure t ∧
      (∀ x ∈ closure t, ∀ f ∈ s, f ∈ (e x).asHomogeneousIdeal) ∧
      ∀ x ∉ closure t, ∃ f ∈ s, f ∉ (e x).asHomogeneousIdeal := by
  exact embedded_bank_generators (fun x : X => e x) e.isClosedEmbedding.isEmbedding t

theorem finite_bank_closure {X : Type*} [TopologicalSpace X] (bank : Finset X) :
    closure (bank : Set X) = ⋃ w ∈ bank, closure ({w} : Set X) := by
  nth_rw 1 [← Set.biUnion_of_singleton (bank : Set X)]
  exact bank.closure_biUnion (fun w => ({w} : Set X))

/-- The exact union of all original-X closures, not just their generic
points, has one finite homogeneous generator bank. -/
theorem actual_scheme_finite_bank_generators (X : Scheme)
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (bank : Finset X) :
    ∃ s : Finset (MvPolynomial σ K),
      (∀ f ∈ s, ∃ d : ℕ, f.IsHomogeneous d) ∧
      (fun x : X => e x) ⁻¹' ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K)) =
        (⋃ w ∈ bank, closure ({w} : Set X)) ∧
      (∀ x ∈ (⋃ w ∈ bank, closure ({w} : Set X)), ∀ f ∈ s, f ∈ (e x).asHomogeneousIdeal) ∧
      ∀ x ∉ (⋃ w ∈ bank, closure ({w} : Set X)), ∃ f ∈ s, f ∉ (e x).asHomogeneousIdeal := by
  simpa only [finite_bank_closure bank] using
    actual_scheme_bank_generators X e (bank : Set X)

end GSTNativeProjectiveBankGenerators

#print axioms GSTNativeProjectiveBankGenerators.finite_homogeneous_generators
#print axioms GSTNativeProjectiveBankGenerators.projective_point_generators
#print axioms GSTNativeProjectiveBankGenerators.actual_scheme_finite_bank_generators
