import GSTNativeProjectionGlue
import GSTNativeFiniteProjectionLicense

/-! Genuine degree-N original-X finite projective projection arising
from a basepoint-free homogeneous family. The morphism is glued on the
actual ambient union of its denominator charts, then restricted to
the original closed scheme. No change of variety and no assumed source. -/
noncomputable section
namespace GSTNativeActualFiniteProjection
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeLinearAxisChart GSTNativeProjectiveScalar
open GSTNativeScaledHomogeneousMap GSTNativeProjectionGlue GSTNativeFiniteProjectionLicense
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ τ K : Type u} [Field K] {X : Scheme.{u}}
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
variable (N : ℕ) (F : τ → MvPolynomial σ K)
variable (hF : ∀ i,(F i).IsHomogeneous N)
variable (hbf : ∀ x : X,∃ i, F i ∉ (e x).asHomogeneousIdeal)

abbrev sourceGrade := grade (σ:=σ) (K:=K)
abbrev targetGrade := grade (σ:=τ) (K:=K)

theorem substitution_X (i : τ) : substitution F (MvPolynomial.X i) = F i := by
  simp [substitution]

include hbf in
theorem range_lift : Set.range e ⊆ Set.range
    (O (ℬ:=sourceGrade (σ:=σ) (K:=K)) (substitution F) (MvPolynomial.X (σ:=τ))).ι := by
  rw [Scheme.Opens.range_ι]
  rintro y ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := hbf x
  apply (le_iSup (fun i => V (ℬ:=sourceGrade (σ:=σ) (K:=K)) (substitution F) (MvPolynomial.X i)) i)
  change e x ∈ Proj.basicOpen _ (substitution F (MvPolynomial.X i))
  rw [show substitution F (MvPolynomial.X i) = F i by simp [substitution]]
  exact (Proj.mem_basicOpen _ _ _).mpr hi

def projection : X ⟶ Proj (targetGrade (τ:=τ) (K:=K)) :=
  projectionOnX (𝒜:=targetGrade (τ:=τ) (K:=K)) (ℬ:=sourceGrade (σ:=σ) (K:=K)) N
    (substitution F) (fun h => substitution_scaled N F hF h)
    (MvPolynomial.X (σ:=τ)) (fun _=>1) (fun i=>isHomogeneous_X K i)
    (fun _=>zero_lt_one) e (range_lift e F hbf)

set_option backward.isDefEq.respectTransparency false in
theorem projection_preimage (hN:0<N) (i:τ) :
    (projection e N F hF hbf) ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) =
      e ⁻¹ᵁ Proj.basicOpen _ (F i) := by
  have h := projectionOnX_preimage (𝒜:=targetGrade (τ:=τ) (K:=K))
    (ℬ:=sourceGrade (σ:=σ) (K:=K)) N (substitution F)
    (fun h => substitution_scaled N F hF h) (MvPolynomial.X (σ:=τ)) (fun _=>1)
    (fun i=>isHomogeneous_X K i) (fun _=>zero_lt_one) e (range_lift e F hbf)
    (MvPolynomial.X i) (isHomogeneous_X K i) zero_lt_one hN
  change (projection e N F hF hbf) ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) =
    e ⁻¹ᵁ Proj.basicOpen (sourceGrade (σ:=σ) (K:=K)) (substitution F (MvPolynomial.X i)) at h
  rw [substitution_X F i] at h
  exact h

theorem zeroMap_scalar :
    (zeroMap (𝒜:=targetGrade (τ:=τ) (K:=K)) (ℬ:=sourceGrade (σ:=σ) (K:=K))
      N (substitution F) (fun h => substitution_scaled N F hF h)).comp
      (algebraMap K (targetGrade (τ:=τ) (K:=K) 0)) =
      algebraMap K (sourceGrade (σ:=σ) (K:=K) 0) := by
  apply RingHom.ext
  intro c
  apply Subtype.ext
  change substitution F (MvPolynomial.C c) = MvPolynomial.C c
  simp [substitution]

set_option backward.isDefEq.respectTransparency false in
theorem projection_base (hN:0<N) :
    projection e N F hF hbf ≫ projectiveBase =
      e ≫ projectiveBase := by
  have hb := projectionOnX_base (𝒜:=targetGrade (τ:=τ) (K:=K))
    (ℬ:=sourceGrade (σ:=σ) (K:=K)) N (substitution F)
    (fun h => substitution_scaled N F hF h) (MvPolynomial.X (σ:=τ)) (fun _=>1)
    (fun i=>isHomogeneous_X K i) (fun _=>zero_lt_one) e (range_lift e F hbf) hN
  change projection e N F hF hbf ≫ Proj.toSpecZero _ = _ at hb
  unfold projectiveBase
  rw [← Category.assoc,hb]
  simp only [Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rw [zeroMap_scalar N F hF]

theorem projection_finite [Finite σ] [Finite τ] [Infinite K] (hN:0<N) :
    IsFinite (projection e N F hF hbf) :=
  finite_of_actual_projection e _ F N hN hF (projection_base e N F hF hbf hN)
    (projection_preimage e N F hF hbf hN)

theorem projection_inverse_plane {ι : Type*} (hN:0<N) (j:ι→τ) :
    (fun x : X => projection e N F hF hbf x) ⁻¹'
      ProjectiveSpectrum.zeroLocus (targetGrade (τ:=τ) (K:=K)) (Set.range (fun i => MvPolynomial.X (j i))) =
    (fun x : X => e x) ⁻¹'
      ProjectiveSpectrum.zeroLocus (sourceGrade (σ:=σ) (K:=K)) (Set.range (fun i => F (j i))) := by
  classical
  ext x
  change (Set.range (fun i => MvPolynomial.X (R:=K) (j i)) ⊆ (projection e N F hF hbf x).asHomogeneousIdeal) ↔
    (Set.range (fun i => F (j i)) ⊆ (e x).asHomogeneousIdeal)
  rw [Set.range_subset_iff,Set.range_subset_iff]
  apply forall_congr'
  intro i
  change MvPolynomial.X (R:=K) (j i) ∈ (projection e N F hF hbf x).asHomogeneousIdeal ↔
    F (j i) ∈ (e x).asHomogeneousIdeal
  have he := congrArg (fun U : X.Opens => x ∈ U) (projection_preimage e N F hF hbf hN (j i))
  change ((projection e N F hF hbf x ∈ Proj.basicOpen _ (MvPolynomial.X (j i))) =
    (e x ∈ Proj.basicOpen _ (F (j i)))) at he
  rw [Proj.mem_basicOpen,Proj.mem_basicOpen] at he
  simpa only [not_not] using (not_congr (Iff.of_eq he))

/- Direct adapter for the actual GST equation bank: empty global common
cut gives a finite morphism with precisely the original selected cut as
inverse coordinate plane. -/
include hF in
theorem finite_from_empty_bank [Finite σ] [Finite τ] [Infinite K] (hN:0<N)
    (hEmpty : (fun x : X => e x) ⁻¹' ProjectiveSpectrum.zeroLocus
      (sourceGrade (σ:=σ) (K:=K)) (Set.range F) = ∅) :
    ∃ f : X ⟶ Proj (targetGrade (τ:=τ) (K:=K)), IsFinite f ∧
      ∀ {ι : Type u} (j : ι → τ), (fun x : X => f x) ⁻¹'
        ProjectiveSpectrum.zeroLocus (targetGrade (τ:=τ) (K:=K))
          (Set.range (fun i => MvPolynomial.X (R:=K) (j i))) =
        (fun x : X => e x) ⁻¹' ProjectiveSpectrum.zeroLocus
          (sourceGrade (σ:=σ) (K:=K)) (Set.range (fun i => F (j i))) := by
  classical
  have hbf' : ∀ x : X, ∃ i, F i ∉ (e x).asHomogeneousIdeal := by
    intro x
    by_contra! h
    have hx : x ∈ (fun x : X => e x) ⁻¹' ProjectiveSpectrum.zeroLocus
        (sourceGrade (σ:=σ) (K:=K)) (Set.range F) := by
      change Set.range F ⊆ (e x).asHomogeneousIdeal
      rw [Set.range_subset_iff]
      exact h
    rw [hEmpty] at hx
    exact hx
  refine ⟨projection e N F hF hbf',projection_finite e N F hF hbf' hN,?_⟩
  intro ι j
  exact projection_inverse_plane e N F hF hbf' hN j

#print axioms finite_from_empty_bank
#print axioms projection_preimage
#print axioms projection_base
#print axioms projection_finite
#print axioms projection_inverse_plane
end GSTNativeActualFiniteProjection
