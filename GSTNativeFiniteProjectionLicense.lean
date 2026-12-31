import GSTNativeProjectiveScalar
import GSTNativeCommonLinearAxis
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Proper
noncomputable section
namespace GSTNativeFiniteProjectionLicense
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeProjectiveScalar
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {K σ τ : Type u} [Field K]

theorem projectiveBase_proper [Finite σ] :
    IsProper (projectiveBase (σ:=σ) (K:=K)) := by
  classical
  letI := Fintype.ofFinite σ
  letI : Algebra.FiniteType ↥(grade (σ:=σ) (K:=K) 0) (MvPolynomial σ K) := by
    constructor
    refine ⟨Finset.univ.image (MvPolynomial.X (σ:=σ) (R:=K)),?_⟩
    rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
    set S := Algebra.adjoin ↥(grade (σ:=σ) (K:=K) 0) (Set.range (MvPolynomial.X (σ:=σ) (R:=K)))
    refine top_unique fun p hp => ?_
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact S.algebraMap_mem ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C (σ:=σ) (R:=K) a⟩
    | add p q hp hq => exact S.add_mem hp hq
    | mul_X p i hp => exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
  have hsurj : Function.Surjective (algebraMap K (grade (σ:=σ) (K:=K) 0)) := by
    intro a
    refine ⟨MvPolynomial.coeff 0 (a : MvPolynomial σ K),?_⟩
    apply Subtype.ext
    change MvPolynomial.C (MvPolynomial.coeff 0 (a : MvPolynomial σ K)) = (a : MvPolynomial σ K)
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_zero_iff_isHomogeneous σ).mpr a.2)).symm
  letI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (grade (σ:=σ) (K:=K) 0)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _ hsurj)
  unfold projectiveBase
  infer_instance

/-- An actual homogeneous projection with the computed affine chart
preimages and scalar compatibility is finite, on the original X. -/
theorem finite_of_actual_projection [Finite σ] [Finite τ] [Infinite K]
    {X : Scheme.{u}} (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (f : X ⟶ Proj (grade (σ:=τ) (K:=K)))
    (F : τ → MvPolynomial σ K) (N : ℕ) (hN : 0 < N) (hF : ∀ i,(F i).IsHomogeneous N)
    (hbase : f ≫ projectiveBase (σ:=τ) (K:=K) = e ≫ projectiveBase (σ:=σ) (K:=K))
    (hpre : ∀ i, f ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) = e ⁻¹ᵁ Proj.basicOpen _ (F i)) :
    IsFinite f := by
  letI : IsProper (projectiveBase (σ:=σ) (K:=K)) := projectiveBase_proper
  letI : IsProper (projectiveBase (σ:=τ) (K:=K)) := projectiveBase_proper
  letI : IsProper (f ≫ projectiveBase (σ:=τ) (K:=K)) := by rw [hbase]; infer_instance
  have hfproper : IsProper f := IsProper.of_comp f (projectiveBase (σ:=τ) (K:=K))
  apply IsFinite.iff_isProper_and_isAffineHom.mpr
  refine ⟨hfproper,isAffineHom_of_forall_exists_isAffineOpen f ?_⟩
  intro y
  obtain ⟨i,hi⟩ := GSTNativeCommonLinearAxis.projective_point_variable_avoidance y
  refine ⟨Proj.basicOpen _ (MvPolynomial.X i),(Proj.mem_basicOpen _ _ _).mpr hi,
    Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X K i) zero_lt_one,?_⟩
  rw [hpre i]
  exact (Proj.isAffineOpen_basicOpen _ _ (hF i) hN).preimage e
#print axioms projectiveBase_proper
#print axioms finite_of_actual_projection
end GSTNativeFiniteProjectionLicense
