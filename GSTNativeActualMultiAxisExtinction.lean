import GSTNativeCombinedTangentRows
import GSTNativeVerticalPhasePulse
import GSTNativeSharedUnitMultijet
import GSTNativeHomogeneousCutGeneration
import GSTNativeActualHomogeneousLength

/-! Genuine multi-axis homogeneous normal/tangent wave at a marked
prime of the original smooth projective X. All scalar phases are exact
at that stalk, using one common unit and homogeneous degree. -/
noncomputable section
namespace GSTNativeActualMultiAxisExtinction
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeSchemeLocalUnitPulse GSTNativeActualHomogeneousLength
open GSTNativeProjectiveScalar GSTNativeLinearAxisJacobianSheaf
open GSTNativeJacobianSmoothGlue GSTNativePulseCycleAssembly
open GSTNativeVerticalPhasePulse GSTNativeCombinedTangentRows
open GSTNativeSharedUnitMultijet GSTNativeHomogeneousCutGeneration
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq Classical.propDecidable
open scoped BigOperators
universe u
variable {σ K : Type u} [Field K] [CharZero K]
variable {J : Type*} [Finite J] {X : Scheme.{u}} [X.IsSeparated]
variable (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
variable (a : J → MvPolynomial σ K) (ha : ∀ j, (a j).IsHomogeneous 1)

def phaseWeight {r:ℕ} (s:K) (t:Fin r→K) (j:Option (Option (Fin r))) : K :=
  match j with
  | none => 1
  | some none => s
  | some (some k) => t k

def field {r:ℕ} (Q:Option (Option (Fin r))→MvPolynomial σ K) (s:K) (t:Fin r→K) :=
  ∑ j,C (phaseWeight s t j)*Q j

theorem field_hom {r:ℕ} (Q:Option (Option (Fin r))→MvPolynomial σ K) (N:ℕ)
    (hQ:∀ j,(Q j).IsHomogeneous N) (s:K) (t:Fin r→K) :
    (field Q s t).IsHomogeneous N := by
  unfold field
  apply IsHomogeneous.sum
  intro j _
  exact (hQ j).C_mul _

set_option backward.isDefEq.respectTransparency false in
theorem actual_all_scalar_extinction
    (f:X ⟶ Spec (.of K)) [Smooth f] (hover:m≫projectiveBase=f)
    (i:J) (P:PrimeSpectrum (embeddedA X m (a i))) (r:ℕ)
    (hr:letI : Algebra K (embeddedA X m (a i)) := (nativeAffineScalar f (embeddedU X m (a i))).toAlgebra
        (r:Cardinal.{u}) ≤ Algebra.trdeg K (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal))) :
    ∃ N₀:ℕ,∀ N≥N₀,∃ Q:Option (Option (Fin r))→MvPolynomial σ K,
      ∃ hQ:∀ j,(Q j).IsHomogeneous N,∀ (s:K) (t:Fin r→K),
      stalkLength (nativeJacobianSheaf m a ha f N (field Q s t) (field_hom Q N hQ s t))
        ((chart m a ha i).2.fromSpec P)=if s=0 ∧ t=0 then 1 else 0 := by
  let A:=embeddedA X m (a i)
  letI : Algebra K A := (nativeAffineScalar f (embeddedU X m (a i))).toAlgebra
  let R:=Localization.AtPrime P.asIdeal
  have hU : IsAffineOpen (embeddedU X m (a i)) :=
    (Proj.isAffineOpen_basicOpen _ _ (ha i) zero_lt_one).preimage m
  obtain ⟨hs,hn⟩ := nativeAffineScalar_properties f (embeddedU X m (a i)) hU
  letI : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp hs
  letI : IsNoetherianRing A := hn
  letI : IsNoetherianRing R := inferInstance
  letI : Algebra.EssFiniteType K R := inferInstance
  letI : Algebra.FormallySmooth K R := by
    letI : Algebra.FormallySmooth A R := Algebra.FormallySmooth.of_isLocalization P.asIdeal.primeCompl
    exact Algebra.FormallySmooth.comp K A R
  obtain ⟨z,y,d,e,hz,hd,hdy,hex,he⟩ := native_actual_combined_rows (K:=K) (R:=R) r hr
  let v : Option (Option (Fin r))→R := fun j =>
    match j with
    | none=>∑ k,z k^2
    | some none=>1
    | some (some k)=>y k
  obtain ⟨C₀,u,hu,hC₀⟩:=clear_finite_denominators P.asIdeal v
  obtain ⟨N₀,hN₀⟩:=actual_homogeneous_family m (a i) (ha i) C₀
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨Q,hQ,hread⟩:=hN₀ N hN
  refine ⟨Q,hQ,?_⟩
  intro s t
  have hscalar := actual_scalar_compatibility X m f hover (a i) (ha i)
  have hfrac : actualFrac X m (a i) (ha i) N (field Q s t) (field_hom Q N hQ s t) =
      ∑ j, algebraMap K A (phaseWeight s t j)*C₀ j := by
    unfold actualFrac
    rw [←chartEval_homogeneous (a i) (ha i) N (field Q s t) (field_hom Q N hQ s t)]
    unfold field
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_mul,chartEval_homogeneous (a i) (ha i) N (Q j) (hQ j)]
    rw [show chartEval (a i) (ha i) (C (phaseWeight s t j))=chartScalar (a i) (phaseWeight s t j) by simp [chartEval]]
    change actualChartMap X m (a i) (ha i) (chartScalar (a i) (phaseWeight s t j)) *
      actualFrac X m (a i) (ha i) N (Q j) (hQ j)=_
    rw [hread j]
    rw [show actualChartMap X m (a i) (ha i) (chartScalar (a i) (phaseWeight s t j))=
      algebraMap K A (phaseWeight s t j) from DFunLike.congr_fun hscalar _]
  have hlocal : algebraMap A R (∑ j,algebraMap K A (phaseWeight s t j)*C₀ j)=
      u*phasePotential (K:=K) (R:=R) z y s t := by
    have hC (j:Option (Option (Fin r))) : algebraMap A R (C₀ j)=u*v j := hC₀ j
    simp only [map_sum,map_mul,←IsScalarTower.algebraMap_apply K A R]
    simp_rw [hC]
    calc
      (∑ j, algebraMap K R (phaseWeight s t j)*(u*v j)) =
          u*(∑ j, algebraMap K R (phaseWeight s t j)*v j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        congr 1
        simp only [Fintype.sum_option,phaseWeight,v,map_one,mul_one,one_mul,phasePotential]
        abel
  rw [homogeneous_stalkLength m a ha f N _ (field_hom Q N hQ s t) i P,localSection_eq_actualFrac,hfrac]
  change Module.length R (R ⧸ GSTNativeProjectiveOverlapJacobian.intrinsicJacobian (K:=K)
    (algebraMap A R (∑ j,algebraMap K A (phaseWeight s t j)*C₀ j)))=_
  rw [hlocal]
  obtain ⟨v₀,hv₀⟩ := isUnit_iff_exists_inv.mp hu
  rw [GSTNativeProjectiveOverlapJacobian.intrinsicJacobian_mul_unit u v₀ _ hv₀]
  change Module.length R (R ⧸ jac (K:=K) (phasePotential (K:=K) (R:=R) z y s t))=_
  rw [exact_multiaxis_extinction z y d e hz hd hdy hex he s t]
  by_cases ht:s=0 ∧ t=0
  · rw [if_pos ht,if_pos ht]
    exact Module.length_eq_one_iff.mpr (isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal R,inferInstance,⟨LinearEquiv.refl R _⟩⟩)
  · rw [if_neg ht,if_neg ht]
    exact Module.length_eq_zero

#print axioms actual_all_scalar_extinction
end GSTNativeActualMultiAxisExtinction
