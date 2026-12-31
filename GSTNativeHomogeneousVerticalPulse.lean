import GSTNativeActualHomogeneousLength
import GSTNativeVerticalPhasePulse

/-! One genuine homogeneous scalar wave on the original projective
scheme. A known length-one Jacobian stalk disappears entirely at every
other scalar parameter. The same homogeneous numerator and chart are
used throughout; this is a local geometric extinction law, not global
off-bank screening or prescribed class calibration. -/
noncomputable section
namespace GSTNativeHomogeneousVerticalPulse
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeSchemeLocalUnitPulse GSTNativeActualHomogeneousLength
open GSTNativeProjectiveScalar GSTNativeLinearAxisJacobianSheaf
open GSTNativeJacobianSmoothGlue GSTNativePulseCycleAssembly
open GSTNativeVerticalPhasePulse
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq Classical.propDecidable
universe u
variable {σ K : Type u} [Field K] [CharZero K]
variable {J : Type*} [Finite J] {X : Scheme.{u}} [X.IsSeparated]
variable (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
variable (a : J → MvPolynomial σ K) (ha : ∀ j, (a j).IsHomogeneous 1)

set_option backward.isDefEq.respectTransparency false in
/-- Shift by a scalar times the actual axis to the homogeneous degree.
In the chosen chart this is literally scalar translation. -/
theorem actual_vertical_shift
    (f : X ⟶ Spec (.of K)) [Smooth f] (hover : m ≫ projectiveBase = f)
    (i:J) (P:PrimeSpectrum (embeddedA X m (a i)))
    (N:ℕ) (Q:MvPolynomial σ K) (hQ:Q.IsHomogeneous N)
    (hunit:stalkLength (nativeJacobianSheaf m a ha f N Q hQ) ((chart m a ha i).2.fromSpec P)=1)
    (t:K) :
    ∃ hF:(Q+C t*(a i)^N).IsHomogeneous N,
      stalkLength (nativeJacobianSheaf m a ha f N (Q+C t*(a i)^N) hF)
        ((chart m a ha i).2.fromSpec P)=if t=0 then 1 else 0 := by
  have hpow : ((a i)^N).IsHomogeneous N := by simpa using (ha i).pow N
  have hT : (C t*(a i)^N).IsHomogeneous N := hpow.C_mul _
  have hF : (Q+C t*(a i)^N).IsHomogeneous N := hQ.add hT
  refine ⟨hF,?_⟩
  let A := embeddedA X m (a i)
  letI : Algebra K A := (nativeAffineScalar f (embeddedU X m (a i))).toAlgebra
  have hscalar := actual_scalar_compatibility X m f hover (a i) (ha i)
  have he : actualFrac X m (a i) (ha i) N (C t*(a i)^N) hT=algebraMap K A t := by
    unfold actualFrac
    rw [←chartEval_homogeneous (a i) (ha i) N (C t*(a i)^N) hT,map_mul,map_pow,chartEval_axis,one_pow,mul_one]
    rw [show chartEval (a i) (ha i) (C t)=chartScalar (a i) t by simp [chartEval]]
    exact DFunLike.congr_fun hscalar t
  rw [homogeneous_stalkLength m a ha f N _ hF i P,localSection_eq_actualFrac,
    actualFrac_add m a ha i N _ _ hQ hT hF,he]
  rw [homogeneous_stalkLength m a ha f N _ hQ i P,localSection_eq_actualFrac] at hunit
  let R := Localization.AtPrime P.asIdeal
  let z : R:=algebraMap A R (actualFrac X m (a i) (ha i) N Q hQ)
  change Module.length R (R ⧸ jac (K:=K) (algebraMap A R (actualFrac X m (a i) (ha i) N Q hQ + algebraMap K A t)))=_
  rw [map_add,←IsScalarTower.algebraMap_apply K A R]
  change Module.length R (R ⧸ jac (K:=K) z)=1 at hunit
  exact actual_unit_scalar_extinction z hunit t

#print axioms actual_vertical_shift
end GSTNativeHomogeneousVerticalPulse
