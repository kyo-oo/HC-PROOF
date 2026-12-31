import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Data.Sign.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Pi

/-! # GST native local contact orientation

The genuine complex normal jet is evaluated on an oriented real
chain tangent. A complex change of normal generators has positive
real determinant; therefore it cannot change the signed local contact.
Orientation of the real chain is separate. No independent global
fundamental-class comparison, transverse contact, or nonzero detector
read is asserted here.
-/
noncomputable section

namespace GSTNativeContactOrientation

open scoped BigOperators

variable {N T : Type*} [AddCommGroup N] [Module ℂ N] [Module ℝ N]
    [IsScalarTower ℝ ℂ N] [AddCommGroup T] [Module ℂ T] [Module ℝ T]
    [IsScalarTower ℝ ℂ T]

/-- Exact real determinant of a complex-linear normal change. -/
theorem real_det_normal_change (U : N →ₗ[ℂ] N) :
    LinearMap.det (U.restrictScalars ℝ) = Complex.normSq (LinearMap.det U) := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

theorem real_det_normal_change_pos (U : N →ₗ[ℂ] N)
    (h : LinearMap.det U ≠ 0) :
    0 < LinearMap.det (U.restrictScalars ℝ) := by
  rw [real_det_normal_change]
  exact Complex.normSq_pos.mpr h

/-- The chosen oriented chain frame is a real tangent map from the
underlying real space of the complex normal space. Its determinant
is read only after the actual complex normal jet. -/
def contactDet (J : T →ₗ[ℂ] N) (v : N →ₗ[ℝ] T) : ℝ :=
  LinearMap.det ((J.restrictScalars ℝ).comp v)

def contactSign (J : T →ₗ[ℂ] N) (v : N →ₗ[ℝ] T) : SignType :=
  SignType.sign (contactDet J v)

theorem contact_det_postcompose (J : T →ₗ[ℂ] N) (v : N →ₗ[ℝ] T)
    (U : N →ₗ[ℂ] N) :
    contactDet (U.comp J) v =
      Complex.normSq (LinearMap.det U) * contactDet J v := by
  unfold contactDet
  rw [LinearMap.restrictScalars_comp, LinearMap.comp_assoc, LinearMap.det_comp,
    real_det_normal_change]

/-- Actual change of local complex normal equations preserves the local
contact orientation, including zero (nontransverse) contacts. -/
theorem contact_sign_normal_invariant (J : T →ₗ[ℂ] N) (v : N →ₗ[ℝ] T)
    (U : N →ₗ[ℂ] N) (hU : LinearMap.det U ≠ 0) :
    contactSign (U.comp J) v = contactSign J v := by
  unfold contactSign
  rw [contact_det_postcompose, sign_mul,
    sign_pos (Complex.normSq_pos.mpr hU), one_mul]

/-- Reorienting the real tangent frame contributes exactly its own sign,
rather than the positive sign of a complex normal basis change. -/
theorem contact_sign_frame (J : T →ₗ[ℂ] N) (v : N →ₗ[ℝ] T)
    (P : N →ₗ[ℝ] N) :
    contactSign J (v.comp P) =
      contactSign J v * SignType.sign (LinearMap.det P) := by
  unfold contactSign contactDet
  rw [← LinearMap.comp_assoc, LinearMap.det_comp, sign_mul]

theorem contact_sign_frame_preserving (J : T →ₗ[ℂ] N) (v : N →ₗ[ℝ] T)
    (P : N →ₗ[ℝ] N) (hp : 0 < LinearMap.det P) :
    contactSign J (v.comp P) = contactSign J v := by
  rw [contact_sign_frame, sign_pos hp, mul_one]

theorem contact_sign_frame_reversing (J : T →ₗ[ℂ] N) (v : N →ₗ[ℝ] T)
    (P : N →ₗ[ℝ] N) (hp : LinearMap.det P < 0) :
    contactSign J (v.comp P) = - contactSign J v := by
  rw [contact_sign_frame, sign_neg hp]
  simp

section ActualJets

variable {A I : Type*} [CommRing A] [Algebra ℂ A] [Module A ℂ]
  [IsScalarTower ℂ A ℂ] [SMulCommClass A ℂ ℂ] [Fintype I]

/-- The owner's actual affine normal first-jet, evaluated on the genuine
derivation tangent. This is the same map as
GSTNativeAffineDerivationJets.evalCoordinates. -/
def normalJet (g : I → A) : Derivation ℂ A ℂ →ₗ[ℂ] (I → ℂ) where
  toFun D i := D (g i)
  map_add' D E := by ext i; rfl
  map_smul' r D := by ext i; rfl

/-- At the actual zero locus, the Leibniz terms from changing coefficients
vanish. The new normal jet is literally the old jet composed with the
pointwise complex coefficient matrix, not an assumed orientation label. -/
theorem actual_normal_jet_change (e : A →ₐ[ℂ] ℂ)
    (he : ∀ a : A, ∀ z : ℂ, a • z = e a * z)
    (g h : I → A) (m : I → I → A)
    (hg : ∀ j, e (g j) = 0)
    (hh : ∀ i, h i = ∑ j, m i j * g j)
    (D : Derivation ℂ A ℂ) (i : I) :
    normalJet h D i = ∑ j, e (m i j) * normalJet g D j := by
  change D (h i) = ∑ j, e (m i j) * D (g j)
  rw [hh, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [D.leibniz, he, he, hg, zero_mul, add_zero]


end ActualJets

end GSTNativeContactOrientation

#print axioms GSTNativeContactOrientation.real_det_normal_change
#print axioms GSTNativeContactOrientation.contact_sign_normal_invariant
#print axioms GSTNativeContactOrientation.contact_sign_frame_reversing
#print axioms GSTNativeContactOrientation.actual_normal_jet_change

