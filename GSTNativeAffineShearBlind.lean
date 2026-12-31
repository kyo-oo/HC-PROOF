import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic
import GSTNativeJacobianPulse

/-! A native local jet ambiguity: translating one coordinate by a coefficient
polynomial gives equal intrinsic normal data at the fiber and diagonal.
This algebraic calculation does not assert equality of their global class
reads. In the P¹×P¹ calibration take R = ℂ[Y], a = Y. -/
namespace GSTNativeAffineShearBlind
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

def shear (a : R) : R[X] ≃ₐ[R] R[X] :=
  Polynomial.algEquivOfCompEqX (X - C a) (X + C a) (by simp) (by simp)

@[simp] theorem shear_X (a : R) : shear a X = X - C a := by
  simp [shear]

theorem shear_pulse (a : R) (n : ℕ) :
    shear a (X ^ n) = (X - C a)^n := by simp

theorem shear_normal_ideal (a : R) (n : ℕ) :
    Ideal.map (shear a).toRingEquiv.toRingHom
      (Ideal.span ({X ^ n} : Set R[X])) =
    Ideal.span ({(X - C a)^n} : Set R[X]) := by
  rw [Ideal.map_span]
  simp [Set.image_singleton, shear_pulse]

theorem shear_normal_jet (a : R) (n : ℕ) :
    Nonempty ((R[X] ⧸ Ideal.span ({X ^ n} : Set R[X])) ≃+*
      (R[X] ⧸ Ideal.span ({(X - C a)^n} : Set R[X]))) := by
  exact ⟨Ideal.quotientEquiv _ _ (shear a).toRingEquiv (shear_normal_ideal a n).symm⟩

section Domain
variable [IsDomain R]

theorem fiber_prime :
    (Ideal.span ({X} : Set R[X])).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X

theorem translated_prime (a : R) :
    (Ideal.span ({X - C a} : Set R[X])).IsPrime :=
  (Ideal.span_singleton_prime (Polynomial.prime_X_sub_C a).ne_zero).mpr
    (Polynomial.prime_X_sub_C a)

/-- The actual generic local rings of the two supports are isomorphic;
every normal power comes from the very same translated coordinate. -/
theorem shear_stalk (a : R) :
    let P := Ideal.span ({X} : Set R[X])
    let Q := Ideal.span ({X - C a} : Set R[X])
    letI : P.IsPrime := fiber_prime
    letI : Q.IsPrime := translated_prime a
    ∃ e : Localization.AtPrime P ≃+* Localization.AtPrime Q,
      ∀ n : ℕ, e (algebraMap R[X] (Localization.AtPrime P) (X^n)) =
        algebraMap R[X] (Localization.AtPrime Q) ((X-C a)^n) := by
  dsimp only
  let P := Ideal.span ({X} : Set R[X])
  let Q := Ideal.span ({X - C a} : Set R[X])
  letI : P.IsPrime := fiber_prime
  letI : Q.IsPrime := translated_prime a
  let E := (shear a).toRingEquiv
  have hm : P.map E.toRingHom = Q := by
    simpa [P,Q,E] using shear_normal_ideal a 1
  have hc : Q.comap E.toRingHom = P := by
    rw [← hm, Ideal.comap_map_of_bijective E.toRingHom E.bijective]
  have hs : P.primeCompl.map E.toMonoidHom = Q.primeCompl := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change E y ∉ Q
      intro h
      apply hy
      change y ∈ P
      rw [← hc]
      exact h
    · intro hx
      refine ⟨E.symm x,?_,E.apply_symm_apply x⟩
      change E.symm x ∉ P
      rw [← hc]
      change E (E.symm x) ∉ Q
      simpa using hx
  refine ⟨IsLocalization.ringEquivOfRingEquiv _ _ E hs, ?_⟩
  intro n
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  simp [E]

end Domain
end
end GSTNativeAffineShearBlind

#print axioms GSTNativeAffineShearBlind.shear_stalk
#print axioms GSTNativeAffineShearBlind.shear_normal_jet

