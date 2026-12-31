import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativeIntegralBaseDenominator
open Polynomial
variable {A R : Type*} [CommRing A] [CommRing R] [Nontrivial A] [Algebra A R]
/-- A nonzerodivisor satisfying a nonzero polynomial relation over the
base divides a nonzero base element. Inverting this one base element
opens every actual separator simultaneously. -/
theorem denominator_of_relation (d : R) (hd : ∀ x : R, d*x=0 → x=0)
    (P : Polynomial A) (hp : P ≠ 0)
    (hev : P.eval₂ (algebraMap A R) d = 0) :
    ∃ a : A, ∃ s : R, a ≠ 0 ∧ d*s=algebraMap A R a := by
  have main : ∀ n : ℕ, ∀ Q : Polynomial A, Q.natDegree=n → Q≠0 →
      Q.eval₂ (algebraMap A R) d=0 →
      ∃ a : A, ∃ s : R, a≠0 ∧ d*s=algebraMap A R a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Q hdeg hQ hzero
      by_cases h0 : Q.coeff 0=0
      · obtain ⟨T,hT⟩ := Polynomial.X_dvd_iff.mpr h0
        have hTne : T≠0 := by
          intro hz
          exact hQ (by simp [hT,hz])
        have hTlt : T.natDegree<n := by
          rw [←hdeg,hT,Polynomial.natDegree_X_mul hTne]
          omega
        have hTev : T.eval₂ (algebraMap A R) d=0 := by
          apply hd
          rw [hT,Polynomial.eval₂_mul,Polynomial.eval₂_X] at hzero
          exact hzero
        exact ih T.natDegree hTlt T rfl hTne hTev
      · have hdvd : (Polynomial.X : Polynomial A) ∣ Q-Polynomial.C (Q.coeff 0) :=
          Polynomial.X_dvd_iff.mpr (by simp)
        obtain ⟨T,hT⟩ := hdvd
        have hEval := congrArg (fun P : Polynomial A => P.eval₂ (algebraMap A R) d) hT
        simp only [Polynomial.eval₂_sub,Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,hzero,zero_sub] at hEval
        refine ⟨Q.coeff 0,-T.eval₂ (algebraMap A R) d,h0,?_⟩
        linear_combination hEval
  exact main P.natDegree P rfl hp hev

theorem integral_nonzerodivisor_base (d : R) (hd : ∀ x : R, d*x=0 → x=0)
    (hi : IsIntegral A d) : ∃ a : A, ∃ s : R, a≠0 ∧ d*s=algebraMap A R a := by
  obtain ⟨P,hmonic,hEval⟩ := hi
  exact denominator_of_relation d hd P hmonic.ne_zero hEval
#print axioms denominator_of_relation
#print axioms integral_nonzerodivisor_base
end GSTNativeIntegralBaseDenominator
