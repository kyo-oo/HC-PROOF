import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.FieldDivision
open Polynomial
noncomputable section
namespace GSTNativeMonicFactorDescent
variable {R K:Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsIntegrallyClosed R]

/-- Genuine monic component factors over the generic fraction field
descend to the original normal polynomial algebra. No denominator
bound on the factor itself is supplied. -/
theorem monic_factor_descends (P:R[X]) (hP:P.Monic) (t:K[X]) (ht:t.Monic)
    (hdiv:t∣P.map (algebraMap R K)) :
    ∃ f:R[X],f.Monic ∧ f∣P ∧ f.map (algebraMap R K)=t := by
  obtain ⟨f,hf⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hP hdiv
  rw [ht.leadingCoeff,Polynomial.C_1,mul_one] at hf
  have hfm : f.Monic := Polynomial.monic_of_injective (IsFractionRing.injective R K) (by rwa [hf])
  refine ⟨f,hfm,?_,hf⟩
  exact Polynomial.Monic.dvd_of_fraction_map_dvd_fraction_map (K:=K) hP hfm (by rwa [hf])

#print axioms monic_factor_descends
end GSTNativeMonicFactorDescent
