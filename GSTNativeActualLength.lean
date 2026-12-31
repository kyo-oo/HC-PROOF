import Mathlib.RingTheory.LocalRing.Length

/-! Actual local-ring multiplicity from a finite-dimensional coefficient
field quotient when the coefficient field maps onto the residue field.
The degree-one residue receipt cannot be replaced by the complex base. -/
namespace GSTNativeActualLength
open IsLocalRing
variable {K Q A : Type*} [Field K] [CommRing Q] [IsLocalRing Q]
    [Algebra K Q] [IsLocalHom (algebraMap K Q)] [Module.Finite K Q]

theorem residue_length_one
    (hs : Function.Surjective (algebraMap (ResidueField K) (ResidueField Q))) :
    Module.length (ResidueField K) (ResidueField Q) = 1 := by
  rw [Module.length_eq_of_surjective hs]
  exact Module.length_eq_one _ _

theorem local_length_eq_finrank
    (hs : Function.Surjective (algebraMap (ResidueField K) (ResidueField Q))) :
    Module.length Q Q = (Module.finrank K Q : ENat) := by
  have eq := IsLocalRing.length_restrictScalars K Q Q
  rw [residue_length_one hs, mul_one] at eq
  rw [← eq, Module.length_eq_finrank]

variable [CommRing A] [Algebra A Q]

theorem actual_quotient_length_eq_finrank
    (hquot : Function.Surjective (algebraMap A Q))
    (hs : Function.Surjective (algebraMap (ResidueField K) (ResidueField Q))) :
    Module.length A Q = (Module.finrank K Q : ENat) := by
  rw [Module.length_eq_of_surjective hquot, local_length_eq_finrank hs]

end GSTNativeActualLength
