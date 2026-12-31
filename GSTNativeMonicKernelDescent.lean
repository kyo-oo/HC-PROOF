import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! Monic presentation kernel in the authentic dense affine stratum.
Clearing denominators is noncircular only if no extra relation survives
in the original localized algebra. -/
noncomputable section
namespace GSTNativeMonicKernelDescent
open Polynomial
variable {R F L : Type*} [CommRing R] [Field F] [Field L]
 [Algebra R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
theorem monic_dvd_of_mapped_aeval_zero (hinj : Function.Injective (algebraMap R F))
    (θ : L) (f g : R[X]) (hf : f.Monic) (hmin : f.map (algebraMap R F) = minpoly F θ)
    (hg : Polynomial.aeval θ g = 0) : f ∣ g := by
  classical
  have hgm : Polynomial.aeval θ (g.map (algebraMap R F)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap F]
    exact hg
  have hd : f.map (algebraMap R F) ∣ g.map (algebraMap R F) := by
    rw [hmin]
    exact minpoly.dvd F θ hgm
  apply (Polynomial.modByMonic_eq_zero_iff_dvd hf).mp
  apply (Polynomial.map_eq_zero_iff hinj).mp
  rw [Polynomial.map_modByMonic _ hf]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (hf.map _)).mpr hd
#print axioms monic_dvd_of_mapped_aeval_zero
end GSTNativeMonicKernelDescent
