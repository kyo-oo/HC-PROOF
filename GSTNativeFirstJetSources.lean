import Mathlib
/-! Direct coordinate identities for selected native first-jet source
calibrations and the intrinsic equal-lower-class collapse contrast.
Actual cut schemes, transversality and class reads remain geometric.
Research draft, uncompiled. -/
namespace GSTNativeFirstJetSources
section Ring
variable {R : Type*} [CommRing R]

/-- The unique generic cubic kernel tuple in the Segre mixed test. -/
theorem segre_kernel (s t : R) :
    s*(-t^3)+t*(s*t^2)=0 ∧
    s*(s*t^2)+t*(-s^2*t)=0 ∧
    s*(-s^2*t)+t*s^3=0 := by
  constructor
  · ring
  constructor <;> ring

/-- Every homogeneous quintic is a difference of the two required products
of quadratic and cubic coordinates, directly from its coefficients. -/
theorem segre_quintic (s t a0 a1 a2 a3 a4 a5 : R) :
    s^2*(a0*s^3+a1*s^2*t+a2*s*t^2+a3*t^3)-
      t^2*(-a4*s*t^2-a5*t^3) =
      a0*s^5+a1*s^4*t+a2*s^3*t^2+a3*s^2*t^3+a4*s*t^4+a5*t^5 := by
  ring
end Ring

theorem grassmann_firstjet_count_gap (r : ℚ) :
    (r+2)*(r+1)/2 - (1+r+r*(r-1)/2) = r := by ring

/-- Actual product-surface determinant divisors have these independent
read coefficients once their oriented divisor class receipt is supplied. -/
theorem intrinsic_equal_lower_contrast (D : ℚ) :
    ((6*D : ℚ), 3*(2*D-2)) - ((6*D-2 : ℚ), 3*(2*D-2)) = (2,0) := by
  apply Prod.ext <;> simp <;> ring

end GSTNativeFirstJetSources
