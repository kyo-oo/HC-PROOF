import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Field.Basic
open scoped BigOperators
/-! Exact identities for the native degree-3k curve and phase seed.
Actual smoothness, support intersections, phase strata and class reads
remain independent geometric receipts. Research draft, uncompiled. -/
namespace GSTNativeFermatTripleSeed
section Ring
variable {R : Type*} [CommRing R]

theorem cube_sum (a b c : R) (h : a+b+c=0) :
    a^3+b^3+c^3=3*a*b*c := by
  linear_combination (a^2+b^2+c^2-a*b-a*c-b*c)*h

theorem seed_equation (k : ℕ) (x y z w l : R)
    (hs : x^k+y^k+z^k=0) (hw : w^3=l*x*y*z)
    (hl : l^k = -3) :
    x^(3*k)+y^(3*k)+z^(3*k)+w^(3*k)=0 := by
  have hc := cube_sum (x^k) (y^k) (z^k) hs
  have hx : x^(3*k) = (x^k)^3 := by rw [mul_comm 3 k, pow_mul]
  have hy : y^(3*k) = (y^k)^3 := by rw [mul_comm 3 k, pow_mul]
  have hz : z^(3*k) = (z^k)^3 := by rw [mul_comm 3 k, pow_mul]
  have hw' : w^(3*k) = -3*(x^k*y^k*z^k) := by
    rw [pow_mul, hw]
    simp only [mul_pow, hl] <;> ring
  rw [hx, hy, hz, hw', hc]
  ring

theorem phase_correction (k omega : R) (h : omega+omega^2 = -1) :
    -6*k^2+3*k^2*omega+3*k^2*omega^2 = -9*k^2 := by
  linear_combination 3*k^2*h

theorem self_read_arithmetic (k : R) :
    3*k^2-9*k*(k-1) = -6*k^2+9*k := by ring

theorem quadratic_divided_difference (a b c d : R) :
    (b-a)*(a+b+c) = (b^2+c*b+d)-(a^2+c*a+d) := by ring
end Ring

section Finite
variable {R : Type*} [CommRing R]
variable {I : Type*} [Fintype I]

theorem weighted_background_cancel (b : R) (f : I → R)
    (h : ∑ i, f i = 0) : ∑ i, b*f i = 0 := by
  rw [← Finset.mul_sum, h, mul_zero]
end Finite
end GSTNativeFermatTripleSeed
