import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Field.Basic
/-! Exact D12 native polynomial-link certificates. Actual compact maps,
differential phase reads, and geometric fiber pairs are proved separately
in the research checkpoint. Research draft, uncompiled. -/
namespace GSTNativeFermatTwelveLinks
section Ring
variable {R : Type*} [CommRing R]

theorem elliptic_square (A d l m : R)
    (hl : l^2 = 3*d) (hm : 2*l*m = 3*d^2+1) (hm2 : m^2 = d^3) :
    A-A^3+(A+d)^3 = (l*A+m)^2 := by
  calc
    _ = (3*d)*A^2+(3*d^2+1)*A+d^3 := by ring
    _ = l^2*A^2+(2*l*m)*A+m^2 := by rw [hl, hm, hm2]
    _ = _ := by ring

def quartic (A T : R) : R := T^4-A^3*T

theorem quartic_involution (A T : R) :
    quartic (A+2*T) (A-T) = 9*quartic A T := by
  unfold quartic
  ring

theorem quartic_scaled_coordinates (A T s : R) (hs : s^2=3) :
    let U := A+(s-1)*T
    let V := A-(s+1)*T
    (-3-2*s)*U^4+6*U^2*V^2+(-3+2*s)*V^4=48*quartic A T := by
  dsimp [quartic]
  linear_combination (-16*A^3*T-16*s^2*A*T^3+(16+16*s^2)*T^4)*hs

theorem quartic_scaled_discriminant (s : R) (hs : s^2=3) :
    (6:R)^2-4*(-3-2*s)*(-3+2*s)=48 := by
  linear_combination 16*hs

theorem quartic_quotient (u v a b c : R)
    (h : a*u^4+b*u^2*v^2+c*v^4=1) :
    (2*c*v^2+b*u^2)^2=(b^2-4*a*c)*u^4+4*c := by
  calc
    _ = (b^2-4*a*c)*u^4+4*c*(a*u^4+b*u^2*v^2+c*v^4) := by ring
    _ = _ := by rw [h, mul_one]

theorem genus_two_numerator (x y i : R)
    (hi : i^2 = -1) (hxy : x^12+y^12=1) :
    (1+i*y^6)^2=x^12+2*i*y^6 := by
  calc
    _ = 1+2*i*y^6+i^2*y^12 := by ring
    _ = _ := by rw [hi]; linear_combination -hxy

theorem genus_two_inversion_numerator (U S i : R)
    (hi : i^2 = -1) (h : S^2 = 1-U^6) :
    (i*S)^2 = U^6-1 := by
  calc
    _ = i^2*S^2 := by ring
    _ = _ := by rw [hi,h]; ring
end Ring

section Field
variable {K : Type*} [Field K]

theorem elliptic_map (A d l m B : K)
    (hB : B ≠ 0) (hB6 : B^6=A-A^3)
    (hl : l^2=3*d) (hm : 2*l*m=3*d^2+1) (hm2 : m^2=d^3) :
    ((l*A+m)/B^3)^2=1+((A+d)/B^2)^3 := by
  have hS : (l*A+m)^2=B^6+(A+d)^3 := by
    rw [hB6]
    exact (elliptic_square A d l m hl hm hm2).symm
  calc
    _ = (B^6+(A+d)^3)/B^6 := by
      rw [div_pow, ← pow_mul, hS] <;> norm_num
    _ = _ := by
      rw [add_div, div_self (pow_ne_zero _ hB), div_pow, ← pow_mul] <;> norm_num

theorem genus_two_map (x y i : K) (hx : x ≠ 0)
    (hi : i^2 = -1) (hxy : x^12+y^12=1) :
    ((1+i*y^6)/x^6)^2=1+2*i*(y/x^2)^6 := by
  calc
    _ = (x^12+2*i*y^6)/x^12 := by
      rw [div_pow, ← pow_mul, genus_two_numerator x y i hi hxy] <;> norm_num
    _ = _ := by
      rw [add_div, div_self (pow_ne_zero _ hx), div_pow, ← pow_mul] <;> norm_num <;> ring
end Field
end GSTNativeFermatTwelveLinks
