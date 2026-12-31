import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
/-! Direct polynomial receipts for singular differential donors and even
Fermat connectors. Actual finite maps, generic normal lengths and oriented
source reads are separate geometry. Research draft, uncompiled. -/
namespace GSTNativeSingularContrastAlgebra
section Ring
variable {R : Type*} [CommRing R]

theorem even_fermat_numerator (k : ℕ) (x y i : R)
    (hi : i^2 = -1) (h : x^(2*k)+y^(2*k)=1) :
    (1+i*y^k)^2=x^(2*k)+2*i*y^k := by
  have hy : y^(2*k)=(y^k)^2 := by rw [mul_comm 2 k, pow_mul]
  calc
    _ = 1+2*i*y^k+i^2*(y^k)^2 := by ring
    _ = _ := by rw [hi, ← hy]; linear_combination -h

theorem even_fermat_second_map (k : ℕ) (x y a : R)
    (ha : a^k=4) (h : x^(2*k)+y^(2*k)=1) :
    (2*x^(2*k)-1)^2+(a*x^2*y^2)^k=1 := by
  have hv : (a*x^2*y^2)^k=4*x^(2*k)*y^(2*k) := by
    rw [mul_pow,mul_pow,ha,← pow_mul,← pow_mul]
  rw [hv]
  linear_combination 4*x^(2*k)*h

theorem line_product_difference (u v c w : R) (h : u-v=c) :
    u*w-v*w=c*w := by rw [← h]; ring

theorem point_discards_twist (a u v : R) (ha : a^2=0) :
    a*(u+a*v)=a*u := by
  calc
    _ = a*u+a^2*v := by ring
    _ = _ := by rw [ha,zero_mul,add_zero]

theorem even_fermat_first_derivative_factor (k : ℕ) (x y i : R)
    (hi : i^2 = -1) (h : x^(2*k)+y^(2*k)=1) :
    x^(2*k)+2*y^(2*k)=(1+i*y^k)*(1-i*y^k) := by
  have hy : y^(2*k)=(y^k)^2 := by rw [mul_comm 2 k, pow_mul]
  calc
    _ = 1+y^(2*k) := by linear_combination h
    _ = 1-i^2*(y^k)^2 := by rw [hi, ← hy]; ring
    _ = _ := by ring

theorem even_fermat_second_derivative_factor (k : ℕ) (x y a : R)
    (h : x^(2*k)+y^(2*k)=1) :
    2*a*x*(y^(2*k)-x^(2*k)) = -(2*a*x)*(2*x^(2*k)-1) := by
  linear_combination (2*a*x)*h
end Ring

section Field
variable {K : Type*} [Field K]

theorem even_fermat_rational_map (k : ℕ) (x y i : K)
    (hx : x≠0) (hi : i^2 = -1)
    (h : x^(2*k)+y^(2*k)=1) :
    ((1+i*y^k)/x^k)^2=1+2*i*(y/x^2)^k := by
  calc
    _ = (1+i*y^k)^2/x^(2*k) := by rw [div_pow, mul_comm 2 k, pow_mul]
    _ = (x^(2*k)+2*i*y^k)/x^(2*k) := by rw [even_fermat_numerator k x y i hi h]
    _ = _ := by
      rw [div_pow, ← pow_mul]
      field_simp [hx] <;> ring

theorem collision_ratio_clear (u v z c : K) (hv : v≠0)
    (h : u+1/v=z*u+c/v) : (z-1)*(u*v)+c-1=0 := by
  calc
    _ = (z*u+c/v)*v-(u+1/v)*v := by field_simp [hv] <;> ring
    _ = 0 := by rw [← h, sub_self]

theorem collision_ratio_power (d r : ℕ) (u z c : K)
    (hu : u≠0) (hr : r≤d)
    (h : u^(d-r)+1/u^r=z*u^(d-r)+c/u^r) :
    (z-1)*u^d+c-1=0 := by
  have hh := collision_ratio_clear (u^(d-r)) (u^r) z c (pow_ne_zero _ hu) h
  rw [← pow_add, Nat.sub_add_cancel hr] at hh
  exact hh
end Field
end GSTNativeSingularContrastAlgebra
