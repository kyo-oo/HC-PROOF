import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open BigOperators

namespace GSTNativeUnequalSplit

def selfRead (q m a : ℚ) : ℚ := q*a*(a-m)
def crossRead (q a b : ℚ) : ℚ := q*a*b

theorem integral_self (q m a b : ℚ) :
    b^2*selfRead q m a - 2*a*b*crossRead q a b + a^2*selfRead q m b =
      -m*q*a*b*(a+b) := by
  unfold selfRead crossRead
  ring

theorem integral_cross (q m a c b : ℚ) :
    b^2*crossRead q a c - b*c*crossRead q a b - a*b*crossRead q c b + a*c*selfRead q m b =
      -m*q*a*c*b := by
  unfold selfRead crossRead
  ring

theorem normalized_self (q m a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    selfRead q m a / a^2 + selfRead q m b / b^2 - 2*crossRead q a b/(a*b) =
      -m*q*(1/a+1/b) := by
  unfold selfRead crossRead
  field_simp
  <;> ring

theorem normalized_cross (q m a c b : ℚ) (ha : a ≠ 0) (hc : c ≠ 0) (hb : b ≠ 0) :
    crossRead q a c/(a*c) - crossRead q a b/(a*b) - crossRead q c b/(c*b) + selfRead q m b/b^2 =
      -m*q/b := by
  unfold selfRead crossRead
  field_simp
  <;> ring

theorem fibre_row_sum (q m a rest : ℚ) (h : m=a+rest) :
    selfRead q m a + q*a*rest = 0 := by
  unfold selfRead
  rw [h]
  ring

theorem cleared_kernel {ι : Type*} [Fintype ι] (a x : ι → ℚ)
    (b : ℚ) (hb : 0 < b) (ha : ∀ i, 0 < a i)
    (h : ∀ i, b*x i + a i*(∑ j, x j) = 0) : ∀ i, x i=0 := by
  classical
  let S : ℚ := ∑ j, x j
  have hz : (∑ i, (b*x i + a i*S)) = 0 := by
    simp only [S, h, Finset.sum_const_zero]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hz
  change b*S + (∑ i, a i)*S = 0 at hz
  have hfact : (b + ∑ i, a i)*S = 0 := by
    rw [add_mul]
    exact hz
  have hsuma : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => le_of_lt (ha i))
  have hpos : 0 < b + ∑ i, a i := by linarith
  have hS : S = 0 := (mul_eq_zero.mp hfact).resolve_left (ne_of_gt hpos)
  intro i
  have hi : b*x i + a i*S=0 := h i
  rw [hS, mul_zero, add_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt hb)

end GSTNativeUnequalSplit
