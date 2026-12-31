import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
open scoped BigOperators

/-!
# Native GST split-bank Gram leaves
Extends the separated-product receipt in GSTNativeLocalExcessBranch:11–43
at 9f4db26. The geometric axis equalities and normal-section counts are
independent obligations; this file proves their exact algebraic consequences.
Research draft, not yet compiled.
-/
namespace GSTNativeSplitGram

theorem matched_step (D d E e R M : ℚ) (hD : D ≠ 0) (hd : d ≠ 0)
    (h : M + E * (D - d) * e / D * (1 - R) = E * e) :
    M = E * d * e / D * (1 - R * (1 - D / d)) := by
  calc
    M = E * e - E * (D - d) * e / D * (1 - R) := by linarith only [h]
    _ = _ := by field_simp [hD, hd] <;> ring

theorem cyclic_contrast (r a b A : ℚ) (hr : r ≠ 0)
    (ha : a = (1 + (r - 1) * A) / r)
    (hrow : a + (r - 1) * b = 1) (hr1 : r - 1 ≠ 0) :
    b = (1 - A) / r ∧ a - b = A := by
  have hmul : r * a = 1 + (r - 1) * A := by
    rw [ha]
    field_simp [hr] <;> ring
  have hcancel : (r - 1) * (b * r - (1 - A)) = 0 := by
    linear_combination r * hrow - hmul
  have hzero := (mul_eq_zero.mp hcancel).resolve_left hr1
  have hb : b = (1 - A) / r := by
    apply (eq_div_iff hr).2
    linarith only [hzero]
  refine ⟨hb, ?_⟩
  rw [ha, hb]
  field_simp [hr] <;> ring

theorem gram_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b A : ℚ) (v : ι → ℚ) (i : ι) :
    (∑ j, (b + if j = i then A else 0) * v j) =
      b * (∑ j, v j) + A * v i := by
  have hd : (∑ j, if j = i then A * v j else 0) = A * v i := by
    classical
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [hji]
    · simp
  calc
    _ = ∑ j, (b * v j + if j = i then A * v j else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j = i <;> simp [h, add_mul]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd]

theorem contrast_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b A : ℚ) (hA : A ≠ 0) (v : ι → ℚ) (hv : ∑ i, v i = 0)
    (h : ∀ i, (∑ j, (b + if j = i then A else 0) * v j) = 0) : v = 0 := by
  funext i
  have hi := h i
  rw [gram_action, hv, mul_zero, zero_add] at hi
  exact (mul_eq_zero.mp hi).resolve_left hA

theorem weighted_kernel_constant {ι : Type*} [Fintype ι]
    (D : ℚ) (hD : D ≠ 0) (d v : ι → ℚ)
    (hd : ∀ i, d i ≠ 0)
    (h : ∀ i, d i * ((∑ j, d j * v j) - D * v i) = 0) :
    ∀ i k, v i = v k := by
  intro i k
  have hi := (mul_eq_zero.mp (h i)).resolve_left (hd i)
  have hk := (mul_eq_zero.mp (h k)).resolve_left (hd k)
  have hh : D * (v i - v k) = 0 := by
    linear_combination hk - hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hD)

end GSTNativeSplitGram
