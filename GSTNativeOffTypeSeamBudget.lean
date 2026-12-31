import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeOffTypeSeamBudget
theorem sharp_square_bound (M D J P Q : ℝ) (hM : 0 ≤ M)
    (hcs : P^2 ≤ M*Q) (hpoint : Q ≤ 2*D-J)
    (hjensen : D^2 ≤ M*J) : P^2 ≤ D*(2*M-D) := by
  calc
    P^2 ≤ M*Q := hcs
    _ ≤ M*(2*D-J) := mul_le_mul_of_nonneg_left hpoint hM
    _ ≤ D*(2*M-D) := by nlinarith
theorem sharp_uniform_deficit (P M D B : ℝ) (hB : 0 < B)
    (hMB : M ≤ B) (hD : 0 ≤ D) (h : P^2 ≤ D*(2*M-D)) :
    P^2/(2*B) ≤ D := by
  apply (div_le_iff₀ (by linarith : 0 < 2*B)).2
  have hle := mul_le_mul_of_nonneg_right hMB hD
  nlinarith [sq_nonneg D]
theorem general_uniform_deficit (P L M D B : ℝ) (hL : 0 < L)
    (hB : 0 < B) (hMB : M ≤ B) (hD : 0 ≤ D)
    (h : P^2 ≤ L*M*D) : P^2/(L*B) ≤ D := by
  apply (div_le_iff₀ (mul_pos hL hB)).2
  rw [mul_comm D]
  calc
    P^2 ≤ L*M*D := h
    _ ≤ L*B*D := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMB hL.le) hD
theorem no_zero_deficit (P L M D : ℝ) (hP : P ≠ 0)
    (hD : 0 ≤ D) (h : P^2 ≤ L*M*D) : 0 < D := by
  by_contra! hn
  have he : D = 0 := le_antisymm hn hD
  rw [he, mul_zero] at h
  have hp : 0 < P^2 := sq_pos_of_ne_zero hP
  linarith
end GSTNativeOffTypeSeamBudget
