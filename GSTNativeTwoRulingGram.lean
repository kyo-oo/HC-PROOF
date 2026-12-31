import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace GSTNativeTwoRulingGram

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two actual split ruling banks have Gram blocks J-dI and I. -/
def readV (d : ℚ) (a b : I → ℚ) (i : I) : ℚ :=
  (∑ j, a j) - d * a i + b i

def readH (d : ℚ) (a b : I → ℚ) (i : I) : ℚ :=
  (∑ j, b j) - d * b i + a i

/-- Exact two-bank kernel theorem, on zero-sum contrasts.
The actual intersection and cobordism receipts remain geometric obligations. -/
theorem contrast_kernel (d : ℚ) (hd : 1 < d) (a b : I → ℚ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (hv : ∀ i, readV d a b i = 0)
    (hh : ∀ i, readH d a b i = 0) :
    a = 0 ∧ b = 0 := by
  have hd2 : d^2 - 1 ≠ 0 := by nlinarith
  constructor
  · funext i
    have hvi := hv i
    have hhi := hh i
    rw [readV, ha, zero_sub] at hvi
    rw [readH, hb, zero_sub] at hhi
    have hmul : (d^2 - 1) * a i = 0 := by
      linear_combination -d * hvi - hhi
    exact (mul_eq_zero.mp hmul).resolve_left hd2
  · funext i
    have hvi := hv i
    have hhi := hh i
    rw [readV, ha, zero_sub] at hvi
    rw [readH, hb, zero_sub] at hhi
    have hmul : (d^2 - 1) * b i = 0 := by
      linear_combination -d * hhi - hvi
    exact (mul_eq_zero.mp hmul).resolve_left hd2

/-- Pointwise negative Gram energy of the two zero-sum banks. -/
theorem contrast_energy (d a b : ℚ) :
    -d * a^2 - d * b^2 + 2 * a * b =
      -(d - 1) * (a^2 + b^2) - (a - b)^2 := by ring

theorem contrast_energy_neg (d a b : ℚ) (hd : 1 < d)
    (hn : a ≠ 0 ∨ b ≠ 0) :
    -d * a^2 - d * b^2 + 2 * a * b < 0 := by
  rw [contrast_energy]
  have hs : 0 < a^2 + b^2 := by
    rcases hn with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  have ht : 0 < (d - 1) * (a^2 + b^2) := mul_pos (sub_pos.mpr hd) hs
  nlinarith [sq_nonneg (a-b)]

end GSTNativeTwoRulingGram
