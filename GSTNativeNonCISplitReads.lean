import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Basic

namespace GSTNativeNonCISplitReads

def segreGram (D : ℤ) : ℤ := -3*D^3+13*D^2-19*D+9

theorem segre_factor (D : ℤ) : segreGram D = -(D-1)*(3*(D-2)^2+2*(D-2)+1) := by
  unfold segreGram
  ring

theorem segre_negative (D : ℤ) (hD : 2 ≤ D) : segreGram D < 0 := by
  rw [segre_factor]
  have h1 : 0 < D-1 := by omega
  have h2 : 0 < 3*(D-2)^2+2*(D-2)+1 := by nlinarith [sq_nonneg (D-2)]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr h1) h2

def veroneseGram (D : ℤ) : ℤ := 4*D^2-14*D+16

theorem veronese_square (D : ℤ) : 4*veroneseGram D = (4*D-7)^2+15 := by
  unfold veroneseGram
  ring

theorem veronese_positive (D : ℤ) : 0 < veroneseGram D := by
  have h := veronese_square D
  nlinarith [sq_nonneg (4*D-7)]

end GSTNativeNonCISplitReads
