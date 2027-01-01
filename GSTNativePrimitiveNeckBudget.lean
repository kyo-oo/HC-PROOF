import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativePrimitiveNeckBudget
theorem level_volume (M D p b v : ℝ) (hp : M-D ≤ 2*p) (hb : b ≤ 2*D) (hv : p ≤ v+b) : M-5*D ≤ 2*v := by linarith
theorem level_min_volume (M D p n b v w : ℝ) (hp : M-D ≤ 2*p) (hn : M-D ≤ 2*n) (hb : b ≤ 2*D) (hv : p ≤ v+b) (hw : n ≤ w+b) : M-5*D ≤ 2*min v w := by
  rcases le_total v w with hvw|hwv
  · simpa [min_eq_left hvw] using level_volume M D p b v hp hb hv
  · simpa [min_eq_right hwv] using level_volume M D n b w hn hb hw
theorem curvature_budget (M D h E : ℝ) (hh : 0 ≤ h) (hD : D ≤ M/10) (he : h*(M-5*D)/2 ≤ E) : h*M/4 ≤ E := by
  have hm : M/2 ≤ M-5*D := by linarith
  have hh' := mul_le_mul_of_nonneg_left hm hh
  linarith
end GSTNativePrimitiveNeckBudget
