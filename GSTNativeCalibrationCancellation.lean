import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! GST calibration: distinguish a small relative angular signal from
the absolute mass defect used by the original-X compactness argument.
The statements audit the numerical interface; they do not construct currents. -/

namespace GSTNativeCalibrationCancellation

/-- A fixed trace (or uniformly bounded trace) converts relative
calibration errors to absolute errors. -/
theorem absolute_le_of_relative
    (mass trace tol : ℚ)
    (htol' : tol < 1)
    (hrel : mass - trace ≤ tol * mass) :
    mass - trace ≤ tol * trace / (1 - tol) := by
  have hden : 0 < 1 - tol := by linarith
  apply (le_div_iff₀ hden).mpr
  nlinarith

/-- Subtract a calibrated background. The difference of the two defects
is exactly the mass cancellation cost, not merely the signed trace. -/
theorem peel_exact
    (totalMass residualMass cutMass totalTrace residualTrace : ℚ)
    (htrace : totalTrace = residualTrace + cutMass) :
    residualMass - residualTrace =
      (totalMass - totalTrace) + (residualMass + cutMass - totalMass) := by
  rw [htrace]
  ring

theorem peel_absolute_budget
    (totalMass residualMass cutMass totalTrace residualTrace err toll : ℚ)
    (htrace : totalTrace = residualTrace + cutMass)
    (hdefect : totalMass - totalTrace ≤ err)
    (hcancel : residualMass + cutMass - totalMass ≤ toll) :
    residualMass - residualTrace ≤ err + toll := by
  rw [peel_exact totalMass residualMass cutMass totalTrace residualTrace htrace]
  exact add_le_add hdefect hcancel

/-- An ample reservoir alone can drive the relative diagnostic below any
given positive tolerance without changing the absolute defect. -/
theorem relative_dilution_test
    (trace defect tol : ℚ) (htol : 0 < tol) (hdef : 0 ≤ defect) :
    ∃ shift : ℚ, 0 ≤ shift ∧
      0 < trace + shift + defect ∧
      defect < tol * (trace + shift + defect) ∧
      trace + shift + defect - (trace + shift) = defect := by
  let shift := |trace| + defect / tol + 1
  have hs : 0 ≤ shift := by dsimp [shift]; positivity
  have hx : 0 < trace + shift + defect := by
    have h₁ : -trace ≤ |trace| := neg_le_abs trace
    have h₂ : 0 ≤ defect / tol := div_nonneg hdef htol.le
    dsimp [shift]
    linarith
  refine ⟨shift, hs, hx, ?_, by ring⟩
  have h₁ : -trace ≤ |trace| := neg_le_abs trace
  have h₂ : tol * (defect / tol) = defect := by
    field_simp
  have h₃ : 0 ≤ tol * (trace + |trace| + defect) :=
    mul_nonneg htol.le (by linarith)
  dsimp [shift]
  nlinarith

/-- On a calibrated background carrier, t is the signed multiplicity
of the total current in that same orientation and a is the positive
multiplicity to be removed. The cancellation cost is twice the
background not covered by the positive part of the total current. -/
theorem peel_density (t a : ℚ) (ha : 0 ≤ a) :
    |t - a| + a - |t| = 2 * max 0 (a - max 0 t) := by
  by_cases ht : t ≤ 0
  · rw [abs_of_nonpos (sub_nonpos.mpr (ht.trans ha)), abs_of_nonpos ht,
      max_eq_left ht, sub_zero, max_eq_right ha]
    ring
  · have ht0 : 0 ≤ t := (lt_of_not_ge ht).le
    rw [abs_of_nonneg ht0, max_eq_right ht0]
    by_cases hta : t ≤ a
    · rw [abs_of_nonpos (sub_nonpos.mpr hta), max_eq_right (sub_nonneg.mpr hta)]
      ring
    · have hat : a ≤ t := (lt_of_not_ge hta).le
      rw [abs_of_nonneg (sub_nonneg.mpr hat), max_eq_left (sub_nonpos.mpr hat)]
      ring

/-- Numerical consequence of the determinant comparison for a smooth
common component with transverse GST determinantal first jet. -/
theorem normal_degree_bound
    (p r d t ampleDeg kernelDeg : ℚ)
    (hp : 1 ≤ p) (hample : 0 < ampleDeg) (hkernel : kernelDeg ≤ 0)
    (hdet : p * d * ampleDeg = r * t * ampleDeg + (1 - p) * kernelDeg) :
    r * t ≤ p * d := by
  have hterm : 0 ≤ (1 - p) * kernelDeg :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp) hkernel
  by_contra! h
  have hscaled := mul_lt_mul_of_pos_right h hample
  rw [hdet] at hscaled
  linarith

#print axioms normal_degree_bound
#print axioms peel_density
#print axioms absolute_le_of_relative
#print axioms peel_exact
#print axioms peel_absolute_budget
#print axioms relative_dilution_test

end GSTNativeCalibrationCancellation
