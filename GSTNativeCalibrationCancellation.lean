import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega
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

/-- The two Chern moments of a transverse equal-degree cut rule out
several candidates that pass the determinant-degree check alone. -/
theorem normal_second_moment
    (p r d t k : ℚ)
    (h₁ : p * (d + k) - k = r * t)
    (h₂ : p * (d + k)^2 - k^2 = r * t^2) :
    p * d^2 = r * (r - p + 1) * t^2 := by
  have h : (p * (d + k) - k)^2 - p * d^2 =
      (p - 1) * (p * (d + k)^2 - k^2) := by ring
  rw [h₁, h₂] at h
  nlinarith only [h]

/-- In codimension two the second moment forces the transverse
background to use the entire ample contribution, at every rank. -/
theorem codim_two_uses_entire_background
    (r d t k : ℚ)
    (h₁ : 2 * (d + k) - k = r * t)
    (h₂ : 2 * (d + k)^2 - k^2 = r * t^2) :
    d^2 = (r * (r - 1) / 2) * t^2 := by
  have h := normal_second_moment 2 r d t k h₁ h₂
  nlinarith only [h]

/-- If the third Chern moment is also pure, the two normal roots can
match the twist moments only at minimal rank. -/
theorem pure_three_moments_force_minimal_rank
    (p r x y t : ℚ) (hr : 0 < r) (ht : 0 < t) (hpr : p ≤ r) (hy : y ≤ 0)
    (h₁ : p * x - y = r * t)
    (h₂ : p * x^2 - y^2 = r * t^2)
    (h₃ : p * x^3 - y^3 = r * t^3) :
    x = t ∧ y = 0 ∧ r = p := by
  have hrec : p * x^3 - y^3 =
      (x + y) * (p * x^2 - y^2) - x * y * (p * x - y) := by ring
  rw [h₁, h₂, h₃] at hrec
  have hzero : (r * t) * ((t - x) * (t - y)) = 0 := by nlinarith only [hrec]
  have hx0 : t - x = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero hr.ne' ht.ne'))).resolve_right (sub_pos.mpr (hy.trans_lt ht)).ne'
  have hx := (sub_eq_zero.mp hx0).symm
  subst x
  have hsmall : p * t^2 ≤ r * t^2 := mul_le_mul_of_nonneg_right hpr (sq_nonneg _)
  have hy2 : y^2 = 0 := by nlinarith only [hsmall, h₂, sq_nonneg y]
  have hy0 : y = 0 := by simpa using hy2
  subst y
  have hrt : (r - p) * t = 0 := by nlinarith only [h₁]
  exact ⟨rfl, rfl, sub_eq_zero.mp ((mul_eq_zero.mp hrt).resolve_right ht.ne')⟩

open scoped BigOperators in
/-- At virtual rank p-1 every lower term in the degree-p Chern twist
vanishes. The final top coefficient has its separate coefficient one. -/
theorem twist_at_pred_rank (p : ℕ) (c : ℕ → ℚ) (l : ℚ) :
    c p + ∑ i ∈ Finset.range p,
      ((p - 1 - i).choose (p - i) : ℚ) * c i * l^(p - i) = c p := by
  have hs : (∑ i ∈ Finset.range p,
      ((p - 1 - i).choose (p - i) : ℚ) * c i * l^(p - i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : i < p := Finset.mem_range.mp hi
    have hc : p - 1 - i < p - i := by omega
    simp [Nat.choose_eq_zero_of_lt hc]
  rw [hs, add_zero]

/-- If the transverse normal top Chern comparison holds for an
ambient-class background, its ambient contribution is the entire budget. -/
theorem normal_top_consumes_ambient_budget
    (background total degree : ℚ)
    (hback : background ≠ 0) (hdegree : degree ≠ 0)
    (h : background * background * degree = background * total * degree) :
    background = total := by
  have hz : (background * degree) * (background - total) = 0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hback hdegree))

#print axioms twist_at_pred_rank
#print axioms normal_top_consumes_ambient_budget
#print axioms normal_second_moment
#print axioms codim_two_uses_entire_background
#print axioms pure_three_moments_force_minimal_rank
#print axioms normal_degree_bound
#print axioms peel_density
#print axioms absolute_le_of_relative
#print axioms peel_exact
#print axioms peel_absolute_budget
#print axioms relative_dilution_test

end GSTNativeCalibrationCancellation
