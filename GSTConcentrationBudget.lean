import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-! Finite arithmetic for the GST calibration concentration test. The use of a
measure, Siu decomposition and limit passage are separate geometric steps. -/

open scoped BigOperators

namespace GSTConcentrationBudget

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem covered_mass_bound {ι : Type*} (s : Finset ι) (mass : ι → R)
    (captured exceptional radius density budget : R) (d : ℕ)
    (ha : 0 ≤ density)
    (hcover : captured ≤ exceptional + ∑ i ∈ s, mass i)
    (hball : ∀ i ∈ s, mass i ≤ density * (2 * radius)^d)
    (hcount : (s.card : R) * radius^d ≤ budget) :
    captured ≤ exceptional + density * 2^d * budget := by
  calc
    captured ≤ exceptional + ∑ i ∈ s, mass i := hcover
    _ ≤ exceptional + ∑ _i ∈ s, density * (2 * radius)^d :=
      add_le_add (le_refl exceptional) (Finset.sum_le_sum hball)
    _ = exceptional + density * 2^d * ((s.card : R) * radius^d) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_pow]
      ring
    _ ≤ exceptional + density * 2^d * budget :=
      add_le_add (le_refl exceptional) (mul_le_mul_of_nonneg_left hcount
        (mul_nonneg ha (pow_nonneg (show (0 : R) ≤ 2 by exact zero_le_two) d)))

theorem smooth_mass_at_dimension_gap (radius ballCount C B : R) (d gap : ℕ)
    (hr : 0 ≤ radius) (hb : 0 ≤ B)
    (hcount : ballCount * radius^d ≤ C) :
    ballCount * (B * radius^(d + gap)) ≤ B * C * radius^gap := by
  have hf : 0 ≤ B * radius^gap := mul_nonneg hb (pow_nonneg hr _)
  calc
    ballCount * (B * radius^(d + gap)) =
        (B * radius^gap) * (ballCount * radius^d) := by rw [pow_add]; ring
    _ ≤ (B * radius^gap) * C := mul_le_mul_of_nonneg_left hcount hf
    _ = B * C * radius^gap := by ring

#print axioms covered_mass_bound
#print axioms smooth_mass_at_dimension_gap

end GSTConcentrationBudget
