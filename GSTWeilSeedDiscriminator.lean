import GSTQuadraticBlockOrbit
import Mathlib.Tactic.Linarith

/-! A coordinate test for the existing [2+i] GST block.
The basis is (ambient b, exceptional e, T e). This arithmetic is not
a construction of a cycle representing the exceptional seed. -/

namespace GSTWeilSeedDiscriminator

/-- Expanded determinant of the three Krylov columns for an arbitrary
seed (a,b,c), using the exact coefficients of span_of_weil_discriminator. -/
def krylovDet (a b c : ℚ) : ℚ :=
  a * ((-625*c)*(-14*b-429*c) - (-625*b+8750*c)*(b-14*c)) -
  (25*a) * (b*(-14*b-429*c) - (-625*b+8750*c)*c) +
  (625*a) * (b*(b-14*c) - (-625*c)*c)

theorem krylovDet_factor (a b c : ℚ) :
    krylovDet a b c = 1600*a*((b-7*c)^2+576*c^2) := by
  unfold krylovDet
  ring

/-- Exact seed criterion over Q, without any fixed choice of seed. -/
theorem krylovDet_ne_zero_iff (a b c : ℚ) :
    krylovDet a b c ≠ 0 ↔ a ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0) := by
  rw [krylovDet_factor]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro ha
      exact h (by simp [ha])
    · by_cases hb : b = 0
      · right
        intro hc
        exact h (by simp [hb, hc])
      · exact Or.inl hb
  · rintro ⟨ha, hbc⟩
    apply mul_ne_zero (mul_ne_zero (by norm_num) ha)
    intro h
    have hc : c = 0 := by nlinarith [sq_nonneg (b-7*c), sq_nonneg c]
    have hb : b = 0 := by
      rw [hc] at h
      nlinarith [sq_nonneg b]
    rcases hbc with hbc | hbc
    · exact hbc hb
    · exact hbc hc

#print axioms krylovDet_factor
#print axioms krylovDet_ne_zero_iff

end GSTWeilSeedDiscriminator
