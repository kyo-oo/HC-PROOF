/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W38)

Telescope-debt law for a detector that is blind to the native image (task E.38).

Abstract content of the repository statements audited in
`research/glm/session-037/W38-circularity-audit.md`: a detector `q` that vanishes on the
whole native image of `cl` cannot see the subtraction of old packets `Z 0, …, Z (n-1)`
from a Hodge class `α`. The residual reading `q (α - ∑ i < n, cl (Z i))` is `q α` at every
depth `n`, so proving "extinction of the residual" for such a detector is exactly proving
`q α = 0`, which contradicts `q α ≠ 0`. Conversely the supply hypothesis
`∃ c, q (cl c) ≠ 0` already IS the acceptance conclusion, for every `α` with `q α ≠ 0`,
with no geometry entering; it is the negation of blindness and can never follow from it.

Mathlib-only (v4.33.0-rc2), no repository imports. Never compiled in this sandbox.
-/
import Mathlib

namespace GLMS37W38

variable {C F : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup F] [Module ℚ F]

/-- (a) A detector blind to the whole native image cannot see the subtraction of old
packets: the residual reading never changes. -/
theorem blind_subtraction_seq (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (α : F) (Z : ℕ → C)
    (hblind : ∀ c, q (cl c) = 0) (n : ℕ) :
    q (α - ∑ i ∈ Finset.range n, cl (Z i)) = q α := by
  rw [map_sub, map_sum]
  simp only [hblind, Finset.sum_const_zero, sub_zero]

/-- The telescope step: subtracting the next packet leaves the reading unchanged. -/
theorem blind_telescope_step (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (α : F) (Z : ℕ → C)
    (hblind : ∀ c, q (cl c) = 0) (n : ℕ) :
    q (α - ∑ i ∈ Finset.range (n + 1), cl (Z i)) =
      q (α - ∑ i ∈ Finset.range n, cl (Z i)) := by
  rw [blind_subtraction_seq cl q α Z hblind (n + 1),
    blind_subtraction_seq cl q α Z hblind n]

/-- (b) For a blind detector, extinction of the residual at every depth is exactly `q α = 0`. -/
theorem extinction_iff_blind (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (α : F) (Z : ℕ → C)
    (hblind : ∀ c, q (cl c) = 0) :
    (∀ n, q (α - ∑ i ∈ Finset.range n, cl (Z i)) = 0) ↔ q α = 0 := by
  constructor
  · intro h
    have h0 := h 0
    rw [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
    exact h0
  · intro h n
    rw [blind_subtraction_seq cl q α Z hblind n, h]

/-- Consequence of (b): a blind detector with `q α ≠ 0` never sees the residual extinct. -/
theorem residual_never_extinct (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (α : F) (Z : ℕ → C)
    (hblind : ∀ c, q (cl c) = 0) (hα : q α ≠ 0) (n : ℕ) :
    q (α - ∑ i ∈ Finset.range n, cl (Z i)) ≠ 0 := by
  rw [blind_subtraction_seq cl q α Z hblind n]
  exact hα

/-- (c) The supply hypothesis `∃ c, q (cl c) ≠ 0` IS the acceptance conclusion at `α`, for
EVERY `α` with `q α ≠ 0`, without any geometry. Any chain that assumes this supply for the
wanted detector `q` and then derives acceptance from it is circular. -/
theorem supply_is_conclusion (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ)
    (hs : ∃ c, q (cl c) ≠ 0) : ∀ α, q α ≠ 0 → ∃ c, q (cl c) ≠ 0 := fun _ _ => hs

/-- A blind detector has no supply at all: supply is the negation of blindness. -/
theorem blind_has_no_supply (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ)
    (hblind : ∀ c, q (cl c) = 0) : ¬ ∃ c, q (cl c) ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := h
  exact hc (hblind c)

#print axioms blind_subtraction_seq
#print axioms blind_telescope_step
#print axioms extinction_iff_blind
#print axioms residual_never_extinct
#print axioms supply_is_conclusion
#print axioms blind_has_no_supply

end GLMS37W38
