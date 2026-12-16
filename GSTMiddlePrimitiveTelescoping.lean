import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

open scoped BigOperators

namespace GSTMiddlePrimitiveTelescoping

variable {M : Type*} [AddCommGroup M]

/-- The adjacent signed contributions to the lifted middle class cancel. -/
theorem edge_cancel (a : ℕ → M) (r : ℕ) :
    (∑ i ∈ Finset.range r, (a i - a (i + 1))) = a 0 - a r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- No interior terms remain once both primitive endpoints are zero. -/
theorem edge_cancel_primitive (a : ℕ → M) (r : ℕ) (h₀ : a 0 = 0) (hr : a r = 0) :
    (∑ i ∈ Finset.range r, (a i - a (i + 1))) = 0 := by
  rw [edge_cancel, h₀, hr, sub_zero]

#print axioms edge_cancel_primitive

end GSTMiddlePrimitiveTelescoping
