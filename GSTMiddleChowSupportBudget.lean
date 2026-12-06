import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
Degree checks and finite reconstruction for the middle Chow source recipe.
Chow localization, resolutions, Hodge theory and canonical Gysin semantics
are the mathematical arguments in the research record, not axioms here.
-/

namespace GSTMiddleChowSupportBudget

/-- A right support of dimension at most p+1 can only see zero,
fundamental, or divisor contribution in middle-degree return. -/
theorem right_degree_budget (p d : ℤ) (h : d ≤ p + 1) :
    2 * (d - p) < 0 ∨ 2 * (d - p) = 0 ∨ 2 * (d - p) = 2 := by
  omega

/-- On a left support of the same size the input degree is either
above top, top, or twice the dimension minus two. -/
theorem left_codegree_budget (p d : ℤ) (h : d ≤ p + 1) :
    2 * d < 2 * p ∨ 2 * d = 2 * p ∨ 2 * d = 2 * p + 2 := by
  omega

variable {M H : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup H] [Module ℚ H]

/-- Push the finite list of actual source cycles through ONE cycle-class map. -/
theorem assemble (cl : M →ₗ[ℚ] H) (pieces : List M) (a : H)
    (ha : (pieces.map cl).sum = a) : cl pieces.sum = a := by
  suffices hs : ∀ l : List M, cl l.sum = (l.map cl).sum by
    rw [hs pieces, ha]
  intro l
  induction l with
  | nil => simp
  | cons z zs ih => simp [ih]

#print axioms right_degree_budget
#print axioms left_codegree_budget
#print axioms assemble

end GSTMiddleChowSupportBudget
