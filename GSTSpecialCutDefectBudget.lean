import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Arithmetic and linear checks for the special-cut source obstruction.
This does not formalize its blowup, weak Lefschetz or local geometry. -/

namespace GSTSpecialCutDefectBudget

theorem conormal_rank_drop_coefficient (p d : ℚ) :
    ((p + 1) * p / 2 - (p + 1) * d + d^2) -
      (p - 1) * (p + 1 - d) + p * (p - 1) / 2 = (d - 1)^2 := by
  ring

theorem primitive_self_pairing (d v : ℚ) (hd : d ≠ 0) :
    (1 - v) / d - 2 / d + d * (1 / d)^2 = -v / d := by
  field_simp
  ring

theorem cubic_plane_checkpoint :
    ((3 : ℚ) - 1)^2 = 4 ∧
      ((1 - (1 - 3)^3) / 3 : ℚ) - 1 / 3 = 8 / 3 := by
  norm_num

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem inherited_span_cannot_detect (read : V →ₗ[ℚ] ℚ) (known : Set V)
    (h : ∀ z ∈ known, read z = 0) (x : V) (hx : x ∈ Submodule.span ℚ known) :
    read x = 0 := by
  have hb : Submodule.span ℚ known ≤ LinearMap.ker read :=
    Submodule.span_le.mpr fun z hz => LinearMap.mem_ker.mpr (h z hz)
  exact LinearMap.mem_ker.mp (hb hx)

#print axioms conormal_rank_drop_coefficient
#print axioms primitive_self_pairing
#print axioms cubic_plane_checkpoint
#print axioms inherited_span_cannot_detect

end GSTSpecialCutDefectBudget
