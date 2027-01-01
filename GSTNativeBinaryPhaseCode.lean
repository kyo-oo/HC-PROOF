import GSTNativeCorrelatedPhaseTrace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace GSTNativeBinaryPhaseCode
open scoped BigOperators
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G]
def sign (a : ZMod 2) : ℚ := if a=0 then 1 else -1
theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  fin_cases a <;> fin_cases b
  · change sign (0+0) = sign 0 * sign 0
    simp [sign]
  · change sign (0+1) = sign 0 * sign 1
    simp [sign]
  · change sign (1+0) = sign 1 * sign 0
    simp [sign]
  · change sign (1+1) = sign 1 * sign 1
    have h : (1:ZMod 2)+1=0 := by decide
    rw [h]
    simp [sign]
theorem phase_trace_of_nonzero (c : G →+ ZMod 2) (h : ∃ u : G, c u ≠ 0) :
    (∑ g : G, sign (c g)) = 0 := by
  obtain ⟨u,hu⟩ := h
  let e : G ≃ G := Equiv.addRight u
  apply GSTNativeCorrelatedPhaseTrace.nontrivial_character_trace_zero
    (fun g => sign (c g)) e (-1) (by norm_num)
  intro g
  change sign (c (g+u)) = -1 * sign (c g)
  rw [map_add, sign_add]
  simp [sign,hu,mul_comm]
theorem phase_trace_of_zero (c : G →+ ZMod 2) (h : ∀ g, c g=0) :
    (∑ g : G, sign (c g)) = (Fintype.card G : ℚ) := by simp [sign,h]
theorem phase_trace_exact (c : G →+ ZMod 2) :
    (∑ g : G, sign (c g)) = if ∀ g, c g=0 then (Fintype.card G : ℚ) else 0 := by
  classical
  by_cases h : ∀ g, c g=0
  · rw [if_pos h,phase_trace_of_zero c h]
  · rw [if_neg h]
    exact phase_trace_of_nonzero c (not_forall.mp h)
end
end GSTNativeBinaryPhaseCode
