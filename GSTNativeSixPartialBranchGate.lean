import GSTNativePartialRamificationGate
import Mathlib.Tactic
noncomputable section
namespace GSTNativeSixPartialBranchGate
open scoped BigOperators
open GSTNativePartialRamificationGate
def group (i : Fin 4) (j : Fin 6) : ℕ := if i.val < 2 then j.val % 2 else j.val % 3
def Edge (x y : Fin 6) : Prop := ∃ i, group i x = group i y
theorem every_phase_to_zero (v : Fin 6) : Relation.ReflTransGen Edge v 0 := by
  fin_cases v
  · exact Relation.ReflTransGen.refl
  · have h1 : Edge 1 3 := ⟨0, by decide⟩
    have h2 : Edge 3 0 := ⟨2, by decide⟩
    exact (Relation.ReflTransGen.single h1).tail h2
  · exact Relation.ReflTransGen.single ⟨0, by decide⟩
  · exact Relation.ReflTransGen.single ⟨2, by decide⟩
  · exact Relation.ReflTransGen.single ⟨0, by decide⟩
  · have h1 : Edge 5 3 := ⟨0, by decide⟩
    have h2 : Edge 3 0 := ⟨2, by decide⟩
    exact (Relation.ReflTransGen.single h1).tail h2
theorem all_signed_phase_transport (w : Fin 6 → ℚ) (h : ∑ j, w j = 0) :
    w ∈ ⨆ i, gateKernel group i :=
  all_zero_sum_in_total_gate group 0 every_phase_to_zero w h
theorem no_single_gate_is_total (i : Fin 4) : ∃ x y : Fin 6, group i x ≠ group i y := by
  fin_cases i <;> exact ⟨0,1,by decide⟩
end GSTNativeSixPartialBranchGate
