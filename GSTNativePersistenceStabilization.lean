import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativePersistenceStabilization

/-- The descending actual complement images of finite masks stabilize
at a single finite mask (existential, not an effective source theorem). -/
theorem finite_mask_minimum {I M:Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (P:Finset I→Submodule ℚ M) (hanti:Antitone P) :
    ∃ S:Finset I, ∀ T, P S≤P T := by
  classical
  let n := Nat.find (show ∃ n:ℕ,∃ S:Finset I, Module.finrank ℚ (P S)=n from ⟨_,∅,rfl⟩)
  obtain ⟨S,hS⟩ := Nat.find_spec (show ∃ n:ℕ,∃ S:Finset I, Module.finrank ℚ (P S)=n from ⟨_,∅,rfl⟩)
  refine ⟨S,?_⟩
  intro T
  have hle : P (S∪T)≤P S := hanti Finset.subset_union_left
  have hmin : n≤Module.finrank ℚ (P (S∪T)) :=
    Nat.find_min' _ ⟨S∪T,rfl⟩
  have hdim : Module.finrank ℚ (P S)≤Module.finrank ℚ (P (S∪T)) := by rw [hS]; exact hmin
  have he : P (S∪T)=P S := Submodule.eq_of_le_of_finrank_le hle hdim
  rw [←he]
  exact hanti Finset.subset_union_right

#print axioms finite_mask_minimum
end GSTNativePersistenceStabilization
