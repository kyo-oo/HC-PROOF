import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic
noncomputable section
namespace GSTNativeMixedResidueRow
variable {K V B : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V] [Finite B]
variable (L W : B → Type*) [∀ b,Field (L b)] [∀ b,Algebra K (L b)] [∀ b,AddCommGroup (W b)] [∀ b,Module K (W b)] [∀ b,Module (L b) (W b)] [∀ b,IsScalarTower K (L b) (W b)]
/-- Simultaneous choice of a new genuine row outside each site's
residue-field span, even with nonidentical residue fields. -/
theorem common_new_tangent_row (T : ∀ b,V→ₗ[K] W b) (U : ∀ b,Submodule (L b) (W b)) (h : ∀ b,∃ v, T b v ∉ U b) : ∃ v,∀ b,T b v ∉ U b := by
  let Q (b : B) : Submodule K V := ((U b).restrictScalars K).comap (T b)
  have hQ (b : B) : Q b ≠ ⊤ := by
    obtain ⟨v,hv⟩ := h b
    intro he
    have hmem : v ∈ Q b := by rw [he]; trivial
    exact hv hmem
  exact Submodule.exists_forall_notMem_of_forall_ne_top Q hQ
#print axioms common_new_tangent_row
end GSTNativeMixedResidueRow
