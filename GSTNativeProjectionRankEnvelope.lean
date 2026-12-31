import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Native exact Jacobian row rank certificate. A true left readback
on selected coordinate rows forces their full independent rank, without
any genericity or source class premise. -/
noncomputable section
namespace GSTNativeProjectionRankEnvelope
open scoped BigOperators
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype J] [DecidableEq J]

theorem exact_row_readback_independent
    (rows : I → V) (sel : J → I) (read : V →ₗ[K] (J → K))
    (h : ∀ j : J, read (rows (sel j)) = Pi.single j 1) :
    LinearIndependent K (rows ∘ sel) := by
  apply LinearIndependent.of_comp read
  have he : read ∘ (rows ∘ sel) = Pi.basisFun K J := by
    funext j
    rw [Pi.basisFun_apply]
    exact h j
  rw [he]
  exact (Pi.basisFun K J).linearIndependent

theorem exact_row_readback_rank [Module.Finite K V]
    (rows : I → V) (sel : J → I) (read : V →ₗ[K] (J → K))
    (h : ∀ j : J, read (rows (sel j)) = Pi.single j 1) :
    Fintype.card J ≤ Module.finrank K (Submodule.span K (Set.range rows)) := by
  rw [← finrank_span_eq_card (exact_row_readback_independent rows sel read h)]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro x ⟨j, rfl⟩
  exact ⟨sel j, rfl⟩

#print axioms exact_row_readback_independent
#print axioms exact_row_readback_rank
end GSTNativeProjectionRankEnvelope
