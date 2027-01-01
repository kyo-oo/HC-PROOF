import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Module
open scoped BigOperators
noncomputable section
namespace GSTNativeHodgeTangentType
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
theorem overfull_tangent_zero [Module.Finite K V]
    {a : ℕ} (f : AlternatingMap K V W (Fin a))
    (h : Module.finrank K V < a) (v : Fin a → V) : f v = 0 := by
  apply f.map_linearDependent
  intro hv
  have hcard := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  exact (not_le_of_gt h) hcard
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem typed_annihilator
    (A : I → Submodule K V) (B : I → Submodule K W)
    (pair : V →ₗ[K] W →ₗ[K] K) (target : I)
    (x : V) (comp : I → V)
    (hcomp : ∀ j, comp j ∈ A j) (hsum : x = ∑ j, comp j)
    (hortho : ∀ i j, i ≠ j → ∀ u ∈ A i, ∀ v ∈ B j, pair u v = 0)
    (hnd : ∀ j u, u ∈ A j → (∀ v ∈ B j, pair u v = 0) → u = 0)
    (hread : ∀ j, j ≠ target → ∀ v ∈ B j, pair x v = 0) : x ∈ A target := by
  have hz : ∀ j, j ≠ target → comp j = 0 := by
    intro j hj
    apply hnd j (comp j) (hcomp j)
    intro v hv
    have he := hread j hj v hv
    rw [hsum, map_sum, LinearMap.sum_apply] at he
    rw [Finset.sum_eq_single j] at he
    · exact he
    · intro b hb hbj
      exact hortho b j hbj (comp b) (hcomp b) v hv
    · simp
  rw [hsum, Finset.sum_eq_single target]
  · exact hcomp target
  · intro b hb hbt
    exact hz b hbt
  · simp
#print axioms overfull_tangent_zero
#print axioms typed_annihilator
end GSTNativeHodgeTangentType
