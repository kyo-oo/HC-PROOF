import GSTNativeScreenedPencilEncoder
import GSTNativePaddedPencilScreen

/-! The screened actual pulse has precisely the original finite union of
bank closures, not merely a subset. Genuine nonzero stalk lengths certify
each designated generic point lies in the actual ideal-sheaf support. -/
namespace GSTNativePencilExactSupport
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeScreenedPencilEncoder GSTNativePulseCycleAssembly
open GSTNativePaddedPencilScreen
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
noncomputable section
universe u
variable {K σ : Type u} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{u}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {f : X ⟶ Spec (.of K)} [Smooth f]
variable {S : Finset X} {c : S → K}

theorem bank_mem_support (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t : K) (x : S) :
    (x : X) ∈ (P.pulse θ t).support := by
  by_contra h
  have hzero := stalkLength_off_support (P.pulse θ t) x h
  rw [P.stalk_weights θ t x] at hzero
  split at hzero <;> simp_all

theorem bank_closure_le_support (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t : K) :
    (⋃ x ∈ S, closure ({x} : Set X)) ⊆ ((P.pulse θ t).support : Set X) := by
  apply Set.iUnion₂_subset
  intro x hx
  apply closure_minimal _ (P.pulse θ t).support.2
  intro y hy
  have he : y = x := Set.mem_singleton_iff.mp hy
  subst y
  exact bank_mem_support P θ t ⟨x,hx⟩

theorem exact_screened_support (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t₀ t : K) (hs : P.Screened θ t₀)
    (ht : t ∈ Set.insert t₀ (Set.range c)) :
    ((P.pulse θ t).support : Set X) = ⋃ x ∈ S, closure ({x} : Set X) :=
  Set.Subset.antisymm (hs t ht) (bank_closure_le_support P θ t)

#print axioms exact_screened_support
end
end GSTNativePencilExactSupport
