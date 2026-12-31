import GSTNativeFiniteChainCalibration
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The actual GST front/back simplex transport. It evaluates a
degree-r cochain on the genuine suffix and retains the genuine prefix.
The differential cancellation and all-degree dual-block comparison
remain separate geometric/combinatorial obligations. -/
noncomputable section
namespace GSTNativeActualCapPort
open CategoryTheory AlgebraicTopology Simplicial
open GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration
open scoped BigOperators

def frontPort (k r : ℕ) : SimplexCategory.mk k ⟶ SimplexCategory.mk (k+r) :=
  SimplexCategory.mkHom
    { toFun := fun j => ⟨j.val,by omega⟩
      monotone' := fun a b hab => hab }

def backPort (k r : ℕ) : SimplexCategory.mk r ⟶ SimplexCategory.mk (k+r) :=
  SimplexCategory.mkHom
    { toFun := fun j => ⟨k+j.val,by omega⟩
      monotone' := fun a b hab => by
        change k+a.val ≤ k+b.val
        exact Nat.add_le_add_left hab k }

def front (X : TopCat) (k r : ℕ) (s : Simplex X (k+r)) : Simplex X k :=
  (TopCat.toSSet.obj X).map (frontPort k r).op s

def back (X : TopCat) (k r : ℕ) (s : Simplex X (k+r)) : Simplex X r :=
  (TopCat.toSSet.obj X).map (backPort k r).op s

def capPort (X : TopCat) (k r : ℕ)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ) :
    (singularChainsOf X).X (k+r) →ₗ[ℚ] (singularChainsOf X).X k :=
  (Finsupp.linearCombination ℚ (fun s : Simplex X (k+r) =>
    β (simplexChain X r (back X k r s)) • simplexChain X k (front X k r s))).comp
      (simplexCoproductIso X (k+r)).toLinearEquiv.symm.toLinearMap

theorem cap_simplex (X : TopCat) (k r : ℕ)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ) (s : Simplex X (k+r)) :
    capPort X k r β (simplexChain X (k+r) s) =
      β (simplexChain X r (back X k r s)) • simplexChain X k (front X k r s) := by
  change Finsupp.linearCombination ℚ _
    ((simplexCoproductIso X (k+r)).toLinearEquiv.symm
      ((simplexCoproductIso X (k+r)).toLinearEquiv (Finsupp.single s 1))) = _
  rw [LinearEquiv.symm_apply_apply]
  simp

theorem cap_finite_chain (X : TopCat) (k r : ℕ)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ)
    (a : Simplex X (k+r) →₀ ℚ) :
    capPort X k r β (∑ s ∈ a.support,a s • simplexChain X (k+r) s) =
      ∑ s ∈ a.support,a s •
        (β (simplexChain X r (back X k r s)) • simplexChain X k (front X k r s)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,cap_simplex]

theorem cap_respects_front_support (X : TopCat) (k r : ℕ)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ)
    (a : Simplex X (k+r) →₀ ℚ)
    (S : Submodule ℚ ((singularChainsOf X).X k))
    (h : ∀ s∈a.support, β (simplexChain X r (back X k r s)) ≠ 0 →
        simplexChain X k (front X k r s) ∈ S) :
    capPort X k r β (∑ s ∈ a.support,a s • simplexChain X (k+r) s) ∈ S := by
  rw [cap_finite_chain]
  apply Submodule.sum_mem
  intro s hs
  apply S.smul_mem
  by_cases hz : β (simplexChain X r (back X k r s)) = 0
  · rw [hz,zero_smul]
    exact S.zero_mem
  · exact S.smul_mem _ (h s hs hz)

#print axioms cap_simplex
#print axioms cap_finite_chain
#print axioms cap_respects_front_support
end GSTNativeActualCapPort
