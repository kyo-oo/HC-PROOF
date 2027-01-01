import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Set.Function

/-! Exact combinatorial separation of prefix and suffix flag vertices.
The actual affine simplex comparison additionally uses its genuine
barycentric coordinate map, not arbitrary labels. -/
namespace GSTNativeDualFlagBlockSets
open Equiv

def blockPermutation (a b:ℕ) (p:Equiv.Perm (Fin a))
    (q:Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a+b)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr p q)

theorem block_apply_left (a b:ℕ) (σ:Equiv.Perm (Fin (a+b)))
    (p:Equiv.Perm (Fin a)) (q:Equiv.Perm (Fin b)) (i:Fin a) :
    (σ * blockPermutation a b p q) (Fin.castAdd b i) =
      σ (Fin.castAdd b (p i)) := by
  simp [blockPermutation,Equiv.Perm.mul_apply]

theorem block_apply_right (a b:ℕ) (σ:Equiv.Perm (Fin (a+b)))
    (p:Equiv.Perm (Fin a)) (q:Equiv.Perm (Fin b)) (j:Fin b) :
    (σ * blockPermutation a b p q) (Fin.natAdd a j) =
      σ (Fin.natAdd a (q j)) := by
  simp [blockPermutation,Equiv.Perm.mul_apply]

/-- Initial partial vertex sets depend only on the prefix ordering. -/
theorem block_partial_prefix (a b:ℕ) (σ:Equiv.Perm (Fin (a+b)))
    (p:Equiv.Perm (Fin a)) (q q':Equiv.Perm (Fin b)) (T:Set (Fin a)) :
    (fun i=> (σ * blockPermutation a b p q) (Fin.castAdd b i)) '' T =
      (fun i=> (σ * blockPermutation a b p q') (Fin.castAdd b i)) '' T := by
  simp only [block_apply_left]

/-- The whole prefix vertex set is independent of every ordering. -/
theorem block_full_prefix (a b:ℕ) (σ:Equiv.Perm (Fin (a+b)))
    (p:Equiv.Perm (Fin a)) (q:Equiv.Perm (Fin b)) :
    Set.range (fun i=> (σ * blockPermutation a b p q) (Fin.castAdd b i)) =
      Set.range (fun i=> σ (Fin.castAdd b i)) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨p i,(block_apply_left a b σ p q i).symm⟩
  · rintro ⟨i,rfl⟩
    refine ⟨p.symm i,?_⟩
    change (σ * blockPermutation a b p q) (Fin.castAdd b (p.symm i)) = σ (Fin.castAdd b i)
    rw [block_apply_left,p.apply_symm_apply]

/-- Appending any suffix initial subset to the full prefix produces
the same vertex set irrespective of the order inside the prefix. -/
theorem block_suffix_set_independent (a b:ℕ) (σ:Equiv.Perm (Fin (a+b)))
    (p p':Equiv.Perm (Fin a)) (q:Equiv.Perm (Fin b)) (T:Set (Fin b)) :
    Set.range (fun i=> (σ * blockPermutation a b p q) (Fin.castAdd b i)) ∪
      (fun j=> (σ * blockPermutation a b p q) (Fin.natAdd a j)) '' T =
    Set.range (fun i=> (σ * blockPermutation a b p' q) (Fin.castAdd b i)) ∪
      (fun j=> (σ * blockPermutation a b p' q) (Fin.natAdd a j)) '' T := by
  rw [block_full_prefix,block_full_prefix]
  simp only [block_apply_right]

#print axioms block_partial_prefix
#print axioms block_full_prefix
#print axioms block_suffix_set_independent
end GSTNativeDualFlagBlockSets
