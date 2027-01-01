import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace GSTNativeFlagRankRectangle
open scoped BigOperators
def rank (w : ℕ → ℕ) (h d : ℕ) : ℤ := ∑ p ∈ Finset.range h, if w p ≤ d then 1 else 0
def swapLabels (w : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ := fun p => if p=i then w j else if p=j then w i else w p
theorem swap_rank (w : ℕ → ℕ) (i j h d : ℕ) (hij : i<j) (hinv : w j<w i) :
    rank (swapLabels w i j) h d = rank w h d + (if i<h ∧ h≤j ∧ w j≤d ∧ d<w i then 1 else 0) := by
  classical
  let c : ℤ := (if w j≤d then 1 else 0) - (if w i≤d then 1 else 0)
  have hsum : rank (swapLabels w i j) h d = rank w h d + (if i<h then c else 0) - (if j<h then c else 0) := by
    unfold rank
    calc
      _ = ∑ p ∈ Finset.range h, ((if w p≤d then 1 else 0 : ℤ) + (if p=i then c else 0) - (if p=j then c else 0)) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hi : p=i
        · subst p; simp [swapLabels,c,ne_of_lt hij] <;> ring
        · by_cases hj : p=j
          · subst p; simp [swapLabels,c,ne_of_gt hij] <;> ring
          · simp [swapLabels,hi,hj]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mem_range]
  rw [hsum]
  unfold c
  split_ifs <;> omega
end GSTNativeFlagRankRectangle
