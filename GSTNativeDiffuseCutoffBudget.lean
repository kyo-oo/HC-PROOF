import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeDiffuseCutoffBudget
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]
theorem unseen_cutoff_deficit (slot : J → I) (target seen : I → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (ht : ∀ i, c ≤ target i)
    (hmiss : ∀ i, (∀ j, slot j ≠ i) → seen i=0) :
    ((Fintype.card I-Fintype.card J : ℕ) : ℝ)*c ≤ ∑ i, |target i-seen i| := by
  classical
  let S : Finset I := Finset.univ.image slot
  let T : Finset I := Finset.univ \ S
  have hs : S.card ≤ Fintype.card J := by simpa [S] using Finset.card_image_le (s:=Finset.univ) (f:=slot)
  have hcard : Fintype.card I-Fintype.card J ≤ T.card := by
    have hEq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    change T.card + S.card = Finset.univ.card at hEq
    rw [Finset.card_univ] at hEq
    omega
  calc
    ((Fintype.card I-Fintype.card J : ℕ) : ℝ)*c ≤ (T.card:ℝ)*c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
    _ = ∑ i ∈ T, c := by simp
    _ ≤ ∑ i ∈ T, |target i-seen i| := by
      apply Finset.sum_le_sum
      intro i hi
      have hzero : seen i=0 := by
        apply hmiss i
        intro j hj
        exact (Finset.mem_sdiff.mp hi).2 (by exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
      rw [hzero,sub_zero,abs_of_nonneg (hc.trans (ht i))]
      exact ht i
    _ ≤ ∑ i, |target i-seen i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _ => abs_nonneg _)
end GSTNativeDiffuseCutoffBudget
