import Mathlib.Tactic
namespace GSTNativeMixedWeightSquare
open scoped BigOperators
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [Nonempty G]
theorem orthogonal_weight_square (χ : G → I → ℚ) (w : I → ℚ)
    (hc : ∀ i j, (∑ g, χ g i * χ g j) = if i=j then (Fintype.card G : ℚ) else 0)
    (h : ∀ g, (∑ i, χ g i * w i)^2 = 1) : ∑ i, w i^2 = 1 := by
  classical
  have hdouble : (∑ g, (∑ i, χ g i*w i)^2) =
      ∑ i, ∑ j, w i*w j*(∑ g, χ g i*χ g j) := by
    calc
      _ = ∑ g, ∑ i, ∑ j, (χ g i*w i)*(χ g j*w j) := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [pow_two,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ g, (χ g i*w i)*(χ g j*w j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g hg
        ring
  have hinner (i : I) : (∑ j, w i*w j*(∑ g, χ g i*χ g j)) = (Fintype.card G : ℚ)*w i^2 := by
    simp_rw [hc]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j hj hji
      simp [Ne.symm hji]
    · simp
  have hmass : (Fintype.card G : ℚ) = (Fintype.card G : ℚ)*(∑ i, w i^2) := by
    calc
      _ = ∑ g,(∑ i, χ g i*w i)^2 := by simp [h]
      _ = ∑ i, ∑ j, w i*w j*(∑ g, χ g i*χ g j) := hdouble
      _ = _ := by simp_rw [hinner]; rw [Finset.mul_sum]
  have hn : (Fintype.card G : ℚ) ≠ 0 := by positivity
  exact (mul_left_cancel₀ hn (by simpa using hmass : (Fintype.card G : ℚ)*1 = (Fintype.card G : ℚ)*(∑ i,w i^2))).symm
end GSTNativeMixedWeightSquare
