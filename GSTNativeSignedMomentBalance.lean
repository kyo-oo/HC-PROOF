import Mathlib.Tactic
namespace GSTNativeSignedMomentBalance
open scoped BigOperators
variable {I : Type*} [Fintype I]
def pos (a : I → ℤ) (i : I) : ℤ := max (a i) 0
def neg (a : I → ℤ) (i : I) : ℤ := max (-a i) 0
theorem signed_split (a : I → ℤ) (i : I) : pos a i-neg a i=a i := by
  unfold pos neg
  rcases le_total (a i) 0 with h|h <;> simp [max_eq_left, max_eq_right,h] <;> omega
theorem signed_split_mass (a : I → ℤ) (i : I) : pos a i+neg a i=|a i| := by
  unfold pos neg
  rcases le_total (a i) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by omega),zero_add,abs_of_nonpos h]
  · rw [max_eq_left h,max_eq_right (by omega),add_zero,abs_of_nonneg h]
theorem balanced_cross_multisets (a b : I → ℤ)
    (h : ∑ i,a i = ∑ i,b i) :
    ∑ i,(pos a i+neg b i)=∑ i,(neg a i+pos b i) := by
  have ha : ∑ i,(pos a i-neg a i)=∑ i,a i := by simp [signed_split]
  have hb : ∑ i,(pos b i-neg b i)=∑ i,b i := by simp [signed_split]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at *
  linarith
end GSTNativeSignedMomentBalance
