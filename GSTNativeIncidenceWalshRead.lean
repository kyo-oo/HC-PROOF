import Mathlib.Tactic
namespace GSTNativeIncidenceWalshRead
open scoped BigOperators
variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
def phaseGram (s a : ℚ) (ψ : A → ℚ) (χ : I → A → ℚ) (x y : A) : ℚ :=
  s * (a * ψ x * ψ y + (∑ i, χ i x * χ i y) / 2) - 1/2

theorem exact_eigenread (s a N : ℚ) (ψ : A → ℚ) (χ : I → A → ℚ)
    (hz : ∀ j, ∑ y, χ j y = 0)
    (hp : ∀ j, ∑ y, ψ y * χ j y = 0)
    (ho : ∀ i j, ∑ y, χ i y * χ j y = if i=j then N else 0)
    (x : A) (j : I) :
    ∑ y, phaseGram s a ψ χ x y * χ j y = s*N*χ j x/2 := by
  classical
  have hm : (∑ y, (∑ i, χ i x * χ i y) * χ j y) = N * χ j x := by
    calc
      _ = ∑ y : A, ∑ i : I, χ i x * (χ i y * χ j y) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i : I, χ i x * (∑ y : A, χ i y * χ j y) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = N * χ j x := by
        simp_rw [ho]
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hij
          simp [hij]
        · simp
  calc
    _ = ∑ y : A, (((s*a*ψ x)*(ψ y*χ j y) + (s/2)*((∑ i, χ i x*χ i y)*χ j y)) - (1/2)*χ j y) := by
      apply Finset.sum_congr rfl
      intro y _
      unfold phaseGram
      ring
    _ = s*N*χ j x/2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hp,hm,hz]
      ring

theorem exact_contrast_read (s a N : ℚ) (ψ : A → ℚ) (χ : I → A → ℚ)
    (hz : ∀ j, ∑ y, χ j y = 0)
    (hp : ∀ j, ∑ y, ψ y * χ j y = 0)
    (ho : ∀ i j, ∑ y, χ i y * χ j y = if i=j then N else 0)
    (i j : I) :
    (∑ x : A, ∑ y : A, χ i x * phaseGram s a ψ χ x y * χ j y) =
      if i=j then s*N^2/2 else 0 := by
  classical
  calc
    _ = ∑ x : A, χ i x * (∑ y : A, phaseGram s a ψ χ x y * χ j y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ x : A, (s*N/2)*(χ i x*χ j x) := by
      simp_rw [exact_eigenread s a N ψ χ hz hp ho]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [← Finset.mul_sum,ho]
      split <;> ring

theorem flip_sum_zero (f : A → ℚ) (e : A ≃ A) (h : ∀ x, f (e x) = -f x) : ∑ x, f x = 0 := by
  have hh : (∑ x, f (e x)) = ∑ x, f x := Equiv.sum_comp e f
  simp_rw [h, Finset.sum_neg_distrib] at hh
  linarith
end GSTNativeIncidenceWalshRead
