import GSTNativeSharedSectionGram
import Mathlib.Tactic
namespace GSTNativeCyclicPartialGram
open scoped BigOperators
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℚ V]
theorem phase_bank_orthogonal_contrast (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (S : Option I → V) (m : ℚ)
    (h : ∀ i j, B (S i) (S j) = if i=j then 1-m else 1)
    (i j : I) :
    B (S (some i)-S none) (S (some j)-S none) = GSTNativeSharedSectionGram.gram (-m) i j := by
  have he := GSTNativeSharedSectionGram.contrast_gram B S (1-m) 1 h i j
  simpa using he
theorem phase_bank_independent (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (S : Option I → V) (m : ℚ) (hm : m≠0)
    (h : ∀ i j, B (S i) (S j) = if i=j then 1-m else 1)
    (c : I → ℚ) (hz : (∑ i, c i • (S (some i)-S none))=0) :
    ∀ i, c i=0 := by
  classical
  apply GSTNativeSharedSectionGram.gram_kernel_zero (-m) (neg_ne_zero.mpr hm) c
  intro j
  have hi := congrArg (fun v => B (S (some j)-S none) v) hz
  change B (S (some j)-S none) (∑ i,c i • (S (some i)-S none)) = B (S (some j)-S none) 0 at hi
  simp only [map_sum,map_smul,smul_eq_mul,map_zero,phase_bank_orthogonal_contrast B S m h] at hi
  simpa only [mul_comm] using hi
end GSTNativeCyclicPartialGram
