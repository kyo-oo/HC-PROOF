import Mathlib.Tactic
namespace GSTNativeCharacterGramBank
open scoped BigOperators
variable {V I : Type*} [AddCommGroup V] [Module ℚ V] [Fintype I] [DecidableEq I]
theorem orthogonal_of_flip (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (T : V →ₗ[ℚ] V)
    (hT : ∀ x y, B (T x) (T y) = B x y) (x y : V)
    (hx : T x = -x) (hy : T y = y) : B x y = 0 := by
  have h := hT x y
  simp only [hx,hy,map_neg,LinearMap.neg_apply] at h
  linarith
theorem sign_bank_coeff_zero (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (S : I → V) (T : I → V →ₗ[ℚ] V)
    (hT : ∀ i x y, B (T i x) (T i y) = B x y)
    (hf : ∀ i, T i (S i) = -S i)
    (ho : ∀ i j, i ≠ j → T i (S j) = S j)
    (hd : ∀ i, B (S i) (S i) ≠ 0)
    (c : I → ℚ) (h : ∑ i, c i • S i = 0) : ∀ j, c j = 0 := by
  intro j
  have hpair : (∑ i, c i * B (S i) (S j)) = 0 := by
    have h' := congrArg (fun v => B v (S j)) h
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_zero,LinearMap.zero_apply] using h'
  rw [Finset.sum_eq_single j] at hpair
  · exact (mul_eq_zero.mp hpair).resolve_right (hd j)
  · intro i _ hij
    rw [orthogonal_of_flip B (T i) (hT i) (S i) (S j) (hf i) (ho i j hij),mul_zero]
  · simp
end GSTNativeCharacterGramBank
