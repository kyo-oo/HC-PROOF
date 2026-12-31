import GSTNativeSignedRootMomentClosure
namespace GSTNativeAtomicMomentFirewall
open scoped BigOperators
variable {K : Type*} [Field K] {n : ℕ}
theorem invisible_atomic_weights (a w : Fin n → K) (ha : Function.Injective a)
    (h : ∀ j : Fin n, ∑ i, w i * a i ^ (j : ℕ) = 0) : ∀ i, w i = 0 := by
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha h
  intro i
  simpa using congrFun hz i
theorem invisible_atomic_all_tests (a w : Fin n → K) (ha : Function.Injective a)
    (h : ∀ j : Fin n, ∑ i, w i * a i ^ (j : ℕ) = 0) (f : Fin n → K) :
    ∑ i, w i * f i = 0 := by
  simp [invisible_atomic_weights a w ha h]
end GSTNativeAtomicMomentFirewall
