import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-! Exact finite signed root-wave closure at an actual local multisection.
The geometry (actual roots and local antiholomorphic derivatives) must be
supplied independently. Holomorphy of the complete moment bank cannot
conceal any nonzero derivative on a distinct root with nonzero weight. -/
open scoped BigOperators
namespace GSTNativeSignedRootMomentClosure

variable {K : Type*} [Field K] {n : ℕ} {T : Type*}

theorem moment_kernel (a c : Fin n → K) (D : Fin n → T → K)
    (ha : Function.Injective a) (hc : ∀ i, c i ≠ 0)
    (h : ∀ (j : Fin n) (t : T), ∑ i, c i * a i ^ (j : ℕ) * D i t = 0) :
    ∀ i t, D i t = 0 := by
  intro i t
  have hh : ∀ j : Fin n, (∑ l, (c l * D l t) * a l ^ (j : ℕ)) = 0 := by
    intro j
    rw [← h j t]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha hh
  have hi : c i * D i t = 0 := by
    simpa using congrFun hz i
  exact (mul_eq_zero.mp hi).resolve_left (hc i)

variable [CharZero K]

/-- The actual derivative of the (j+1)-st moment has the prefactor j+1,
which is invertible in characteristic zero. -/
theorem complete_derivative_bank (a c : Fin n → K) (D : Fin n → T → K)
    (ha : Function.Injective a) (hc : ∀ i, c i ≠ 0)
    (h : ∀ (j : Fin n) (t : T),
      ((j : ℕ) + 1 : K) * (∑ i, c i * a i ^ (j : ℕ) * D i t) = 0) :
    ∀ i t, D i t = 0 := by
  apply moment_kernel a c D ha hc
  intro j t
  exact (mul_eq_zero.mp (h j t)).resolve_left (by
    exact_mod_cast Nat.succ_ne_zero (j : ℕ))

theorem exact_derivative_bank_iff (a c : Fin n → K) (D : Fin n → T → K)
    (ha : Function.Injective a) (hc : ∀ i, c i ≠ 0) :
    (∀ (j : Fin n) (t : T),
      ((j : ℕ) + 1 : K) * (∑ i, c i * a i ^ (j : ℕ) * D i t) = 0) ↔
    ∀ i t, D i t = 0 := by
  constructor
  · exact complete_derivative_bank a c D ha hc
  · intro h j t
    simp [h]

#print axioms moment_kernel
#print axioms complete_derivative_bank
#print axioms exact_derivative_bank_iff
end GSTNativeSignedRootMomentClosure
