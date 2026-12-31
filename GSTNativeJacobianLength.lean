import GSTNativeJacobianPulse
import GSTNativeAxisLength
import GSTNativeBoxLength

/-! Exact model quotient lengths for the already-proved native diagonal
Jacobian ideals. A genuine geometric local-coordinate/length comparison
must still be supplied; this file does not assert one on an arbitrary X. -/
open scoped BigOperators
namespace GSTNativeJacobianLength
open GSTNativeJacobianPulse GSTNativeBoxLength
variable {ι K : Type*} [Fintype ι] [Field K] [CharZero K]

theorem diagonal_box_ideal (w : ι → ℕ) :
    jacIdeal (∑ i, (MvPolynomial.X i : MvPolynomial ι K) ^ (w i+1))
      (fun i => ((w i+1 : ℕ) : MvPolynomial ι K) * MvPolynomial.X i ^ w i) =
        boxIdeal (K := K) w := by
  have hv : ∀ i : ι,
      ((w i+1 : ℕ) : MvPolynomial ι K) *
        MvPolynomial.C (((w i+1 : ℕ) : K)⁻¹) = 1 := by
    intro i
    have hn : ((w i+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (w i)
    calc
      _ = MvPolynomial.C (((w i+1 : ℕ) : K) * (((w i+1 : ℕ) : K)⁻¹)) := by
        rw [map_mul, map_natCast]
      _ = 1 := by rw [mul_inv_cancel₀ hn, map_one]
  have h := diagonal_potential_jacIdeal
    (fun i : ι => (MvPolynomial.X i : MvPolynomial ι K))
    (fun i => w i+1)
    (fun i => MvPolynomial.C (((w i+1 : ℕ) : K)⁻¹))
    (by intro i; omega) hv
  simpa only [Nat.add_sub_cancel] using h.trans (boxIdeal_eq_axisPowers (K := K) w).symm

theorem diagonal_box_finrank (w : ι → ℕ) :
    Module.finrank K (MvPolynomial ι K ⧸
      jacIdeal (∑ i, (MvPolynomial.X i : MvPolynomial ι K) ^ (w i+1))
        (fun i => ((w i+1 : ℕ) : MvPolynomial ι K) * MvPolynomial.X i ^ w i)) =
        ∏ i, w i := by
  rw [diagonal_box_ideal]
  exact boxQuot_finrank (K := K) w

end GSTNativeJacobianLength
