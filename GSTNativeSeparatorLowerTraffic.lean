import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeSeparatorLowerTraffic
open scoped BigOperators
variable {I : Type*} [Fintype I]
theorem doubled_cut_lower (a b : I → ℝ) (s K M : ℝ) (hK : 0 < K)
    (hm : M = ∑ i, a i) (hb : ∀ i, a i ≤ K * b i)
    (hcut : ∑ i, b i = 2 * s) : M / (2*K) ≤ s := by
  apply (div_le_iff₀ (by positivity : 0 < 2*K)).2
  have h : (∑ i, a i) ≤ ∑ i, K*b i := Finset.sum_le_sum (fun i _ => hb i)
  rw [← hm, ← Finset.mul_sum, hcut] at h
  nlinarith
theorem exterior_retains_read (q : I → ℝ) (i₀ : I)
    (h : ∀ i, i ≠ i₀ → q i = 0) : (∑ i, q i) = q i₀ := by
  classical
  rw [Finset.sum_eq_single i₀]
  · intro i hi hne; exact h i hne
  · simp
theorem exterior_mass_budget (Q M R W C : ℝ)
    (hC : 0 ≤ C) (hq : Q ≤ C*M) (hm : M ≤ R+W) : Q ≤ C*(R+W) :=
  hq.trans (mul_le_mul_of_nonneg_left hm hC)
end GSTNativeSeparatorLowerTraffic
