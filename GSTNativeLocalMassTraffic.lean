import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeLocalMassTraffic
open scoped BigOperators
theorem deficit_after_sweep (M M' P a b eps L W : ℝ)
    (hold : M-eps ≤ a) (hsweep : a-b ≤ L*W) (hnew : b ≤ M') :
    M-P-eps-L*W ≤ M'-P := by linarith
theorem necessary_traffic (D D' eps L δ B S : ℝ)
    (h : D-eps-L*δ*(B+S) ≤ D') :
    D-D'-eps ≤ L*δ*(B+S) := by linarith
variable {I J : Type*} [Fintype I] [Fintype J]
def gram (w : J → ℝ) (v : J → I → ℝ) (a b : I) : ℝ :=
    ∑ j, w j * v j a * v j b
theorem gram_kernel (w : J → ℝ) (v : J → I → ℝ) (x : I → ℝ)
    (h : ∀ j, ∑ b, v j b*x b=0) (a : I) :
    ∑ b, gram w v a b * x b = 0 := by
  calc
    (∑ b, gram w v a b * x b) = ∑ b, ∑ j, (w j*v j a)*(v j b*x b) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [gram,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j, ∑ b, (w j*v j a)*(v j b*x b) := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [← Finset.mul_sum,h j,mul_zero]
theorem finite_gram_gap (G H : I → I → ℝ) (x : I → ℝ) (lam : ℝ)
    (hx : ∀ a, |x a| ≤ 1)
    (hG : lam ≤ ∑ a, ∑ b, x a * G a b * x b)
    (hH : ∀ a, ∑ b, H a b*x b=0) :
    lam ≤ ∑ a, ∑ b, |G a b-H a b| := by
  calc
    lam ≤ ∑ a, ∑ b, x a * G a b * x b := hG
    _ = ∑ a, ∑ b, x a * (G a b-H a b) * x b := by
      apply Finset.sum_congr rfl
      intro a ha
      have hz : (∑ b, x a*H a b*x b)=0 := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum,hH a,mul_zero]
      calc
        _ = (∑ b, x a*G a b*x b) - (∑ b, x a*H a b*x b) := by rw [hz,sub_zero]
        _ = _ := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      calc
        x a*(G a b-H a b)*x b ≤ |x a*(G a b-H a b)*x b| := le_abs_self _
        _ = |x a| * |G a b-H a b| * |x b| := by rw [abs_mul,abs_mul]
        _ ≤ _ := by
          have h1 := mul_le_mul_of_nonneg_right (hx a) (abs_nonneg (G a b-H a b))
          rw [one_mul] at h1
          exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg (x b))).trans (by simpa using mul_le_mul_of_nonneg_left (hx b) (abs_nonneg (G a b-H a b)))
end GSTNativeLocalMassTraffic
