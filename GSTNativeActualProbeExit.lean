import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeActualProbeExit
open scoped BigOperators
variable {I : Type*} [Fintype I]
theorem finite_probe_exit (q err δ B : ℝ) (c v : I → ℝ)
    (hδ : 0 < δ) (hB : 0 < B) (hr : |q| ≥ δ)
    (hdecomp : q = err + ∑ i, c i*v i)
    (herr : |err| ≤ δ/2) (hweight : ∑ i, |c i| ≤ B) :
    ∃ i, |v i| ≥ δ/(2*B) := by
  classical
  by_contra! hn
  have hlo : δ/2 ≤ |∑ i, c i*v i| := by
    have h := abs_add_le err (∑ i, c i*v i)
    rw [← hdecomp] at h
    linarith
  have hp : ∑ i, |c i*v i| ≤ (∑ i, |c i|)*(δ/(2*B)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hn i).le (abs_nonneg _)
  have hsum : |∑ i, c i*v i| ≤ ∑ i, |c i*v i| := Finset.abs_sum_le_sum_abs _ _
  have hstrict : ∑ i, |c i*v i| < B*(δ/(2*B)) := by
    have hnonzero : ∃ i, 0 < |c i| := by
      by_contra! h
      have hc : ∀ i, c i = 0 := fun i => abs_eq_zero.mp (le_antisymm (h i) (abs_nonneg _))
      simp [hc] at hlo
      linarith
    have hlt : (∑ i, |c i*v i|) < ∑ i, |c i| *(δ/(2*B)) := by
      obtain ⟨i,hi⟩ := hnonzero
      apply Finset.sum_lt_sum
      · intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hn j).le (abs_nonneg _)
      · exact ⟨i, Finset.mem_univ _, by rw [abs_mul]; exact mul_lt_mul_of_pos_left (hn i) hi⟩
    rw [← Finset.sum_mul] at hlt
    exact hlt.trans_le (mul_le_mul_of_nonneg_right hweight (by positivity))
  have heq : B*(δ/(2*B))=δ/2 := by field_simp <;> ring
  rw [heq] at hstrict
  linarith
end GSTNativeActualProbeExit
