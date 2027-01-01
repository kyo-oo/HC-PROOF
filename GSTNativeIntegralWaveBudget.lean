import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
namespace GSTNativeIntegralWaveBudget
open scoped BigOperators
variable {I : Type*} [DecidableEq I] [Fintype I]
def budget (m d : I → ℕ) : ℕ := ∑ i, m i * d i
def active (m : I → ℕ) : Finset I := Finset.univ.filter (fun i => 0 < m i)
theorem active_card_le_budget (m d : I → ℕ) (hd : ∀ i, 1 ≤ d i) :
    (active m).card ≤ budget m d := by
  classical
  calc
    (active m).card = ∑ i ∈ active m, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ active m, m i * d i := by
      apply Finset.sum_le_sum
      intro i hi
      have hm : 1 ≤ m i := Nat.succ_le_of_lt ((Finset.mem_filter.mp hi).2)
      simpa using Nat.mul_le_mul hm (hd i)
    _ ≤ budget m d := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
theorem mass_budget_le (m d : I → ℕ) (hd : ∀ i, 1 ≤ d i) :
    (∑ i, m i) ≤ budget m d := by
  apply Finset.sum_le_sum
  intro i hi
  calc
    m i = m i * 1 := by simp
    _ ≤ m i * d i := Nat.mul_le_mul_left _ (hd i)
theorem primitive_balanced_mass (pos neg d : I → ℕ)
    (hbal : budget pos d = budget neg d) :
    budget (fun i => pos i + neg i) d = 2 * budget pos d := by
  unfold budget at *
  simp only [Nat.add_mul, Finset.sum_add_distrib]
  omega
theorem primitive_nonzero_mass_ge_two (pos neg d : I → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hbal : budget pos d = budget neg d)
    (hn : ∃ i, 0 < pos i) : 2 ≤ budget (fun i => pos i + neg i) d := by
  obtain ⟨i,hi⟩ := hn
  have hm : 1 ≤ pos i := by omega
  have hterm : pos i ≤ ∑ j, pos j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hmass := mass_budget_le pos d hd
  rw [primitive_balanced_mass pos neg d hbal]
  omega
end GSTNativeIntegralWaveBudget
