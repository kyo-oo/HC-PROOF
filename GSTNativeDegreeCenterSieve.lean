import GSTNativeFiniteLinearFormGrid
import Mathlib.Tactic
namespace GSTNativeDegreeCenterSieve
open scoped BigOperators
variable {K I : Type*} [Field K] [CharZero K] [DecidableEq I]
theorem positive_degree_count (s : Finset I) (deg : I → ℕ) (D : ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ deg i) (hsum : (∑ i ∈ s, deg i) ≤ D) : s.card ≤ D := by
  calc
    s.card = ∑ i ∈ s, (1:ℕ) := by simp
    _ ≤ ∑ i ∈ s, deg i := Finset.sum_le_sum hpos
    _ ≤ D := hsum
theorem degree_center_step (s : Finset I) (deg : I → ℕ) (D r : ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ deg i) (hsum : (∑ i ∈ s, deg i) ≤ D)
    (v : I → Fin r → K) (hv : ∀ i ∈ s, ∃ j, v i j ≠ 0) :
    ∃ a : Fin r → ℕ, (∀ j, a j ≤ D) ∧ ∀ i ∈ s, (∑ j, (a j:K)*v i j) ≠ 0 :=
  GSTNativeFiniteLinearFormGrid.finite_grid_witness s D r (positive_degree_count s deg D hpos hsum) v hv
theorem new_form_not_in_old_span (m r : ℕ) (old : Fin m → Fin r → K)
    (a p : Fin r → K) (ho : ∀ i, (∑ j, old i j*p j)=0)
    (ha : (∑ j, a j*p j) ≠ 0) :
    ¬ ∃ c : Fin m → K, ∀ j, a j=∑ i,c i*old i j := by
  rintro ⟨c,hc⟩
  apply ha
  calc
    (∑ j, a j*p j) = ∑ j, ∑ i, c i*(old i j*p j) := by
      simp_rw [hc,Finset.sum_mul,mul_assoc]
    _ = ∑ i, ∑ j, c i*(old i j*p j) := Finset.sum_comm
    _ = 0 := by apply Finset.sum_eq_zero; intro i hi; rw [← Finset.mul_sum,ho i,mul_zero]
end GSTNativeDegreeCenterSieve
