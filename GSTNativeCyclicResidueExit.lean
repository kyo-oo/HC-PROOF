import Mathlib.Tactic
namespace GSTNativeCyclicResidueExit
open scoped BigOperators
variable {I : Type*} [Fintype I] [Nonempty I]
theorem cyclic_difference_exit (σ : I → I) (base : I)
    (horbit : ∀ i, ∃ n : ℕ, σ^[n] base = i)
    (Q : I → ℚ) (hsum : ∑ i, Q i = 0) (hn : ∃ i, Q i ≠ 0) :
    ∃ i, Q i - Q (σ i) ≠ 0 := by
  classical
  by_contra! h
  have hq : ∀ i, Q i = Q (σ i) := fun i => sub_eq_zero.mp (h i)
  have hi (n : ℕ) : Q (σ^[n] base) = Q base := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← hq, ih]
  have hc : ∀ i, Q i = Q base := by
    intro i; obtain ⟨n,hn'⟩ := horbit i
    rw [← hn']; exact hi n
  have hz : (Fintype.card I : ℚ) * Q base = 0 := by simpa [hc] using hsum
  have hcard : (Fintype.card I : ℚ) ≠ 0 := by positivity
  have hbase := (mul_eq_zero.mp hz).resolve_left hcard
  obtain ⟨i,hi'⟩ := hn
  exact hi' ((hc i).trans hbase)
end GSTNativeCyclicResidueExit
