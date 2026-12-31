import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

/-!
# Native coefficient specialization ledger
Finite local ideal identities remain exact when a genuine coefficient
specialization is evaluated in one field. Actual parameter-root existence,
conormal rank, exclusion boxes, and signed read are independently required.
Research draft; not yet locally compiled.
-/
namespace GSTNativeSpecializationLedger
variable {R K : Type*} [CommRing R] [Field K]

theorem preserved_inverse (ev : R →+* K) (d u : R) (h : d*u=1) :
    ev d ≠ 0 := by
  have hh := congrArg ev h
  simp only [map_mul, map_one] at hh
  intro hz
  rw [hz, zero_mul] at hh
  exact zero_ne_one hh

/-- Evaluation keeps all local defining equations, not just selected ones. -/
theorem specialized_generators {I J : Type*} [Fintype I]
    (ev : R →+* K) (d u : R) (chosen : I → R) (all : J → R)
    (a : J → I → R) (hinv : d*u=1)
    (heq : ∀ j, d * all j = ∑ i, a j i * chosen i)
    (hin : ∀ i, ∃ j, chosen i = all j) :
    (∀ j, ev (all j) = 0) ↔ (∀ i, ev (chosen i) = 0) := by
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := hin i
    rw [hj]
    exact h j
  · intro hc j
    have h := congrArg ev (heq j)
    simp only [map_mul, map_sum] at h
    have hz : ev d * ev (all j) = 0 := by
      rw [h]
      simp [hc]
    exact (mul_eq_zero.mp hz).resolve_left (preserved_inverse ev d u hinv)

end GSTNativeSpecializationLedger
