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
/-! Native explicit separator CRT ledger, evaluated in a local square-ideal
quotient. Genuine separators and prescribed jets are separately authenticated.
Research draft; uncompiled. -/
namespace GSTNativeSelectorCRT
variable {R : Type*} [CommRing R]
variable {I : Type*} [Fintype I] [DecidableEq I]

def numerator (U a b : I → R) : R := ∑ i, U i * b i * a i
def denominator (U b : I → R) : R := ∑ i, U i * (b i)^2

theorem selector_numerator (U a b : I → R) (i : I)
    (h : ∀ j, j ≠ i → U j = 0) :
    numerator U a b = U i * b i * a i := by
  unfold numerator
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    simp [h j hj]
  · simp

theorem selector_denominator (U b : I → R) (i : I)
    (h : ∀ j, j ≠ i → U j = 0) :
    denominator U b = U i * (b i)^2 := by
  unfold denominator
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    simp [h j hj]
  · simp

theorem cross_identity (U a b : I → R) (i : I)
    (h : ∀ j, j ≠ i → U j = 0) :
    numerator U a b * b i = denominator U b * a i := by
  rw [selector_numerator U a b i h, selector_denominator U b i h]
  ring

end GSTNativeSelectorCRT
