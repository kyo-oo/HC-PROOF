import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Arithmetic for the strict finite-fiber padding construction. Scheme
geometry, Betti realization and the curve representation are proved in the
research note, not assumed to be formalized by these equations. -/

open scoped BigOperators

namespace GSTStrictFiberPadding

theorem class_sum_after_padding {V : Type*} [AddCommGroup V] [Module ℚ V]
    {ι : Type*} (old extra : Finset ι) (classOf : ι → V)
    (a : V) (degree : ℕ) (hdegree : old.card + extra.card = degree)
    (hold : ∀ i ∈ old, classOf i = a)
    (hextra : ∀ i ∈ extra, classOf i = a) :
    (∑ i ∈ old, classOf i) + (∑ i ∈ extra, classOf i) = (degree : ℚ) • a := by
  have hOld : (∑ i ∈ old, classOf i) = ∑ _i ∈ old, a :=
    Finset.sum_congr rfl hold
  have hExtra : (∑ i ∈ extra, classOf i) = ∑ _i ∈ extra, a :=
    Finset.sum_congr rfl hextra
  rw [hOld, hExtra, Finset.sum_const, Finset.sum_const, ← add_nsmul, hdegree]
  exact (Nat.cast_smul_eq_nsmul ℚ degree a).symm

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable def middleFilter (K : V →ₗ[ℚ] V) (D : ℚ) : V →ₗ[ℚ] V :=
  LinearMap.id - D⁻¹ • K

theorem middleFilter_zero_of_outer (K : V →ₗ[ℚ] V) (D : ℚ)
    (hD : D ≠ 0) (v : V) (h : K v = D • v) :
    middleFilter K D v = 0 := by
  simp [middleFilter, h, smul_smul, hD]

theorem middleFilter_fix_of_middle (K : V →ₗ[ℚ] V) (D : ℚ)
    (v : V) (h : K v = 0) : middleFilter K D v = v := by
  simp [middleFilter, h]

#print axioms class_sum_after_padding
#print axioms middleFilter_zero_of_outer
#print axioms middleFilter_fix_of_middle

end GSTStrictFiberPadding
