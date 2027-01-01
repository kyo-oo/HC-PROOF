import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Real.Basic

/-! The finite oriented-prepend sum in the genuine partition-of-unity
Whitney differential. A represents the original derivative wedge and the
B_i the signed wedges with one vertex omitted; the scalar d_j i is the
actual j-th partition derivative evaluated in the corresponding inserted
tangent slot. This pays the exact cancellation algebra, not existence of
a smooth partition or the differential-form evaluation comparison. -/
namespace GSTNativeWhitneyPrependNormalization
open scoped BigOperators
variable {V I M : Type*} [Fintype V] [Fintype I]
  [AddCommGroup M] [Module ℝ M]

/-- Every original derivative wedge occurs exactly once when the
partition values sum to one and every derivative insertion sums to zero. -/
theorem prepend_normalization (lam : V → ℝ) (d : V → I → ℝ)
    (A : M) (B : I → M) (hlam : ∑ j, lam j = 1)
    (hd : ∀ i, ∑ j, d j i = 0) :
    (∑ j, (lam j • A + ∑ i, d j i • B i)) = A := by
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, hlam, one_smul,
    Finset.sum_comm]
  have hzero : ∑ i, ∑ j, d j i • B i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [← Finset.sum_smul, hd i, zero_smul]
  rw [hzero, add_zero]

/-- The normalization still holds when terms outside the admitted
simplex bank vanish. This is applied to nonfaces and repeated vertices,
not a replacement for the genuine smooth support proof. -/
theorem admitted_prepend_normalization [DecidableEq V]
    (S : Finset V) (lam : V → ℝ) (d : V → I → ℝ)
    (A : M) (B : I → M) (hlam : ∑ j, lam j = 1)
    (hd : ∀ i, ∑ j, d j i = 0)
    (hvan : ∀ j, j ∉ S → lam j • A + ∑ i, d j i • B i = 0) :
    (∑ j ∈ S, (lam j • A + ∑ i, d j i • B i)) = A := by
  calc
    _ = ∑ j, (lam j • A + ∑ i, d j i • B i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j hj hjS
      exact hvan j hjS
    _ = A := prepend_normalization lam d A B hlam hd

#print axioms prepend_normalization
#print axioms admitted_prepend_normalization
end GSTNativeWhitneyPrependNormalization
