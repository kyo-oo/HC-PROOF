import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace GSTNativeTorusDualGrade
open scoped BigOperators
variable {I : Type*} [Fintype I]
/-- On paired exterior monomials, omit the common factorial.  A signed
coefficient in one pair contributes to every complementary missing pair. -/
def dualPair (a : I → ℚ) : I → ℚ := fun i => (∑ j, a j) - a i

/-- Explicit inverse to the grade-one/dual-grade diagonal block. -/
def dualPairInverse (b : I → ℚ) : I → ℚ :=
  fun i => (∑ j, b j) / ((Fintype.card I : ℚ) - 1) - b i

theorem dualPair_sum (a : I → ℚ) :
    ∑ i, dualPair a i = ((Fintype.card I : ℚ) - 1) * ∑ i, a i := by
  simp only [dualPair, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

theorem inverse_sum (b : I → ℚ) (hn : (Fintype.card I : ℚ) - 1 ≠ 0) :
    ∑ i, dualPairInverse b i = (∑ i, b i) / ((Fintype.card I : ℚ) - 1) := by
  simp only [dualPairInverse, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem dualPair_right_inverse (b : I → ℚ) (hn : (Fintype.card I : ℚ) - 1 ≠ 0) :
    dualPair (dualPairInverse b) = b := by
  funext i
  rw [dualPair, inverse_sum b hn, dualPairInverse]
  ring

theorem dualPair_left_inverse (a : I → ℚ) (hn : (Fintype.card I : ℚ) - 1 ≠ 0) :
    dualPairInverse (dualPair a) = a := by
  funext i
  rw [dualPairInverse, dualPair_sum]
  unfold dualPair
  field_simp
  ring

theorem dualPair_bijective (hn : (Fintype.card I : ℚ) - 1 ≠ 0) :
    Function.Bijective (dualPair : (I → ℚ) → I → ℚ) :=
  ⟨(show Function.LeftInverse dualPairInverse dualPair from fun a => dualPair_left_inverse a hn).injective,
   (show Function.RightInverse dualPairInverse dualPair from fun b => dualPair_right_inverse b hn).surjective⟩

end GSTNativeTorusDualGrade
