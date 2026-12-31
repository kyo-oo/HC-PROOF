import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
open scoped BigOperators
/-! Arithmetic for fixed-shell weighted singular-source encoding.
Actual separator equations, generic singular loci, normal splitting and
jet class comparisons are separate geometric receipts. Uncompiled. -/
namespace GSTNativeWeightedSeamBank

def commonDegree (M Delta : ℕ) := (M+1)*Delta+1

theorem term_degree_bound (M Delta d m : ℕ)
    (hd : d ≤ Delta) (hm : m ≤ M) :
    (M+1)*(Delta-d)+m*d ≤ commonDegree M Delta := by
  have hn : m*d ≤ (M+1)*d := Nat.mul_le_mul_right d (by omega)
  calc
    _ ≤ (M+1)*(Delta-d)+(M+1)*d := Nat.add_le_add_left hn _
    _ = (M+1)*Delta := by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
    _ ≤ commonDegree M Delta := by unfold commonDegree; omega

section Read
variable {H I : Type*} [AddCommGroup H] [Module ℚ H]

/-- Two independently paid jet-seam comparisons of identical degree
cancel the common smooth reference, leaving the exact contrast. -/
theorem difference (a x y : H) (z : I → H) (s : Finset I)
    (m n : I → ℕ)
    (hx : a-x = ∑ i ∈ s, (m i : ℚ) • z i)
    (hy : a-y = ∑ i ∈ s, (n i : ℚ) • z i) :
    x-y = (∑ i ∈ s, (n i : ℚ) • z i) -
      (∑ i ∈ s, (m i : ℚ) • z i) := by
  rw [← hx, ← hy]
  abel

theorem integral_unit (a x y : H) (z : H)
    (h2 : a-x = (2 : ℚ) • z)
    (h3 : a-y = (3 : ℚ) • z) :
    x-y = z := by
  calc
    x-y = (a-y)-(a-x) := by abel
    _ = (3 : ℚ) • z - (2 : ℚ) • z := by rw [h2,h3]
    _ = z := by rw [← sub_smul]; norm_num

end Read
end GSTNativeWeightedSeamBank
