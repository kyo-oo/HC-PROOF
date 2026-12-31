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


namespace GSTNativeSignPlane

def gramRead (d : ℤ) : ℤ := if d % 2 = 0 then d / 2 + 1 else -(d / 2 + 1)
def paritySign (d : ℤ) : ℤ := if d % 2 = 0 then 1 else -1

theorem gram_fourfold (d : ℤ) : 4 * gramRead d = 1 + paritySign d * (2*d+3) := by
  by_cases h : d % 2 = 0 <;> simp [gramRead, paritySign, h] <;> omega

theorem gram_disjoint : gramRead (-1) = 0 := by norm_num [gramRead]

theorem parity_distance (p s : ℤ) : paritySign (p-s) = paritySign (p+s) := by
  have h : (p-s) % 2 = 0 ↔ (p+s) % 2 = 0 := by omega
  simp only [paritySign, h]

theorem sign_plane_fourfold (p s : ℤ) : 4 * gramRead (p-s) = 1 + paritySign (p+s) * (2*p+3-2*s) := by
  rw [gram_fourfold, parity_distance]
  ring

open BigOperators

theorem excluded_char (z e w : ℤ) (hz : z*z=1) (hw : w*z=e) : w=e*z := by
  calc
    w = w*(z*z) := by rw [hz, mul_one]
    _ = (w*z)*z := by ring
    _ = e*z := by rw [hw]

theorem sum_signs {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (neg : ι → Prop) [DecidablePred neg] :
    (∑ j ∈ t, if neg j then (-1 : ℤ) else 1) =
      (t.card : ℤ) - 2 * ((t.filter neg).card : ℤ) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    have hjf : j ∉ t.filter neg := by simp [hj]
    by_cases hn : neg j <;>
      simp [Finset.sum_insert, Finset.filter_insert, hj, hjf, hn, ih, Nat.cast_add] <;> omega

end GSTNativeSignPlane
