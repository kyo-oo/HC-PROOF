import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Arithmetic checks for actual rank-return Grassmannian sources.
The geometric fixed loci, class comparison, and flag tower integration are
proved independently at paper level in the 0553 checkpoint. -/
open Matrix
namespace GSTNativeGrassmannRead

def detector (p j s : ℕ) : ℤ :=
  if j ≤ s then (Nat.choose (p - 2*j) (s-j) : ℤ) else 0

theorem detector_diagonal (p j : ℕ) : detector p j j = 1 := by
  simp [detector]

theorem detector_below (p j s : ℕ) (h : s < j) : detector p j s = 0 := by
  simp [detector, Nat.not_le.mpr h]

def primitiveCoeff (l s : ℕ) : ℤ :=
  if s = l then 1 else if s < l then 2 * (-1)^(l-s) else 0

def primitiveRow (l j : ℕ) : ℤ :=
  ∑ s ∈ Finset.range (l+1), primitiveCoeff l s * detector (2*l) j s

theorem primitive2 : primitiveRow 1 0 = 0 ∧ primitiveRow 1 1 = 1 := by
  decide

theorem primitive4 : primitiveRow 2 0 = 0 ∧ primitiveRow 2 1 = 0 ∧ primitiveRow 2 2 = 1 := by
  decide

theorem primitive6 : primitiveRow 3 0 = 0 ∧ primitiveRow 3 1 = 0 ∧ primitiveRow 3 2 = 0 ∧ primitiveRow 3 3 = 1 := by
  decide

def minor48 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![14,5,2,0;140,65,31,2;280,140,72,6;14,9,6,1]

def scaledInverse48 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![58,-8,1,10;-308,112,-42,28;420,-224,98,-140;-560,448,-224,560]

theorem certificate48 :
    scaledInverse48 * minor48 = (112 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [minor48,scaledInverse48,Matrix.mul_apply,Fin.sum_univ_succ]

end GSTNativeGrassmannRead
