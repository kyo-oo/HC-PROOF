import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Field.Basic
open scoped BigOperators

/-!
# Native degree-nine split seed
The actual cubic/cubic branch curve on F9 supplies a noncomplementary
character. This file proves its coordinate equation and finite Fourier
ledger arithmetic, not the geometric intersection multiplicities.
Research draft; not yet locally compiled.
-/
namespace GSTNativeFermatNineSeed

theorem cubic_zero_sum {K : Type*} [CommRing K] (a b c : K)
    (h : a+b+c=0) : a^3+b^3+c^3=3*a*b*c := by
  linear_combination (a^2+b^2+c^2-a*b-b*c-c*a)*h

/-- Every genuine point of the proposed two-cut curve satisfies the F9 equation. -/
theorem seed_equation {K : Type*} [CommRing K] (x y z w phase : K)
    (h : x^3+y^3+z^3=0) (hw : w^3=phase*x*y*z)
    (hp : phase^3 = -3) :
    x^9+y^9+z^9+w^9=0 := by
  have hc := cubic_zero_sum (x^3) (y^3) (z^3) h
  have hw9 : w^9 = -3*x^3*y^3*z^3 := by
    calc
      _ = (w^3)^3 := by ring
      _ = (phase*x*y*z)^3 := by rw [hw]
      _ = phase^3*x^3*y^3*z^3 := by ring
      _ = _ := by rw [hp]
  rw [hw9]
  linear_combination hc

/-- Orbit index of the C phase for A,B in μ3, C³=AB. -/
def cIndex (a b k : ℕ) : ℕ := (a+b+3*k)%9

def hitWeight (a b k : ℕ) : ℤ :=
  if cIndex a b k = 0 then
    if a=0 ∧ b=0 then -27 else 27
  else 9*((if a=b then 1 else 0)+(if a=0 then 1 else 0)+(if b=0 then 1 else 0))

def charIndex (a b k : ℕ) : ℕ := (2*cIndex a b k+18-6*a)%9

def fourierEntry (e : Fin 9) : ℤ :=
  ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, ∑ k ∈ Finset.range 3,
    if charIndex a b k = e.val then hitWeight a b k else 0

/-- Exact finite ledger after the geometric intersection weights are supplied. -/
theorem fourier_ledger : ∀ e : Fin 9,
    fourierEntry e = if e.val=0 then -27 else
      if e.val=3 ∨ e.val=6 then 54 else 27 := by
  decide

/-- Reduction of the ledger by the actual primitive ninth-root relation. -/
theorem fourier_nonzero {K : Type*} [Field K] [CharZero K] (z : K)
    (h : 1+z^3+z^6=0) :
    -27 + 27*z + 27*z^2 + 54*z^3 + 27*z^4 + 27*z^5 +
      54*z^6 + 27*z^7 + 27*z^8 = -81 := by
  linear_combination (54+27*z+27*z^2)*h

end GSTNativeFermatNineSeed
