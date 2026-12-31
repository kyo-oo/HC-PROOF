import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Field.Basic
open scoped BigOperators
/-! Native degree-twelve branch equation and Fourier arithmetic. The
actual geometric intersection weights are an independent receipt.
Research draft, uncompiled. -/
namespace GSTNativeFermatTwelveSeed

theorem seed_equation {K : Type*} [CommRing K] (x y z w phase : K)
    (h : x^4+y^4+z^4=0) (hw : w^3=phase*x*y*z)
    (hp : phase^4 = -3) :
    x^12+y^12+z^12+w^12=0 := by
  have hc : (x^4)^3+(y^4)^3+(z^4)^3=3*x^4*y^4*z^4 := by
    linear_combination ((x^4)^2+(y^4)^2+(z^4)^2-x^4*y^4-y^4*z^4-z^4*x^4)*h
  have hw12 : w^12 = -3*x^4*y^4*z^4 := by
    calc
      _ = (w^3)^4 := by ring
      _ = (phase*x*y*z)^4 := by rw [hw]
      _ = phase^4*x^4*y^4*z^4 := by ring
      _ = _ := by rw [hp]
  rw [hw12]
  linear_combination hc

def cIndex (a b k : ℕ) : ℕ := (a+b+3*k)%12

def hitWeight (a b k : ℕ) : ℤ :=
  if cIndex a b k = 0 then
    if a=0 ∧ b=0 then -60 else 48
  else 12*((if a=b then 1 else 0)+(if a=0 then 1 else 0)+(if b=0 then 1 else 0))

def charIndex (ychar zchar a b k : ℕ) : ℕ :=
  (36+9*k-ychar*a-zchar*b)%12

def fourierEntry (ychar zchar : ℕ) (e : Fin 12) : ℤ :=
  ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, ∑ k ∈ Finset.range 4,
    if charIndex ychar zchar a b k = e.val then hitWeight a b k else 0

def expected (e : Fin 12) : ℤ :=
  if e.val=0 then -36 else
  if e.val=3 ∨ e.val=6 ∨ e.val=9 then 60 else
  if e.val=4 ∨ e.val=8 then 72 else 24

theorem fourier_ledger_first : ∀ e : Fin 12, fourierEntry 9 5 e = expected e := by
  decide

theorem fourier_ledger_second : ∀ e : Fin 12, fourierEntry 5 9 e = expected e := by
  decide

theorem fourier_nonzero {K : Type*} [Field K] [CharZero K] (z : K)
    (h : z^4-z^2+1=0) :
    -36+24*z+24*z^2+60*z^3+72*z^4+24*z^5+60*z^6+
    24*z^7+72*z^8+60*z^9+24*z^10+24*z^11 = -144 := by
  linear_combination (108+24*z+132*z^2+84*z^3+96*z^4+84*z^5+24*z^6+24*z^7)*h
end GSTNativeFermatTwelveSeed
