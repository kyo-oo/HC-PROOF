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


namespace GSTNativeOrderedAndTripleReads
variable {R : Type*} [CommRing R]

def k0 (x : R) := (1+x)^3
def k1 (x : R) := x*(1+x)^2
def k2 (x : R) := x^2*(1+x)
def denom (x : R) := (1+x)*(1+2*x)*(1+3*x)

theorem trivial_num (x : R) : k0 x+3*k1 x+2*k2 x=denom x := by
  unfold k0 k1 k2 denom
  ring

theorem standard_num (x : R) : (k0 x-k2 x)*(1+3*x)=denom x := by
  unfold k0 k2 denom
  ring

theorem sign_num (x : R) : k0 x-3*k1 x+2*k2 x=(1+x)*(1-x) := by
  unfold k0 k1 k2
  ring

theorem sign_fraction_clear (x : R) : 1-x=4*(1+2*x)-3*(1+3*x) := by ring

theorem sign_full_clear (x : R) : k0 x-3*k1 x+2*k2 x=4*(1+x)*(1+2*x)-3*(1+x)*(1+3*x) := by
  unfold k0 k1 k2
  ring

def tripleEuler (e : ℚ) := 12-18*e+9*e^2
def tripleSelf (e : ℚ) := 4*((10-15*e+9*e^2)-(5-3*e)*(3-3*e/2)+(3-3*e/2)^2)-tripleEuler e

theorem triple_self_read (e : ℚ) : tripleSelf e=4-12*e+18*e^2 := by
  unfold tripleSelf tripleEuler
  ring

theorem triple_contrast_read (e : ℚ) : 2*tripleSelf e-2*(4-tripleSelf e)=8*(3*e-1)^2 := by
  rw [triple_self_read]
  ring

theorem triple_contrast_pos (e : ℚ) (he : 1 ≤ e) : 0 < 8*(3*e-1)^2 := by
  have h : 0 < 3*e-1 := by linarith
  positivity

end GSTNativeOrderedAndTripleReads
