import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace GSTNativeBinaryRootContrast
variable {R : Type*} [CommRing R]

def omit0 (t d : R) : R := (t-d)*t*(t+d)*(t+2*d)
def omit1 (t d : R) : R := (t-2*d)*t*(t+d)*(t+2*d)
def omit2 (t d : R) : R := (t-2*d)*(t-d)*(t+d)*(t+2*d)
def omit3 (t d : R) : R := (t-2*d)*(t-d)*t*(t+2*d)
def omit4 (t d : R) : R := (t-2*d)*(t-d)*t*(t+d)
def num22 (t d : R) : R := omit0 t d - 2*omit2 t d + omit4 t d
def num31 (t d : R) : R := omit0 t d - omit1 t d - omit3 t d + omit4 t d

theorem num22_exact (t d : R) : num22 t d = 8*d^2*(t^2-d^2) := by
  unfold num22 omit0 omit2 omit4
  ring

theorem num31_exact (t d : R) : num31 t d = 6*d^2*t^2 := by
  unfold num31 omit0 omit1 omit3 omit4
  ring

theorem contrast_clear (t d : R) : 3*num22 t d - 4*num31 t d = -24*d^4 := by
  rw [num22_exact, num31_exact]
  ring

theorem intrinsic_contrast (d c1 c2 : R) (h : d^2 = c1^2-4*c2) :
    -12*d^2 = 48*c2-12*c1^2 := by
  rw [h]
  ring

def cubicDisc (a b c : R) : R := a^2*b^2-4*b^3-4*a^3*c-27*c^2+18*a*b*c
def depressedP (a b : R) : R := 3*b-a^2
def depressedQ (a b c : R) : R := 2*a^3-9*a*b+27*c

theorem cubic_depress (a b c : R) :
    27*cubicDisc a b c = -4*(depressedP a b)^3-(depressedQ a b c)^2 := by
  unfold cubicDisc depressedP depressedQ
  ring

def cuspDisc (u v : R) : R := -4*u^3-27*v^2

theorem cusp_expansion (u v x y : R) : cuspDisc (u+x) (v+y) - cuspDisc u v =
    (-12*u^2*x-54*v*y)+(-12*u*x^2-27*y^2)-4*x^3 := by
  unfold cuspDisc
  ring

theorem node_polar (x y u v : R) : (x+u)*(y+v)-x*y-u*v = x*v+u*y := by ring

end GSTNativeBinaryRootContrast
