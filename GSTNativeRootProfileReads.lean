import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Arithmetic receipts for literal finite root-profile parameter maps.
Actual generic degrees, source supports and true class reads are separately
authenticated geometry. Research draft, uncompiled. -/
namespace GSTNativeRootProfileReads

def commonRead (a b j l : ℕ) : ℕ :=
  Nat.choose (a-l) (a-j) * Nat.choose (b-j+l) (b-j)

theorem commonRead_zero (a b j : ℕ) :
    commonRead a b j 0 = Nat.choose a (a-j) := by
  simp [commonRead]

def adjacentLeft (a mu : ℚ) : ℚ := mu*(a-mu+1)
def adjacentRight (b nu : ℚ) : ℚ := nu*(b-nu+1)

theorem adjacent_annihilates (x y mu nu w0 w1 : ℚ)
    (h : nu*y*w1 = -mu*x*w0) :
    w0*(mu*x)+w1*(nu*y)=0 := by
  linear_combination h

theorem common_read_alternates (A B c0 c1 w0 w1 : ℚ)
    (hA : A ≠ 0) (hc : A*c1=B*c0)
    (hw : B*w1= -A*w0) : w1*c1 = -(w0*c0) := by
  have hz : A*(w1*c1+w0*c0)=0 := by
    linear_combination w1*hc+c0*hw
  have hs := (mul_eq_zero.mp hz).resolve_left hA
  linarith

def filler (A B x y w0 w1 w2 : ℚ) : ℚ :=
    w0*x*(x-1)*(A-1)+w1*(x-1)*y*(A+B-2)+w2*(y+1)*y*(B-1)

theorem filler_exact (A B x y w0 w1 w2 : ℚ)
    (h1 : B*y*w1= -(A-1)*x*w0)
    (h2 : (B-1)*(y+1)*w2= -A*(x-1)*w1) :
    B*filler A B x y w0 w1 w2=2*w0*x*(x-1)*(A-1) := by
  unfold filler
  linear_combination (B-2)*(x-1)*h1+B*y*h2

theorem filler_nonzero (A B x y w0 w1 w2 : ℚ)
    (h1 : B*y*w1= -(A-1)*x*w0)
    (h2 : (B-1)*(y+1)*w2= -A*(x-1)*w1)
    (hw0 : w0 ≠ 0) (hx : x ≠ 0) (hx1 : x-1 ≠ 0)
    (ha : A-1 ≠ 0) : filler A B x y w0 w1 w2 ≠ 0 := by
  intro hz
  have he := filler_exact A B x y w0 w1 w2 h1 h2
  rw [hz,mul_zero] at he
  have hn : 2*w0*x*(x-1)*(A-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hw0) hx) hx1) ha
  exact hn he.symm

theorem divided_filler_nonzero (A B x y w0 w1 w2 : ℚ)
    (h : filler A B x y w0 w1 w2 ≠ 0) :
    filler A B x y w0 w1 w2 / 2 ≠ 0 := by
  exact div_ne_zero h (by norm_num)

end GSTNativeRootProfileReads
