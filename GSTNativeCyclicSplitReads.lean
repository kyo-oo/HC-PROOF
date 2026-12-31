import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace GSTNativeCyclicSplitReads

def crossRead (d e : ℤ) : ℕ → ℤ
  | 0 => 0
  | p+1 => e + (1-d*e)*crossRead d e p

theorem cross_clear (d e : ℤ) (p : ℕ) :
    d*crossRead d e p = 1-(1-d*e)^p := by
  induction p with
  | zero => simp [crossRead]
  | succ p ih =>
      simp only [crossRead, pow_succ]
      calc
        d*(e+(1-d*e)*crossRead d e p) = d*e+(1-d*e)*(d*crossRead d e p) := by ring
        _ = d*e+(1-d*e)*(1-(1-d*e)^p) := by rw [ih]
        _ = 1-(1-d*e)^p*(1-d*e) := by ring

def selfRead (d e : ℤ) (p : ℕ) : ℤ := 1-(d-1)*crossRead d e p

theorem contrast_read (d e : ℤ) (p : ℕ) :
    selfRead d e p - crossRead d e p = (1-d*e)^p := by
  unfold selfRead
  calc
    1-(d-1)*crossRead d e p-crossRead d e p = 1-d*crossRead d e p := by ring
    _ = (1-d*e)^p := by rw [cross_clear]; ring

theorem same_contrast (d e : ℤ) (p : ℕ) :
    2*selfRead d e p-2*crossRead d e p = 2*(1-d*e)^p := by
  calc
    2*selfRead d e p-2*crossRead d e p = 2*(selfRead d e p-crossRead d e p) := by ring
    _ = 2*(1-d*e)^p := by rw [contrast_read]

theorem distinct_contrast (d e : ℤ) (p : ℕ) :
    crossRead d e p-crossRead d e p-crossRead d e p+selfRead d e p = (1-d*e)^p := by
  calc
    crossRead d e p-crossRead d e p-crossRead d e p+selfRead d e p = selfRead d e p-crossRead d e p := by ring
    _ = (1-d*e)^p := contrast_read d e p

end GSTNativeCyclicSplitReads
