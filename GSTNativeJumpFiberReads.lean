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


namespace GSTNativeJumpFiber

def primitiveWeight (p i : ℤ) : ℤ := (i + 1) * (p + 1 - i)

theorem primitive_four_reads (p i s : ℤ) :
    s * primitiveWeight p i - 3 * s * primitiveWeight p (i+1) +
      3 * s * primitiveWeight p (i+2) - s * primitiveWeight p (i+3) = 0 := by
  unfold primitiveWeight
  ring

theorem boundary_left (p : ℤ) : primitiveWeight p (-1) = 0 := by
  unfold primitiveWeight
  ring

theorem boundary_right (p : ℤ) : primitiveWeight p (p+1) = 0 := by
  unfold primitiveWeight
  ring

theorem primitive_nonzero (p : ℤ) (hp : 0 ≤ p) : primitiveWeight p 0 ≠ 0 := by
  unfold primitiveWeight
  intro h
  nlinarith

theorem gram_recurrence (m : ℤ) : 2 * (m + 2) - (m + 1) = m + 3 := by ring

def delta : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f, x => f x
  | n+1, f, x => delta n f (x+1) - delta n f x

theorem delta_linear (n : ℕ) (f : ℤ → ℤ) (a : ℤ) : ∀ x : ℤ,
    delta (n+1) (fun y => (y-a)*f y) x =
      (x-a)*delta (n+1) f x + ((n+1 : ℕ) : ℤ)*delta n f (x+1) := by
  induction n with
  | zero =>
      intro x
      simp only [delta, Nat.cast_one]
      ring
  | succ n ih =>
      intro x
      change delta (n+1) (fun y => (y-a)*f y) (x+1) -
        delta (n+1) (fun y => (y-a)*f y) x =
        (x-a)*(delta (n+1) f (x+1)-delta (n+1) f x) +
          ((n+1+1 : ℕ) : ℤ)*delta (n+1) f (x+1)
      rw [ih (x+1), ih x]
      simp only [delta, Nat.cast_add, Nat.cast_one]
      ring

def factors : List ℤ → ℤ → ℤ
  | [], _ => 1
  | a :: as, x => (x-a) * factors as x

theorem delta_factors (ls : List ℤ) : ∀ x : ℤ,
    delta (ls.length+1) (factors ls) x = 0 := by
  induction ls with
  | nil =>
      intro x
      simp [factors, delta]
  | cons a ls ih =>
      intro x
      change delta (ls.length+1+1) (fun y => (y-a)*factors ls y) x = 0
      rw [delta_linear]
      have h : delta (ls.length+1+1) (factors ls) x = 0 := by
        change delta (ls.length+1) (factors ls) (x+1) -
          delta (ls.length+1) (factors ls) x = 0
        simp only [ih, sub_self]
      rw [h, ih (x+1)]
      ring

end GSTNativeJumpFiber
