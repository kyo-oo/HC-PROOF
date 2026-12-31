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

open scoped BigOperators

/-!
# Native complementary token balance
Finite-list integer proof compiler for the native spanning-forest inverse join.
A nonzero determinant/left certificate and actual phase geometry are separate.
Research draft; not yet locally compiled.
-/
namespace GSTNativeSawtoothBalance

def centered (d a : ℤ) : ℤ := 2*a-d

theorem centered_complement (d a : ℤ) :
    centered d (d-a) = -centered d a := by
  unfold centered
  ring

variable {R : Type*} [Fintype R] [DecidableEq R]

def posMass (r : R) (t : Bool × R) : ℤ :=
  if t.2 = r ∧ t.1 = true then 1 else 0

def negMass (r : R) (t : Bool × R) : ℤ :=
  if t.2 = r ∧ t.1 = false then 1 else 0

def signedMass (r : R) (t : Bool × R) : ℤ :=
  if t.2 = r then (if t.1 = true then 1 else -1) else 0

theorem signedMass_diff (r : R) (t : Bool × R) :
    signedMass r t = posMass r t - negMass r t := by
  rcases t with ⟨b,s⟩
  cases b <;> by_cases h : s = r <;>
    simp [signedMass,posMass,negMass,h]

def posCount (xs : List (Bool × R)) (r : R) : ℤ :=
  ∑ j : Fin xs.length, posMass r (xs.get j)

def negCount (xs : List (Bool × R)) (r : R) : ℤ :=
  ∑ j : Fin xs.length, negMass r (xs.get j)

def signedCount (xs : List (Bool × R)) (r : R) : ℤ :=
  ∑ j : Fin xs.length, signedMass r (xs.get j)

theorem signedCount_diff (xs : List (Bool × R)) (r : R) :
    signedCount xs r = posCount xs r - negCount xs r := by
  unfold signedCount posCount negCount
  simp only [signedMass_diff, Finset.sum_sub_distrib]

def unitRead (S : R → ℤ) (xs : List (Bool × R)) : ℤ :=
  ∑ j : Fin xs.length,
    if (xs.get j).1 = true then S (xs.get j).2 else -S (xs.get j).2

theorem unit_read_decomposition (S : R → ℤ) (xs : List (Bool × R)) :
    (∑ r, S r * signedCount xs r) = unitRead S xs := by
  unfold unitRead
  calc
    _ = ∑ r, ∑ j : Fin xs.length, S r * signedMass r (xs.get j) := by
      simp only [signedCount, Finset.mul_sum]
    _ = ∑ j : Fin xs.length, ∑ r, S r * signedMass r (xs.get j) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      let t := xs.get j
      change (∑ r, S r * signedMass r t) =
        if t.1 = true then S t.2 else -S t.2
      rw [Finset.sum_eq_single t.2]
      · cases h : t.1 <;> simp [signedMass,h]
      · intro r _ hne
        simp [signedMass, Ne.symm hne]
      · simp

theorem equal_counts_of_trivial_kernel {U : Type*}
    (S : U → R → ℤ) (xs : List (Bool × R))
    (hK : ∀ v : R → ℤ, (∀ u, (∑ r, S u r * v r) = 0) → v = 0)
    (hbal : ∀ u, unitRead (S u) xs = 0) :
    ∀ r, posCount xs r = negCount xs r := by
  have hm : ∀ u, (∑ r, S u r * signedCount xs r) = 0 := by
    intro u
    rw [unit_read_decomposition]
    exact hbal u
  intro r
  have hz : signedCount xs r = 0 := congrFun (hK (signedCount xs) hm) r
  rw [signedCount_diff] at hz
  exact sub_eq_zero.mp hz

/-- Exact integer certificate, avoiding an assumed numerical rank. -/
theorem trivial_kernel_of_left_certificate {U : Type*} [Fintype U]
    (S : U → R → ℤ) (T : R → U → ℤ) (c : ℤ) (hc : c ≠ 0)
    (hcert : ∀ r s, (∑ u, T r u * S u s) = if r = s then c else 0) :
    ∀ v : R → ℤ, (∀ u, (∑ r, S u r * v r) = 0) → v = 0 := by
  intro v hv
  funext r
  have hz : (∑ u, T r u * (∑ s, S u s * v s)) = 0 := by
    simp [hv]
  have hx : (∑ s, (∑ u, T r u * S u s) * v s) = 0 := by
    calc
      _ = ∑ s, ∑ u, (T r u * S u s) * v s := by
        simp only [Finset.sum_mul]
      _ = ∑ u, ∑ s, (T r u * S u s) * v s := Finset.sum_comm
      _ = ∑ u, T r u * (∑ s, S u s * v s) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = 0 := hz
  simp only [hcert] at hx
  have he : (∑ s, (if r=s then c else 0)*v s) = c*v r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  rw [he] at hx
  exact (mul_eq_zero.mp hx).resolve_left hc

end GSTNativeSawtoothBalance
