import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Ring.Nat
open BigOperators

namespace GSTNativeMultiCyclicReads

def hcoeff : List ℕ → ℕ → ℕ
  | [], p => if p = 0 then 1 else 0
  | a :: xs, p => ∑ i ∈ Finset.range (p+1), a^i * hcoeff xs (p-i)

theorem hcoeff_zero (xs : List ℕ) : hcoeff xs 0 = 1 := by
  induction xs with
  | nil => simp [hcoeff]
  | cons a xs ih => simp [hcoeff, ih]

theorem hcoeff_bound (a : ℕ) (xs : List ℕ) (p : ℕ) :
    a^p ≤ hcoeff (a::xs) p := by
  change a^p ≤ ∑ i ∈ Finset.range (p+1), a^i * hcoeff xs (p-i)
  have h : a^p * hcoeff xs (p-p) ≤ ∑ i ∈ Finset.range (p+1), a^i * hcoeff xs (p-i) :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (a^i * hcoeff xs (p-i))) (Finset.mem_range.mpr (Nat.lt_succ_self p))
  simpa [hcoeff_zero] using h

def eigenMagnitude (xs : List ℕ) (p : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (p+1), (xs.length-1).choose j * hcoeff xs (p-j)

theorem eigen_bound (a : ℕ) (xs : List ℕ) (p : ℕ) : a^p ≤ eigenMagnitude (a::xs) p := by
  unfold eigenMagnitude
  have h : ((a::xs).length-1).choose 0 * hcoeff (a::xs) (p-0) ≤
      ∑ j ∈ Finset.range (p+1), ((a::xs).length-1).choose j * hcoeff (a::xs) (p-j) :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (((a::xs).length-1).choose j * hcoeff (a::xs) (p-j))) (Finset.mem_range.mpr (Nat.zero_lt_succ p))
  exact le_trans (hcoeff_bound a xs p) (by simpa using h)

theorem eigen_pos (a : ℕ) (xs : List ℕ) (p : ℕ) (ha : 0 < a) : 0 < eigenMagnitude (a::xs) p :=
  lt_of_lt_of_le (pow_pos ha _) (eigen_bound a xs p)

end GSTNativeMultiCyclicReads
