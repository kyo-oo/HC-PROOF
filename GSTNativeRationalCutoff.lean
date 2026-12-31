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


/-!
# Native D-fold finite prefix
Corrections to the impossible universally quantified budget and the
unbounded label list in GSTDFoldBirthGeneralization.lean (Astra 89fa2c6).
Rational class-span growth, not increasing denominator lattices, is the
productive criterion. No claim that an arbitrary-X geometric birth exists.
Research draft; not yet compiled.
-/
namespace GSTNativeRationalCutoff

theorem impossible_depth_budget
    (h : ∀ n j : ℕ, ∃ w : List ℕ, w.length + j + 1 ≤ n + 1) : False := by
  obtain ⟨w, hw⟩ := h 0 1
  omega

/-- A word-length budget alone admits arbitrary future indices. -/
theorem length_budget_not_prefix (k : ℕ) :
    ∃ w : List ℕ, w.length + 0 + 1 ≤ 2 ∧ k ∈ w := by
  exact ⟨[k], by simp, by simp⟩

def prefixWord (n : ℕ) (w : List ℕ) : Prop :=
  ∀ k ∈ w, k < n

theorem prefixWord_mono {n m : ℕ} {w : List ℕ}
    (h : n ≤ m) (hw : prefixWord n w) : prefixWord m w := by
  intro k hk
  exact lt_of_lt_of_le (hw k hk) h

variable {A B : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B]

def classSpan (cl : A →ₗ[ℚ] B) (L : ℕ → Set A) (n : ℕ) : Submodule ℚ B :=
  Submodule.span ℚ (cl '' L n)

theorem classSpan_mono (cl : A →ₗ[ℚ] B) (L : ℕ → Set A)
    (hL : Monotone L) : Monotone (classSpan cl L) := by
  intro n m hnm
  apply Submodule.span_mono
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, hL hnm ha, rfl⟩

theorem birth_strict (cl : A →ₗ[ℚ] B) (L : ℕ → Set A)
    (hL : Monotone L) (n : ℕ) (a : A) (ha : a ∈ L (n+1))
    (hesc : cl a ∉ classSpan cl L n) :
    classSpan cl L n < classSpan cl L (n+1) := by
  refine lt_of_le_of_ne (classSpan_mono cl L hL (Nat.le_succ n)) ?_
  intro heq
  apply hesc
  rw [heq]
  exact Submodule.subset_span ⟨a, ha, rfl⟩

variable [FiniteDimensional ℚ B]

theorem prefix_rank (V : ℕ → Submodule ℚ B) (N : ℕ)
    (hprod : ∀ n < N, V n < V (n+1)) :
    ∀ n ≤ N, n + Module.finrank ℚ (V 0) ≤ Module.finrank ℚ (V n) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hlt : n < N := by omega
    have hstep := Submodule.finrank_lt_finrank_of_lt (hprod n hlt)
    have hprev := ih (by omega)
    omega

theorem prefix_budget (V : ℕ → Submodule ℚ B) (N : ℕ)
    (hprod : ∀ n < N, V n < V (n+1)) :
    N + Module.finrank ℚ (V 0) ≤ Module.finrank ℚ B :=
  le_trans (prefix_rank V N hprod N le_rfl) (Submodule.finrank_le (V N))

/-- First plateau only; permanent stopping needs an independent recurrence. -/
theorem first_stall (V : ℕ → Submodule ℚ B) (hV : Monotone V) :
    ∃ n ≤ Module.finrank ℚ B, V (n+1) = V n := by
  by_contra! h
  have hp : ∀ n < Module.finrank ℚ B + 1, V n < V (n+1) := by
    intro n hn
    exact lt_of_le_of_ne (hV (Nat.le_succ n)) (Ne.symm (h n (by omega)))
  have hh := prefix_budget V (Module.finrank ℚ B + 1) hp
  omega

end GSTNativeRationalCutoff
