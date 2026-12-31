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
/-! Exact weighted point-ledger arithmetic and dimension-drop termination
for the native translated-overlap fusion of finite-left carriers. Actual
closed schemes, right translations, and left-image dimension drops are
independent geometry receipts in the accompanying research checkpoint.
Research draft, uncompiled. -/
namespace GSTNativeCarrierFusion
variable {P : Type*} [DecidableEq P]

def read (w : P → ℚ) (s : Finset P) : ℚ := ∑ q ∈ s, w q

theorem union_inter_read (w : P → ℚ) (a b : Finset P) :
    read w (a ∪ b) + read w (a ∩ b) = read w a + read w b := by
  unfold read
  first
  | exact Finset.sum_union_inter
  | exact Finset.sum_union_inter a b w
  | exact Finset.sum_union_inter (f := w) a b

variable {C : Type*}

/-- One translated overlap step preserves total read, which includes the
remaining overlap debt. Termination is uniform in the source index. -/
theorem recover_read {I : Type*} (read : C → I → ℚ)
    (height : C → ℕ) (m : ℕ) (step : C → C)
    (settled : C → Prop) [DecidablePred settled]
    (hdrop : ∀ c, ¬ settled c → height (step c) < height c)
    (hsettled : ∀ c, height c < m → settled c)
    (hkeep : ∀ c i, read (step c) i = read c i)
    (c : C) : ∃ b, settled b ∧ ∀ i, read b i = read c i := by
  have hs : ∀ n (c : C), height c = n →
      ∃ b, settled b ∧ ∀ i, read b i = read c i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      by_cases h : settled a
      · exact ⟨a,h,fun _ => rfl⟩
      · have hlt : height (step a) < n := by
          rw [← ha]
          exact hdrop a h
        obtain ⟨b,hb,hr⟩ := ih (height (step a)) hlt (step a) rfl
        exact ⟨b,hb,fun i => (hr i).trans (hkeep a i)⟩
  exact hs (height c) c rfl

/-- The residual intersection contributes zero once its left image cannot
contain a source of the specified dimension. -/
theorem remove_debt {I : Type*} (visible debt total : I → ℚ)
    (h : ∀ i, visible i + debt i = total i)
    (hz : ∀ i, debt i = 0) : ∀ i, visible i = total i := by
  intro i
  simpa [hz i] using h i

end GSTNativeCarrierFusion
