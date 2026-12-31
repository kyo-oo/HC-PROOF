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

open scoped BigOperators Classical
/-! Native bounded monomial reduction ledger. Actual reduction identities
and root persistence are distinct geometric receipts. Uncompiled draft. -/
namespace GSTNativeBoundedRootReduction
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

def totalDegree (a : ι → ℕ) : ℕ := ∑ i, a i

def box (D : ℕ) (m : (ι → ℕ) → V) : Set V :=
  Set.range (fun a : ι → Fin (D+1) => m (fun i => (a i).val))

theorem bounded_span (D : ℕ) (m : (ι → ℕ) → V)
    (step : ∀ a, ¬ (∀ i, a i ≤ D) →
      ∃ (s : Finset (ι → ℕ)) (c : (ι → ℕ) → K),
        (∀ b ∈ s, totalDegree b < totalDegree a) ∧
        m a = ∑ b ∈ s, c b • m b) :
    ∀ a, m a ∈ Submodule.span K (box D m) := by
  classical
  let S := Submodule.span K (box D m)
  have go : ∀ n : ℕ, ∀ a, totalDegree a = n → m a ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      by_cases hb : ∀ i, a i ≤ D
      · change m a ∈ Submodule.span K (box D m)
        apply Submodule.subset_span
        exact ⟨fun i => ⟨a i, Nat.lt_succ_of_le (hb i)⟩, rfl⟩
      · obtain ⟨s,c,hd,he⟩ := step a hb
        rw [he]
        apply S.sum_mem
        intro b hbs
        exact S.smul_mem (c b) (ih (totalDegree b) (by simpa [ha] using hd b hbs) b rfl)
  intro a
  exact go (totalDegree a) a rfl

theorem box_spans_top (D : ℕ) (m : (ι → ℕ) → V)
    (step : ∀ a, ¬ (∀ i, a i ≤ D) →
      ∃ (s : Finset (ι → ℕ)) (c : (ι → ℕ) → K),
        (∀ b ∈ s, totalDegree b < totalDegree a) ∧
        m a = ∑ b ∈ s, c b • m b)
    (gen : Submodule.span K (Set.range m) = ⊤) :
    Submodule.span K (box D m) = ⊤ := by
  apply top_unique
  rw [← gen]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact bounded_span D m step a

theorem box_index_count (D : ℕ) :
    Fintype.card (ι → Fin (D+1)) = (D+1) ^ Fintype.card ι := by
  classical
  simp [Fintype.card_fun]
end GSTNativeBoundedRootReduction
