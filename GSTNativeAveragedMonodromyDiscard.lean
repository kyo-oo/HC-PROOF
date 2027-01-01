import Mathlib.Tactic
import Mathlib.Data.Real.Basic
namespace GSTNativeAveragedMonodromyDiscard
open scoped BigOperators
variable {I : Type*} [Fintype I]
theorem markov_discard (Δ : I → ℝ) (τ : ℝ) (hτ : 0 < τ) (hn : ∀ i, 0 ≤ Δ i) :
    ((Finset.univ.filter (fun i => τ < Δ i)).card : ℝ) * τ ≤ ∑ i, Δ i := by
  classical
  let S : Finset I := Finset.univ.filter (fun i => τ < Δ i)
  calc
    (S.card : ℝ) * τ = ∑ i ∈ S, τ := by simp
    _ ≤ ∑ i ∈ S, Δ i := by
      apply Finset.sum_le_sum
      intro i hi
      exact ((Finset.mem_filter.mp hi).2).le
    _ ≤ ∑ i, Δ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hn i)
theorem discard_read_bound (Δ q : I → ℝ) (τ L : ℝ)
    (hτ : 0 < τ) (hL : 0 ≤ L) (hn : ∀ i, 0 ≤ Δ i)
    (hq : ∀ i, q i ≤ L) :
    τ * (∑ i ∈ Finset.univ.filter (fun i => τ < Δ i), q i) ≤ L*(∑ i,Δ i) := by
  classical
  let S : Finset I := Finset.univ.filter (fun i => τ < Δ i)
  have hsum : (∑ i ∈ S, q i) ≤ (S.card:ℝ)*L := by
    calc
      _ ≤ ∑ _i ∈ S, L := Finset.sum_le_sum (fun i _ => hq i)
      _ = _ := by simp
  have hm := markov_discard Δ τ hτ hn
  change (S.card:ℝ)*τ ≤ ∑ i, Δ i at hm
  calc
    τ * (∑ i ∈ S, q i) ≤ τ*((S.card:ℝ)*L) := mul_le_mul_of_nonneg_left hsum hτ.le
    _ = L*((S.card:ℝ)*τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hL
theorem retained_with_repairs (before lost repair after η E : ℝ)
    (hb : η ≤ before) (hl : lost ≤ E) (hr : -repair ≤ after-(before-lost)) :
    η-E-repair ≤ after := by linarith
end GSTNativeAveragedMonodromyDiscard
