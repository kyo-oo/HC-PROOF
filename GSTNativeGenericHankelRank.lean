import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic

namespace GSTNativeGenericHankelRank
open Set MeasureTheory

variable {X K : Type*} [MeasurableSpace X] [Zero K]

/-- An a.e. finite actual minor bank has a uniform finite bound, provided
    every nonidentically-zero minor has null zero locus. The latter is a
    separate analytic fact, not an assumed finite-count bound. -/
theorem finite_bank_uniform (μ : Measure X) (hμ : μ univ ≠ 0)
    (minor : ℕ → ℕ → X → K)
    (hzero : ∀ k j, (∃ x, minor k j x ≠ 0) →
      μ {x | minor k j x = 0} = 0)
    (hfinite : ∀ᵐ x ∂μ, ∃ n : ℕ, ∀ k ≥ n, ∀ j, minor k j x = 0) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ j x, minor k j x = 0 := by
  classical
  let E (n : ℕ) : Set X := {x | ∀ k ≥ n, ∀ j, minor k j x = 0}
  by_contra! h
  have hz : ∀ n, μ (E n) = 0 := by
    intro n
    obtain ⟨k,hk,j,x,hx⟩ := h n
    exact measure_mono_null (fun y hy => hy k hk j) (hzero k j ⟨x,hx⟩)
  have hE : μ (⋃ n, E n) = 0 := measure_iUnion_null hz
  have hc : μ (⋃ n, E n)ᶜ = 0 := by
    rw [ae_iff] at hfinite
    have heq : (⋃ n, E n)ᶜ = {x | ¬ ∃ n : ℕ, ∀ k ≥ n, ∀ j, minor k j x = 0} := by
      ext x
      simp [E]
    exact heq ▸ hfinite
  exact hμ (by simpa only [Set.union_compl_self] using measure_union_null hE hc)

/-- The least finite global vanishing threshold controls the generic rank.
    Either the entire bank is identically zero, or some minor immediately
    below the threshold is nonzero a.e. and every higher minor vanishes
    globally. The particular minor is fixed, not selected separately at
    each point. -/
theorem generic_threshold (μ : Measure X) (hμ : μ univ ≠ 0)
    (minor : ℕ → ℕ → X → K)
    (hzero : ∀ k j, (∃ x, minor k j x ≠ 0) →
      μ {x | minor k j x = 0} = 0)
    (hfinite : ∀ᵐ x ∂μ, ∃ n : ℕ, ∀ k ≥ n, ∀ j, minor k j x = 0) :
    (∀ k j x, minor k j x = 0) ∨
    ∃ r j : ℕ, (∀ k > r, ∀ l x, minor k l x = 0) ∧
      (∀ᵐ x ∂μ, minor r j x ≠ 0) := by
  classical
  let P (n : ℕ) : Prop := ∀ k ≥ n, ∀ j x, minor k j x = 0
  have hP : ∃ n, P n := finite_bank_uniform μ hμ minor hzero hfinite
  have hs := Nat.find_spec hP
  by_cases he : Nat.find hP = 0
  · left
    intro k j x
    exact hs k (by omega) j x
  · right
    let r := Nat.find hP - 1
    have hr : r < Nat.find hP := by dsimp [r]; omega
    have hn : ¬ P r := Nat.find_min hP hr
    change ¬ (∀ k ≥ r, ∀ j x, minor k j x = 0) at hn
    push Not at hn
    obtain ⟨k,hk,j,x,hx⟩ := hn
    have hkr : k = r := by
      by_contra hne
      exact hx (hs k (by dsimp [r] at *; omega) j x)
    subst k
    refine ⟨r,j,?_,?_⟩
    · intro k hk l y
      exact hs k (by dsimp [r] at *; omega) l y
    · rw [ae_iff]
      simpa using hzero r j ⟨x,hx⟩
end GSTNativeGenericHankelRank
