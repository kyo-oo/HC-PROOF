/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W19)
GLMS37W19.lean — the DESCENT LAW for a mixed class through the actual classes.
Boss's task C.19: "Handle mixed u by lower-grade descent without assuming grade p."

Self-contained: `import Mathlib` only (Mathlib v4.33.0-rc2), no repository import.
Written in a sandbox WITHOUT a Lean toolchain: this file has never been compiled.
Label: ABSTRACT-LEAN-UNCHECKED. No placeholders, no decision procedures, no new axiom.

Abstract content. `F` is a ℚ-vector space (the rational cohomology of one chart), `A` is the
submodule of ACTUAL classes (the range of the cycle-class map), `s` indexes the lower Hodge
grades, `g j` is the lower component of grade `p − j` and `u₀` the top component (grade `p`).
The mixed class is `mixed u₀ s g = u₀ + ∑ j ∈ s, g j`.

DESCENT LAW.
(a) `descent_iff`                — if every lower component is actual, the mixed class is actual
                                    iff its top component is actual (add / subtract `∑ g j`).
(b) `descent_contrapositive`     — a non-actual top component makes the mixed class non-actual.
(c) `descent_needs_lower_grades` — the hypothesis "every lower component is actual" is NOT
                                    removable: an explicit counterexample in `ℚ × ℚ`.
(d) `lowerGradesActual`          — the hypothesis named, with its meaning (a docstring only).

Every Mathlib identifier below was checked against this repository's CI-compiled files or
against the Mathlib v4.33.0-rc2 source (see research/glm/session-037/W19-lower-grade-descent.md).
-/

import Mathlib

namespace GLMS37W19

variable {F : Type*} [AddCommGroup F] [Module ℚ F] {ι : Type*}

/-- The mixed class `u = u₀ + ∑_{j ∈ s} g j`: the top component `u₀` (grade `p`) plus the lower
components `g j` (grade `p − j`, `j ≥ 1`). -/
def mixed (u₀ : F) (s : Finset ι) (g : ι → F) : F := u₀ + ∑ j ∈ s, g j

/-- **(a) DESCENT LAW.** A submodule is closed under addition and subtraction, so once every
lower component `g j` is actual (`g j ∈ A`) the sum `∑ j ∈ s, g j` is actual and
`u₀ = (u₀ + ∑ j ∈ s, g j) - ∑ j ∈ s, g j`. Hence the mixed class is actual iff its top
component is. This is DOT's "u₀ actual by subtraction", and its converse, in one statement. -/
theorem descent_iff (A : Submodule ℚ F) (u₀ : F) (s : Finset ι) (g : ι → F)
    (hl : ∀ j ∈ s, g j ∈ A) : mixed u₀ s g ∈ A ↔ u₀ ∈ A := by
  unfold mixed
  have hsum : (∑ j ∈ s, g j) ∈ A := A.sum_mem hl
  constructor
  · intro h
    have hu : u₀ = (u₀ + ∑ j ∈ s, g j) - ∑ j ∈ s, g j := by abel
    rw [hu]
    exact A.sub_mem h hsum
  · intro h
    exact A.add_mem h hsum

/-- **(b) CONTRAPOSITIVE.** If every lower component is actual and the top component is NOT
actual, then the mixed class is NOT actual: descent is an equivalence, not a one-way repair. -/
theorem descent_contrapositive (A : Submodule ℚ F) (u₀ : F) (s : Finset ι) (g : ι → F)
    (hl : ∀ j ∈ s, g j ∈ A) (h₀ : u₀ ∉ A) : mixed u₀ s g ∉ A :=
  fun hm => h₀ ((descent_iff A u₀ s g hl).mp hm)

/-- In `ℚ × ℚ` with actual classes `A = span ℚ {e₀}`, `e₀ = (1, 0)`: a vector with nonzero
second coordinate is NOT actual, because a rational multiple `a • (1, 0)` of `e₀` has second
coordinate `a * 0 = 0`. -/
theorem not_mem_span_e0 {c d : ℚ} (hd : d ≠ 0) :
    (c, d) ∉ Submodule.span ℚ ({(1, 0)} : Set (ℚ × ℚ)) := by
  intro h
  rw [Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  have h2 := congrArg Prod.snd ha
  rw [Prod.smul_mk] at h2
  have h3 : a • (0:ℚ) = d := h2
  rw [smul_eq_mul, mul_zero] at h3
  exact hd h3.symm

/-- **(c) THE HIDDEN HYPOTHESIS, MADE EXACT.** The implication `mixed u₀ s g ∈ A → u₀ ∈ A`
FAILS when a lower component is not actual. Here `F = ℚ × ℚ`, `A = span ℚ {(1, 0)}`, one lower
component `g 0 = -(0, 1) = -e₁`, top component `u₀ = e₁ = (0, 1)`. The mixed class is
`u = e₁ + (-e₁) = 0 ∈ A`, but `u₀ = e₁ ∉ A` and `g 0 ∉ A`. -/
theorem descent_needs_lower_grades :
    ∃ (A : Submodule ℚ (ℚ × ℚ)) (s : Finset (Fin 1)) (g : Fin 1 → ℚ × ℚ) (u₀ : ℚ × ℚ),
      mixed u₀ s g ∈ A ∧ u₀ ∉ A ∧ ¬ (∀ j ∈ s, g j ∈ A) := by
  refine' ⟨Submodule.span ℚ ({(1, 0)} : Set (ℚ × ℚ)), Finset.univ,
    fun _ => -((0:ℚ), (1:ℚ)), ((0:ℚ), (1:ℚ)), ?_, not_mem_span_e0 (one_ne_zero), ?_⟩
  · have h1 : ∑ j ∈ (Finset.univ : Finset (Fin 1)), (fun _ => -((0:ℚ), (1:ℚ))) j
        = -((0:ℚ), (1:ℚ)) := by
      rw [Fin.sum_univ_one]
    show ((0:ℚ), (1:ℚ)) +
      ∑ j ∈ (Finset.univ : Finset (Fin 1)), (fun _ => -((0:ℚ), (1:ℚ))) j ∈ _
    rw [h1, add_neg_cancel]
    exact Submodule.zero_mem _
  · intro hall
    have hg : -((0:ℚ), (1:ℚ)) ∈ Submodule.span ℚ ({(1, 0)} : Set (ℚ × ℚ)) :=
      hall 0 (Finset.mem_univ 0)
    have hg' := Submodule.neg_mem _ hg
    rw [neg_neg] at hg'
    exact not_mem_span_e0 (one_ne_zero) hg'

/-- **(d) `descent_is_hodge_at_lower_grades` — the hypothesis named (a definition, not a theorem).**
`lowerGradesActual A s g` is exactly the hypothesis of `descent_iff`: every lower component
`g j` (grade `p − j`, `j ≥ 1`) is an actual class, which is the chart Hodge statement for the
lower grades `p − j` on the SAME chart `X`; the descent law therefore REDUCES grade-`p`
acquisition for the mixed class `u` to (i) grade-`p` acquisition of the top component `u₀` and
(ii) the Hodge statement at the lower grades — it does not remove Hodge-strength. -/
def lowerGradesActual (A : Submodule ℚ F) (s : Finset ι) (g : ι → F) : Prop := ∀ j ∈ s, g j ∈ A

#print axioms descent_iff
#print axioms descent_contrapositive
#print axioms not_mem_span_e0
#print axioms descent_needs_lower_grades

end GLMS37W19
