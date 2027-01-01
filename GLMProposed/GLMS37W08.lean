/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W08).

Task A.8 (challenge tasks 3–7, "hidden preselected cycles or matched columns"), abstract content.

A *preselected bank* is a set `s` of cycles (with cycle classes `cl c`) that was fixed BEFORE the
detector `q : F →ₗ[ℚ] ℚ` is inspected.  A construction that answers every detector `q` with `q α ≠ 0`
by some bank element `c ∈ s` with `q (cl c) ≠ 0` therefore pins the Hodge class `α` to the ℚ-span of
the bank's classes — and nothing else.  Mathlib-only; no repository import; never compiled here.

Main result (`fixed_bank_iff`):
  (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c ∈ s, q (cl c) ≠ 0)  ↔  α ∈ Submodule.span ℚ (cl '' s)
Direction ⇐ is the one-line span argument.  Direction ⇒ is by contrapositive: if `α` is outside
the span, the repo-verified Mathlib separator `Submodule.exists_dual_map_eq_bot_of_notMem` gives a
functional `q` with `q α ≠ 0` and `(span ℚ (cl '' s)).map q = ⊥`, so `q (cl c) = 0` for every
`c ∈ s`.  No finiteness of the bank is needed (the separator needs only that `F` is a ℚ-vector
space); the `Finset` form is a corollary of the `Set` form.
-/
import Mathlib

namespace GLMS37W08

/-! ## §1 The fixed-bank lemma -/

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- **THE FIXED-BANK LEMMA.**  A class `α` is seen by every detector that sees `α` through the
fixed bank `s` if and only if `α` lies in the ℚ-span of the bank's cycle classes. -/
theorem fixed_bank_iff (cl : C →ₗ[ℚ] F) (s : Set C) (α : F) :
    (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c ∈ s, q (cl c) ≠ 0) ↔
      α ∈ Submodule.span ℚ (cl '' s) := by
  constructor
  · -- ⇒ by contrapositive: a functional vanishing on the span but not on α.
    intro h
    by_contra hα
    obtain ⟨q, hqα, hq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance
    obtain ⟨c, hc, hqc⟩ := h q hqα
    apply hqc
    have hmem : cl c ∈ Submodule.span ℚ (cl '' s) :=
      Submodule.subset_span (Set.mem_image_of_mem cl hc)
    have hqmem : q (cl c) ∈ (Submodule.span ℚ (cl '' s)).map q :=
      Submodule.mem_map_of_mem hmem
    rw [hq] at hqmem
    exact (Submodule.mem_bot _).mp hqmem
  · -- ⇐: a detector vanishing on the whole bank vanishes on its span, hence on α.
    intro hα q hqα
    by_contra hcon
    have hzero : ∀ c ∈ s, q (cl c) = 0 := by
      intro c hc
      by_contra hne
      exact hcon ⟨c, hc, hne⟩
    have hK : Submodule.span ℚ (cl '' s) ≤ LinearMap.ker q :=
      Submodule.span_le.mpr (fun y hy => by
        obtain ⟨c, hc, rfl⟩ := hy
        exact LinearMap.mem_ker.mpr (hzero c hc))
    exact hqα (LinearMap.mem_ker.mp (hK hα))

/-- The `Finset` form of the fixed-bank lemma (the bank read as the set of its members). -/
theorem fixed_bank_iff_finset (cl : C →ₗ[ℚ] F) (s : Finset C) (α : F) :
    (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c ∈ s, q (cl c) ≠ 0) ↔
      α ∈ Submodule.span ℚ (cl '' (↑s : Set C)) :=
  fixed_bank_iff cl (↑s) α

/-! ## §2 Corollaries: the acceptance target restricted to a preselected bank -/

/-- The acceptance target at `α` (session-037 BRIEF §3 F1), restricted to answers drawn from the
fixed bank `s` (the bank is chosen before the detector `q` is seen). -/
def FixedBankAccepts (cl : C →ₗ[ℚ] F) (s : Set C) (α : F) : Prop :=
  ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c ∈ s, q (cl c) ≠ 0

/-- A preselected bank meets the acceptance target at `α` exactly when `α` is a rational
combination of the bank's cycle classes. -/
theorem fixed_bank_meets_target_iff (cl : C →ₗ[ℚ] F) (s : Set C) (α : F) :
    FixedBankAccepts cl s α ↔ α ∈ Submodule.span ℚ (cl '' s) :=
  fixed_bank_iff cl s α

/-- **A PRESELECTED BANK CANNOT PAY OUTSIDE ITS SPAN.**  If `α` is not a rational combination of
the classes of the bank, there is a detector `q` with `q α ≠ 0` that vanishes on every class of
the bank — so no answer drawn from the bank can serve `α`. -/
theorem fixed_bank_cannot_pay (cl : C →ₗ[ℚ] F) (s : Set C) (α : F)
    (hα : α ∉ Submodule.span ℚ (cl '' s)) :
    ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ c ∈ s, q (cl c) = 0 := by
  obtain ⟨q, hqα, hq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance
  refine ⟨q, hqα, fun c hc => ?_⟩
  have hmem : cl c ∈ Submodule.span ℚ (cl '' s) :=
    Submodule.subset_span (Set.mem_image_of_mem cl hc)
  have hqmem : q (cl c) ∈ (Submodule.span ℚ (cl '' s)).map q :=
    Submodule.mem_map_of_mem hmem
  rw [hq] at hqmem
  exact (Submodule.mem_bot _).mp hqmem

/-- Restatement of the fixed-bank lemma as an implication: a preselected bank that answers every
detector of `α` forces `α` into the span of its classes (the "matched columns" of the bank). -/
theorem fixed_bank_answers_force_mem_span (cl : C →ₗ[ℚ] F) (s : Set C) (α : F)
    (h : ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ c ∈ s, q (cl c) ≠ 0) :
    α ∈ Submodule.span ℚ (cl '' s) :=
  (fixed_bank_iff cl s α).mp h

/-- The contrapositive, stated for a subspace of Hodge classes: if the Hodge subspace `D` has a
class outside the span of the bank, then the bank fails the acceptance target at that class. -/
theorem fixed_bank_misses_hodge_class (cl : C →ₗ[ℚ] F) (s : Set C) (D : Submodule ℚ F)
    (hD : ¬ D ≤ Submodule.span ℚ (cl '' s)) :
    ∃ α ∈ D, ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ c ∈ s, q (cl c) = 0 := by
  obtain ⟨α, hαD, hα⟩ := SetLike.not_le_iff_exists.mp hD
  exact ⟨α, hαD, fixed_bank_cannot_pay cl s α hα⟩

end GLMS37W08

#print axioms GLMS37W08.fixed_bank_iff
#print axioms GLMS37W08.fixed_bank_iff_finset
#print axioms GLMS37W08.fixed_bank_meets_target_iff
#print axioms GLMS37W08.fixed_bank_cannot_pay
#print axioms GLMS37W08.fixed_bank_answers_force_mem_span
#print axioms GLMS37W08.fixed_bank_misses_hodge_class
