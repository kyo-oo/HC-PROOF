/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W05)

THE SELECTION LAW  (Mathlib only; the abstract content of task A.5
"Realize the selected factors over the original scheme").

`C` is a ℚ-vector space of realized cycles (the abstract analogue of
`codimensionCycles V.X p`), `cl : C →ₗ[ℚ] F` the cycle-class map into a
ℚ-vector space `F` of cohomology classes, `Z : ι → C` a PRESCRIBED family of
realized cycles and `σ : κ → ι` a selection (a subset `T ⊆ B` of a prescribed
bank `x : B → X`, as in `GSTAstraProjection.lean:255-266` and `:334-369`).

(a)  the span of the selected classes is contained in the span of the family;
(b)  a class outside the span of the WHOLE family is outside the span of every
     selection, and a detector witnessing this is blind on every selected class;
(c)  selection preserves the type of the object (a selected factor is a cycle
     of the same kind as its family) — which is all that a realization of the
     factors can claim without a cycle-class reading.

Consequence: a selection that answers every detector of `α` forces `α` into
the span of the prescribed family.  The family is prescribed (a hypothesis),
so realizing selected factors over the original scheme pays only for Hodge
classes inside that span.

Identifiers used (`Submodule.span_le`, `Submodule.subset_span`,
`Submodule.exists_dual_map_eq_bot_of_notMem` in the owner call shape of
`GSTRelativeGramTrace.lean:102-108`, `Submodule.mem_map_of_mem`,
`Submodule.mem_bot`, `Submodule.mem_top`, `Set.mem_range`) all occur in
repository `.lean` files that compile on CI.
-/
import Mathlib

namespace GLMS37W05

variable {ι κ C F : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup F] [Module ℚ F]

/-- **(a) THE SELECTION LAW.**  The ℚ-span of the classes of a selection `Z ∘ σ` of a
family of realized cycles is contained in the ℚ-span of the classes of the whole family. -/
theorem selection_span_le (Z : ι → C) (cl : C →ₗ[ℚ] F) (σ : κ → ι) :
    Submodule.span ℚ (Set.range fun k => cl (Z (σ k))) ≤
      Submodule.span ℚ (Set.range fun i => cl (Z i)) := by
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨k, rfl⟩ := Set.mem_range.mp hy
  exact Submodule.subset_span ⟨σ k, rfl⟩

/-- **(b) A SELECTION CANNOT ENLARGE.**  A class `α` outside the ℚ-span of the classes of the
WHOLE family is outside the span of every selection, and there is a detector `q` with
`q α ≠ 0` that vanishes on every selected class `cl (Z (σ k))`.  (Detector witness via
`Submodule.exists_dual_map_eq_bot_of_notMem`, owner call shape
`GSTRelativeGramTrace.lean:102-108`; same lemma as `GLMS37W08.fixed_bank_cannot_pay`, not
imported here.) -/
theorem selection_cannot_enlarge (Z : ι → C) (cl : C →ₗ[ℚ] F) (σ : κ → ι) (α : F)
    (hα : α ∉ Submodule.span ℚ (Set.range fun i => cl (Z i))) :
    ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ k, q (cl (Z (σ k))) = 0 := by
  have hsel : α ∉ Submodule.span ℚ (Set.range fun k => cl (Z (σ k))) :=
    fun h => hα (selection_span_le Z cl σ h)
  obtain ⟨q, hqα, hq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hsel inferInstance
  refine ⟨q, hqα, fun k => ?_⟩
  have hmem : cl (Z (σ k)) ∈ Submodule.span ℚ (Set.range fun k => cl (Z (σ k))) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hqmem : q (cl (Z (σ k))) ∈
      (Submodule.span ℚ (Set.range fun k => cl (Z (σ k)))).map q :=
    Submodule.mem_map_of_mem hmem
  rw [hq] at hqmem
  exact (Submodule.mem_bot ℚ).mp hqmem

/-- **(c) SELECTION MEMBERSHIP.**  Each selected factor is a genuine object of the cycle
type it was selected from: `Z (σ k)` is a cycle (member of the ambient `⊤`).  This records
that selection preserves the TYPE of the object — all that a realization of the factors
can claim without a cycle-class reading. -/
theorem selection_membership (Z : ι → C) (σ : κ → ι) (k : κ) :
    Z (σ k) ∈ (⊤ : Submodule ℚ C) :=
  Submodule.mem_top

/-- **(c′) SELECTION PRESERVES GENUINENESS.**  If every member of the family is a cycle of a
prescribed kind `K` (for `K := codimensionCycles V.X p`: a rational cycle supported on the
coheight-`p` locus of the ORIGINAL scheme), then so is every selected factor. -/
theorem selection_preserves_genus (K : Submodule ℚ C) (Z : ι → C) (hZ : ∀ i, Z i ∈ K)
    (σ : κ → ι) (k : κ) : Z (σ k) ∈ K :=
  hZ (σ k)

/-- **CONSEQUENCE (acceptance shape through a selection).**  If every detector `q` with
`q α ≠ 0` is answered by SOME selected cycle, then `α` lies in the ℚ-span of the classes of
the WHOLE prescribed family.  Contrapositive of (b): a prescribed family can pay only for
the classes in its own span. -/
theorem selection_answers_force_mem_family_span (Z : ι → C) (cl : C →ₗ[ℚ] F) (σ : κ → ι)
    (α : F)
    (h : ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ k, q (cl (Z (σ k))) ≠ 0) :
    α ∈ Submodule.span ℚ (Set.range fun i => cl (Z i)) := by
  by_contra hα
  obtain ⟨q, hqα, hq⟩ := selection_cannot_enlarge Z cl σ α hα
  obtain ⟨k, hk⟩ := h q hqα
  exact hk (hq k)

#print axioms GLMS37W05.selection_span_le
#print axioms GLMS37W05.selection_cannot_enlarge
#print axioms GLMS37W05.selection_membership
#print axioms GLMS37W05.selection_preserves_genus
#print axioms GLMS37W05.selection_answers_force_mem_family_span

end GLMS37W05
