/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W03)
GLMS37W03.lean — q-sensitive parameter families of complete cuts: the exact acceptance
scope of one family and the degree-graded union (Boss's task A.3, abstract form).
Self-contained (`import Mathlib` only, v4.33.0-rc2); written WITHOUT a Lean toolchain, so
never compiled. No placeholders, no decision procedures, no new axiom.

`F` is a ℚ-vector space (cohomology of one chart), `C` the genuine cycles, `cl : C →ₗ[ℚ] F`
the cycle-class map, `Z : T → C` a family of cuts, `α : F` a Hodge class, `q` a detector.
The span of the family's classes is `A := Submodule.span ℚ (Set.range (fun t => cl (Z t)))`
(the `Set.range (cl ∘ Z)` of the work order).

* `family_acceptance_iff_mem_span` (MAIN): q-sensitivity at `α` ↔ `α ∈ A`.
* `family_cannot_pay`: `α ∉ A` gives one detector killing the family and reading `α`.
* `adaptive_parameter_same`: a detector-dependent parameter changes nothing.
* `graded_acceptance_iff_mem_iSup`: through banks `B d`, acceptance ↔ `α ∈ ⨆ d, span ℚ (cl '' B d)`.
* `iSup_span_eq_range_of_cover`, `graded_acceptance_iff_hodge_slice_of_cover`: if the banks
  cover every genuine cycle, graded acceptance IS the Hodge slice `U ≤ LinearMap.range cl`.
-/
import Mathlib

namespace GLMS37W03

variable {F T C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- A detector vanishing on a set vanishes on its ℚ-span (the span lies in the kernel). -/
theorem eq_zero_of_mem_span_of_forall (q : F →ₗ[ℚ] ℚ) {s : Set F}
    (h : ∀ x ∈ s, q x = 0) : ∀ x ∈ Submodule.span ℚ s, q x = 0 := by
  have hle : Submodule.span ℚ s ≤ LinearMap.ker q :=
    Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (h x hx)
  intro x hx
  exact LinearMap.mem_ker.mp (hle hx)

/-- Every member of the family has its class in `A`. -/
theorem mem_span_of_mem_family (cl : C →ₗ[ℚ] F) (Z : T → C) (t : T) :
    cl (Z t) ∈ Submodule.span ℚ (Set.range (fun t => cl (Z t))) :=
  Submodule.subset_span ⟨t, rfl⟩

/-- A detector whose image of `A` is `⊥` reads `0` on every member of the family. -/
theorem apply_eq_zero_of_map_span_eq_bot (cl : C →ₗ[ℚ] F) (Z : T → C) (q : F →ₗ[ℚ] ℚ)
    (hmap : (Submodule.span ℚ (Set.range (fun t => cl (Z t)))).map q = ⊥) (t : T) :
    q (cl (Z t)) = 0 := by
  have hmem : q (cl (Z t)) ∈ (Submodule.span ℚ (Set.range (fun t => cl (Z t)))).map q :=
    ⟨cl (Z t), mem_span_of_mem_family cl Z t, rfl⟩
  rw [hmap] at hmem
  exact (Submodule.mem_bot ℚ).mp hmem

/-- **MAIN.** The family `Z` is q-sensitive at `α` — every detector `q` with `q α ≠ 0` reads
some member `q (cl (Z t)) ≠ 0` — exactly when `α` lies in the span `A` of the family's classes.
`←`: a detector vanishing on all `cl (Z t)` vanishes on `A`, hence on `α`. `→` (contrapositive):
`α ∉ A` gives a detector vanishing on `A` with `q α ≠ 0` (`exists_dual_map_eq_bot_of_notMem`,
the call shape of `GSTRelativeGramTrace.lean:103`), so it reads `0` on the whole family. -/
theorem family_acceptance_iff_mem_span (cl : C →ₗ[ℚ] F) (Z : T → C) (α : F) :
    (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ t : T, q (cl (Z t)) ≠ 0) ↔
      α ∈ Submodule.span ℚ (Set.range (fun t => cl (Z t))) := by
  constructor
  · intro h
    by_contra hα
    obtain ⟨q, hqα, hqmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance
    obtain ⟨t, ht⟩ := h q hqα
    exact ht (apply_eq_zero_of_map_span_eq_bot cl Z q hqmap t)
  · intro hα q hq
    by_contra hcon
    have hz : ∀ t : T, q (cl (Z t)) = 0 := by
      intro t
      by_contra ht
      exact hcon ⟨t, ht⟩
    have hv : ∀ x ∈ Set.range (fun t => cl (Z t)), q x = 0 := by
      intro x hx
      obtain ⟨t, rfl⟩ := Set.mem_range.mp hx
      exact hz t
    exact hq (eq_zero_of_mem_span_of_forall q hv α hα)

/-- A family cannot pay for a Hodge class outside its own span: one detector reads `α`
and kills every member of the family. -/
theorem family_cannot_pay (cl : C →ₗ[ℚ] F) (Z : T → C) {α : F}
    (hα : α ∉ Submodule.span ℚ (Set.range (fun t => cl (Z t)))) :
    ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ t : T, q (cl (Z t)) = 0 := by
  obtain ⟨q, hqα, hqmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance
  exact ⟨q, hqα, apply_eq_zero_of_map_span_eq_bot cl Z q hqmap⟩

/-- The family pays the acceptance target for every class of `U` iff `U ≤ A`. Since
`A ≤ LinearMap.range cl`, payment for all of `U` forces `U ≤ LinearMap.range cl`. -/
theorem family_pays_hodge_iff_le_span (cl : C →ₗ[ℚ] F) (Z : T → C) (U : Submodule ℚ F) :
    (∀ α : F, α ∈ U → ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ t : T, q (cl (Z t)) ≠ 0) ↔
      U ≤ Submodule.span ℚ (Set.range (fun t => cl (Z t))) := by
  constructor
  · intro h α hαU
    exact (family_acceptance_iff_mem_span cl Z α).mp (h α hαU)
  · intro h α hαU
    exact (family_acceptance_iff_mem_span cl Z α).mpr (h hαU)

/-- An ADAPTIVE parameter (a choice function `t` on the detectors with `q α ≠ 0`) accepts
exactly the same Hodge classes as the `∃ t` of the main theorem: `∃ t` is inside `q`'s scope. -/
theorem adaptive_parameter_same (cl : C →ₗ[ℚ] F) (Z : T → C) (α : F) :
    (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ t : T, q (cl (Z t)) ≠ 0) ↔
      ∃ t : {q : F →ₗ[ℚ] ℚ // q α ≠ 0} → T,
        ∀ (q : F →ₗ[ℚ] ℚ) (hq : q α ≠ 0), q (cl (Z (t ⟨q, hq⟩))) ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun q => (h q.1 q.2).choose, fun q hq => ?_⟩
    exact (h q hq).choose_spec
  · rintro ⟨t, ht⟩ q hq
    exact ⟨t ⟨q, hq⟩, ht q hq⟩

/-- **Degree-graded union.** Acceptance through the banks `B d` of cuts of degree `d` iff
`α` lies in the supremum of the spans `span ℚ (cl '' B d)`. -/
theorem graded_acceptance_iff_mem_iSup (cl : C →ₗ[ℚ] F) (B : ℕ → Set C) (α : F) :
    (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ d, ∃ c ∈ B d, q (cl c) ≠ 0) ↔
      α ∈ ⨆ d, Submodule.span ℚ (cl '' B d) := by
  constructor
  · intro h
    by_contra hα
    obtain ⟨q, hqα, hqmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance
    obtain ⟨d, c, hc, hc'⟩ := h q hqα
    apply hc'
    have hmem : q (cl c) ∈ (⨆ d, Submodule.span ℚ (cl '' B d)).map q :=
      ⟨cl c, le_iSup (fun d => Submodule.span ℚ (cl '' B d)) d
        (Submodule.subset_span ⟨c, hc, rfl⟩), rfl⟩
    rw [hqmap] at hmem
    exact (Submodule.mem_bot ℚ).mp hmem
  · intro hα q hq
    by_contra hcon
    have hz : ∀ d, ∀ c ∈ B d, q (cl c) = 0 := by
      intro d c hc
      by_contra hc'
      exact hcon ⟨d, c, hc, hc'⟩
    have hker : (⨆ d, Submodule.span ℚ (cl '' B d)) ≤ LinearMap.ker q := by
      apply iSup_le
      intro d
      rw [Submodule.span_le]
      rintro x ⟨c, hc, rfl⟩
      exact LinearMap.mem_ker.mpr (hz d c hc)
    exact hq (LinearMap.mem_ker.mp (hker hα))

/-- If every genuine cycle belongs to some bank, the graded union of spans is the whole
range of `cl`: the union over all degrees IS the algebraic part of the cohomology. -/
theorem iSup_span_eq_range_of_cover (cl : C →ₗ[ℚ] F) (B : ℕ → Set C)
    (hcov : ∀ c : C, ∃ d, c ∈ B d) :
    (⨆ d, Submodule.span ℚ (cl '' B d)) = LinearMap.range cl := by
  apply le_antisymm
  · apply iSup_le
    intro d
    rw [Submodule.span_le]
    rintro x ⟨c, hc, rfl⟩
    exact LinearMap.mem_range.mpr ⟨c, rfl⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨d, hd⟩ := hcov c
    exact le_iSup (fun d => Submodule.span ℚ (cl '' B d)) d
      (Submodule.subset_span ⟨c, hd, rfl⟩)

/-- Under the cover hypothesis, acceptance through the degree-graded banks for every class of
`U` is EXACTLY the Hodge slice `U ≤ LinearMap.range cl` (abstract `ChartHodgeStatement`). -/
theorem graded_acceptance_iff_hodge_slice_of_cover (cl : C →ₗ[ℚ] F) (B : ℕ → Set C)
    (U : Submodule ℚ F) (hcov : ∀ c : C, ∃ d, c ∈ B d) :
    (∀ α : F, α ∈ U → ∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ d, ∃ c ∈ B d, q (cl c) ≠ 0) ↔
      U ≤ LinearMap.range cl := by
  rw [← iSup_span_eq_range_of_cover cl B hcov]
  constructor
  · intro h α hαU
    exact (graded_acceptance_iff_mem_iSup cl B α).mp (h α hαU)
  · intro h α hαU
    exact (graded_acceptance_iff_mem_iSup cl B α).mpr (h hαU)

#print axioms eq_zero_of_mem_span_of_forall
#print axioms mem_span_of_mem_family
#print axioms apply_eq_zero_of_map_span_eq_bot
#print axioms family_acceptance_iff_mem_span
#print axioms family_cannot_pay
#print axioms family_pays_hodge_iff_le_span
#print axioms adaptive_parameter_same
#print axioms graded_acceptance_iff_mem_iSup
#print axioms iSup_span_eq_range_of_cover
#print axioms graded_acceptance_iff_hodge_slice_of_cover

end GLMS37W03
