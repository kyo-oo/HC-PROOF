/-
GLM-PROPOSED, unchecked.  (January work order, Wave 1, worker 3: ticket comparison.)
No HC-PROOF imports: Mathlib-only abstract form of the owner's types.  No placeholders.

Owner sources abstracted here (tree 4b21d8a4):
* `HodgeBigradedBettiData` (GSTGeometricRealizationStage2G.lean:126-137) carries a raw
  FIELD `cycleClass : ∀ p, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology
  analytification (2 * p)` and a FIELD `hodgeBigrading`; the fibre
  `ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)`
  (GSTClassicalHodgeFiberedCosmology.lean:44-48) is DEFINED from the second field only.
* `GSTClassicalHodgeStage2GSemanticRigidity.zeroCycleClassData H` keeps `hodgeBigrading`
  and sets `cycleClass := fun _ => 0` (GSTClassicalHodgeStage2GSemanticRigidity.lean:42-47).
* The centered-patch interior (GSTNativeCenteredPatchBirth.lean:39-70) is a membership
  `sectionAt H f g a b - (H+a+b+a*b) ∈ (RingHom.ker (ev 2))^m` in an abstract `CommRing R`.
  No map from that datum to `codimensionCycles V.X p` is constructed anywhere in the repo.

Abstract content.  `CycleClassRecord C Z` = (rational Hodge fibre, cycle-class linear map).
`TicketComparison κ R q d` = `q (R.cl (κ d)) ≠ 0` where `κ : D → Z` is a hypothetical
chart-datum-to-cycle construction, `d : D` the chart datum, `q` the independent reading.
Results:
* `ticketComparison_not_determined_by_chart_data`: for every `κ d ≠ 0` and every Hodge `α`
  with `q α ≠ 0`, two records with the SAME fibre (hence the same α and q), both landing
  in that fibre, disagree on the comparison.
* `ticketComparison_false_when_cycle_zero`: if the construction returns the zero cycle,
  the comparison is false in EVERY record.
* `no_chart_data_predicate_decides_ticketComparison`: no proposition independent of the
  record (i.e. depending only on chart data, α, q) is equivalent to the comparison.
* `ideal_power_datum_contains_zero_and_all_multiples`: the interior's ideal-power datum is
  satisfied by `0` and by every ring multiple, so it carries no multiplicity.
-/
import Mathlib

namespace GLMJanW13

/-! ## A nonzero vector has a linear functional that does not kill it -/

/-- For every nonzero `z` of a rational vector space there is a linear functional `φ`
with `φ z ≠ 0`.  Mirrors the owner's `GSTNativeActualQFSL.separating_read`
(GSTNativeActualQFSL.lean:20-39). -/
theorem exists_functional_ne_zero {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    {z : Z} (hz : z ≠ 0) : ∃ φ : Z →ₗ[ℚ] ℚ, φ z ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis ℚ Z
  have hr : b.repr z ≠ 0 := fun h => hz (b.repr.map_eq_zero_iff.mp h)
  have hs : (b.repr z).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr
  let i := hs.choose
  have hi : (b.repr z) i ≠ 0 := Finsupp.mem_support_iff.mp hs.choose_spec
  refine ⟨(Finsupp.lapply i).comp b.repr.toLinearMap, ?_⟩
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply]
  exact hi

/-! ## Abstract cycle-class records -/

/-- Abstract form of the owner's record: `hodge` is the rational Hodge fibre
(`ClassicalHodgeFiber V H p`), `cl` is the cycle-class linear map (`H.cycleClass p`),
which is a FIELD of the owner's structure, not a constructed map. -/
structure CycleClassRecord (C Z : Type*) [AddCommGroup C] [Module ℚ C]
    [AddCommGroup Z] [Module ℚ Z] where
  hodge : Submodule ℚ C
  cl : Z →ₗ[ℚ] C

variable {D C Z : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup Z] [Module ℚ Z]

/-- The ticket comparison: the cycle `κ d` built from the chart datum `d : D` is read
through the record's cycle class and the independent reading `q`.  Owner form:
`q (H.cycleClass p Z) ≠ 0` (GSTNativeActualQFSL.lean:46). -/
def TicketComparison (κ : D → Z) (R : CycleClassRecord C Z)
    (q : C →ₗ[ℚ] ℚ) (d : D) : Prop := q (R.cl (κ d)) ≠ 0

/-- The zero cycle-class record, abstracting
`GSTClassicalHodgeStage2GSemanticRigidity.zeroCycleClassData`. -/
def zeroRecord (hodge : Submodule ℚ C) : CycleClassRecord C Z := ⟨hodge, 0⟩

theorem zeroRecord_cl_apply (hodge : Submodule ℚ C) (z : Z) :
    (zeroRecord (Z := Z) hodge).cl z = 0 := rfl

/-- Record whose cycle class of any cycle `z` is `φ z • α`: one fixed Hodge direction
scaled by a linear functional of the cycle. -/
def hitRecord (hodge : Submodule ℚ C) (φ : Z →ₗ[ℚ] ℚ) (α : C) : CycleClassRecord C Z :=
  ⟨hodge, φ.smulRight α⟩

theorem hitRecord_cl_apply (hodge : Submodule ℚ C) (φ : Z →ₗ[ℚ] ℚ) (α : C) (z : Z) :
    (hitRecord hodge φ α).cl z = φ z • α := LinearMap.smulRight_apply φ α z

/-- The zero record fails every ticket comparison. -/
theorem ticketComparison_zeroRecord (κ : D → Z) (hodge : Submodule ℚ C)
    (q : C →ₗ[ℚ] ℚ) (d : D) : ¬ TicketComparison κ (zeroRecord hodge) q d := by
  unfold TicketComparison
  rw [zeroRecord_cl_apply, map_zero]
  exact fun h => h rfl

theorem hitRecord_cl_mem (hodge : Submodule ℚ C) (φ : Z →ₗ[ℚ] ℚ) (α : C)
    (hα : α ∈ hodge) (z : Z) : (hitRecord hodge φ α).cl z ∈ hodge := by
  rw [hitRecord_cl_apply]
  exact hodge.smul_mem (φ z) hα

/-- The hit record satisfies the comparison as soon as the functional sees the built
cycle and `q` sees the Hodge direction. -/
theorem ticketComparison_hitRecord (κ : D → Z) (d : D) (hodge : Submodule ℚ C)
    (α : C) (hα : α ∈ hodge) (q : C →ₗ[ℚ] ℚ) (hq : q α ≠ 0) (φ : Z →ₗ[ℚ] ℚ)
    (hφ : φ (κ d) ≠ 0) : TicketComparison κ (hitRecord hodge φ α) q d := by
  unfold TicketComparison
  rw [hitRecord_cl_apply, map_smul, smul_eq_mul]
  exact mul_ne_zero hφ hq

/-- MAIN.  Chart data alone does not determine the ticket comparison: for every nonzero
built cycle and every Hodge `α` with `q α ≠ 0`, two records with the same fibre `hodge`
(both cycle classes landing in `hodge`) disagree on `q (cl (κ d)) ≠ 0`. -/
theorem ticketComparison_not_determined_by_chart_data
    (κ : D → Z) (d : D) (hnez : κ d ≠ 0)
    (hodge : Submodule ℚ C) (α : C) (hα : α ∈ hodge)
    (q : C →ₗ[ℚ] ℚ) (hq : q α ≠ 0) :
    ∃ R₀ R₁ : CycleClassRecord C Z,
      R₀.hodge = hodge ∧ R₁.hodge = hodge ∧
      (∀ z, R₀.cl z ∈ hodge) ∧ (∀ z, R₁.cl z ∈ hodge) ∧
      ¬ TicketComparison κ R₀ q d ∧ TicketComparison κ R₁ q d := by
  obtain ⟨φ, hφ⟩ := exists_functional_ne_zero hnez
  refine ⟨zeroRecord hodge, hitRecord hodge φ α, rfl, rfl,
    fun z => by rw [zeroRecord_cl_apply]; exact Submodule.zero_mem hodge,
    hitRecord_cl_mem hodge φ α hα,
    ticketComparison_zeroRecord κ hodge q d,
    ticketComparison_hitRecord κ d hodge α hα q hq φ hφ⟩

/-- A construction that returns the zero cycle from the chart datum can never satisfy
the ticket comparison, in any record, for any reading. -/
theorem ticketComparison_false_when_cycle_zero (κ : D → Z) (d : D) (hz : κ d = 0)
    (R : CycleClassRecord C Z) (q : C →ₗ[ℚ] ℚ) : ¬ TicketComparison κ R q d := by
  unfold TicketComparison
  rw [hz, map_zero, map_zero]
  exact fun h => h rfl

/-- Dichotomy for every construction value: either it is the zero cycle (comparison false
in every record) or two records with the same fibre disagree on the comparison. -/
theorem ticketComparison_dichotomy (κ : D → Z) (d : D)
    (hodge : Submodule ℚ C) (α : C) (hα : α ∈ hodge)
    (q : C →ₗ[ℚ] ℚ) (hq : q α ≠ 0) :
    (∀ R : CycleClassRecord C Z, ¬ TicketComparison κ R q d) ∨
      ∃ R₀ R₁ : CycleClassRecord C Z,
        R₀.hodge = R₁.hodge ∧ R₀.hodge = hodge ∧
        ¬ TicketComparison κ R₀ q d ∧ TicketComparison κ R₁ q d := by
  by_cases hz : κ d = 0
  · exact Or.inl fun R => ticketComparison_false_when_cycle_zero κ d hz R q
  · obtain ⟨R₀, R₁, h₀, h₁, _, _, hn, hy⟩ :=
      ticketComparison_not_determined_by_chart_data κ d hz hodge α hα q hq
    exact Or.inr ⟨R₀, R₁, h₀.trans h₁.symm, h₀, hn, hy⟩

/-- No proposition independent of the record (so built only from the chart datum, the
Hodge fibre, α and q) is equivalent to the ticket comparison across all records with
the given fibre. -/
theorem no_chart_data_predicate_decides_ticketComparison
    (κ : D → Z) (d : D) (hnez : κ d ≠ 0)
    (hodge : Submodule ℚ C) (α : C) (hα : α ∈ hodge)
    (q : C →ₗ[ℚ] ℚ) (hq : q α ≠ 0) :
    ¬ ∃ P : Prop, ∀ R : CycleClassRecord C Z,
      R.hodge = hodge → (∀ z, R.cl z ∈ hodge) → (P ↔ TicketComparison κ R q d) := by
  rintro ⟨P, hP⟩
  obtain ⟨R₀, R₁, h₀, h₁, hh₀, hh₁, hn, hy⟩ :=
    ticketComparison_not_determined_by_chart_data κ d hnez hodge α hα q hq
  exact hn ((hP R₀ h₀ hh₀).mp ((hP R₁ h₁ hh₁).mpr hy))

/-! ## The interior's ideal-power datum carries no multiplicity -/

/-- The chart datum of the centered-patch interior, `x ∈ P ^ m`
(GSTNativeCenteredPatchBirth.lean:39-41, 56-63), is satisfied by the zero section and
by every ring multiple of `x`. -/
theorem ideal_power_datum_contains_zero_and_all_multiples {R : Type*} [CommRing R]
    (P : Ideal R) (m : ℕ) :
    (0 : R) ∈ P ^ m ∧ ∀ (s : R) {x : R}, x ∈ P ^ m → s * x ∈ P ^ m :=
  ⟨(P ^ m).zero_mem, fun s _ hx => (P ^ m).mul_mem_left s hx⟩

/-- The owner's section (GSTNativeCenteredPatchBirth.lean:11) at `a = b = 0` is `H`, so
the interior difference of `exact_interaction` is the zero section. -/
theorem interior_difference_at_origin {R : Type*} [CommRing R] (H f g : R) :
    (H + 0 * f + 0 * g + 0 * 0 * f * g) - (H + 0 + 0 + 0 * 0) = (0 : R) := by ring

#print axioms exists_functional_ne_zero
#print axioms ticketComparison_zeroRecord
#print axioms ticketComparison_hitRecord
#print axioms ticketComparison_not_determined_by_chart_data
#print axioms ticketComparison_false_when_cycle_zero
#print axioms ticketComparison_dichotomy
#print axioms no_chart_data_predicate_decides_ticketComparison
#print axioms ideal_power_datum_contains_zero_and_all_multiples
#print axioms interior_difference_at_origin

end GLMJanW13
