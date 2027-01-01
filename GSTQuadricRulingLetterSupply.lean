/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.
-/
import GSTCorrespondenceComp

/-!
# S2-Q1 — THE QUADRIC RULING LETTER SUPPLY (the direct E₁₀ letter, gated)

THE TARGET: `GSTQuadricSupplyDischarge.QuadricRulingLetterSupply`
(GSTQuadricSupplyDischarge.lean:314-316) — the corpus's own NAMED missing lemma: a
Hodge-compatible realized closed correspondence of the quadric middle chart whose
Hodge operator is the fold letter `E_{1,0}` of the quadric ruling basis — the
frontier's item 2 (audit wave 21, ROUND.md: "THE QUADRIC SUPPLY:
QuadricRulingLetterSupply (the direct E₁₀ ruling letter) OR the h₁ discharge (a
realized E₁₁) — the W2-4 timeout strike, re-armed").

## THE DECISION-POINT VERDICT (why the letter ships behind ONE named gate)

The corpus's Route C datum (`quadricHodgeDataC`) reads the middle cycle class
through ONE chosen pair functional and its σ-conjugate:
`classC Z = φ Z • α + φ (σ_* Z) • β` (`quadricMiddleCycleClassC`,
GSTQuadricRulingWordRouteC.lean:301-335).  This σ-conjugate design is exactly
what made the SWAP letter's `realizes_on_points` square an IDENTITY (the §3
identity argument, `quadricRulingSwapLetter_realizes`, :500-544): the square at
a codimension-`m` point `x` reads
`classC (σ_* Z_x) = swap (classC Z_x)`, and both sides reduce to
`φ (σ_* Z_x) • α + φ Z_x • β` by construction — no coincidence demand on the
CHOSEN functional survives, because the swap is σ-EQUIVARIANT.

The ruling letter is NOT σ-equivariant: `E_{1,0} (α) = β`, `E_{1,0} (β) = 0`
breaks the involution (`σ ∘ E₁₀ ∘ σ = E₀₁ ≠ E₁₀`).  Its realizes square at a
codimension-`m` point `x` demands
`classC (K(x)) = φ (Z_x) • β`, i.e. the correspondence geometry must READ the
chosen functional's value at EVERY codimension-`m` point and output that
multiple of the β-class — at the ruling seeds the readings are forced
(`φ Z_A = 1`, `φ Z_B = 0`), but at the infinitude of other codimension-`m`
points the chosen functional is opaque (a `Classical.choose` of
`exists_pair_functionals`), so the square is a COINCIDENCE DEMAND ON CHOSEN
DATA — exactly the blocker class Route C's header names
(GSTQuadricRulingWordRouteC.lean:37-44) and discharged there only for the
σ-equivariant swap.  The same analysis kills the h₁ letter (E₁₁), the E₀₀
letter, and any σ-asymmetric finite-correspondence geometry: only the
σ-equivariant operators `a • id + b • swap` (graphs and their unions) close
their squares unconditionally, and `E_{1,0}` is outside that span
(`quadric_foldLetter_not_mem_diagSwap_span`,
GSTQuadricSupplyDischarge.lean:331-337).

So THIS module ships the full ruling-letter supply layer — the cohomological
E₁₀/E₁₁/E₀₀ operators, the letters, the Hodge-compatibility proofs, the exact
`hodgeOperator` equations to the matrix letters of the quadric ruling basis,
and the supply theorems — with the ONE remaining geometric input isolated as a
NAMED GATE (the corpus discipline of `QuadricRulingSeedSwap`): the retraction
realization `QuadricRulingLetterRealized` (a genuine finite closed
correspondence realizing the fold operator on points).  Classically the gate is
the ruling retraction: on the split quadric, retracting onto a fixed β-ruling
plane sends every α-ruling cycle to its ruling degree times the β-plane class
and kills the β-ruling strata (codimension jump), which IS the E₁₀ action —
the missing geometry is that retraction endomorphism and its point-class
square, NOT any further supply mechanism.

## THE CONTENTS

* §1 the abstract ruling-letter operators at a dual pair (the twins of
  `quadricSwapOperatorOf`, GSTQuadricRulingAction.lean:218-220):
  `quadricFoldOperatorOf` (E₁₀: read the first functional, write `β`),
  `quadricProjOperatorOf` (E₁₁: read the second, write `β`),
  `quadricDiagOperatorOf` (E₀₀: read the first, write `α`) — with the value
  formula, the seed readings, the pair-combination formulas, the middle-span
  laws, and the OPERATOR DECOMPOSITION `E₁₀ = E₁₁ ∘ S` (§1's
  `quadricFoldOperatorOf_eq_proj_comp_swap`, the cohomological twin of
  `GSTQuadricCompositionSupply.offdiag_projcomp`).
* §2 the quadric instantiation at the chosen pair functionals of the middle
  cohomology (the twins of `quadricSwapOperator`,
  GSTQuadricRulingAction.lean:291-296) with all receipts.
* §3 the fiber letter laws (the twins of `swapLaw_apply`,
  GSTQuadricSupplyDischarge.lean:238-265): any operator with the fold/proj/diag
  pair-combination formula acts on the fiber as the corresponding letter of the
  ruling basis.
* §4 THE GATES: `QuadricRulingLetterRealized` (the direct E₁₀ route),
  `QuadricRulingProjLetterRealized` (the h₁ route), and
  `QuadricRulingDiagLetterRealized` (the h₀ route) — each the existence of a
  genuine finite closed correspondence realizing the respective operator on
  points at the Route C datum.
* §5 THE LETTERS: `quadricRulingLetterC` (E₁₀), `quadricProjLetterC` (E₁₁),
  `quadricDiagLetterC` (E₀₀) — the `quadricRulingSwapLetterC` pattern
  (GSTQuadricRulingWordRouteC.lean:552-568: the gate's geometry with the
  operator) — each with its `HodgeCompatible` proof (the middle-span law through
  `quadricHodgeDataC_middleFiber`) and its `hodgeOperator` equation to the
  matrix letter (`foldLetter` / `diagLetter … 1` / `diagLetter … 0` of
  `quadricRulingBasis`).
* §6 THE SUPPLY: the named missing lemma `QuadricRulingLetterSupply` DISCHARGED
  modulo the E₁₀ gate (hence `quadric_supply_of_rulingLetter`'s supply row); the
  h₁ and h₀ discharges (the exact hypotheses of
  `quadric_identity_supply_of_projectors` and `quadric_offdiag_supply`); the
  composed-supply row from h₁; the single-composite seam bridge
  (`quadric_supplySpan_of_singleCompositeLetter` — the E₁₀ gate IS the S1 seam's
  input); and the composite-iff (`CompositeRealized (E₁₁-letter, swap-letter)
  ↔ the E₁₀ gate` — GSTCorrespondenceComp's language).

Honesty ledger: every statement is proved unconditionally EXCEPT the gate-consuming
supply rows, whose single hypothesis is the named gate itself (a Prop, never
assumed).  No `sorry`, no new axioms, no `native_decide`.  Repo law: no local
Lean — the GitHub CI lane owns the kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTPersistentHilbertReturn
open GSTFinitePointWorldCarrier GSTFinitePointAnalytification GSTFinitePointHodgeData
open GSTFinitePointShiftWord GSTSurfaceAlgebraicProjectors GSTDiagonalSeedUnit
open GSTFinitePointCapacityAssembly GSTCanonicalGenuineFamily GSTAssemblyIntegration
open GSTQuadricWorld GSTQuadricRulingAction GSTQuadricRulingWordRouteC
open GSTQuadricHodgeData
open GSTQuadricSupplyDischarge
open GSTQuadricCompositionSupply
open GSTCorrespondenceComp

namespace GSTQuadricRulingLetterSupply

/-! ## §1 The abstract ruling-letter operators at a dual pair -/

section Abstract
variable {X : Type} [AddCommGroup X] [Module ℚ X]

/-- **THE FOLD OPERATOR `E_{1,0}` OF A DUAL PAIR** — read the first coordinate
functional, write the second vector: `v ↦ f v • β` (a single
`LinearMap.smulRight` matrix unit; the E₁₀ twin of `quadricSwapOperatorOf`,
GSTQuadricRulingAction.lean:218-220). -/
noncomputable def quadricFoldOperatorOf (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X :=
  LinearMap.smulRight f β

/-- The fold operator's value: the defining formula (the `rfl` idiom of
`quadricSwapOperatorOf_apply`, GSTQuadricRulingAction.lean:224-226). -/
theorem quadricFoldOperatorOf_apply (α β : X) (f g : X →ₗ[ℚ] ℚ) (v : X) :
    quadricFoldOperatorOf α β f g v = f v • β := rfl

/-- **RECEIPT 1** — `E₁₀ α = β`: the first functional reads one on `α`. -/
theorem quadricFoldOperatorOf_α (α β : X) (f g : X →ₗ[ℚ] ℚ) (hfa : f α = 1) :
    quadricFoldOperatorOf α β f g α = β := by
  simp only [quadricFoldOperatorOf_apply, hfa, one_smul]

/-- **RECEIPT 2** — `E₁₀ β = 0`: the first functional reads zero on `β`. -/
theorem quadricFoldOperatorOf_β (α β : X) (f g : X →ₗ[ℚ] ℚ) (hfb : f β = 0) :
    quadricFoldOperatorOf α β f g β = 0 := by
  simp only [quadricFoldOperatorOf_apply, hfb, zero_smul]

/-- **RECEIPT 3 — THE FOLD FORMULA**: on a pair-combination the operator reads
the first coefficient onto `β` (the E₁₀ twin of `quadricSwapOperatorOf_swap`,
GSTQuadricRulingAction.lean:244-250). -/
theorem quadricFoldOperatorOf_fold (α β : X) (f g : X →ₗ[ℚ] ℚ)
    (hfa : f α = 1) (hfb : f β = 0) (a b : ℚ) :
    quadricFoldOperatorOf α β f g (a • α + b • β) = a • β := by
  simp only [map_add, map_smul, RingHom.id_apply,
    quadricFoldOperatorOf_α α β f g hfa, quadricFoldOperatorOf_β α β f g hfb,
    zero_smul, smul_zero, add_zero]

/-- **MIDDLE-SPAN STABILITY.**  The fold operator always lands in the span of
the pair — it only ever writes `β` (no functional reading needed). -/
theorem quadricFoldOperatorOf_mem_span (α β : X) (f g : X →ₗ[ℚ] ℚ) (v : X) :
    quadricFoldOperatorOf α β f g v ∈
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → X)) := by
  rw [quadricFoldOperatorOf_apply]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(1 : Fin 2), rfl⟩)

/-- **THE RULING PROJECTOR OPERATOR `E_{1,1}` OF A DUAL PAIR** — read the
second coordinate functional, write the second vector: `v ↦ g v • β`. -/
noncomputable def quadricProjOperatorOf (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X :=
  LinearMap.smulRight g β

/-- The projector operator's value: the defining formula. -/
theorem quadricProjOperatorOf_apply (α β : X) (f g : X →ₗ[ℚ] ℚ) (v : X) :
    quadricProjOperatorOf α β f g v = g v • β := rfl

/-- **RECEIPT 1** — `E₁₁ α = 0`: the second functional reads zero on `α`. -/
theorem quadricProjOperatorOf_α (α β : X) (f g : X →ₗ[ℚ] ℚ) (hga : g α = 0) :
    quadricProjOperatorOf α β f g α = 0 := by
  simp only [quadricProjOperatorOf_apply, hga, zero_smul]

/-- **RECEIPT 2** — `E₁₁ β = β`: the second functional reads one on `β`. -/
theorem quadricProjOperatorOf_β (α β : X) (f g : X →ₗ[ℚ] ℚ) (hgb : g β = 1) :
    quadricProjOperatorOf α β f g β = β := by
  simp only [quadricProjOperatorOf_apply, hgb, one_smul]

/-- **RECEIPT 3 — THE PROJECTOR FORMULA**: on a pair-combination the operator
reads the second coefficient onto `β`. -/
theorem quadricProjOperatorOf_proj (α β : X) (f g : X →ₗ[ℚ] ℚ)
    (hga : g α = 0) (hgb : g β = 1) (a b : ℚ) :
    quadricProjOperatorOf α β f g (a • α + b • β) = b • β := by
  simp only [map_add, map_smul, RingHom.id_apply,
    quadricProjOperatorOf_α α β f g hga, quadricProjOperatorOf_β α β f g hgb,
    zero_smul, smul_zero, zero_add]

/-- **MIDDLE-SPAN STABILITY** (it only ever writes `β`). -/
theorem quadricProjOperatorOf_mem_span (α β : X) (f g : X →ₗ[ℚ] ℚ) (v : X) :
    quadricProjOperatorOf α β f g v ∈
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → X)) := by
  rw [quadricProjOperatorOf_apply]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(1 : Fin 2), rfl⟩)

/-- **THE DIAGONAL OPERATOR `E_{0,0}` OF A DUAL PAIR** — read the first
coordinate functional, write the first vector: `v ↦ f v • α`. -/
noncomputable def quadricDiagOperatorOf (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X :=
  LinearMap.smulRight f α

/-- The diagonal operator's value: the defining formula. -/
theorem quadricDiagOperatorOf_apply (α β : X) (f g : X →ₗ[ℚ] ℚ) (v : X) :
    quadricDiagOperatorOf α β f g v = f v • α := rfl

/-- **RECEIPT 1** — `E₀₀ α = α`. -/
theorem quadricDiagOperatorOf_α (α β : X) (f g : X →ₗ[ℚ] ℚ) (hfa : f α = 1) :
    quadricDiagOperatorOf α β f g α = α := by
  simp only [quadricDiagOperatorOf_apply, hfa, one_smul]

/-- **RECEIPT 2** — `E₀₀ β = 0`. -/
theorem quadricDiagOperatorOf_β (α β : X) (f g : X →ₗ[ℚ] ℚ) (hfb : f β = 0) :
    quadricDiagOperatorOf α β f g β = 0 := by
  simp only [quadricDiagOperatorOf_apply, hfb, zero_smul]

/-- **RECEIPT 3 — THE DIAGONAL FORMULA**: reads the first coefficient onto `α`. -/
theorem quadricDiagOperatorOf_diag (α β : X) (f g : X →ₗ[ℚ] ℚ)
    (hfa : f α = 1) (hfb : f β = 0) (a b : ℚ) :
    quadricDiagOperatorOf α β f g (a • α + b • β) = a • α := by
  simp only [map_add, map_smul, RingHom.id_apply,
    quadricDiagOperatorOf_α α β f g hfa, quadricDiagOperatorOf_β α β f g hfb,
    zero_smul, smul_zero, add_zero]

/-- **MIDDLE-SPAN STABILITY** (it only ever writes `α`). -/
theorem quadricDiagOperatorOf_mem_span (α β : X) (f g : X →ₗ[ℚ] ℚ) (v : X) :
    quadricDiagOperatorOf α β f g v ∈
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → X)) := by
  rw [quadricDiagOperatorOf_apply]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩)

/-- **THE OPERATOR DECOMPOSITION `E₁₀ = E₁₁ ∘ S`** — the cohomological twin of
`GSTQuadricCompositionSupply.offdiag_projcomp`
(GSTQuadricCompositionSupply.lean:152-159): the ruling projector composed with
the swap operator (of the SAME dual pair) is the fold operator.  `g (S v) =
g (g v • α + f v • β) = f v` exchanges exactly the two readings. -/
theorem quadricFoldOperatorOf_eq_proj_comp_swap (α β : X) (f g : X →ₗ[ℚ] ℚ)
    (hga : g α = 0) (hgb : g β = 1) :
    (quadricProjOperatorOf α β f g).comp (quadricSwapOperatorOf α β f g) =
      quadricFoldOperatorOf α β f g := by
  apply LinearMap.ext
  intro v
  have hpr : quadricProjOperatorOf α β f g (quadricSwapOperatorOf α β f g v) =
      f v • β := by
    rw [quadricSwapOperatorOf_apply, quadricProjOperatorOf_apply,
      map_add, map_smul, map_smul, hga, hgb, smul_zero, smul_eq_mul, mul_one, zero_add]
  rw [LinearMap.comp_apply, hpr, quadricFoldOperatorOf_apply]

end Abstract

/-! ## §2 The quadric instantiation (the chosen dual pair of the middle
cohomology) -/

/-- **THE QUADRIC FOLD OPERATOR `E_{1,0}`** — at the middle cohomology, on the
chosen pair functionals of the two ruling classes (`exists_pair_functionals`,
GSTQuadricHodgeData.lean:203-206: `f α = 1`, `f β = 0`, `g α = 0`,
`g β = 1`): read `f`, write `β` (the E₁₀ twin of `quadricSwapOperator`,
GSTQuadricRulingAction.lean:291-296). -/
noncomputable def quadricFoldOperator (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    RationalSingularCohomology A (2 * m) →ₗ[ℚ] RationalSingularCohomology A (2 * m) :=
  quadricFoldOperatorOf α β (Classical.choose (exists_pair_functionals hαβ)).1
    (Classical.choose (exists_pair_functionals hαβ)).2

/-- **RECEIPT 1 — THE FOLD READS THE FIRST RULING CLASS TO THE SECOND.** -/
theorem quadricFoldOperator_α (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    quadricFoldOperator m A α β hαβ α = β :=
  quadricFoldOperatorOf_α α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).1

/-- **RECEIPT 2 — THE FOLD KILLS THE SECOND RULING CLASS.** -/
theorem quadricFoldOperator_β (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    quadricFoldOperator m A α β hαβ β = 0 :=
  quadricFoldOperatorOf_β α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.1

/-- **RECEIPT 3 — THE FOLD FORMULA** on the middle pair-combinations. -/
theorem quadricFoldOperator_fold (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) (a b : ℚ) :
    quadricFoldOperator m A α β hαβ (a • α + b • β) = a • β :=
  quadricFoldOperatorOf_fold α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.1 a b

/-- **MIDDLE-FIBER STABILITY** (the fold only ever writes `β`). -/
theorem quadricFoldOperator_mem_span (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) (v : RationalSingularCohomology A (2 * m)) :
    quadricFoldOperator m A α β hαβ v ∈
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :=
  quadricFoldOperatorOf_mem_span α β _ _ v

/-- **THE QUADRIC RULING PROJECTOR `E_{1,1}`** — read `g`, write `β`. -/
noncomputable def quadricProjOperator (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    RationalSingularCohomology A (2 * m) →ₗ[ℚ] RationalSingularCohomology A (2 * m) :=
  quadricProjOperatorOf α β (Classical.choose (exists_pair_functionals hαβ)).1
    (Classical.choose (exists_pair_functionals hαβ)).2

/-- **RECEIPT 1** — `E₁₁ α = 0`. -/
theorem quadricProjOperator_α (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    quadricProjOperator m A α β hαβ α = 0 :=
  quadricProjOperatorOf_α α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.1

/-- **RECEIPT 2** — `E₁₁ β = β`. -/
theorem quadricProjOperator_β (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    quadricProjOperator m A α β hαβ β = β :=
  quadricProjOperatorOf_β α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.2

/-- **RECEIPT 3 — THE PROJECTOR FORMULA** on the middle pair-combinations. -/
theorem quadricProjOperator_proj (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) (a b : ℚ) :
    quadricProjOperator m A α β hαβ (a • α + b • β) = b • β :=
  quadricProjOperatorOf_proj α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.2 a b

/-- **MIDDLE-FIBER STABILITY** (the projector only ever writes `β`). -/
theorem quadricProjOperator_mem_span (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) (v : RationalSingularCohomology A (2 * m)) :
    quadricProjOperator m A α β hαβ v ∈
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :=
  quadricProjOperatorOf_mem_span α β _ _ v

/-- **THE QUADRIC DIAGONAL OPERATOR `E_{0,0}`** — read `f`, write `α`. -/
noncomputable def quadricDiagOperator (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    RationalSingularCohomology A (2 * m) →ₗ[ℚ] RationalSingularCohomology A (2 * m) :=
  quadricDiagOperatorOf α β (Classical.choose (exists_pair_functionals hαβ)).1
    (Classical.choose (exists_pair_functionals hαβ)).2

/-- **RECEIPT 1** — `E₀₀ α = α`. -/
theorem quadricDiagOperator_α (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    quadricDiagOperator m A α β hαβ α = α :=
  quadricDiagOperatorOf_α α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).1

/-- **RECEIPT 2** — `E₀₀ β = 0`. -/
theorem quadricDiagOperator_β (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    quadricDiagOperator m A α β hαβ β = 0 :=
  quadricDiagOperatorOf_β α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.1

/-- **RECEIPT 3 — THE DIAGONAL FORMULA** on the middle pair-combinations. -/
theorem quadricDiagOperator_diag (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) (a b : ℚ) :
    quadricDiagOperator m A α β hαβ (a • α + b • β) = a • α :=
  quadricDiagOperatorOf_diag α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.1 a b

/-- **MIDDLE-FIBER STABILITY** (the diagonal only ever writes `α`). -/
theorem quadricDiagOperator_mem_span (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) (v : RationalSingularCohomology A (2 * m)) :
    quadricDiagOperator m A α β hαβ v ∈
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :=
  quadricDiagOperatorOf_mem_span α β _ _ v

/-- **THE OPERATOR DECOMPOSITION AT THE QUADRIC** — `E₁₀ = E₁₁ ∘ S` at the
middle cohomology (through `quadricSwapOperator`'s own chosen dual pair —
literally the same `Classical.choose`).  The operator-level twin of
`offdiag_projcomp` and the cohomological face of the composition strike's
`quadric_offdiag_sandwich`. -/
theorem quadricFoldOperator_eq_proj_comp_swap (m : ℕ)
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    (quadricProjOperator m A α β hαβ).comp (quadricSwapOperator m A α β hαβ) =
      quadricFoldOperator m A α β hαβ :=
  quadricFoldOperatorOf_eq_proj_comp_swap α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.2

/-! ## §3 The fiber letter laws (the twins of `swapLaw_apply`) -/

section FiberLaws
variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}

/-- **A FOLD LAW IS THE FOLD LETTER OF THE RULING BASIS.**  Any operator
reading the pair-combination first coefficient onto `β` acts on the fiber as
`E_{1,0}` of the ruling basis (the twin of `swapLaw_apply`,
GSTQuadricSupplyDischarge.lean:238-265: the middle line's surjectivity reads
`x` in ruling coordinates, the fold formula is the exchange, and the basis
coordinate is the ruling coordinate). -/
theorem foldLaw_apply
    (T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p))
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 →
      RationalSingularCohomology H.analytification (2 * p)))
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 →
        RationalSingularCohomology H.analytification (2 * p))))
    (hT : ∀ a b : ℚ, T (a • α + b • β) = a • β)
    (x : ClassicalHodgeFiber V H p) :
    T x.1 = ((foldLetter (rulingBasis α β hαβ hspan) x : ClassicalHodgeFiber V H p) :
      RationalSingularCohomology H.analytification (2 * p)) := by
  obtain ⟨u, hu⟩ := GSTQuadricHodgeData.quadricMiddleLine_surjective (V := V) (H := H) α β hspan x
  have hval : u.1 • α + u.2 • β = x.1 := congrArg Subtype.val hu
  have hxs : u.1 • rulingBasis α β hαβ hspan 0 + u.2 • rulingBasis α β hαβ hspan 1 = x := by
    apply Subtype.ext
    show u.1 • ((rulingBasis α β hαβ hspan 0 : ClassicalHodgeFiber V H p) :
        RationalSingularCohomology H.analytification (2 * p)) +
      u.2 • ((rulingBasis α β hαβ hspan 1 : ClassicalHodgeFiber V H p) :
        RationalSingularCohomology H.analytification (2 * p)) = x.1
    rw [rulingBasis_apply α β hαβ hspan 0, rulingBasis_apply α β hαβ hspan 1]
    exact hval
  have hc0 : (rulingBasis α β hαβ hspan).coord 0 x = u.1 := by
    rw [← hxs, map_add, map_smul, map_smul, basis_coord_dual _ 0 0, basis_coord_dual _ 0 1,
      if_pos rfl, if_neg (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, add_zero]
  show T x.1 = (rulingBasis α β hαβ hspan).coord 0 x •
    ((rulingBasis α β hαβ hspan 1 : ClassicalHodgeFiber V H p) :
      RationalSingularCohomology H.analytification (2 * p))
  rw [rulingBasis_apply α β hαβ hspan 1, hc0, ← hval]
  exact hT u.1 u.2

/-- **A PROJECTOR LAW IS THE DIAGONAL LETTER `E_{1,1}` OF THE RULING BASIS.** -/
theorem projLaw_apply
    (T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p))
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 →
      RationalSingularCohomology H.analytification (2 * p)))
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 →
        RationalSingularCohomology H.analytification (2 * p))))
    (hT : ∀ a b : ℚ, T (a • α + b • β) = b • β)
    (x : ClassicalHodgeFiber V H p) :
    T x.1 = ((diagLetter (rulingBasis α β hαβ hspan) 1 x : ClassicalHodgeFiber V H p) :
      RationalSingularCohomology H.analytification (2 * p)) := by
  obtain ⟨u, hu⟩ := GSTQuadricHodgeData.quadricMiddleLine_surjective (V := V) (H := H) α β hspan x
  have hval : u.1 • α + u.2 • β = x.1 := congrArg Subtype.val hu
  have hxs : u.1 • rulingBasis α β hαβ hspan 0 + u.2 • rulingBasis α β hαβ hspan 1 = x := by
    apply Subtype.ext
    show u.1 • ((rulingBasis α β hαβ hspan 0 : ClassicalHodgeFiber V H p) :
        RationalSingularCohomology H.analytification (2 * p)) +
      u.2 • ((rulingBasis α β hαβ hspan 1 : ClassicalHodgeFiber V H p) :
        RationalSingularCohomology H.analytification (2 * p)) = x.1
    rw [rulingBasis_apply α β hαβ hspan 0, rulingBasis_apply α β hαβ hspan 1]
    exact hval
  have hc1 : (rulingBasis α β hαβ hspan).coord 1 x = u.2 := by
    rw [← hxs, map_add, map_smul, map_smul, basis_coord_dual _ 1 0, basis_coord_dual _ 1 1,
      if_neg (by decide : (1 : Fin 2) ≠ 0), if_pos rfl, smul_eq_mul, smul_eq_mul,
      mul_zero, mul_one, zero_add]
  show T x.1 = (rulingBasis α β hαβ hspan).coord 1 x •
    ((rulingBasis α β hαβ hspan 1 : ClassicalHodgeFiber V H p) :
      RationalSingularCohomology H.analytification (2 * p))
  rw [rulingBasis_apply α β hαβ hspan 1, hc1, ← hval]
  exact hT u.1 u.2

/-- **A DIAGONAL LAW IS THE DIAGONAL LETTER `E_{0,0}` OF THE RULING BASIS.** -/
theorem diagLaw_apply
    (T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p))
    (α β : RationalSingularCohomology H.analytification (2 * p))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 →
      RationalSingularCohomology H.analytification (2 * p)))
    (hspan : rationalHodgeSubspace (H.hodgeBigrading p) =
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 →
        RationalSingularCohomology H.analytification (2 * p))))
    (hT : ∀ a b : ℚ, T (a • α + b • β) = a • α)
    (x : ClassicalHodgeFiber V H p) :
    T x.1 = ((diagLetter (rulingBasis α β hαβ hspan) 0 x : ClassicalHodgeFiber V H p) :
      RationalSingularCohomology H.analytification (2 * p)) := by
  obtain ⟨u, hu⟩ := GSTQuadricHodgeData.quadricMiddleLine_surjective (V := V) (H := H) α β hspan x
  have hval : u.1 • α + u.2 • β = x.1 := congrArg Subtype.val hu
  have hxs : u.1 • rulingBasis α β hαβ hspan 0 + u.2 • rulingBasis α β hαβ hspan 1 = x := by
    apply Subtype.ext
    show u.1 • ((rulingBasis α β hαβ hspan 0 : ClassicalHodgeFiber V H p) :
        RationalSingularCohomology H.analytification (2 * p)) +
      u.2 • ((rulingBasis α β hαβ hspan 1 : ClassicalHodgeFiber V H p) :
        RationalSingularCohomology H.analytification (2 * p)) = x.1
    rw [rulingBasis_apply α β hαβ hspan 0, rulingBasis_apply α β hαβ hspan 1]
    exact hval
  have hc0 : (rulingBasis α β hαβ hspan).coord 0 x = u.1 := by
    rw [← hxs, map_add, map_smul, map_smul, basis_coord_dual _ 0 0, basis_coord_dual _ 0 1,
      if_pos rfl, if_neg (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, add_zero]
  show T x.1 = (rulingBasis α β hαβ hspan).coord 0 x •
    ((rulingBasis α β hαβ hspan 0 : ClassicalHodgeFiber V H p) :
      RationalSingularCohomology H.analytification (2 * p))
  rw [rulingBasis_apply α β hαβ hspan 0, hc0, ← hval]
  exact hT u.1 u.2

end FiberLaws

/-! ## §4 The gates (the named remaining geometric inputs) -/

section Quadric
variable (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
  (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
  (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
  (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p) (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
  (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
  (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
  (hswap : GSTQuadricRulingWordRouteC.QuadricRulingSeedSwap m Z_A Z_B)

/-- **THE E₁₀ GATE — THE RULING LETTER'S POINT-CLASS SQUARE.**  A genuine finite
closed correspondence of the quadric world realizing the fold operator on
points at the Route C datum (the retraction realization: the missing geometric
input, see the module header).  This is the exact remaining content of
`QuadricRulingLetterSupply` — everything downstream of the square is proved in
§5-§6. -/
def QuadricRulingLetterRealized : Prop :=
  ∃ K : FiniteClosedCorrespondence (quadricWorld m),
    K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricFoldOperator m A α β hαβ)

/-- **THE h₁ GATE — THE RULING PROJECTOR'S POINT-CLASS SQUARE** (the audit's
h₁ discharge route: a realized `E_{1,1}`). -/
def QuadricRulingProjLetterRealized : Prop :=
  ∃ K : FiniteClosedCorrespondence (quadricWorld m),
    K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)

/-- **THE h₀ GATE — THE OTHER DIAGONAL LETTER'S POINT-CLASS SQUARE** (a
realized `E_{0,0}`). -/
def QuadricRulingDiagLetterRealized : Prop :=
  ∃ K : FiniteClosedCorrespondence (quadricWorld m),
    K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)

/-! ## §5 The letters (the `quadricRulingSwapLetterC` pattern) -/

/-- **THE QUADRIC RULING LETTER `E_{1,0}`** — the gate's geometry with the fold
operator as the cohomological operator (the `quadricRulingSwapLetterC` pattern,
GSTQuadricRulingWordRouteC.lean:552-568: a `RealizedFiniteClosedCorrespondence`
is the geometry plus the operator plus the pointwise realization). -/
noncomputable def quadricRulingLetterC
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricFoldOperator m A α β hαβ)) :
    RealizedFiniteClosedCorrespondence (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m where
  geometry := K
  cohomologyOperator := quadricFoldOperator m A α β hαβ
  realizes_on_points := hK

/-- **THE RULING LETTER IS HODGE-COMPATIBLE** — the fold operator carries the
middle fiber (the span of the two ruling classes,
`quadricHodgeDataC_middleFiber`) into itself, because it only ever writes
`β` (the `quadricRulingSwapWordC_hodge` span pattern,
GSTQuadricRulingWordRouteC.lean:619-647). -/
theorem quadricRulingLetterC_hodgeCompatible
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricFoldOperator m A α β hαβ)) :
    (quadricRulingLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK).HodgeCompatible := by
  intro γ
  have hspan : rationalHodgeSubspace
      ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) =
    Submodule.span ℚ
      (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :=
    quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap
  rw [hspan]
  exact quadricFoldOperator_mem_span m A α β hαβ γ.1

/-- **THE RULING LETTER IS THE FOLD LETTER `E_{1,0}` OF THE QUADRIC RULING
BASIS** (`foldLaw_apply` through the fold formula; the twin of
`quadric_swapLetter_eq`, GSTQuadricSupplyDischarge.lean:296-306). -/
theorem quadricRulingLetterC_hodgeOperator
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricFoldOperator m A α β hαβ)) :
    (quadricRulingLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK).hodgeOperator
      (quadricRulingLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK) =
      foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  show quadricFoldOperator m A α β hαβ x.1 = _
  exact foldLaw_apply (V := quadricWorld m)
    (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)
    (quadricFoldOperator m A α β hαβ) α β hαβ
    (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (quadricFoldOperator_fold m A α β hαβ) x

/-- **THE QUADRIC RULING PROJECTOR LETTER `E_{1,1}`** (the h₁ discharge's
letter). -/
noncomputable def quadricProjLetterC
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    RealizedFiniteClosedCorrespondence (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m where
  geometry := K
  cohomologyOperator := quadricProjOperator m A α β hαβ
  realizes_on_points := hK

/-- **THE PROJECTOR LETTER IS HODGE-COMPATIBLE** (it only ever writes `β`). -/
theorem quadricProjLetterC_hodgeCompatible
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK).HodgeCompatible := by
  intro γ
  have hspan : rationalHodgeSubspace
      ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) =
    Submodule.span ℚ
      (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :=
    quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap
  rw [hspan]
  exact quadricProjOperator_mem_span m A α β hαβ γ.1

/-- **THE PROJECTOR LETTER IS THE DIAGONAL LETTER `E_{1,1}` OF THE QUADRIC
RULING BASIS** (`projLaw_apply` through the projector formula). -/
theorem quadricProjLetterC_hodgeOperator
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ)) :
    (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK).hodgeOperator
      (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK) =
      diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  show quadricProjOperator m A α β hαβ x.1 = _
  exact projLaw_apply (V := quadricWorld m)
    (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)
    (quadricProjOperator m A α β hαβ) α β hαβ
    (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (quadricProjOperator_proj m A α β hαβ) x

/-- **THE QUADRIC DIAGONAL LETTER `E_{0,0}`** (the h₀ letter). -/
noncomputable def quadricDiagLetterC
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)) :
    RealizedFiniteClosedCorrespondence (quadricWorld m)
      (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) m where
  geometry := K
  cohomologyOperator := quadricDiagOperator m A α β hαβ
  realizes_on_points := hK

/-- **THE DIAGONAL LETTER IS HODGE-COMPATIBLE** (it only ever writes `α`). -/
theorem quadricDiagLetterC_hodgeCompatible
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)) :
    (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK).HodgeCompatible := by
  intro γ
  have hspan : rationalHodgeSubspace
      ((quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) =
    Submodule.span ℚ
      (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) :=
    quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap
  rw [hspan]
  exact quadricDiagOperator_mem_span m A α β hαβ γ.1

/-- **THE DIAGONAL LETTER IS THE DIAGONAL LETTER `E_{0,0}` OF THE QUADRIC
RULING BASIS** (`diagLaw_apply` through the diagonal formula). -/
theorem quadricDiagLetterC_hodgeOperator
    (K : FiniteClosedCorrespondence (quadricWorld m))
    (hK : K.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)) :
    (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK).hodgeOperator
      (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK) =
      diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  show quadricDiagOperator m A α β hαβ x.1 = _
  exact diagLaw_apply (V := quadricWorld m)
    (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)
    (quadricDiagOperator m A α β hαβ) α β hαβ
    (quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (quadricDiagOperator_diag m A α β hαβ) x

/-! ## §6 The supply (the discharge layer) -/

/-- **THE NAMED MISSING LEMMA, DISCHARGED MODULO THE GATE.**  The E₁₀ gate
implies `QuadricRulingLetterSupply` (GSTQuadricSupplyDischarge.lean:314-316):
the gate's geometry with the fold operator IS the ruling letter (§5), it is
Hodge-compatible, and its Hodge operator is the fold letter of the quadric
ruling basis.  Everything except the pointwise class square is proved. -/
theorem quadric_rulingLetterSupply
    (hgate : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    QuadricRulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap := by
  obtain ⟨K, hK⟩ := hgate
  exact ⟨quadricRulingLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK,
    quadricRulingLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK,
    quadricRulingLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK⟩

/-- **THE QUADRIC SUPPLY, DIRECT ROUTE** — the E₁₀ gate implies the residual's
SUPPLY conjunct at the quadric middle chart (through the corpus's own reduction
`quadric_supply_of_rulingLetter`, GSTQuadricSupplyDischarge.lean:318-326). -/
theorem quadric_supply_of_letterRealized
    (hgate : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      SupplySpan (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  quadric_supply_of_rulingLetter m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    (quadric_rulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hgate)

/-- **THE QUADRIC SUPPLY, S1-SEAM ROUTE** — the E₁₀ gate also lands the fold in
the terminal weapon's SINGLE supply span through the composition seam
(`quadric_supplySpan_of_singleComposite`, GSTCorrespondenceComp.lean:340-355):
the ruling letter IS the single-composite realization (its operator is the fold
letter `= E_{1,1} ∘ S` by `offdiag_projcomp`). -/
theorem quadric_supplySpan_of_singleCompositeLetter
    (hgate : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      SupplySpan (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m := by
  obtain ⟨K, hK⟩ := hgate
  refine quadric_supplySpan_of_singleComposite m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    ⟨quadricRulingLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK,
      quadricRulingLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK, ?_⟩
  refine (quadricRulingLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK).trans ?_
  erw [quadricFiberSwap_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]
  exact (offdiag_projcomp _).symm

/-- **THE h₁ DISCHARGE** — the h₁ gate realizes the ruling projector `E_{1,1}`
(the exact hypothesis shape of `quadric_identity_supply_of_projectors`'s second
conjunct and of `quadric_offdiag_supply`). -/
theorem quadric_h₁_of_projLetterRealized
    (hgate : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR =
          diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1 := by
  obtain ⟨K, hK⟩ := hgate
  exact ⟨quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK,
    quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK,
    quadricProjLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK⟩

/-- **THE h₀ DISCHARGE** — the h₀ gate realizes the other diagonal letter
`E_{0,0}` (the first conjunct of `quadric_identity_supply_of_projectors`). -/
theorem quadric_h₀_of_diagLetterRealized
    (hgate : QuadricRulingDiagLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR =
          diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 := by
  obtain ⟨K, hK⟩ := hgate
  exact ⟨quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK,
    quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK,
    quadricDiagLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK⟩

/-- **THE COMPOSED SUPPLY FROM h₁** — the h₁ gate lands the quadric successor
fold in the span of COMPOSED letters (the composition strike's
`quadric_offdiag_supply`, GSTQuadricCompositionSupply.lean:249-271, with its
projector hypothesis discharged by §6's h₁ row). -/
theorem quadric_offdiag_supply_of_projLetter
    (hgate : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      ComposedSupplySpan (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  quadric_offdiag_supply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    (quadric_h₁_of_projLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hgate)

/-- **THE QUADRIC KÜNNETH ROW FROM THE TWO DIAGONAL GATES** — with both ruling
projectors realized the identity is in the quadric supply span
(`quadric_identity_supply_of_projectors`,
GSTQuadricSupplyDischarge.lean:339-352, with both hypotheses discharged). -/
theorem quadric_identity_supply_of_letters
    (hgate₀ : QuadricRulingDiagLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (hgate₁ : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    (LinearMap.id : Module.End ℚ
        (ClassicalHodgeFiber (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) ∈
      SupplySpan (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  quadric_identity_supply_of_projectors m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    (quadric_h₀_of_diagLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hgate₀)
    (quadric_h₁_of_projLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hgate₁)

/-- **THE S1 SEAM BRIDGE — THE COMPOSITE FORM OF THE E₁₀ GATE.**  Given the h₁
letter, the single-composite realization of the S1 seam
(`CompositeRealized (E₁₁-letter, swap-letter)`,
GSTCorrespondenceComp.lean:275-278) is EQUIVALENT to the E₁₀ gate: the
composite operator is literally the fold operator (§2's decomposition — the
chosen dual pair is the same `Classical.choose` in all three operators). -/
theorem quadric_letterComposite_iff
    (hgate : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    CompositeRealized
        (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
        (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
          (Classical.choose (hgate)) (Classical.choose_spec (hgate)))
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) ↔
      QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap := by
  let K₁ := Classical.choose hgate
  have hK₁ := Classical.choose_spec hgate
  have hop : (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁).cohomologyOperator.comp
      (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).cohomologyOperator =
      quadricFoldOperator m A α β hαβ :=
    quadricFoldOperator_eq_proj_comp_swap m A α β hαβ
  constructor
  · rintro ⟨K, hK⟩
    erw [hop] at hK
    exact ⟨K, hK⟩
  · rintro ⟨K, hK⟩
    refine ⟨K, ?_⟩
    erw [hop]
    exact hK

end Quadric

/-! ## Receipts (the audit law: `#print axioms` on every theorem) -/

#check quadricFoldOperatorOf
#check quadricProjOperatorOf
#check quadricDiagOperatorOf
#check quadricFoldOperator
#check quadricProjOperator
#check quadricDiagOperator
#check QuadricRulingLetterRealized
#check QuadricRulingProjLetterRealized
#check QuadricRulingDiagLetterRealized
#check quadricRulingLetterC
#check quadricProjLetterC
#check quadricDiagLetterC
#check quadric_rulingLetterSupply
#check quadric_supply_of_letterRealized
#check quadric_supplySpan_of_singleCompositeLetter
#check quadric_h₁_of_projLetterRealized
#check quadric_h₀_of_diagLetterRealized
#check quadric_offdiag_supply_of_projLetter
#check quadric_identity_supply_of_letters
#check quadric_letterComposite_iff

#print axioms quadricFoldOperatorOf_α
#print axioms quadricFoldOperatorOf_β
#print axioms quadricFoldOperatorOf_fold
#print axioms quadricFoldOperatorOf_mem_span
#print axioms quadricProjOperatorOf_α
#print axioms quadricProjOperatorOf_β
#print axioms quadricProjOperatorOf_proj
#print axioms quadricProjOperatorOf_mem_span
#print axioms quadricDiagOperatorOf_α
#print axioms quadricDiagOperatorOf_β
#print axioms quadricDiagOperatorOf_diag
#print axioms quadricDiagOperatorOf_mem_span
#print axioms quadricFoldOperatorOf_eq_proj_comp_swap
#print axioms quadricFoldOperator_α
#print axioms quadricFoldOperator_β
#print axioms quadricFoldOperator_fold
#print axioms quadricFoldOperator_mem_span
#print axioms quadricProjOperator_α
#print axioms quadricProjOperator_β
#print axioms quadricProjOperator_proj
#print axioms quadricProjOperator_mem_span
#print axioms quadricDiagOperator_α
#print axioms quadricDiagOperator_β
#print axioms quadricDiagOperator_diag
#print axioms quadricDiagOperator_mem_span
#print axioms quadricFoldOperator_eq_proj_comp_swap
#print axioms foldLaw_apply
#print axioms projLaw_apply
#print axioms diagLaw_apply
#print axioms quadricRulingLetterC_hodgeCompatible
#print axioms quadricRulingLetterC_hodgeOperator
#print axioms quadricProjLetterC_hodgeCompatible
#print axioms quadricProjLetterC_hodgeOperator
#print axioms quadricDiagLetterC_hodgeCompatible
#print axioms quadricDiagLetterC_hodgeOperator
#print axioms quadric_rulingLetterSupply
#print axioms quadric_supply_of_letterRealized
#print axioms quadric_supplySpan_of_singleCompositeLetter
#print axioms quadric_h₁_of_projLetterRealized
#print axioms quadric_h₀_of_diagLetterRealized
#print axioms quadric_offdiag_supply_of_projLetter
#print axioms quadric_identity_supply_of_letters
#print axioms quadric_letterComposite_iff

end GSTQuadricRulingLetterSupply

end -- noncomputable section

/-! ## STRIKE STATUS (S2-Q1)

THE DECISION-POINT VERDICT: the direct E₁₀ letter is NOT unconditionally
constructible at the Route C datum this round — its `realizes_on_points` square
at the infinitude of codimension-`m` points is a coincidence demand on the
CHOSEN pair functional (the Route-C blocker class,
GSTQuadricRulingWordRouteC.lean:37-44), because `E₁₀` breaks the σ-symmetry the
C-class is built on.  The same verdict covers the h₁ route (`E₁₁`), `E₀₀`, and
every σ-asymmetric letter; only `a • id + b • swap` close unconditionally, and
the fold is outside that span
(`quadric_foldLetter_not_mem_diagSwap_span`).

THE DELIVERABLE: the complete ruling-letter SUPPLY LAYER — the cohomological
operators (E₁₀ fold, E₁₁ projector, E₀₀ diagonal) with receipts and the
operator-level decomposition `E₁₀ = E₁₁ ∘ S`; the fiber letter laws; the three
letters with Hodge-compatibility and the exact `hodgeOperator` equations to
the matrix letters of the quadric ruling basis; the discharge of the named
missing lemma `QuadricRulingLetterSupply` modulo the single named gate
`QuadricRulingLetterRealized` (the retraction's point-class square); the h₀/h₁
discharges; the composed-supply row from h₁; the Künneth identity row from
h₀+h₁; the S1 single-composite seam bridge; and the composite-iff tying the
gate to `GSTCorrespondenceComp.CompositeRealized`.

THE RESIDUAL GAP (one, named): `QuadricRulingLetterRealized` — a genuine finite
closed correspondence (classically: the ruling retraction's graph, or any
σ-asymmetric finite correspondence) whose point-class square realizes the fold
operator at the C-datum.  Its battle: (i) the retraction endomorphism of
`quadricWorld m` (the `quadricRulingInvolution`-style graded-ring battle at a
fixed ruling plane), (ii) its point residue weights, (iii) the classC square at
every codimension-`m` point — which requires either the φ-degree
identification (the chosen functional reads the ruling degree) or a
class-design whose second coordinate is an independent functional (the
pre-Route-C design, which instead breaks the swap letter's square).  No
`sorry`, no new axioms, no `native_decide`; the CI lane owns the kernel check. -/
