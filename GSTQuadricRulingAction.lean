import Mathlib
import GSTQuadricRulingInvolution
import GSTQuadricHodgeData
import GSTClassicalHodgeProjectivePointTransport

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# GATE W — THE RULING INVOLUTION'S ACTION LINKS (WAVE2-WLINKS: MAP-W's links 1-3)

THE SUPPORT LEMMAS of the ruling-swap word on the kernel-stamped quadric
involution `quadricRulingInvolution m : ComplexSchemeEndomorphism (quadricWorld m)`
(`GSTQuadricRulingInvolution.lean:427-443`, with `_sq` and `_isIso`): three
transpositions of the finite-line cycle's green templates onto the quadric
involution.

* **LINK 1 — coheight preservation** (`quadricRulingInvolution_coheight`):
  the involution is monotone, reflecting (its square is the identity),
  strictly monotone, and the pin's `Order.coheight_eq_of_strictMono`
  (Mathlib.Order.KrullDimension, `research/pin/mathlib-51e6992/Order_KrullDimension.lean:331-333`)
  transports the coheight of every point.  Template: `finiteLineCycle_coheight`
  (`GSTFiniteLineCycleCorrespondenceAction.lean:353-362`, the strict-mono /
  reflect route at :333-347).  The one transposed mechanism: the cycle reads
  its monotonicity off its comap on ideals (`le_iff_ideal`); the quadric
  involution is a scheme homomorphism, hence continuous, and a continuous map
  is monotone for the specialization order
  (`Continuous.specialization_monotone` — the corpus's green scheme-hom usage
  `V.projective.immersion.continuous.specialization_monotone`,
  `GSTClassicalHodgeSeparatorRelativeCover.lean:69-71`).
* **LINK 2 — residue weight one** (`quadricRulingInvolution_pointResidueWeight`):
  the involution is an isomorphism (`quadricRulingInvolution_isIso`), its
  residue field maps are bijective (`ConcreteCategory.bijective_of_isIso`),
  and the induced residue extension has rank one.  Template:
  `GSTFiniteLineCycleCorrespondenceBasic.lean:150-190` (verbatim under the
  rename, with the ShiftWord open-immersion receipt as a `first` fallback), on
  `pointResidueWeight` (`GSTClassicalHodgeProjectivePointTransport.lean:54-56`).
* **LINK 3 — the middle swap operator** (`quadricSwapOperator`): the pair of
  coordinate functionals of `exists_pair_functionals`
  (`GSTQuadricHodgeData.lean:176-196`) builds `T v = g v • α + f v • β` — two
  `LinearMap.smulRight` matrix units (the corpus pattern of
  `GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:68-80`) summed — with
  the receipts `T α = β`, `T β = α`, the swap formula
  `T (a • α + b • β) = b • α + a • β`, and the stability of the middle fiber
  `span ℚ (range ![α, β])` (the span-induction pattern of
  `GSTQuadricHodgeData.lean:335-344` and :410-440).

Honesty ledger: every statement is proved unconditionally.  No `sorry`,
no new axioms, no `native_decide`.  Repo law: no local Lean — the GitHub
CI lane `gst-quadric-ruling-action.yml` owns the kernel check.
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTQuadricWorld
open GSTQuadricRulingInvolution
open GSTQuadricHodgeData
open GSTClassicalHodgeProjectivePointTransport

-- The order on the quadric world's points is the SPECIALIZATION order of its
-- Zariski topology (`x ≤ y ↔ x ∈ closure {y}`), provisioned locally — the
-- corpus discipline of `GSTFiniteLinePointAlgebra.lean:802` and
-- `GSTClassicalHodgeSuccessorGroundFloor.lean:77`; every `≤` and every
-- `Order.coheight` below is stated against this order.
attribute [local instance] specializationOrder

namespace GSTQuadricRulingAction

/-! ## §1 LINK 1 — the involution preserves coheight -/

/-- **THE INVOLUTION IS MONOTONE.**  The involution is a scheme homomorphism,
hence continuous, and a continuous map is monotone for the specialization
order.  Green pattern: `V.projective.immersion.continuous.specialization_monotone`
(`GSTClassicalHodgeSeparatorRelativeCover.lean:69-71` and
`GSTClassicalHodgePointClosureRelativeCut.lean:202-203` — the scheme
homomorphism's `.continuous` fed to Mathlib's `Continuous.specialization_monotone`,
under the same local `specializationOrder` instance). -/
theorem quadricRulingInvolution_mono (m : ℕ) :
    Monotone (⇑(quadricRulingInvolution m).hom :
      (quadricWorld m).X → (quadricWorld m).X) :=
  (quadricRulingInvolution m).hom.continuous.specialization_monotone

/-- **THE POINT-LEVEL SQUARE LAW.**  The involution applied twice is the
identity on points (the `finiteLineCycleInv_apply` pattern,
`GSTFiniteLineCycleCorrespondenceBasic.lean:119-126`: the `congrArg` descent
of the hom-level square law and the `Scheme.Hom.comp_apply` normalization,
the identity application closed by `rfl`). -/
theorem quadricRulingInvolution_apply_apply (m : ℕ) (x : (quadricWorld m).X) :
    (quadricRulingInvolution m).hom ((quadricRulingInvolution m).hom x) = x := by
  have h := congrArg (fun f => f x) (quadricRulingInvolution_sq m)
  rw [Scheme.Hom.comp_apply] at h
  exact h.trans rfl

/-- **THE INVOLUTION REFLECTS THE ORDER** — undo the image by the square law
(the `finiteLineCycle_reflect` step, `GSTFiniteLineCycleCorrespondenceAction.lean:290-320`,
at the point level: there the inverse is the Inv-cycle's comap; here it is the
involution itself). -/
theorem quadricRulingInvolution_reflect (m : ℕ) {x y : (quadricWorld m).X}
    (h : (quadricRulingInvolution m).hom x ≤ (quadricRulingInvolution m).hom y) :
    x ≤ y :=
  calc x = (quadricRulingInvolution m).hom ((quadricRulingInvolution m).hom x) :=
        (quadricRulingInvolution_apply_apply m x).symm
    _ ≤ (quadricRulingInvolution m).hom ((quadricRulingInvolution m).hom y) :=
        quadricRulingInvolution_mono m h
    _ = y := quadricRulingInvolution_apply_apply m y

/-- The involution is strictly monotone (the mono plus the reflection; the
`finiteLineCycle_strictMono` pattern, `GSTFiniteLineCycleCorrespondenceAction.lean:333-338`). -/
theorem quadricRulingInvolution_strictMono (m : ℕ) :
    StrictMono (⇑(quadricRulingInvolution m).hom :
      (quadricWorld m).X → (quadricWorld m).X) := by
  intro a b hab
  refine ⟨quadricRulingInvolution_mono m hab.le, ?_⟩
  intro hcon
  exact absurd (quadricRulingInvolution_reflect m hcon) (not_le_of_gt hab)

/-- The involution reflects the strict order (the reflection plus its own
monotonicity; `finiteLineCycle_strictReflect`,
`GSTFiniteLineCycleCorrespondenceAction.lean:342-347`). -/
theorem quadricRulingInvolution_strictReflect (m : ℕ) {x y : (quadricWorld m).X}
    (h : (quadricRulingInvolution m).hom x < (quadricRulingInvolution m).hom y) :
    x < y := by
  refine ⟨quadricRulingInvolution_reflect m h.le, ?_⟩
  intro hle
  exact absurd (quadricRulingInvolution_mono m hle) (not_le_of_gt h)

/-- **LINK 1 — THE INVOLUTION PRESERVES COHEIGHT.**  The involution is a
strictly monotone order reflection whose strict-lift witness is its own
square (the inverse is the involution itself), so the pin's
`Order.coheight_eq_of_strictMono` transports the coheight of every point of
the quadric world.  Template: `finiteLineCycle_coheight`
(`GSTFiniteLineCycleCorrespondenceAction.lean:353-362`, verbatim under the
rename — the Inv-cycle witness `finiteLineCycleInv M b` is the involution's
own image `(quadricRulingInvolution m).hom b`). -/
theorem quadricRulingInvolution_coheight (m : ℕ) (x : (quadricWorld m).X) :
    Order.coheight ((quadricRulingInvolution m).hom x) = Order.coheight x := by
  refine (Order.coheight_eq_of_strictMono (⇑(quadricRulingInvolution m).hom)
    (quadricRulingInvolution_strictMono m) ?_ x).symm
  intro a b hab
  refine ⟨(quadricRulingInvolution m).hom b, ?_,
    quadricRulingInvolution_apply_apply m b⟩
  have h1 : (quadricRulingInvolution m).hom a <
      (quadricRulingInvolution m).hom ((quadricRulingInvolution m).hom b) := by
    rw [quadricRulingInvolution_apply_apply m b]
    exact hab
  exact quadricRulingInvolution_strictReflect m h1

/-! ## §2 LINK 2 — the involution has residue weight one -/

/-- **THE RESIDUE FIELD MAPS OF THE INVOLUTION ARE BIJECTIVE** — the involution
is an isomorphism (`quadricRulingInvolution_isIso`,
`GSTQuadricRulingInvolution.lean:441-443`) and Mathlib's residue-field API
makes the residue map of an isomorphism an isomorphism.  Template:
`finiteLineCycle_residueFieldMap_bijective`
(`GSTFiniteLineCycleCorrespondenceBasic.lean:150-155`: the `IsIso` instance in
scope, then `ConcreteCategory.bijective_of_isIso` with no further witness —
the template's own flagged risk site, its "instance chain at the plain-IsIso
case").  The `first` fallback is the corpus's OTHER green receipt for the same
step — the ShiftWord/FoldWord form `haveI hoi : IsOpenImmersion … then
(ConcreteCategory.bijective_of_isIso _).2` (`GSTFinitePointShiftWord.lean:349-355`,
`GSTTwelvePointFoldWord.lean:368-374`) — reached only if the plain-instance
route misses. -/
theorem quadricRulingInvolution_residueFieldMap_bijective (m : ℕ)
    (x : (quadricWorld m).X) :
    Function.Bijective
      (Scheme.Hom.residueFieldMap (quadricRulingInvolution m).hom x) := by
  haveI := quadricRulingInvolution_isIso m
  first
  | exact ConcreteCategory.bijective_of_isIso _
  | (haveI hoi : IsOpenImmersion (quadricRulingInvolution m).hom :=
        IsOpenImmersion.of_isIso (quadricRulingInvolution m).hom
    exact (ConcreteCategory.bijective_of_isIso _).2)

/-- **LINK 2 — THE INVOLUTION'S RESIDUE WEIGHT IS ONE.**  The isomorphism's
residue field maps are bijective, so the induced residue extension has rank
one (the green finrank pattern of the finite-point lane).  Template:
`finiteLineCycle_pointResidueWeight` (`GSTFiniteLineCycleCorrespondenceBasic.lean:160-190`,
verbatim under the rename: the TRANSPARENT `letI` algebra instance, the
`dsimp only` delta of `pointResidueWeight` and `Scheme.Hom.residueDegree`,
`finrank_eq_one_iff_of_nonzero'`, and the surjectivity witness). -/
theorem quadricRulingInvolution_pointResidueWeight (m : ℕ) (x : (quadricWorld m).X) :
    pointResidueWeight (quadricRulingInvolution m).hom x = 1 := by
  have hsurj : Function.Surjective (Scheme.Hom.residueFieldMap
      (quadricRulingInvolution m).hom x) :=
    (quadricRulingInvolution_residueFieldMap_bijective m x).2
  letI : Algebra
      ((quadricWorld m).X.residueField ((quadricRulingInvolution m).hom x))
      ((quadricWorld m).X.residueField x) :=
    (Scheme.Hom.residueFieldMap (quadricRulingInvolution m).hom x).hom.toAlgebra
  dsimp only [pointResidueWeight, Scheme.Hom.residueDegree]
  have hrank : (Module.finrank
      ((quadricWorld m).X.residueField ((quadricRulingInvolution m).hom x))
      ((quadricWorld m).X.residueField x)) = 1 := by
    refine (finrank_eq_one_iff_of_nonzero'
      (1 : (quadricWorld m).X.residueField x) one_ne_zero).mpr ?_
    intro w
    obtain ⟨a, ha⟩ := hsurj w
    refine ⟨a, ?_⟩
    calc a • (1 : (quadricWorld m).X.residueField x)
        = Scheme.Hom.residueFieldMap (quadricRulingInvolution m).hom x a := by
          rw [Algebra.smul_def, mul_one]
          rfl
      _ = w := ha
  rw [hrank]
  rfl

/-! ## §3 LINK 3 — the swap operator on the middle cohomology -/

/-- **THE SWAP OPERATOR FROM A DUAL PAIR.**  Given the two classes and their
coordinate functionals, `T v = g v • α + f v • β` — the sum of two
`LinearMap.smulRight` matrix units (the corpus pattern of `hodgeMatrixUnit`,
`GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:68-72`: read a
functional, write a vector).  Linearity is the `LinearMap` structure of the
sum. -/
noncomputable def quadricSwapOperatorOf {X : Type} [AddCommGroup X] [Module ℚ X]
    (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X :=
  LinearMap.smulRight g α + LinearMap.smulRight f β

/-- The swap operator's value: the defining formula (the `rfl` idiom of
`hodgeMatrixUnit_apply`, `GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:75-80`). -/
theorem quadricSwapOperatorOf_apply {X : Type} [AddCommGroup X] [Module ℚ X]
    (α β : X) (f g : X →ₗ[ℚ] ℚ) (v : X) :
    quadricSwapOperatorOf α β f g v = g v • α + f v • β := rfl

/-- **RECEIPT 1 (dual-pair form)** — `T α = β`: the `g`-coordinate of `α`
vanishes and the `f`-coordinate is one. -/
theorem quadricSwapOperatorOf_α {X : Type} [AddCommGroup X] [Module ℚ X]
    (α β : X) (f g : X →ₗ[ℚ] ℚ) (hfa : f α = 1) (hga : g α = 0) :
    quadricSwapOperatorOf α β f g α = β := by
  simp only [quadricSwapOperatorOf_apply, hga, hfa, zero_smul, one_smul, zero_add]

/-- **RECEIPT 2 (dual-pair form)** — `T β = α`: the `f`-coordinate of `β`
vanishes and the `g`-coordinate is one. -/
theorem quadricSwapOperatorOf_β {X : Type} [AddCommGroup X] [Module ℚ X]
    (α β : X) (f g : X →ₗ[ℚ] ℚ) (hfb : f β = 0) (hgb : g β = 1) :
    quadricSwapOperatorOf α β f g β = α := by
  simp only [quadricSwapOperatorOf_apply, hgb, hfb, one_smul, zero_smul, add_zero]

/-- **RECEIPT 3 (dual-pair form) — THE SWAP FORMULA**: on a pair-combination
the operator exchanges the coefficients, by linearity and the two receipts. -/
theorem quadricSwapOperatorOf_swap {X : Type} [AddCommGroup X] [Module ℚ X]
    (α β : X) (f g : X →ₗ[ℚ] ℚ) (hfa : f α = 1) (hfb : f β = 0)
    (hga : g α = 0) (hgb : g β = 1) (a b : ℚ) :
    quadricSwapOperatorOf α β f g (a • α + b • β) = b • α + a • β := by
  simp only [map_add, map_smul, RingHom.id_apply,
    quadricSwapOperatorOf_α α β f g hfa hga, quadricSwapOperatorOf_β α β f g hfb hgb,
    add_comm]

/-- **MIDDLE-FIBER STABILITY (dual-pair form).**  The operator carries the
rational span of the pair into itself (the span-induction pattern of
`GSTQuadricHodgeData.lean:335-344` and :410-440). -/
theorem quadricSwapOperatorOf_mem_span {X : Type} [AddCommGroup X] [Module ℚ X]
    (α β : X) (f g : X →ₗ[ℚ] ℚ) (hfa : f α = 1) (hfb : f β = 0)
    (hga : g α = 0) (hgb : g β = 1) (v : X)
    (hv : v ∈ Submodule.span ℚ (Set.range (![α, β] : Fin 2 → X))) :
    quadricSwapOperatorOf α β f g v ∈
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → X)) := by
  have hα : quadricSwapOperatorOf α β f g α ∈
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → X)) := by
    rw [quadricSwapOperatorOf_α α β f g hfa hga]
    exact Submodule.subset_span ⟨(1 : Fin 2), rfl⟩
  have hβ : quadricSwapOperatorOf α β f g β ∈
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → X)) := by
    rw [quadricSwapOperatorOf_β α β f g hfb hgb]
    exact Submodule.subset_span ⟨(0 : Fin 2), rfl⟩
  refine Submodule.span_induction
    (p := fun v _ => quadricSwapOperatorOf α β f g v ∈
      Submodule.span ℚ (Set.range (![α, β] : Fin 2 → X))) ?_ ?_ ?_ ?_ hv
  · intro x hx
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact hα
    · exact hβ
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul, RingHom.id_apply]
    exact Submodule.smul_mem _ c hx

/-- **LINK 3 — THE MIDDLE SWAP OPERATOR.**  At the quadric data: two linearly
independent middle classes `α β` carry their pair of coordinate functionals
(`exists_pair_functionals`, `GSTQuadricHodgeData.lean:176-196` — `f α = 1`,
`f β = 0`, `g α = 0`, `g β = 1`), and the swap operator is
`T v = g v • α + f v • β` (`quadricSwapOperatorOf`). -/
noncomputable def quadricSwapOperator (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    RationalSingularCohomology A (2 * m) →ₗ[ℚ] RationalSingularCohomology A (2 * m) :=
  quadricSwapOperatorOf α β (Classical.choose (exists_pair_functionals hαβ)).1
    (Classical.choose (exists_pair_functionals hαβ)).2

/-- **THE OPERATOR'S COORDINATE FUNCTIONALS** — the chosen dual pair, with its
four readings and the definitional bridge. -/
theorem quadricSwapOperator_functionals (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    ∃ f g : RationalSingularCohomology A (2 * m) →ₗ[ℚ] ℚ,
      f α = 1 ∧ f β = 0 ∧ g α = 0 ∧ g β = 1 ∧
        quadricSwapOperator m A α β hαβ = quadricSwapOperatorOf α β f g := by
  refine ⟨(Classical.choose (exists_pair_functionals hαβ)).1,
    (Classical.choose (exists_pair_functionals hαβ)).2, ?_, ?_, ?_, ?_, rfl⟩
  · exact (Classical.choose_spec (exists_pair_functionals hαβ)).1
  · exact (Classical.choose_spec (exists_pair_functionals hαβ)).2.1
  · exact (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.1
  · exact (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.2

/-- **RECEIPT 1 — `T α = β`.** -/
theorem quadricSwapOperator_α (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    quadricSwapOperator m A α β hαβ α = β :=
  quadricSwapOperatorOf_α α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.1

/-- **RECEIPT 2 — `T β = α`.** -/
theorem quadricSwapOperator_β (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    quadricSwapOperator m A α β hαβ β = α :=
  quadricSwapOperatorOf_β α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.2

/-- **RECEIPT 3 — THE SWAP FORMULA**: `T (a • α + b • β) = b • α + a • β`
for all rational `a b`. -/
theorem quadricSwapOperator_swap (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) (a b : ℚ) :
    quadricSwapOperator m A α β hαβ (a • α + b • β) = b • α + a • β :=
  quadricSwapOperatorOf_swap α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.2 a b

/-- **MIDDLE-FIBER STABILITY.**  The swap operator carries the middle fiber —
the rational span of the two ruling classes — into itself. -/
theorem quadricSwapOperator_mem_span (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β]) :
    ∀ v ∈ Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))),
      quadricSwapOperator m A α β hαβ v ∈
        Submodule.span ℚ
          (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) := by
  intro v hv
  exact quadricSwapOperatorOf_mem_span α β _ _
    (Classical.choose_spec (exists_pair_functionals hαβ)).1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.1
    (Classical.choose_spec (exists_pair_functionals hαβ)).2.2.2 v hv

/-! ## Receipts (the audit law: `#print axioms` on every theorem) -/

#print axioms quadricRulingInvolution_mono
#print axioms quadricRulingInvolution_apply_apply
#print axioms quadricRulingInvolution_reflect
#print axioms quadricRulingInvolution_strictMono
#print axioms quadricRulingInvolution_strictReflect
#print axioms quadricRulingInvolution_coheight
#print axioms quadricRulingInvolution_residueFieldMap_bijective
#print axioms quadricRulingInvolution_pointResidueWeight
#print axioms quadricSwapOperatorOf_apply
#print axioms quadricSwapOperatorOf_α
#print axioms quadricSwapOperatorOf_β
#print axioms quadricSwapOperatorOf_swap
#print axioms quadricSwapOperatorOf_mem_span
#print axioms quadricSwapOperator
#print axioms quadricSwapOperator_functionals
#print axioms quadricSwapOperator_α
#print axioms quadricSwapOperator_β
#print axioms quadricSwapOperator_swap
#print axioms quadricSwapOperator_mem_span

end GSTQuadricRulingAction

end

/-! ## DRAFT STATUS

FARM-W (GATE W support, WAVE2-WLINKS): MAP-W's three links on the ruling
involution.  LINK 1: the involution is monotone (it is continuous, and a
continuous map is monotone for the specialization order), reflecting (its
square is the identity), strictly monotone, and preserves the coheight of
every point of the quadric world (the strict-mono route of the finite-line
cycle).  LINK 2: the involution's residue field maps
are bijective (it is an isomorphism) and its residue weight is one at every
point.  LINK 3: the middle swap operator `T v = g v • α + f v • β` on the
pair of coordinate functionals, with `T α = β`, `T β = α`, the swap formula
on pair-combinations, and the stability of the middle fiber.  No `sorry`, no
new axioms, no `native_decide`; the GitHub CI lane
`gst-quadric-ruling-action.yml` owns the kernel check (repo law: no local
Lean, CI owns compilation). -/
