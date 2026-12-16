import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricPointsGate
import GSTQuadricChartSections
import GSTFiniteLineAnalytification
import GSTGeometricRealizationStage2F

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE3-GATE-A — THE HONEST ANALYTIFICATION OF THE QUADRIC WORLD

THE TARGET (the critical-path gate `A : AnalytificationData (quadricWorld m)` of
`quadric_world_hodge_closure`, `GSTQuadricHodgeData.lean:973`): the honest space
of the quadric world, in the gate form of the finite-line template
(`finiteLineAnalytificationOfGate`, `GSTFiniteLineAnalytification.lean:412-418`).

**THE SPACE (the classical topology, the cone-quotient model).**  The honest
analytification of a projective quadric is the isotropic cone of the split form
— the nonzero solutions of `quadricForm m = 0` in `ℂ^{2m+2}` — modulo the
`ℂ*`-scaling action (`x ~ c • x`).  The topology is the honest classical one:
the quotient topology from the subspace topology of the ambient product
`Fin (2m+2) → ℂ`.  The scaling setoid needs NO homogeneity input (the
equivalence laws are pure `ℂ*`-group algebra; the form's cone-closure is
carried by the subtype).

**THE ISOTROPIC WITNESS (the evaluation kill).**  The zero-indicator `e₀`
reads `1` at the first coordinate; every form term `X i * X (2m+1-i)` has its
second factor at the partner index `2m+1-i ≠ 0` for every `i ≤ m` — the
partner coordinate ALWAYS reads `0`, so the whole evaluation reads `0`: the
witness is isotropic with NO case analysis.

**THE GATE (the classification discipline).**  The scheme-level classification
`ComplexPoint (quadricWorld m) ≃ QuadricSpace m` is isolated as the explicit
gate `QuadricPointsGate m` (the finite-line gate discipline — the discharge
route runs through strike 129/130's chart machinery: the cover
`quadricComplexPoint_cover`, the chart classification
`quadChartPointSpace_equiv`, the honest chart sections `quadChartPointSection`
and their readback).  The assembled analytification carries the honest space
definitionally.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricPointsGate GSTQuadricChartSections
open GSTProjectiveOverC
open CategoryTheory
open GSTFiniteLineAnalytification
open GSTGeometricRealizationStage2F
open MvPolynomial

namespace GSTQuadricAnalytification

/-! ## §1 The isotropic cone -/

/-- **THE ZERO-INDICATOR FUNCTION** — the coordinate function reading `1` at
the first coordinate and `0` elsewhere (the carrier of the cone witness). -/
def quadricEZero (m : ℕ) : Fin (2 * m + 2) → ℂ :=
  fun j => if j = 0 then (1 : ℂ) else 0

/-- **THE PARTNER INDEX IS NEVER THE FIRST COORDINATE** — for every `i ≤ m`
the partner index `2m+1-i` is nonzero (it is `≥ m+1 > 0`), so the
zero-indicator reads `0` there. -/
theorem quadricEZero_partner (m : ℕ) (i : Fin (m + 1)) :
    quadricEZero m (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)) = 0 := by
  have hiv : (i : ℕ) < m + 1 := i.isLt
  have hne : (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega) : Fin (2 * m + 2)) ≠ 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp at hval
    omega
  show (if (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega) : Fin (2 * m + 2)) = 0
      then (1 : ℂ) else 0) = 0
  rw [if_neg hne]

/-- **THE FIRST BASIS VECTOR IS ISOTROPIC** — every form term `X i * X (2m+1-i)`
reads `0` at the zero-indicator: the partner factor always reads `0`
(`quadricEZero_partner`), so every product and the whole sum read `0`. -/
theorem quadricCone_eval_e_zero (m : ℕ) :
    MvPolynomial.aeval (quadricEZero m) (quadricForm m) = 0 := by
  have hform : quadricForm m =
      ∑ i : Fin (m + 1),
        (X ((i : Fin (m + 1)).castLE (by omega)) : quadRing m) *
          X (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)) := rfl
  rw [hform,
    map_sum (MvPolynomial.aeval (quadricEZero m) :
      quadRing m →ₐ[ℂ] ℂ)]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [map_mul (MvPolynomial.aeval (quadricEZero m) : quadRing m →ₐ[ℂ] ℂ),
    MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    quadricEZero_partner m i, mul_zero]

/-- **THE CONE** — the nonzero solutions of the split form in `ℂ^{2m+2}`
(the affine cone over the projective quadric, punctured at the origin). -/
def quadricCone (m : ℕ) : Type :=
  {x : Fin (2 * m + 2) → ℂ //
    MvPolynomial.aeval x (quadricForm m) = 0 ∧ x ≠ 0}

/-- **THE CONE IS NONEMPTY** — the zero-indicator is a genuine point (it reads
`1` at the first coordinate, so it is not the zero function). -/
theorem quadricCone_nonempty (m : ℕ) : Nonempty (quadricCone m) := by
  refine ⟨⟨quadricEZero m, quadricCone_eval_e_zero m, ?_⟩⟩
  intro hzero
  have hread : quadricEZero m 0 = (0 : ℂ) := by
    rw [show quadricEZero m = (0 : Fin (2 * m + 2) → ℂ) from hzero]
    rfl
  have hone : quadricEZero m 0 = (1 : ℂ) := by
    show (if (0 : Fin (2 * m + 2)) = 0 then (1 : ℂ) else 0) = (1 : ℂ)
    rw [if_pos rfl]
  rw [hone] at hread
  exact zero_ne_one hread.symm

/-! ## §2 The scaling setoid and the honest quotient space -/

/-- **THE SCALING RELATION** — two cone points are equivalent when they lie on
the same `ℂ*`-line (`y = c • x`, `c ≠ 0`).  The setoid laws are pure
`ℂ*`-group algebra — no form input. -/
def quadricScaling (m : ℕ) (x y : quadricCone m) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ y.val = c • x.val

/-- **THE CONE SETOID** — the `ℂ*`-line equivalence on the isotropic cone. -/
instance quadricConeSetoid (m : ℕ) : Setoid (quadricCone m) where
  r := quadricScaling m
  iseqv := by
    constructor
    · intro x
      exact ⟨1, one_ne_zero, (one_smul ℂ x.val).symm⟩
    · intro x y ⟨c, hc, hy⟩
      have hinv : c⁻¹ • y.val = x.val := by
        rw [hy]
        exact inv_smul_smul₀ hc x.val
      exact ⟨c⁻¹, inv_ne_zero hc, hinv.symm⟩
    · intro x y z ⟨c₁, hc₁, hy⟩ ⟨c₂, hc₂, hz⟩
      refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, ?_⟩
      rw [hz, hy, smul_smul]

/-- **THE HONEST QUADRIC SPACE** — the isotropic cone modulo `ℂ*`-scaling: the
classical complex points of the projective quadric. -/
def QuadricSpace (m : ℕ) : Type :=
  Quotient (quadricConeSetoid m)

/-- **THE CONE'S TOPOLOGY** — the subspace topology from the ambient product
`Fin (2m+2) → ℂ` (the canonical subtype instance over the product topology on
the finite coordinate cube). -/
instance quadricCone_topologicalSpace (m : ℕ) :
    TopologicalSpace (quadricCone m) :=
  instTopologicalSpaceSubtype

/-- **THE HONEST CLASSICAL TOPOLOGY** — the quotient topology on the
`ℂ*`-lines of the cone (coinduced from the cone's subspace topology along
the quotient map — the classical quotient-space topology). -/
instance quadricSpace_topologicalSpace (m : ℕ) :
    TopologicalSpace (QuadricSpace m) :=
  TopologicalSpace.coinduced (Quotient.mk (quadricConeSetoid m))
    inferInstance

/-- **THE ANALYTIFICATION SPACE OF THE QUADRIC WORLD** — the honest
cone-quotient packaged as a `TopCat` through the canonical `TopCat.of`
(the finite-line space pattern, `GSTFiniteLineAnalytification.lean:111`). -/
def quadricSpace (m : ℕ) : TopCat :=
  TopCat.of (QuadricSpace m)

/-- The underlying type of the analytification space is definitionally the
cone-quotient (the `TopCat.of` Sort-coe is the identity carrier — the
finite-line `finiteLineSpace_coe` receipt pattern, :117-118). -/
theorem quadricSpace_coe (m : ℕ) :
    ↥(quadricSpace m) = QuadricSpace m := rfl

/-- **THE SPACE IS NONEMPTY** — the isotropic cone is nonempty, and
nonemptiness descends to the quotient. -/
theorem quadricSpace_nonempty (m : ℕ) : Nonempty (QuadricSpace m) := by
  obtain ⟨x⟩ := quadricCone_nonempty m
  exact ⟨Quotient.mk (quadricConeSetoid m) x⟩

/-! ## §3 The gate and the assembled analytification -/

/-- **THE SCHEME-LEVEL CLASSIFICATION GATE** — the honest residual interface:
the classification of the quadric world's complex points over the honest
cone-quotient space.  (The finite-line gate discipline,
`FiniteLinePointsGate`, `GSTFiniteLineAnalytification.lean:403-404`.)  The
discharge route runs through the green chart machinery: the cover
`quadricComplexPoint_cover`, the chart classification
`quadChartPointSpace_equiv`, and the honest chart sections with their
readback. -/
abbrev QuadricPointsGate (m : ℕ) : Type _ :=
  ComplexPoint (quadricWorld m) ≃ QuadricSpace m

/-- **THE ASSEMBLED ANALYTIFICATION (GATE FORM)** — given the scheme-level
classification gate, the quadric world's analytification is the honest
cone-quotient: the space is `TopCat.of (QuadricSpace m)` and the points ride
the gate through the definitional carrier cast.  (The gate-form discipline of
`finiteLineAnalytificationOfGate`, `GSTFiniteLineAnalytification.lean:412-418`.) -/
noncomputable def quadricAnalytificationOfGate (m : ℕ)
    (gate : QuadricPointsGate m) :
    AnalytificationData (quadricWorld m) where
  space := quadricSpace m
  pointsEquiv :=
    gate.trans (Equiv.cast (quadricSpace_coe m).symm)

/-- **THE SPACE RECEIPT** — the assembled analytification's space IS the honest
cone-quotient space (definitionally). -/
theorem quadricAnalytificationOfGate_space (m : ℕ)
    (gate : QuadricPointsGate m) :
    (quadricAnalytificationOfGate m gate).space =
      quadricSpace m := rfl

/-- **THE NONEMPTY RECEIPT** — the assembled analytification's space is
nonempty (the cone witness descends through the definitional carrier). -/
theorem quadricAnalytificationOfGate_nonempty (m : ℕ)
    (gate : QuadricPointsGate m) :
    Nonempty ↥(quadricAnalytificationOfGate m gate).space := by
  rw [quadricAnalytificationOfGate_space m gate]
  exact quadricSpace_nonempty m

/-! ## Receipts -/

#check quadricEZero
#check quadricEZero_partner
#check quadricCone_eval_e_zero
#check quadricCone_nonempty
#check quadricCone
#check quadricScaling
#check quadricConeSetoid
#check QuadricSpace
#check quadricCone_topologicalSpace
#check quadricSpace_topologicalSpace
#check quadricSpace
#check quadricSpace_coe
#check quadricSpace_nonempty
#check QuadricPointsGate
#check quadricAnalytificationOfGate
#check quadricAnalytificationOfGate_space
#check quadricAnalytificationOfGate_nonempty
#check (inferInstance : TopologicalSpace (QuadricSpace 3))
#check MvPolynomial.aeval_X
#check inv_smul_smul₀
#check TopologicalSpace.coinduced

#print axioms quadricCone_eval_e_zero
#print axioms quadricCone_nonempty
#print axioms quadricAnalytificationOfGate
#print axioms quadricAnalytificationOfGate_space
#print axioms quadricAnalytificationOfGate_nonempty

end GSTQuadricAnalytification

end -- noncomputable section
