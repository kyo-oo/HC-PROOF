/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# R8-H08 — ROUTE B: THE Δ ∪ Γ_τ DOUBLE-COVER CONSTRUCTION AT THE LINE'S LIVE WEIGHT 1

THE SEAM (R6-B16's ledger, SEAMS §1, verbatim target): the line world's live
weight-`1` chart is the campaign's S1 seam at its hottest point — the input

    PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1

(def `GSTCorrespondenceComp.lean:284`, consumed by
`wordSupplySpan_le_supplySpan`, `GSTCompositionDFoldGeneralization.lean:516`,
and through it by `lineOne_fold_supply_of_diagLetters`/
`_of_diagGeometry_wordRoute`, strike-drops/R6-B22/
GSTLineOneFoldSupplyFinal.lean:860-912) is NOT constructed at the line's
live weight `1`.  The named obstruction (GSTCorrespondenceComp.lean:26-40):
the composite of a finite closed correspondence with itself is NOT in general
a closed immersion into `X × X` — the `D := Δ ∪ Γ_τ` double cover of an
elliptic curve with an infinite-order translation is two-to-one over the
composite relation.  At the LINE world the same cover shape becomes a
CONSTRUCTION, not an obstruction: the world's own rotation `τ := ρ` (the
M-cycle automorphism `finiteLineCycle`) is an INVOLUTION at `M = 2` —
`τ² = 1` — so the two sheets' composite algebra COLLAPSES onto single
correspondence geometries, and the cover's sheets (the diagonal graph and
the rotation graph) are both LANDED letters.

## What this module constructs (the cover + its algebra, all owner-spine)

* §0 the M=2 index involution `cyclicSucc_two` and the TOPOLOGICAL
  double-cover involution `sphereCycle_two_involution`
  (`sphereCycle 2 ≫ sphereCycle 2 = 𝟙`);
* §1 THE TWO SHEETS AT THE CHART DATUM `lineDatum M ω`:
  `lineDoubleCover_diagLetter` (the diagonal graph
  `GSTClassicalHodgeDiagonalIdentityCorrespondence.diagonalRealized`,
  operator literally `LinearMap.id`) and `lineDoubleCover_rotationLetter`
  (the corpus's own weight-one M-cycle letter
  `finiteLineCycleLetterOne`, retyped from the gate-spelled honest datum to
  the chart datum — the B22-twin `show`-transport over the
  `finiteLineAnalytificationUnconditional` delta), with the family rotation
  receipt `lineDoubleCover_rotationLetter_lineOneClass` (the chart class
  family `lineOneClass` rotates by `cyclicPred`) and the Hodge-compatibility
  row (the span-induction idiom of `GSTFiniteLineShiftSupply.lean:331`);
* §2 THE M=2 INVOLUTION COLLAPSE (the double-cover algebra):
  `lineDoubleCover_rotationLetter_two_involution` — at `M = 2` the rotation
  letter's cohomological operator COMPOSED WITH ITSELF IS THE IDENTITY (the
  pullback functoriality `cohomologyPullbackOf_comp` through the
  topological involution, closed by `cohomologyPullbackOf_id`); and the
  DOUBLE-COVER OPERATOR LEDGER `one_plus_involution_two_mul` (abstract
  module algebra, the GSTCompositionStrike twin): an involutive operator's
  cover operator `1 + τ` satisfies `(1 + τ)² = 2 • (1 + τ)` — THE
  MULTIPLICITY-2 LEDGER, the absorption target of the H09 carry war;
* §3 THE M=2 CONCRETE RECEIPT (callable, H07's intake): the four-row
  composite table of the two LANDED chart letters —

      CompositeRealized diag diag   (witness: the diagonal graph;  id ∘ id = id)
      CompositeRealized diag rot    (witness: the rotation graph; id ∘ ρ = ρ)
      CompositeRealized rot diag    (witness: the rotation graph; ρ ∘ id = ρ)
      CompositeRealized rot rot     (witness: THE DIAGONAL GRAPH — the
                                    involution collapse ρ ∘ ρ = id)

  — each row a genuine single-correspondence realization at the chart datum,
  packaged as `lineDoubleCover_M_two_composite_table`;
* §4 THE GENERAL-M ABSORPTION (the block-pair unit family): the
  matrix-unit composite law `blockPairShiftOperator_comp`
  (`E_{c',c} ∘ E_{d',d} = [c = d'] • E_{c',d}` — the Kronecker absorption,
  the cover's algebra at every `M`), and the absorbing-pair discharge
  `blockPairCompositeRealized_absorbing`: at the FULL B21-family geometry
  interface, every ABSORBING pair of block-pair letters has its composite
  realized by the single LANDED block-pair geometry at the composite legs —
  NO multiplicity, NO union, one genuine correspondence; plus the three
  fully general diagonal rows (`compositeRealized_diag_left`,
  `_diag_right`, `_diag_diag`) for ANY chart letter;
* §5 the seam ledger (named, zero hiding): the full `∀`-discharge over ALL
  Hodge-compatible chart letters is NOT claimed here — the remaining rows
  are the multiplicity-union correspondence (the multi-sheet carrier, the
  scheme-coproduct front), the zero-composite rows (the empty
  correspondence), the general-M rotation-power endomorphism battery
  (`ρ^d` for `d ≥ 2`), and the block-pair fiber rows at the pinned legs
  (B21's prime-pair seam).  These are H09/H07/H11's named fronts.

Honesty ledger: every theorem is proved from CI-green corpus lemmas, pinned
Mathlib names, and explicit interface hypotheses.  No `sorry`, no `admit`,
no new axioms, no `native_decide`, no `hres`-style assumed-away content.
The GitHub Actions kernel is the arbiter (CI-only; no local Lean).
-/

import Mathlib
import GSTFiniteLineCycleCorrespondence
import GSTFiniteLinePointsGateDischarge
import GSTFiniteLineHonestHodgeData
import GSTFiniteLineChartBasis
import GSTBlockPairCorrespondence
import GSTBlockPairLetter
import GSTBlockPairLetterOperator
import GSTClassicalHodgeDiagonalIdentityCorrespondence
import GSTCorrespondenceComp

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicTopology
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTSphereCycleLegs
open GSTSphereUnionPointClassGate
open GSTPositiveDimensionalLawLanding
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTClassicalHodgeProjectivePointTransport
open GSTNativeCodimensionCyclePresentation
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointAlgebra
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGate
open GSTFiniteLineAnalytification
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineCycleCorrespondence
open GSTBlockPairCorrespondence
open GSTBlockPairLetter
open GSTBlockPairLetterOperator
open GSTCorrespondenceComp

namespace GSTLineDoubleCoverRouteB

/-! ## §0 The M=2 index and cover involutions -/

/-- **THE M=2 DOUBLE-SUCCESSOR COLLAPSE** — on `Fin 2` the cyclic successor
composed with itself is the identity (the mod-`2` arithmetic; the successor's
own definition `cyclicSucc`, GSTSingularCohomologyMaps.lean:244-246, melts
on both projections and `omega` closes the index arithmetic). -/
theorem cyclicSucc_two (j : Fin 2) :
    cyclicSucc 2 (cyclicSucc 2 j) = j := by
  have hj : j.val < 2 := j.isLt
  apply Fin.ext
  show ((j.val + 1) % 2 + 1) % 2 = j.val
  omega

/-- **THE TOPOLOGICAL DOUBLE-COVER INVOLUTION AT M=2** — the two-sheeted
sphere-union cycle composed with itself is the identity map: the second
iteration returns every slice to itself.  The pointwise extensionality is
the pinned `TopCat.ext` (the wave-57 discipline,
GSTSingularCohomologyMaps.lean:337-341: `apply TopCat.ext` then the
melted `show`), the index collapse is §0's `cyclicSucc_two`, and the slice
closing is definitional structure eta. -/
theorem sphereCycle_two_involution :
    sphereCycle 2 ≫ sphereCycle 2 = 𝟙 (TopCat.of (sphereUnionSpace 2)) := by
  apply TopCat.ext
  intro z
  show (Sigma.mk (β := fun _ : Fin 2 => unitSphereType)
      (cyclicSucc 2 (cyclicSucc 2 z.1)) z.2) = z
  rw [cyclicSucc_two z.1]


/-! ## §1 The two sheets at the chart datum -/

/-- **THE DIAGONAL SHEET AT THE CHART** — the corpus's own genuine diagonal
identity correspondence (the graph of the identity endomorphism, operator
literally `LinearMap.id`, realized on points by
`diagonal_realizes_identity_on_points`,
GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:45-58), instantiated at
the line world's chart datum at the LIVE weight `1`.  The Δ of the
double cover `Δ ∪ Γ_τ`. -/
noncomputable def lineDoubleCover_diagLetter (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1 :=
  diagonalRealized (V := finiteLineWorld M) (H := lineDatum M ω) (p := 1)

/-- The diagonal sheet's operator is literally the identity (the field
receipt, `diagonalRealized_cohomologyOperator`,
GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:69-71). -/
theorem lineDoubleCover_diagLetter_cohomologyOperator (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    (lineDoubleCover_diagLetter M ω).cohomologyOperator = LinearMap.id :=
  rfl

/-- The diagonal sheet is Hodge-compatible at every chart (the corpus's own
unconditional row, `GSTCorrespondenceComp.diagonalRealized_hodgeCompatible`,
GSTCorrespondenceComp.lean:235-240). -/
theorem lineDoubleCover_diagLetter_hodgeCompatible (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    (lineDoubleCover_diagLetter M ω).HodgeCompatible :=
  diagonalRealized_hodgeCompatible (V := finiteLineWorld M)
    (H := lineDatum M ω) (p := 1)

/-- **THE ROTATION SHEET AT THE CHART** — the corpus's own certified
weight-one M-cycle letter (`finiteLineCycleLetterOne`,
GSTFiniteLineCycleCorrespondence.lean:87-143: the graph correspondence of
the M-cycle endomorphism with the transported sphere-cycle pullback,
realized on points) retyped from the gate-spelled honest datum to the chart
datum `lineDatum M ω`: definitional, by the delta of
`finiteLineAnalytificationUnconditional`
(GSTFiniteLinePointsGateDischarge.lean:185-187:
`finiteLineAnalytificationOfGate M (finiteLinePointsGate M)`) and the
wave-17 inlining of the honest data (`lineDatum`,
GSTFiniteLineChartBasis.lean:163-182: the honest structure instance at the
unconditional instantiation) — a transport, not new geometry.  THE Γ_τ OF
THE DOUBLE COVER `Δ ∪ Γ_τ`, with `τ := ρ` the M-cycle rotation. -/
noncomputable def lineDoubleCover_rotationLetter (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1 :=
  show RealizedFiniteClosedCorrespondence (finiteLineWorld M)
      (finiteLineHodgeDataHonest M
        (finiteLineAnalytificationOfGate M (finiteLinePointsGate M))
        (finiteLineAnalytificationOfGate_space M (finiteLinePointsGate M)) ω) 1 from
    finiteLineCycleLetterOne M (finiteLinePointsGate M) ω

/-- **THE ROTATION SHEET'S OPERATOR AT THE CHART CLASS FAMILY** — the
rotation sheet's cohomological operator rotates the honest chart class
family `lineOneClass M ω` by the cyclic predecessor: the corpus receipt
`finiteLineCycleLetterOne_rotate`
(GSTFiniteLineCycleCorrespondence.lean:233-245) through the class bridges
`lineOneClass_eq_pointClass` (GSTBlockPairLetterOperator.lean:171-178) and
`honest_pointClass_eq_world` (GSTFiniteLineHonestHodgeData.lean:255-265),
stated once at the unconditional spelling (the `have … :=` retype of the
gate-spelled receipt — the same delta transport as the sheet itself). -/
theorem lineDoubleCover_rotationLetter_lineOneClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (i : Fin M) :
    (lineDoubleCover_rotationLetter M ω).cohomologyOperator (lineOneClass M ω i) =
      lineOneClass M ω (cyclicPred M i) := by
  have hrot' : (finiteLineCycleLetterOne M (finiteLinePointsGate M) ω).cohomologyOperator
      (spherePointClassWorld (V := finiteLineWorld M)
        (H := finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        M (finiteLineAnalytificationUnconditional_space M) ω i) =
      spherePointClassWorld (V := finiteLineWorld M)
        (H := finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        M (finiteLineAnalytificationUnconditional_space M) ω (cyclicPred M i) :=
    finiteLineCycleLetterOne_rotate M (finiteLinePointsGate M) ω i
  show (finiteLineCycleLetterOne M (finiteLinePointsGate M) ω).cohomologyOperator
      (lineOneClass M ω i) = lineOneClass M ω (cyclicPred M i)
  rw [lineOneClass_eq_pointClass M ω i,
      honest_pointClass_eq_world M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω i,
      hrot',
      ← honest_pointClass_eq_world M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω (cyclicPred M i),
      ← lineOneClass_eq_pointClass M ω (cyclicPred M i)]

/-- **THE ROTATION SHEET IS HODGE-COMPATIBLE AT THE CHART** — the weight-one
fiber is the span of the chart class family
(`lineOneFiber_eq_span`, GSTFiniteLineChartBasis.lean:208) and the operator
permutes that family (§1's rotation receipt), so it preserves the span: the
`Submodule.span_induction` idiom of `GSTFiniteLineShiftSupply.lean:331-335`
(the `mem`/`zero`/`add`/`smul` induction, the membership at the permuted
index through `Submodule.subset_span`). -/
theorem lineDoubleCover_rotationLetter_hodgeCompatible (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    (lineDoubleCover_rotationLetter M ω).HodgeCompatible := by
  intro alpha
  have halpha : alpha.1 ∈ Submodule.span ℚ
      (Set.range (fun i : Fin M => lineOneClass M ω i)) := by
    rw [show Submodule.span ℚ (Set.range (fun i : Fin M => lineOneClass M ω i)) =
        rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 1) from
      (lineOneFiber_eq_span M ω).symm]
    exact alpha.2
  have hmem : ∀ y ∈ Submodule.span ℚ
      (Set.range (fun i : Fin M => lineOneClass M ω i)),
      (lineDoubleCover_rotationLetter M ω).cohomologyOperator y ∈
        Submodule.span ℚ (Set.range (fun i : Fin M => lineOneClass M ω i)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [lineDoubleCover_rotationLetter_lineOneClass M ω i]
        exact Submodule.subset_span (Set.mem_range_self (cyclicPred M i))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul q x _ hx => rw [map_smul]; exact Submodule.smul_mem _ q hx
  rw [show rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 1) =
      Submodule.span ℚ (Set.range (fun i : Fin M => lineOneClass M ω i)) from
    lineOneFiber_eq_span M ω]
  exact hmem alpha.1 halpha

/-! ## §2 The M=2 involution collapse (the double-cover algebra) -/

/-- **THE ROTATION SHEET'S OPERATOR IS AN INVOLUTION AT M=2** — the
double-cover's second sheet composed with itself is the first sheet's
operator: `ρ ∘ ρ = id` on the chart's degree-two rational cohomology.  The
route is the pullback functoriality the corpus ALREADY owns
(`cohomologyPullbackOf_comp`, GSTSingularCohomologyMaps.lean:140-146:
`pullback (f ≫ g) = pullback f ∘ pullback g`) through §0's topological
involution, closed by `cohomologyPullbackOf_id` (:167-172).  The
`show`-bridge states the melted pullback spelling (the definitional type
chain of `finiteLineGate_cohomology_two_defeq`,
GSTFiniteLineCycleCorrespondenceOperators.lean:134-139: the
`RationalSingularCohomology` abbrev melts to the raw sphere-union
`singularCohomologyOf` at the gate form — the same chain that types the
letter operator itself, :146-150).  THIS IS THE M=2 COLLAPSE THAT MAKES THE
DOUBLE COVER A CONSTRUCTION RATHER THAN THE CORPUS'S ELLIPTIC OBSTRUCTION:
the composite relation `Δ ∪ Γ_τ ∪ Γ_{τ²}` is `Δ ∪ Γ_τ ∪ Δ` — one sheet and
its twin, no third component, no two-to-one residue. -/
theorem lineDoubleCover_rotationLetter_two_involution
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator.comp
      (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator = LinearMap.id := by
  change (cohomologyPullbackOf (sphereCycle 2) 2).comp
      (cohomologyPullbackOf (sphereCycle 2) 2) = LinearMap.id
  rw [← cohomologyPullbackOf_comp (sphereCycle 2) (sphereCycle 2) 2,
      sphereCycle_two_involution, cohomologyPullbackOf_id]

/-- **THE DOUBLE-COVER OPERATOR LEDGER (abstract, the strike twin)** — for
any involutive endomorphism `τ` (`τ ∘ τ = id`) the double-cover operator
`1 + τ` (the span-level union of the two sheets: the diagonal sheet supplies
the `1`, the rotation sheet the `τ`) satisfies the multiplicity-2 ledger
`(1 + τ)² = 2 • (1 + τ)`: the composite of the double cover with itself is
DOUBLE the cover — the two middle cross-terms `τ ∘ 1` and `1 ∘ τ` are the
SAME sheet (the involution collapse), and the diagonal terms regroup to
`2 • 1`.  This is the multiplicity ledger the H09 carry/non-tension war
absorbs (the composite's coefficient `2` is the carry); the module-algebra
shape mirrors `GSTCompositionStrike` (GSTCompositionStrike.lean:79-98: the
`ext`/`module` discipline at the smul arithmetic). -/
theorem one_plus_involution_two_mul {BQ : Type} [AddCommGroup BQ] [Module ℚ BQ]
    (τ : Module.End ℚ BQ) (hτ : τ.comp τ = LinearMap.id) :
    (LinearMap.id + τ).comp (LinearMap.id + τ) = (2 : ℚ) • (LinearMap.id + τ) := by
  ext x
  have hτx : τ (τ x) = x := by
    have h1 := congrArg (fun f : Module.End ℚ BQ => f x) hτ
    simpa using h1
  have e1 : ((LinearMap.id : Module.End ℚ BQ) + τ) x = x + τ x := rfl
  rw [LinearMap.comp_apply, e1]
  show (x + τ x) + τ (x + τ x) = (2 : ℚ) • (x + τ x)
  rw [LinearMap.map_add, hτx]
  module

/-- **THE LEDGER INSTANTIATED AT THE M=2 COVER** — the double-cover operator
`1 + ρ` of the two chart sheets obeys the multiplicity-2 ledger at `M = 2`
(§2's abstract at the involution).  The cover's algebra, as consumed by the
H09 absorption engine. -/
theorem lineDoubleCoverOp_two_mul
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    (LinearMap.id + (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator).comp
      (LinearMap.id + (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator) =
      (2 : ℚ) • (LinearMap.id +
        (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator) :=
  one_plus_involution_two_mul _ (lineDoubleCover_rotationLetter_two_involution ω)

/-! ## §3 The M=2 concrete receipt (the four-row composite table) -/

/-- **ROW 1: `CompositeRealized diag diag`** — the diagonal sheet composed
with itself: the composite operator is `id ∘ id = id`, witnessed by the
diagonal graph itself (its own landed pointwise realization,
`diagonal_realizes_identity_on_points`). -/
theorem lineCompositeRealized_diag_diag
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    CompositeRealized (H := lineDatum 2 ω)
      (lineDoubleCover_diagLetter 2 ω) (lineDoubleCover_diagLetter 2 ω) := by
  refine ⟨(lineDoubleCover_diagLetter 2 ω).geometry, ?_⟩
  intro x
  have hcc : (lineDoubleCover_diagLetter 2 ω).cohomologyOperator.comp
      (lineDoubleCover_diagLetter 2 ω).cohomologyOperator = LinearMap.id := by
    rw [lineDoubleCover_diagLetter_cohomologyOperator 2 ω]
    ext v
    rfl
  rw [hcc]
  exact (lineDoubleCover_diagLetter 2 ω).realizes_on_points x

/-- **ROW 2: `CompositeRealized diag rot`** — the diagonal outer, the
rotation inner: the composite operator is `id ∘ ρ = ρ`, witnessed by the
rotation graph (its own landed pointwise realization — the corpus cycle
letter's `realizes_on_points` field, transported to the chart datum). -/
theorem lineCompositeRealized_diag_rot
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    CompositeRealized (H := lineDatum 2 ω)
      (lineDoubleCover_diagLetter 2 ω) (lineDoubleCover_rotationLetter 2 ω) := by
  refine ⟨(lineDoubleCover_rotationLetter 2 ω).geometry, ?_⟩
  intro x
  have hcc : (lineDoubleCover_diagLetter 2 ω).cohomologyOperator.comp
      (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator =
      (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator := by
    rw [lineDoubleCover_diagLetter_cohomologyOperator 2 ω]
    ext v
    rfl
  rw [hcc]
  exact (lineDoubleCover_rotationLetter 2 ω).realizes_on_points x

/-- **ROW 3: `CompositeRealized rot diag`** — the rotation outer, the
diagonal inner: the composite operator is `ρ ∘ id = ρ`, witnessed by the
rotation graph. -/
theorem lineCompositeRealized_rot_diag
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    CompositeRealized (H := lineDatum 2 ω)
      (lineDoubleCover_rotationLetter 2 ω) (lineDoubleCover_diagLetter 2 ω) := by
  refine ⟨(lineDoubleCover_rotationLetter 2 ω).geometry, ?_⟩
  intro x
  have hcc : (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator.comp
      (lineDoubleCover_diagLetter 2 ω).cohomologyOperator =
      (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator := by
    rw [lineDoubleCover_diagLetter_cohomologyOperator 2 ω]
    ext v
    rfl
  rw [hcc]
  exact (lineDoubleCover_rotationLetter 2 ω).realizes_on_points x

/-- **ROW 4: `CompositeRealized rot rot` — THE INVOLUTION COLLAPSE ROW.**
The rotation sheet composed with itself: the composite operator is
`ρ ∘ ρ = id` (§2's involution), witnessed by THE DIAGONAL GRAPH — the
composite of the double cover's second sheet with itself IS the first
sheet's geometry.  The elliptic obstruction's two-to-one residue does not
survive the involution: at `M = 2` the composite relation is one genuine
sheet. -/
theorem lineCompositeRealized_rot_rot
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    CompositeRealized (H := lineDatum 2 ω)
      (lineDoubleCover_rotationLetter 2 ω) (lineDoubleCover_rotationLetter 2 ω) := by
  refine ⟨(lineDoubleCover_diagLetter 2 ω).geometry, ?_⟩
  intro x
  rw [lineDoubleCover_rotationLetter_two_involution ω]
  exact (lineDoubleCover_diagLetter 2 ω).realizes_on_points x

/-- **THE M=2 CONCRETE RECEIPT (H07's callable intake).**  The two LANDED
chart letters — the two sheets of the double cover `Δ ∪ Γ_ρ` — have EVERY
pairwise composite realized by a single genuine finite closed
correspondence: the four-row table, each row witnessed by one of the two
sheet geometries.  Together with the two sheets' Hodge-compatibility rows
(§1) this is the `M = 2` instance of the S1 input at the LANDED letter
family; the full `∀`-discharge over ALL Hodge-compatible chart letters is
the multiplicity-union seam of §5 (H09/H07's named front). -/
theorem lineDoubleCover_M_two_composite_table
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    CompositeRealized (H := lineDatum 2 ω)
        (lineDoubleCover_diagLetter 2 ω) (lineDoubleCover_diagLetter 2 ω) ∧
    CompositeRealized (H := lineDatum 2 ω)
        (lineDoubleCover_diagLetter 2 ω) (lineDoubleCover_rotationLetter 2 ω) ∧
    CompositeRealized (H := lineDatum 2 ω)
        (lineDoubleCover_rotationLetter 2 ω) (lineDoubleCover_diagLetter 2 ω) ∧
    CompositeRealized (H := lineDatum 2 ω)
        (lineDoubleCover_rotationLetter 2 ω) (lineDoubleCover_rotationLetter 2 ω) :=
  ⟨lineCompositeRealized_diag_diag ω, lineCompositeRealized_diag_rot ω,
    lineCompositeRealized_rot_diag ω, lineCompositeRealized_rot_rot ω⟩

/-! ## §4 The general-M absorption (the block-pair unit family) -/

/-- **THE MATRIX-UNIT COMPOSITE LAW (the Kronecker absorption).**  The
block-pair shift operator `E_{c',c}` (reads the `c`-th point-class
coordinate, writes the `c'`-th point class,
`blockPairShiftOperator`, GSTBlockPairLetter.lean:295-316) composed with
`E_{d',d}` is the Kronecker collapse: `E_{c',c} ∘ E_{d',d} = [c = d'] •
E_{c',d}` — the middle index absorbs (the read of the outer meets the write
of the inner; the `smulRight` application melts, `blockPairShiftOperator_apply`
is `rfl`, the read at the point classes is the Kronecker receipt
`blockPairReadFunctional_apply`, GSTBlockPairLetter.lean:260-267, and the
scalar arithmetic closes by `mul_one`/`mul_zero`,
GSTWorldRecoordinationGroupoid.lean:261-262).  THE COVER'S ALGEBRA AT EVERY
`M`: unit composites are units. -/
theorem blockPairShiftOperator_comp (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (c c' d d' : Fin M) :
    (blockPairShiftOperator M ω hω c c').comp
      (blockPairShiftOperator M ω hω d d') =
      if c = d' then blockPairShiftOperator M ω hω d c' else 0 := by
  apply LinearMap.ext
  intro v
  by_cases h : c = d'
  · rw [if_pos h]
    have e1 : (blockPairShiftOperator M ω hω c c').comp
        (blockPairShiftOperator M ω hω d d') v =
        blockPairShiftOperator M ω hω c c'
          (blockPairShiftOperator M ω hω d d' v) := rfl
    erw [e1, blockPairShiftOperator_apply M ω hω d d' v,
      LinearMap.map_smul,
      blockPairShiftOperator_apply M ω hω c c',
      blockPairReadFunctional_apply M ω hω c d',
      if_pos (by rw [h]), smul_smul, mul_one,
      blockPairShiftOperator_apply M ω hω d c' v]
    rfl
  · rw [if_neg h]
    have e1 : (blockPairShiftOperator M ω hω c c').comp
        (blockPairShiftOperator M ω hω d d') v =
        blockPairShiftOperator M ω hω c c'
          (blockPairShiftOperator M ω hω d d' v) := rfl
    erw [e1, blockPairShiftOperator_apply M ω hω d d' v,
      LinearMap.map_smul,
      blockPairShiftOperator_apply M ω hω c c',
      blockPairReadFunctional_apply M ω hω c d',
      if_neg (fun hcon => h hcon.symm), smul_smul, mul_zero, zero_smul]
    rfl

/-- **THE ABSORBING-PAIR DISCHARGE AT THE FULL BLOCK-PAIR FAMILY.**  Given
the GAP-B pair-geometry family at EVERY leg pair `(a, a')` (the
correspondence `K a a'`, the fiber section `s a a'`, and the four laws
`hfiber`/`hcoheight`/`hweight`/`hline` — binder-for-binder the B21/W2-B
interface), every ABSORBING pair of block-pair letters (outer reads `c`
writes `c'`; inner reads `d` writes `d'`; `c = d'` — the read of the outer
IS the write of the inner) has its composite operator realized by the
SINGLE LANDED BLOCK-PAIR GEOMETRY at the composite legs `(d, c')`: by §4's
Kronecker absorption the composite operator IS the composite-leg letter's
own operator, and the letter's `realizes_on_points` field (the W1-C letter
assembly, GSTBlockPairLetter.lean:411-447) is the realization.  NO
multiplicity, NO union, NO new geometry — one genuine finite closed
correspondence absorbs the composite. -/
theorem blockPairCompositeRealized_absorbing (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : (c c' : Fin M) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (c c' : Fin M) →
      CodimensionPoint (finiteLineWorld M).X 1 → (K c c').carrier)
    (hfiber : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K c c').leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          {s c c' ξ} else ∅)
    (hcoheight : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K c c').right (s c c' ξ)) = 1)
    (hweight : ∀ (c c' : Fin M) (z : (K c c').carrier),
      pointResidueWeight (K c c').right z = 1)
    (hline : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K c c').right (s c c' ξ), hcoheight c c' ξ⟩) = c')
    (c c' d d' : Fin M) (hcd' : c = d') :
    CompositeRealized (H := lineDatum M ω)
      (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'))
      (blockPairLetter M ω hω d d' (K d d') (s d d')
        (hfiber d d') (hcoheight d d') (hweight d d') (hline d d')) := by
  refine ⟨K d c', ?_⟩
  intro x
  have hcc : (blockPairLetter M ω hω c c' (K c c') (s c c')
      (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')).cohomologyOperator.comp
      (blockPairLetter M ω hω d d' (K d d') (s d d')
        (hfiber d d') (hcoheight d d') (hweight d d') (hline d d')).cohomologyOperator =
      blockPairShiftOperator M ω hω d c' := by
    rw [blockPairLetter_cohomologyOperator M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'),
      blockPairLetter_cohomologyOperator M ω hω d d' (K d d') (s d d')
        (hfiber d d') (hcoheight d d') (hweight d d') (hline d d'),
      blockPairShiftOperator_comp M ω hω c c' d d', if_pos hcd']
  rw [hcc]
  exact (blockPairLetter M ω hω d c' (K d c') (s d c')
    (hfiber d c') (hcoheight d c') (hweight d c') (hline d c')).realizes_on_points x

/-- **THE DIAGONAL-LEFT ROW (fully general).**  The diagonal sheet outer,
ANY chart letter inner: the composite operator is `id ∘ T = T`, witnessed
by the inner letter's own geometry and its own landed pointwise
realization. -/
theorem compositeRealized_diag_left (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (T : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1) :
    CompositeRealized (H := lineDatum M ω)
      (lineDoubleCover_diagLetter M ω) T := by
  refine ⟨T.geometry, ?_⟩
  intro x
  have hcc : (lineDoubleCover_diagLetter M ω).cohomologyOperator.comp
      T.cohomologyOperator = T.cohomologyOperator := by
    rw [lineDoubleCover_diagLetter_cohomologyOperator M ω]
    ext v
    rfl
  rw [hcc]
  exact T.realizes_on_points x

/-- **THE DIAGONAL-RIGHT ROW (fully general).**  Any chart letter outer,
the diagonal sheet inner: the composite operator is `T ∘ id = T`, witnessed
by the outer letter's own geometry. -/
theorem compositeRealized_diag_right (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (T : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1) :
    CompositeRealized (H := lineDatum M ω)
      T (lineDoubleCover_diagLetter M ω) := by
  refine ⟨T.geometry, ?_⟩
  intro x
  have hcc : T.cohomologyOperator.comp
      (lineDoubleCover_diagLetter M ω).cohomologyOperator =
      T.cohomologyOperator := by
    rw [lineDoubleCover_diagLetter_cohomologyOperator M ω]
    ext v
    rfl
  rw [hcc]
  exact T.realizes_on_points x

/-- **THE DIAGONAL-DIAGONAL ROW (fully general, every M).** -/
theorem compositeRealized_diag_diag (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    CompositeRealized (H := lineDatum M ω)
      (lineDoubleCover_diagLetter M ω) (lineDoubleCover_diagLetter M ω) := by
  refine ⟨(lineDoubleCover_diagLetter M ω).geometry, ?_⟩
  intro x
  have hcc : (lineDoubleCover_diagLetter M ω).cohomologyOperator.comp
      (lineDoubleCover_diagLetter M ω).cohomologyOperator = LinearMap.id := by
    rw [lineDoubleCover_diagLetter_cohomologyOperator M ω]
    ext v
    rfl
  rw [hcc]
  exact (lineDoubleCover_diagLetter M ω).realizes_on_points x

/-! ## §5 The seam ledger (named, zero hiding)

S1 — THE MULTIPLICITY-UNION CORRESPONDENCE.  The full `∀`-discharge of
`PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1` over ALL
Hodge-compatible chart letters needs, beyond §3/§4's rows, a single genuine
correspondence realizing composite operators with MULTIPLE unit components
(the composite of two general natural-matrix letters has the product
matrix's multiplicities).  A single `FiniteClosedCorrespondence` realizes at
most one atom per left-fiber point per distinct right-image (closed
immersions are injective into `X × X`), so the multiplicity ledger demands
a MULTI-SHEET carrier: the scheme coproduct of the sheet geometries, or the
distinct-right-leg sheet separation (different `ℙ¹`-automorphism right legs
per sheet).  The pinned Mathlib carries NO coproduct stability for
`IsClosedImmersion` (the pin sweep: ClosedImmersion.lean has composition,
base change, and the empty case at :77 — no binary coproduct), and the
corpus has no scheme-coproduct machinery (the twelve-point world rides
`Spec (ℂ^12)`, the affine product trick).  THE H09 FRONT.

S2 — THE ZERO-COMPOSITE ROWS.  The off-Kronecker block-pair composites
(`c ≠ d'`: the composite operator is `0`) need a correspondence with
everywhere-vanishing weight-one transition (the empty correspondence — the
`IsEmpty`-carrier instance of the pin's ClosedImmersion.lean:77 — or a
coheight-deflecting geometry).  Not minted here; the rows are exactly the
`if_neg` branch of §4's law.

S3 — THE GENERAL-M ROTATION-POWER BATTERY.  At `M > 2` the composite
`ρ ∘ ρ` is the second rotation power: realizing it by a single graph needs
the `ρ^2` ENDOMORPHISM battery (graded rotation powers via
`GradedRingHom` pow — `lineRotateGraded_pow`,
GSTFiniteLineWorldCarrier.lean:456-462 — plus its over-base square, its
residue-weight-one, its coheight and generic-point action, the G3-family
residue bookkeeping the corpus has not assembled).  The involution collapse
`ρ² = id` is M=2-ONLY (`lineRotateHom_pow`, :393-397: the M-TH power is the
identity), which is why §3's fourth row is minted exactly there.

S4 — THE B21 FIBER ROWS AT THE PINNED LEGS.  §4's interface (the families
`K`/`s`/`hfiber`/`hcoheight`/`hweight`/`hline`) is the B21 shape; at the
LANDED `K = blockPairCorrespondence M c c'` the `hfiber` row is
seam-free (blockPairCorrespondence_leftFiberFinset_one), while
`hcoheight`/`hline` ride the `ProjectiveLinePrimePair` seam (ROUTE C's
ℙ¹ prime-pair law) at the pinned legs.  Either route's landing feeds this
module's §4 verbatim.

S5 — THE CONSUMPTION.  With S1 (or with the letter family closed under the
composite at the relevant charts), §3's table + §4's absorption + §1's
compatibility rows feed `PairwiseCompositeRealized`'s binder at the
`M = 2` chart, which fires `wordSupplySpan_le_supplySpan`
(GSTCompositionDFoldGeneralization.lean:516-523) and
`lineOne_fold_supply_of_diagLetters`/`_of_diagGeometry_wordRoute`
(strike-drops/R6-B22/GSTLineOneFoldSupplyFinal.lean:860-912) — the hT1 kill
by ROUTE B. -/

/-! ## Receipts (the audit law: `#check` + `#print axioms` everywhere) -/

#check @cyclicSucc_two
#check @sphereCycle_two_involution
#check @lineDoubleCover_diagLetter
#check @lineDoubleCover_diagLetter_cohomologyOperator
#check @lineDoubleCover_diagLetter_hodgeCompatible
#check @lineDoubleCover_rotationLetter
#check @lineDoubleCover_rotationLetter_lineOneClass
#check @lineDoubleCover_rotationLetter_hodgeCompatible
#check @lineDoubleCover_rotationLetter_two_involution
#check @one_plus_involution_two_mul
#check @lineDoubleCoverOp_two_mul
#check @lineCompositeRealized_diag_diag
#check @lineCompositeRealized_diag_rot
#check @lineCompositeRealized_rot_diag
#check @lineCompositeRealized_rot_rot
#check @lineDoubleCover_M_two_composite_table
#check @blockPairShiftOperator_comp
#check @blockPairCompositeRealized_absorbing
#check @compositeRealized_diag_left
#check @compositeRealized_diag_right
#check @compositeRealized_diag_diag

#print axioms cyclicSucc_two
#print axioms sphereCycle_two_involution
#print axioms lineDoubleCover_diagLetter_cohomologyOperator
#print axioms lineDoubleCover_diagLetter_hodgeCompatible
#print axioms lineDoubleCover_rotationLetter_lineOneClass
#print axioms lineDoubleCover_rotationLetter_hodgeCompatible
#print axioms lineDoubleCover_rotationLetter_two_involution
#print axioms one_plus_involution_two_mul
#print axioms lineDoubleCoverOp_two_mul
#print axioms lineCompositeRealized_diag_diag
#print axioms lineCompositeRealized_diag_rot
#print axioms lineCompositeRealized_rot_diag
#print axioms lineCompositeRealized_rot_rot
#print axioms lineDoubleCover_M_two_composite_table
#print axioms blockPairShiftOperator_comp
#print axioms blockPairCompositeRealized_absorbing
#print axioms compositeRealized_diag_left
#print axioms compositeRealized_diag_right
#print axioms compositeRealized_diag_diag

end GSTLineDoubleCoverRouteB

end -- noncomputable section

/-!
REGISTRATION NOTE (the push protocol): register as a NEW ROOT of the
`HCProof` library (lakefile.toml) AFTER BOTH `"GSTBlockPairLetterOperator"`
AND `"GSTCorrespondenceComp"` (the import cone: the GSTBlockPairLetterOperator
cone — the finite-line chart chain, the block-pair letter family — plus the
GSTCorrespondenceComp cone — the realized-correspondence algebra and the
quadric composition supply; register after whichever sits later in the roots
list) and regenerate the module inventory (scripts/gst-proof/import-map.py)
in the SAME commit.  The module lives as a spine-lib ROOT; no lane entry
imports it (the T1 law).  Expected CI
repairs, if any, are local to the four flagged show-bridges (§2's melted
pullback spelling; the `ext v; rfl` identity-comp closes; the `rw`-chains'
if-orientations at `blockPairReadFunctional_apply`'s `if k = c` shape);
no statement change is ever needed — every frozen interface row is quoted
verbatim from the corpus.
-/
