/-
Copyright 2026. The HC-PROOF campaign. All rights reserved.

# R6-B15 — THE CONCRETE NAVIGATION INSTANTIATION (Task 4 seam, B15)

**Strike R6-B15 of the GST Hodge campaign (wave-26, single-round swarm).**
The W5-I pairing-level composition law
(`GSTCompositionDFoldGeneralization.lean`, landed 8bd54c9) CLOSED its
honesty ledger with one named deferral (its §6, verbatim): *"the concrete
`CrossWorldEdge`/`Route` instantiation of the pairing words — a
`chartSpace : IndexedSpace D` from a Program. No concrete
`IndexedSpace`/`CrossWorldEdge` exists anywhere in the corpus."*  This
module KILLS that deferral: the owner's navigation interface
(`IndexedSpace` / `CrossWorldEdge` / `Route` / `CardinalLanding`,
GSTCardinalIndexedNativeHodge.lean:23, GSTCardinalConnectedNavigation.lean:39/:51,
GSTPersistentDFold.lean:109) is INSTANTIATED at the concrete model worlds —
the finite-line block chart `(finiteLineWorld M, lineDatum M ω, 1)` — with
the block pair correspondence's TWO LEGS as the channels:

* **§2 `chartSpace`** — the first concrete `IndexedSpace` of the corpus:
  index `Fin M` (the M line-blocks of the chart), point fibers the chart's
  coheight-one points, native fibers its codimension-one cycles, Hodge
  fibers its honest degree-two rational singular cohomology, cycle-class
  the honest weight-one atom-formula map `honestCycleClassOne`, and the
  per-fiber FOLD the DIAGONAL pair channel (the line projector letter
  `E_{a,a}` of the block-pair design's §4.3 diagonal variant) — the
  owner's `fold_natural` law discharged by the letter's own
  cycle-class square.

* **§3 `pairEdge`** — the block pair correspondence's two legs as ONE
  cross-world channel: the incidence is the two-leg point relation
  (`(x, y)` when a carrier point reads `x` through the LEFT leg and
  writes `y` through the RIGHT leg), the native transport is the
  genuine correspondence native operator `K.nativeOperator 1`, the Hodge
  transport is the block-pair matrix unit `blockPairShiftOperator`
  (the point-class gate `E_{c',c}`), and `class_natural` is the letter's
  own pointwise-realized square — upgraded to ALL cycles by the corpus's
  point-kernel engine.  The **two-legs receipt** (`pairIncidence_iff`):
  the channel fires exactly on line `c` (the LEFT leg is the gate) and
  aims at the right-leg image point (the RIGHT leg is the aim) — the
  S1-B2 fiber rows read as a navigation channel law.

* **§4 `pairScheduleRoute`** — the route structure through the owner's
  gate laws: the D-fold schedule shape (`sched : ℕ → Fin M`) threaded
  through the pair edges, and the **chained gate law**
  (`pairScheduleRoute_hodge_gate`): along ANY route of `n + 1` channels
  the only gate that can close is the source-line Kronecker read — the
  transported class is `[k = sched 0] • pointClass (sched (n+1))` — every
  interior gate is open because each edge reads exactly what the
  previous edge wrote.  The owner's `Route.canonical_square` lands at
  the chart verbatim (`pairScheduleRoute_square`, all depths, native
  side AND Betti side in one square).

* **§5 `pairLandingOne`** — the owner's `CardinalLanding` (the
  heterogeneous emergent chart navigation, GSTPersistentDFold.lean:109)
  at the chart: the point-atom seeds of the whole coheight-one stratum
  landed through the one-edge pair route; the native source rows ARE the
  GAP-D point images (`nativeOperator_point`), the class source rows
  ARE the gated point-class writes, and `source_square` is the owner's
  own theorem at the concrete chart.

* **§6 THE INSTANCE ROWS THE PAIRING-LEVEL LAWS NEED** — the concrete
  consumption of W5-I at the chart: the letter row family
  (`pairLetterRow`), the exact `CycleClassOperatorPair` rows
  (`pairRow`, the `operatorPair` of the letters), the right-leg atom
  source rows (`pairSourceRow`, with the class receipt
  `pairSourceRow_class`: every source row's class IS the write-line
  point class), the packaged D-fold program
  (`blockChartPairProgram := pairProgram …`), and the four W5-I laws
  instantiated row-by-row (`blockChart_response_mem`,
  `blockChart_responseClass_mem`,
  `blockChart_responseClass_terminal_mem`, `blockChart_pairWord_natural`)
  — plus the SUPPLY row (`pairRow_supply`: every letter's Hodge operator
  is in the terminal weapon's `SupplySpan`) and the S1 seam row at the
  chart (`blockChart_seam_row`: `WordSupplySpan ≤ SupplySpan` under the
  named `PairwiseCompositeRealized` input — carried OPENLY, never
  assumed).

* **§7 THE LANDED INSTANCE ROWS** — the feeding at the LANDED
  `blockPairCorrespondence M c c'` (GSTBlockPairCorrespondence.lean:164):
  the GAP-C weight row is DISCHARGED unconditionally
  (`blockPairCorrespondence_pointResidueWeight_one`), and the three
  S1-B2 rows (fiber section, coheight, line landing) are the named
  open seam — exactly the B21 front.  Feed them and the whole
  instantiation (§2–§6) exists at the landed correspondence.

## THE CUT DISCIPLINE (the sibling interface, verbatim)

This module NEVER builds the pair's geometry and NEVER assumes the
successor-fold supply: the channel rows (`BlockChartChannelRows`, §1)
are the family form of the S1-B2 interface — the pair correspondence
family `K`, the fiber section family, and the four geometry laws
(`hfiber` the GAP-A image law at the left leg, `hcoheight`/`hline` the
right-leg landing laws, `hweight` the GAP-C residue-weight law) — the
EXACT hypotheses `GSTBlockPairNativeImage.lean` and
`GSTBlockPairLetter.lean` consume, packaged once for the whole
`Fin M × Fin M` edge family.  The successor-fold channel (`hT1`,
`lineOne_fold_supply`) is NOT constructed, NOT assumed, NOT weakened —
the diagonal pair channel is the per-fiber fold, and the successor
letters enter only as the off-diagonal rows of the same family.

## Honesty ledger

* No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
* The geometry is hypothesis-carried exactly as in the landed siblings
  (the S1-B2 rows); §7 discharges `hweight` at the landed
  correspondence and carries `s`/`hfiber`/`hcoheight`/`hline` as the
  named seam.
* `PairwiseCompositeRealized` is NEVER assumed; the seam row is stated
  conditional on it (B16's front).
* Every external name is corpus-attested; the singletons are fresh
  elaborations of the `{…}` Finset literal (the f10a30f `Finset.singleton`
  casualties are Front A's same-wave repairs; see the drop NOTES).
-/
import Mathlib
import GSTCardinalConnectedNavigation
import GSTPersistentDFold
import GSTCompositionDFoldGeneralization
import GSTBlockPairLetter
import GSTBlockPairCorrespondence

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTNativeCodimensionCyclePresentation
open GSTSphereUnionComponents
open GSTFiniteLineWorldCarrier
open GSTFiniteLineOverBase
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointAlgebra
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTPositiveDimensionalLiveCoreKit
open GSTBlockPairNativeImage
open GSTBlockPairLetter
open GSTBlockPairCorrespondence
open GSTCardinalIndexedNativeHodge
open GSTCardinalConnectedNavigation
open GSTPersistentDFold
open GSTCompositionDFoldGeneralization
open GSTCorrespondenceComp
open GSTQuadricSupplyDischarge

open GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence
namespace GSTNavigationInstanceConcrete

/-! ## §0 The instance-structure bridges (the wave-57 discipline, verbatim
from `GSTBlockPairLetter.lean:121-130` / `GSTFiniteLineChartBasis.lean:120-129`) -/

/-- The Module-structure bridge: the analytification's degree-n rational
singular cohomology's Module structure, provided locally at high priority
through the raw-space family (the two families are definitionally identical,
`GSTSingularCohomologyMaps.singularCohomologyOf_eq`, :79-81). -/
local instance (priority := high) instNavConcreteModule
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

/-- The AddCommGroup-structure bridge, same discipline. -/
local instance (priority := high) instNavConcreteAddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

/-! ## §1 The block-chart channel rows (the S1-B2 interface, family form) -/

/-- **THE BLOCK-CHART CHANNEL ROWS** — the family form of the S1-B2
interface: the pair correspondence family of the chart (the two block
embeddings per pair of lines, GAP-B), the fiber-section family, and the
four geometry laws the landed siblings consume — `hfiber` (GAP-A's image
law at the left leg: the left fiber over a coheight-one point is the
singleton of the section exactly when the point lies on the read line),
`hcoheight` (the right image stays in the coheight-one stratum),
`hweight` (GAP-C's closed-immersion residue weight one at the right
leg), `hline` (the right image lands ON the write line).  These are the
EXACT hypotheses of `blockPairLetter` (GSTBlockPairLetter.lean:370-384),
packaged for the whole edge family. -/
structure BlockChartChannelRows (M : ℕ) [NeZero M] where
  pairK : Fin M → Fin M → FiniteClosedCorrespondence (finiteLineWorld M)
  pairS : (c c' : Fin M) → CodimensionPoint (finiteLineWorld M).X 1 → (pairK c c').carrier
  hfiber : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
    (pairK c c').leftFiberFinset ξ.1 =
      if lineIndexOfGeneric M (lineComponentOf M ξ) = c then {pairS c c' ξ} else ∅
  hcoheight : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
    Order.coheight ((pairK c c').right (pairS c c' ξ)) = 1
  hweight : ∀ (c c' : Fin M) (z : (pairK c c').carrier),
    pointResidueWeight (pairK c c').right z = 1
  hline : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
    lineIndexOfGeneric M (lineComponentOf M ⟨(pairK c c').right (pairS c c' ξ), hcoheight c c' ξ⟩) = c'

/-! ## §2 The chart space (the first concrete `IndexedSpace` of the corpus) -/

/-- **THE PAIR-EDGE CLASS SQUARE** — the letter's own pointwise-realized
cycle-class square, upgraded to ALL native cycles by the corpus's
point-kernel engine (`RealizedFiniteClosedCorrespondence.cycleClass_natural`,
GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:109): the
honest weight-one class of the correspondence's native channel equals the
block-pair matrix unit read on the class.  This single lemma is the
`class_natural` field of the pair edge, the `fold_natural` field of the
chart space, and the concrete shadow of `Route.canonical_square`. -/
theorem pairEdge_class_natural (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M)
    (z : codimensionCycles (finiteLineWorld M).X 1) :
    honestCycleClassOne M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω
      ((rows.pairK c c').nativeOperator 1 z) =
      blockPairShiftOperator M ω hω c c'
        (honestCycleClassOne M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω z) :=
  (blockPairLetter M ω hω c c' (rows.pairK c c') (rows.pairS c c')
    (rows.hfiber c c') (rows.hcoheight c c') (rows.hweight c c')
    (rows.hline c c')).cycleClass_natural z

/-- **THE CHART SPACE** — the finite-line block chart as the owner's
cardinal-indexed world system: index `Fin M` (the M line-blocks), point
fibers the chart's coheight-one points, native fibers its
codimension-one cycles, Hodge fibers its honest degree-two rational
singular cohomology, cycle-class the honest weight-one atom-formula map
(`honestCycleClassOne`, which IS the datum's `(lineDatum M ω).cycleClass 1`
by the wave-17 reducible-datum law, GSTFiniteLineChartBasis.lean:163), and
the per-fiber fold the DIAGONAL pair channel — the line projector letter
`E_{a,a}` of the block-pair design's diagonal variant
(GSTFiniteLineShiftSupply.lean §4.3): `nativeFold a` the correspondence
native operator of `(a, a)`-pair, `hodgeFold a` the matrix unit
`blockPairShiftOperator … a a`, and the owner's `fold_natural` law the
diagonal letter's own square (§0).  THE WAVE-17 DISCIPLINE: the space is
`@[reducible]` so every projection iota-reduces at every transparency and
the generic carrier-instance bridges fire on its spelling. -/
@[reducible] noncomputable def chartSpace (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) :
    IndexedSpace (Fin M) where
  Point _ := CodimensionPoint (finiteLineWorld M).X 1
  topology _ := inferInstance
  Native _ := codimensionCycles (finiteLineWorld M).X 1
  Hodge _ := RationalSingularCohomology (lineDatum M ω).analytification 2
  cycleClass _ := honestCycleClassOne M (finiteLineWorld M)
    (finiteLineAnalytificationUnconditional M)
    (finiteLineAnalytificationUnconditional_space M) ω
  nativeFold a := (rows.pairK a a).nativeOperator 1
  hodgeFold a := blockPairShiftOperator M ω hω a a
  fold_natural a z := pairEdge_class_natural M ω hω rows a a z

/-- The chart space's point fibers are the chart's coheight-one points. -/
theorem chartSpace_Point (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (a : Fin M) :
    (chartSpace M ω hω rows).Point a = CodimensionPoint (finiteLineWorld M).X 1 := rfl

/-- The chart space's native fibers are the chart's codimension-one cycles. -/
theorem chartSpace_Native (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (a : Fin M) :
    (chartSpace M ω hω rows).Native a = codimensionCycles (finiteLineWorld M).X 1 := rfl

/-- The chart space's Hodge fibers are the chart's honest degree-two
rational singular cohomology. -/
theorem chartSpace_Hodge (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (a : Fin M) :
    (chartSpace M ω hω rows).Hodge a =
      RationalSingularCohomology (lineDatum M ω).analytification 2 := rfl

/-- The chart space's cycle-class field is the honest weight-one
atom-formula map — which is the datum's own cycle-class map by the
reducible-datum law (`(lineDatum M ω).cycleClass 1` by `rfl`). -/
theorem chartSpace_cycleClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (a : Fin M) :
    (chartSpace M ω hω rows).cycleClass a =
      (lineDatum M ω).cycleClass 1 := rfl

/-! ## §3 The pair edge (the two legs as one channel) -/

/-- **THE TWO-LEG CHANNEL RELATION** — the pair correspondence's point
incidence: `(x, y)` when some carrier point reads `x` through the LEFT
leg (`K.left`) and writes `y` through the RIGHT leg (`K.right`).  This is
the pair map's image relation, read at the coheight-one stratum. -/
def pairIncidence (M : ℕ) [NeZero M] (rows : BlockChartChannelRows M) (c c' : Fin M) :
    Set (CodimensionPoint (finiteLineWorld M).X 1 ×
      CodimensionPoint (finiteLineWorld M).X 1) :=
  {p | ∃ t : (rows.pairK c c').carrier,
    (rows.pairK c c').left t = (p.1).1 ∧ (rows.pairK c c').right t = (p.2).1}

/-- **THE PAIR EDGE** — the block pair correspondence's two legs as ONE
cross-world channel of the chart space: the incidence is the two-leg
point relation, the native transport is the genuine correspondence
native operator (`K.nativeOperator 1`,
GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:113 — the
free point-transition extension conjugated through the compact
cycle/presentation equivalence), the Hodge transport is the block-pair
matrix unit (`blockPairShiftOperator … c c'`, the point-class gate
`E_{c',c}`), and the square is the letter's own (§0).  A genuine finite
closed correspondence with a PROVED Chow-style square — exactly what
the navigation module's header demands of an edge
(GSTCardinalConnectedNavigation.lean:14-19: "To conclude a geometric
claim one MUST instantiate each edge with an actual algebraic
correspondence … and prove the required … compatibility.  A relation on
topological points alone is NOT such a correspondence"). -/
def pairEdge (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M) :
    CrossWorldEdge (chartSpace M ω hω rows) c c' where
  incidence := pairIncidence M rows c c'
  nativeMap := (rows.pairK c c').nativeOperator 1
  hodgeMap := blockPairShiftOperator M ω hω c c'
  class_natural z := pairEdge_class_natural M ω hω rows c c' z

/-- The pair edge's incidence is the two-leg relation (field receipt). -/
theorem pairEdge_incidence (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M) :
    (pairEdge M ω hω rows c c').incidence = pairIncidence M rows c c' := rfl

/-- The pair edge's native transport is the correspondence native
operator (field receipt). -/
theorem pairEdge_native (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M) :
    (pairEdge M ω hω rows c c').nativeMap =
      (rows.pairK c c').nativeOperator 1 := rfl

/-- The pair edge's Hodge transport is the block-pair matrix unit (field
receipt). -/
theorem pairEdge_hodge (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M) :
    (pairEdge M ω hω rows c c').hodgeMap =
      blockPairShiftOperator M ω hω c c' := rfl

/-- **THE TWO-LEGS RECEIPT** — the channel law of the pair edge: the
incidence fires exactly on the read line (the LEFT leg is the gate:
only points of line `c` have a nonempty fiber, by the GAP-A image law
`hfiber`) and aims at the right-leg image of the section point (the
RIGHT leg is the aim: the target is `K.right (pairS c c' x)`).  The
S1-B2 fiber rows, read as a navigation channel law. -/
theorem pairIncidence_iff (M : ℕ) [NeZero M] (rows : BlockChartChannelRows M)
    (c c' : Fin M) (x y : CodimensionPoint (finiteLineWorld M).X 1) :
    (x, y) ∈ pairIncidence M rows c c' ↔
      lineIndexOfGeneric M (lineComponentOf M x) = c ∧
        y.1 = (rows.pairK c c').right (rows.pairS c c' x) := by
  show (∃ t : (rows.pairK c c').carrier,
      (rows.pairK c c').left t = (x, y).1.1 ∧
        (rows.pairK c c').right t = (x, y).2.1) ↔ _
  constructor
  · rintro ⟨t, htl, htr⟩
    have hmem : t ∈ (rows.pairK c c').leftFiberFinset x.1 :=
      (mem_leftFiberFinset (rows.pairK c c') x.1 t).mpr htl
    by_cases hx : lineIndexOfGeneric M (lineComponentOf M x) = c
    · rw [rows.hfiber c c' x, if_pos hx] at hmem
      have ht : t = rows.pairS c c' x := Finset.mem_singleton.mp hmem
      subst ht
      exact ⟨hx, htr.symm⟩
    · rw [rows.hfiber c c' x, if_neg hx] at hmem
      exact absurd hmem (Finset.notMem_empty t)
  · rintro ⟨hx, hy⟩
    have hmem : rows.pairS c c' x ∈ (rows.pairK c c').leftFiberFinset x.1 := by
      rw [rows.hfiber c c' x, if_pos hx]
      exact Finset.mem_singleton.mpr rfl
    exact ⟨rows.pairS c c' x,
      (mem_leftFiberFinset (rows.pairK c c') x.1 (rows.pairS c c' x)).mp hmem,
      hy.symm⟩

/-- **THE EDGE'S GATE AT THE POINT CLASSES** — the Hodge transport of the
pair edge at the `k`-th point class is the Kronecker-gated write:
`E_{c',c} (pointClass k) = [k = c] • pointClass c'` — the matrix-unit
receipt (`blockPairShiftOperator_pointClass`,
GSTBlockPairLetter.lean:323) read as the edge's channel action. -/
theorem pairEdge_hodgeMap_pointClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' k : Fin M) :
    (pairEdge M ω hω rows c c').hodgeMap
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
      if k = c then
        finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω c'
      else 0 :=
  blockPairShiftOperator_pointClass M ω hω c c' k

/-- The edge's Hodge transport is ℚ-linear (the operator's linearity
through the coercion — the smul half used by the chained gate law). -/
theorem pairEdge_hodgeMap_smul (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M) (q : ℚ)
    (x : RationalSingularCohomology (lineDatum M ω).analytification 2) :
    (pairEdge M ω hω rows c c').hodgeMap (q • x) =
      q • (pairEdge M ω hω rows c c').hodgeMap x := by
  show blockPairShiftOperator M ω hω c c' (q • x) =
    q • blockPairShiftOperator M ω hω c c' x
  rw [map_smul]

/-! ## §4 The route structure through the owner's gate laws -/

/-- **THE ONE-EDGE PAIR ROUTE** — the single pair channel from line `c`
to line `c'` (the depth-1 schedule). -/
def pairRouteOne (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M) :
    Route (chartSpace M ω hω rows) c c' :=
  Route.extend (Route.refl c) (pairEdge M ω hω rows c c')

/-- **THE SCHEDULE PAIR ROUTE** — the D-fold's own schedule shape
(`sched : ℕ → Fin M`) threaded through the pair edges: from `sched 0`
through the successive pair channels `(sched n → sched (n+1))`.  This is
the route recursion the D-fold response recursion shadows (the newest
fold outermost): one edge per scheduled depth. -/
def pairScheduleRoute (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (sched : ℕ → Fin M) :
    (n : ℕ) → Route (chartSpace M ω hω rows) (sched 0) (sched n)
  | 0 => Route.refl (sched 0)
  | n + 1 => Route.extend (pairScheduleRoute M ω hω rows sched n)
      (pairEdge M ω hω rows (sched n) (sched (n + 1)))

/-- **THE CHAINED GATE LAW** — the route structure through the owner's
gate laws: along ANY route of `n + 1` pair channels the ONLY gate that
can close is the source-line Kronecker read — the transported class of
the `k`-th point class is `[k = sched 0] • pointClass (sched (n + 1))`.
Every interior gate is open: each edge reads exactly the line the
previous edge wrote (the successor-channel chain of the block-pair
design), so the navigation constant of the whole route is the FIRST
channel's line gate.  This is the owner's gate-matrix logic
(`gate_receipt_apply`, GSTOwnerExoticNavigation.lean:20 — the diagonal
channel receipt) instantiated at the block chart's line-index gates. -/
theorem pairScheduleRoute_hodge_gate (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (sched : ℕ → Fin M) (n : ℕ) (k : Fin M) :
    Route.hodge (chartSpace M ω hω rows)
      (pairScheduleRoute M ω hω rows sched (n + 1))
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
    (if k = sched 0 then (1 : ℚ) else 0) •
      finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω (sched (n + 1)) := by
  induction n with
  | zero =>
      simp only [pairScheduleRoute,Route.hodge,id_eq]



      erw [pairEdge_hodgeMap_pointClass M ω hω rows (sched 0) (sched 1) k]
      by_cases hk : k = sched 0
      · simp only [if_pos hk,one_smul] <;> rfl
      · simp only [if_neg hk,zero_smul] <;> rfl
  | succ n ih =>
      simp only [pairScheduleRoute,Route.hodge] at ih ⊢




      erw [ih, pairEdge_hodgeMap_smul M ω hω rows (sched (n + 1)) (sched (n + 1 + 1))
        (if k = sched 0 then (1 : ℚ) else 0)
        (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω (sched (n + 1)))]
      by_cases hk : k = sched 0
      · simp only [if_pos hk, one_smul,
          pairEdge_hodgeMap_pointClass M ω hω rows (sched (n + 1)) (sched (n + 1 + 1)) (sched (n + 1)),
          ite_true,zero_smul] <;> first | rfl | erw [one_smul]
      · simp only [if_neg hk,
          pairEdge_hodgeMap_pointClass M ω hω rows (sched (n + 1)) (sched (n + 1 + 1)) (sched (n + 1)),
          ite_true,zero_smul] <;> first | rfl | erw [zero_smul]
        all_goals rfl

/-- **THE NAVIGATION SQUARE AT THE CHART, ALL DEPTHS** — the owner's own
`Route.canonical_square` (GSTCardinalConnectedNavigation.lean:71)
instantiated at the concrete chart space: for every schedule, every
depth, and every native cycle, the honest weight-one class of the
route-transported cycle is the route-transported class.  The abstract
pairing-level shadow (`pairWord_natural`,
GSTCompositionDFoldGeneralization.lean:419) now has a genuine
cross-world route reading. -/
theorem pairScheduleRoute_square (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (sched : ℕ → Fin M) (n : ℕ)
    (z : codimensionCycles (finiteLineWorld M).X 1) :
    honestCycleClassOne M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω
      (Route.native (chartSpace M ω hω rows)
        (pairScheduleRoute M ω hω rows sched n) z) =
    Route.hodge (chartSpace M ω hω rows) (pairScheduleRoute M ω hω rows sched n)
      (honestCycleClassOne M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω z) :=
  Route.canonical_square (chartSpace M ω hω rows)
    (pairScheduleRoute M ω hω rows sched n) z

/-! ## §5 The emergent landing (the owner's `CardinalLanding` at the chart) -/

/-- **THE ONE-EDGE PAIR LANDING** — the owner's heterogeneous emergent
chart navigation (GSTPersistentDFold.lean:109) at the block chart: the
source packets are the chart's WHOLE coheight-one stratum
(`I := CodimensionPoint (finiteLineWorld M).X 1`), the seeds are the
point-atom cycles, every origin is the read line `c`, the target is the
write line `c'`, and every route is the one-edge pair route (§4).  One
fold index (`D := Unit`): the landing of the single pair channel. -/
def pairLandingOne (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M) :
    CardinalLanding (chartSpace M ω hω rows) c'
      (CodimensionPoint (finiteLineWorld M).X 1) Unit where
  origin _ := c
  seed ξ := codimensionPointCycle (finiteLineWorld M).X 1 ξ
  route _ _ := pairRouteOne M ω hω rows c c'

/-- **THE LANDING'S NATIVE SOURCE ROWS ARE THE GAP-D POINT IMAGES** — the
transported seed at a packet is the correspondence's genuine native
point image of that packet's point (`nativeOperator_point`,
GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:124 — the
point-action receipt of the native channel). -/
theorem pairLandingOne_nativeSource (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1) :
    (pairLandingOne M ω hω rows c c').nativeSource () ξ =
      (rows.pairK c c').nativePointImage 1 ξ := by
  simp only [CardinalLanding.nativeSource,pairLandingOne,pairRouteOne,Route.native,id_eq]

  exact nativeOperator_point (rows.pairK c c') 1 ξ

/-- **THE LANDING'S CLASS SOURCE ROWS ARE THE GATED WRITES** — the
transported seed CLASS is the source-line Kronecker gate times the
write-line point class: the atom formula evaluates the seed's class as
the point class of its own line, and the one-edge gate law (§4's depth-1
instance) transports it to `[line ξ = c] • pointClass c'`. -/
theorem pairLandingOne_hodgeSource (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1) :
    (pairLandingOne M ω hω rows c c').hodgeSource () ξ =
      (if lineIndexOfGeneric M (lineComponentOf M ξ) = c then (1 : ℚ) else 0) •
        finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω c' := by
  simp only [CardinalLanding.hodgeSource,pairLandingOne,pairRouteOne,Route.hodge,id_eq]
  change (pairEdge M ω hω rows c c').hodgeMap
      (honestCycleClassOne M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω
        (codimensionPointCycle (finiteLineWorld M).X 1 ξ)) = _
  rw [honestCycleClassOne_atom M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω ξ,
    pairEdge_hodgeMap_pointClass M ω hω rows c c'
      (lineIndexOfGeneric M (lineComponentOf M ξ))]
  by_cases hx : lineIndexOfGeneric M (lineComponentOf M ξ) = c
  · rw [if_pos hx, if_pos hx, one_smul]
  · rw [if_neg hx, if_neg hx, zero_smul]

/-- **THE LANDING'S SOURCE SQUARE** — the owner's own theorem at the
concrete chart (`CardinalLanding.source_square`,
GSTPersistentDFold.lean:127): the class of the transported native source
is the transported class source. -/
theorem pairLandingOne_source_square (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (c c' : Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1) :
    honestCycleClassOne M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω
      ((pairLandingOne M ω hω rows c c').nativeSource () ξ) =
    (pairLandingOne M ω hω rows c c').hodgeSource () ξ :=
  (pairLandingOne M ω hω rows c c').source_square () ξ

/-! ## §6 The instance rows the pairing-level laws need -/

/-- **THE LETTER ROW** — the block-pair letter at the channel rows: the
landed letter construction (`blockPairLetter`,
GSTBlockPairLetter.lean:370) fed the rows family — the pair geometry
with the matrix unit, realized on points. -/
def pairLetterRow (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (d : Fin M × Fin M) :
    RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1 :=
  blockPairLetter M ω hω d.1 d.2 (rows.pairK d.1 d.2) (rows.pairS d.1 d.2)
    (rows.hfiber d.1 d.2) (rows.hcoheight d.1 d.2) (rows.hweight d.1 d.2)
    (rows.hline d.1 d.2)

/-- **THE INSTANCE ROW** — the letter's exact native/Betti operator pair
(`operatorPair`, GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:82):
the row the pairing-level D-fold laws consume
(`pairProgram … pairs …`, GSTCompositionDFoldGeneralization.lean:308). -/
def pairRow (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (d : Fin M × Fin M) :
    CycleClassOperatorPair (finiteLineWorld M) (lineDatum M ω) 1 :=
  (pairLetterRow M ω hω rows d).operatorPair

/-- The instance row's native action is the correspondence native
operator (the pair edge's channel, row receipt). -/
theorem pairRow_cycle (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (d : Fin M × Fin M) :
    (pairRow M ω hω rows d).cycleOperator =
      (rows.pairK d.1 d.2).nativeOperator 1 := by
  have h := RealizedFiniteClosedCorrespondence.operatorPair_cycle (pairLetterRow M ω hω rows d)
  unfold pairLetterRow at h
  rw [blockPairLetter_geometry M ω hω d.1 d.2 (rows.pairK d.1 d.2)
    (rows.pairS d.1 d.2) (rows.hfiber d.1 d.2) (rows.hcoheight d.1 d.2)
    (rows.hweight d.1 d.2) (rows.hline d.1 d.2)] at h
  exact h

/-- The instance row's Betti action is the block-pair matrix unit (the
pair edge's Hodge transport, row receipt). -/
theorem pairRow_cohomology (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (d : Fin M × Fin M) :
    (pairRow M ω hω rows d).cohomologyOperator =
      blockPairShiftOperator M ω hω d.1 d.2 := by
  have h := RealizedFiniteClosedCorrespondence.operatorPair_cohomology (pairLetterRow M ω hω rows d)
  unfold pairLetterRow at h
  rw [blockPairLetter_cohomologyOperator M ω hω d.1 d.2 (rows.pairK d.1 d.2)
    (rows.pairS d.1 d.2) (rows.hfiber d.1 d.2) (rows.hcoheight d.1 d.2)
    (rows.hweight d.1 d.2) (rows.hline d.1 d.2)] at h
  exact h

/-- Every instance row's letter is Hodge-compatible (the letter's own
certificate at the rows family). -/
theorem pairRow_hodgeCompatible (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (d : Fin M × Fin M) :
    (pairLetterRow M ω hω rows d).HodgeCompatible :=
  blockPairLetter_hodgeCompatible M ω hω d.1 d.2 (rows.pairK d.1 d.2)
    (rows.pairS d.1 d.2) (rows.hfiber d.1 d.2) (rows.hcoheight d.1 d.2)
    (rows.hweight d.1 d.2) (rows.hline d.1 d.2)

/-- **THE SUPPLY ROW** — every pair letter's Hodge operator lies in the
terminal weapon's supply span (`SupplySpan`,
GSTQuadricSupplyDischarge.lean:44 — the exact span of the weapon's
per-chart supply conjunct, `finiteLine_one_live_capacity_row`'s `hT`
shape, GSTFiniteLineCapacityChart.lean:403).  The rows are SUPPLY-SPAN
members; the successor-fold channel itself (`hT1`) is the open seam and
is NOT claimed here. -/
theorem pairRow_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (d : Fin M × Fin M) :
    (pairLetterRow M ω hω rows d).hodgeOperator
      (pairRow_hodgeCompatible M ω hω rows d) ∈
    SupplySpan (finiteLineWorld M) (lineDatum M ω) 1 :=
  SupplySpan_of_letter (finiteLineWorld M) (lineDatum M ω) 1
    ⟨pairLetterRow M ω hω rows d, pairRow_hodgeCompatible M ω hω rows d, rfl⟩

/-- **THE SOURCE ROW** — the right-leg atom: the unit cycle at the
right-leg image of the section point (`K.right (pairS …)` — a genuine
coheight-one point of the write line by `hcoheight`/`hline`). -/
def pairSourceRow (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (d : Fin M × Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1) :
    codimensionCycles (finiteLineWorld M).X 1 :=
  codimensionPointCycle (finiteLineWorld M).X 1
    ⟨(rows.pairK d.1 d.2).right (rows.pairS d.1 d.2 ξ), rows.hcoheight d.1 d.2 ξ⟩

/-- **THE SOURCE-CLASS RECEIPT** — every source row's class IS the
write-line point class: the atom formula (`honestCycleClassOne_atom`,
GSTFiniteLineHonestHodgeData.lean:170) evaluates the image atom as the
point class of its line, and `hline` says that line is the write line. -/
theorem pairSourceRow_class (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (d : Fin M × Fin M)
    (ξ : CodimensionPoint (finiteLineWorld M).X 1) :
    honestCycleClassOne M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω
      (pairSourceRow M ω hω rows d ξ) =
    finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω d.2 := by
  show honestCycleClassOne M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω
      (codimensionPointCycle (finiteLineWorld M).X 1
        ⟨(rows.pairK d.1 d.2).right (rows.pairS d.1 d.2 ξ), rows.hcoheight d.1 d.2 ξ⟩) = _
  rw [honestCycleClassOne_atom M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω
      ⟨(rows.pairK d.1 d.2).right (rows.pairS d.1 d.2 ξ), rows.hcoheight d.1 d.2 ξ⟩]
  exact congrArg
    (fun i : Fin M => finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω i)
    (rows.hline d.1 d.2 ξ)

/-- **THE BLOCK-CHART PAIRING-LEVEL D-FOLD PROGRAM** — the W5-I
pairing-carried program instantiated at the concrete chart: the folds
are the pair instance rows (§6), the source letters are the right-leg
atom rows, the packets are the chart's coheight-one points, the fold
index is the edge family `Fin M × Fin M`.  By W5-I's
`pairProgram_eq_originalXProgram` this is the corpus's own
`originalXProgram` at the single-letter words — the D-fold ran on the
pair edges from the start. -/
def blockChartPairProgram (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) :
    GSTPersistentDFold.Program (CodimensionPoint (finiteLineWorld M).X 1)
      (Fin M × Fin M) (codimensionCycles (finiteLineWorld M).X 1)
      (RationalSingularCohomology (lineDatum M ω).analytification (2 * 1))
      ((lineDatum M ω).cycleClass 1) :=
  pairProgram (lineDatum M ω) 1 (CodimensionPoint (finiteLineWorld M).X 1)
    (Fin M × Fin M) (pairRow M ω hω rows) (pairSourceRow M ω hω rows)

/-- **INSTANCE ROW 1 — THE COMPOSED-WORD LAW AT THE CHART** — every
response wave of the block-chart pair program lies in the pair-word
span (W5-I `pairProgram_response_mem`,
GSTCompositionDFoldGeneralization.lean:348, at the concrete rows). -/
theorem blockChart_response_mem (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (schedule : ℕ → Fin M × Fin M) (n : ℕ) :
    ((blockChartPairProgram M ω hω rows).response schedule n).2 ∈
      pairWordSpan (lineDatum M ω) 1 (CodimensionPoint (finiteLineWorld M).X 1)
        (Fin M × Fin M) (pairRow M ω hω rows) (pairSourceRow M ω hω rows) :=
  pairProgram_response_mem (lineDatum M ω) 1
    (CodimensionPoint (finiteLineWorld M).X 1) (Fin M × Fin M)
    (pairRow M ω hω rows) (pairSourceRow M ω hω rows) schedule n

/-- **INSTANCE ROW 2 — THE PAIRING LAW AT THE CHART** — every response
wave's cycle class lies in the SAME combination read on the Betti side
(W5-I `pairProgram_responseClass_mem`,
GSTCompositionDFoldGeneralization.lean:395, at the concrete rows). -/
theorem blockChart_responseClass_mem (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (schedule : ℕ → Fin M × Fin M) (n : ℕ) :
    (blockChartPairProgram M ω hω rows).responseClass schedule n ∈
      pairWordClassSpan (lineDatum M ω) 1 (CodimensionPoint (finiteLineWorld M).X 1)
        (Fin M × Fin M) (pairRow M ω hω rows) (pairSourceRow M ω hω rows) :=
  pairProgram_responseClass_mem (lineDatum M ω) 1
    (CodimensionPoint (finiteLineWorld M).X 1) (Fin M × Fin M)
    (pairRow M ω hω rows) (pairSourceRow M ω hω rows) schedule n

/-- **INSTANCE ROW 3 — THE TERMINAL READING AT THE CHART** — every
terminal response class, packetwise, is a rational combination of the
composed pair-words' Betti actions on the classes of the right-leg atom
source rows (W5-I `pairProgram_responseClass_terminal_mem`,
GSTCompositionDFoldGeneralization.lean:430, at the concrete rows). -/
theorem blockChart_responseClass_terminal_mem (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (schedule : ℕ → Fin M × Fin M) (n : ℕ)
    (s : GSTPersistentDFold.Sigma (CodimensionPoint (finiteLineWorld M).X 1)) :
    (blockChartPairProgram M ω hω rows).responseClass schedule n s ∈
      Submodule.span ℚ (Set.range
        (fun wd : List (Fin M × Fin M) × (Fin M × Fin M) =>
          (composedWord (pairRow M ω hω rows) wd.1).cohomologyOperator
            ((lineDatum M ω).cycleClass 1
              ((blockChartPairProgram M ω hω rows).birth wd.2 s)))) :=
  pairProgram_responseClass_terminal_mem (lineDatum M ω) 1
    (CodimensionPoint (finiteLineWorld M).X 1) (Fin M × Fin M)
    (pairRow M ω hω rows) (pairSourceRow M ω hω rows) schedule n s

/-- **INSTANCE ROW 4 — THE NAVIGATION LAW AT THE CHART** — every
composed pair-word commutes with the honest cycle class (W5-I
`pairWord_natural`, GSTCompositionDFoldGeneralization.lean:419 — the
single-chart shadow of `Route.canonical_square` — at the concrete rows;
the genuine cross-world shadow is §4's `pairScheduleRoute_square`). -/
theorem blockChart_pairWord_natural (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (rows : BlockChartChannelRows M) (w : List (Fin M × Fin M))
    (z : codimensionCycles (finiteLineWorld M).X 1) :
    (lineDatum M ω).cycleClass 1
        ((composedWord (pairRow M ω hω rows) w).cycleOperator z) =
      (composedWord (pairRow M ω hω rows) w).cohomologyOperator
        ((lineDatum M ω).cycleClass 1 z) :=
  pairWord_natural (lineDatum M ω) 1 (CodimensionPoint (finiteLineWorld M).X 1)
    (Fin M × Fin M) (pairRow M ω hω rows) (pairSourceRow M ω hω rows) w z

/-- **THE S1 SEAM ROW AT THE CHART** — under the named `PairwiseCompositeRealized`
input the all-depth word span crosses into the weapon's single supply span
(W5-I `wordSupplySpan_le_supplySpan`,
GSTCompositionDFoldGeneralization.lean:516, at the concrete chart).  The
hypothesis is B16's front and is carried OPENLY here: the word-route →
supply-route conversion at the model worlds is NOT assumed. -/
theorem blockChart_seam_row (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (h : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1) :
    WordSupplySpan (finiteLineWorld M) (lineDatum M ω) 1 ≤
      SupplySpan (finiteLineWorld M) (lineDatum M ω) 1 :=
  wordSupplySpan_le_supplySpan (finiteLineWorld M) (lineDatum M ω) 1 h

/-! ## §7 The landed instance rows (the `blockPairCorrespondence` feeding) -/

/-- **THE LANDED ROWS** — the channel rows at the LANDED block pair
correspondence (GAP-B's instance, GSTBlockPairCorrespondence.lean:164):
the GAP-C weight row is DISCHARGED unconditionally (the right projection
is the block embedding, a closed immersion, and a closed immersion
carries residue weight one — `blockPairCorrespondence_pointResidueWeight_one`,
:252); the three S1-B2 rows (fiber section `sect`, image law `hfiber`,
right-leg landing `hcoheight`/`hline`) are the named open seam — the
B21 front.  Feed them and the WHOLE instantiation (§2 the chart space,
§3 the pair edges, §4 the routes and gate laws, §5 the landing, §6 the
pairing-level rows) exists at the landed correspondence. -/
def blockChartRows_ofLanded (M : ℕ) [NeZero M]
    (sect : (c c' : Fin M) → CodimensionPoint (finiteLineWorld M).X 1 →
      (blockPairCorrespondence M c c').carrier)
    (hfiber : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (blockPairCorrespondence M c c').leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then {sect c c' ξ} else ∅)
    (hcoheight : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((blockPairCorrespondence M c c').right (sect c c' ξ)) = 1)
    (hline : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M
          ⟨(blockPairCorrespondence M c c').right (sect c c' ξ), hcoheight c c' ξ⟩) = c') :
    BlockChartChannelRows M where
  pairK := fun c c' => blockPairCorrespondence M c c'
  pairS := sect
  hfiber := hfiber
  hcoheight := hcoheight
  hweight := fun c c' z => blockPairCorrespondence_pointResidueWeight_one M c c' z
  hline := hline

/-- The landed rows carry the landed correspondence family (field
receipt). -/
theorem blockChartRows_ofLanded_pairK (M : ℕ) [NeZero M]
    (sect : (c c' : Fin M) → CodimensionPoint (finiteLineWorld M).X 1 →
      (blockPairCorrespondence M c c').carrier)
    (hfiber : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (blockPairCorrespondence M c c').leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then {sect c c' ξ} else ∅)
    (hcoheight : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((blockPairCorrespondence M c c').right (sect c c' ξ)) = 1)
    (hline : ∀ (c c' : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M
          ⟨(blockPairCorrespondence M c c').right (sect c c' ξ), hcoheight c c' ξ⟩) = c')
    (c c' : Fin M) :
    (blockChartRows_ofLanded M sect hfiber hcoheight hline).pairK c c' =
      blockPairCorrespondence M c c' := rfl

/-! ## Receipts (the audit law: `#check` + `#print axioms` on every theorem) -/

#check @GSTNavigationInstanceConcrete.BlockChartChannelRows
#check @GSTNavigationInstanceConcrete.pairEdge_class_natural
#check @GSTNavigationInstanceConcrete.chartSpace
#check @GSTNavigationInstanceConcrete.chartSpace_Point
#check @GSTNavigationInstanceConcrete.chartSpace_Native
#check @GSTNavigationInstanceConcrete.chartSpace_Hodge
#check @GSTNavigationInstanceConcrete.chartSpace_cycleClass
#check @GSTNavigationInstanceConcrete.pairIncidence
#check @GSTNavigationInstanceConcrete.pairEdge
#check @GSTNavigationInstanceConcrete.pairEdge_incidence
#check @GSTNavigationInstanceConcrete.pairEdge_native
#check @GSTNavigationInstanceConcrete.pairEdge_hodge
#check @GSTNavigationInstanceConcrete.pairIncidence_iff
#check @GSTNavigationInstanceConcrete.pairEdge_hodgeMap_pointClass
#check @GSTNavigationInstanceConcrete.pairEdge_hodgeMap_smul
#check @GSTNavigationInstanceConcrete.pairRouteOne
#check @GSTNavigationInstanceConcrete.pairScheduleRoute
#check @GSTNavigationInstanceConcrete.pairScheduleRoute_hodge_gate
#check @GSTNavigationInstanceConcrete.pairScheduleRoute_square
#check @GSTNavigationInstanceConcrete.pairLandingOne
#check @GSTNavigationInstanceConcrete.pairLandingOne_nativeSource
#check @GSTNavigationInstanceConcrete.pairLandingOne_hodgeSource
#check @GSTNavigationInstanceConcrete.pairLandingOne_source_square
#check @GSTNavigationInstanceConcrete.pairLetterRow
#check @GSTNavigationInstanceConcrete.pairRow
#check @GSTNavigationInstanceConcrete.pairRow_cycle
#check @GSTNavigationInstanceConcrete.pairRow_cohomology
#check @GSTNavigationInstanceConcrete.pairRow_hodgeCompatible
#check @GSTNavigationInstanceConcrete.pairRow_supply
#check @GSTNavigationInstanceConcrete.pairSourceRow
#check @GSTNavigationInstanceConcrete.pairSourceRow_class
#check @GSTNavigationInstanceConcrete.blockChartPairProgram
#check @GSTNavigationInstanceConcrete.blockChart_response_mem
#check @GSTNavigationInstanceConcrete.blockChart_responseClass_mem
#check @GSTNavigationInstanceConcrete.blockChart_responseClass_terminal_mem
#check @GSTNavigationInstanceConcrete.blockChart_pairWord_natural
#check @GSTNavigationInstanceConcrete.blockChart_seam_row
#check @GSTNavigationInstanceConcrete.blockChartRows_ofLanded
#check @GSTNavigationInstanceConcrete.blockChartRows_ofLanded_pairK

#print axioms GSTNavigationInstanceConcrete.pairEdge_class_natural
#print axioms GSTNavigationInstanceConcrete.chartSpace_Point
#print axioms GSTNavigationInstanceConcrete.chartSpace_Native
#print axioms GSTNavigationInstanceConcrete.chartSpace_Hodge
#print axioms GSTNavigationInstanceConcrete.chartSpace_cycleClass
#print axioms GSTNavigationInstanceConcrete.pairEdge_incidence
#print axioms GSTNavigationInstanceConcrete.pairEdge_native
#print axioms GSTNavigationInstanceConcrete.pairEdge_hodge
#print axioms GSTNavigationInstanceConcrete.pairIncidence_iff
#print axioms GSTNavigationInstanceConcrete.pairEdge_hodgeMap_pointClass
#print axioms GSTNavigationInstanceConcrete.pairEdge_hodgeMap_smul
#print axioms GSTNavigationInstanceConcrete.pairScheduleRoute_hodge_gate
#print axioms GSTNavigationInstanceConcrete.pairScheduleRoute_square
#print axioms GSTNavigationInstanceConcrete.pairLandingOne_nativeSource
#print axioms GSTNavigationInstanceConcrete.pairLandingOne_hodgeSource
#print axioms GSTNavigationInstanceConcrete.pairLandingOne_source_square
#print axioms GSTNavigationInstanceConcrete.pairRow_cycle
#print axioms GSTNavigationInstanceConcrete.pairRow_cohomology
#print axioms GSTNavigationInstanceConcrete.pairRow_hodgeCompatible
#print axioms GSTNavigationInstanceConcrete.pairRow_supply
#print axioms GSTNavigationInstanceConcrete.pairSourceRow_class
#print axioms GSTNavigationInstanceConcrete.blockChart_response_mem
#print axioms GSTNavigationInstanceConcrete.blockChart_responseClass_mem
#print axioms GSTNavigationInstanceConcrete.blockChart_responseClass_terminal_mem
#print axioms GSTNavigationInstanceConcrete.blockChart_pairWord_natural
#print axioms GSTNavigationInstanceConcrete.blockChart_seam_row
#print axioms GSTNavigationInstanceConcrete.blockChartRows_ofLanded_pairK

end GSTNavigationInstanceConcrete

end -- noncomputable section

/-! ## STRIKE STATUS (R6-B15)

LANDED HERE: the concrete navigation instantiation — the first concrete
`IndexedSpace` of the corpus (§2 `chartSpace` at the finite-line block
chart, reducible per the wave-17 law), the block pair correspondence's
two legs as genuine cross-world channels (§3 `pairEdge` with the
two-legs receipt `pairIncidence_iff` — the LEFT leg the gate, the RIGHT
leg the aim — and the matrix-unit gate at the point classes), the route
structure through the owner's gate laws (§4 — the schedule-indexed
pair routes, the chained gate law: only the source-line Kronecker read
can close, and the owner's `canonical_square` at every depth), the
owner's `CardinalLanding` at the chart (§5 — the native source rows ARE
the GAP-D point images, the class source rows ARE the gated writes),
and the instance rows the pairing-level laws need (§6 — the letter
rows, the `CycleClassOperatorPair` rows, the right-leg atom source rows
with the write-line class receipt, the packaged `pairProgram`, the four
W5-I laws row-by-row, the supply-span row, and the S1 seam row stated
conditional on `PairwiseCompositeRealized`), plus the feeding at the
LANDED correspondence (§7 — GAP-C discharged, S1-B2 named).

SEAMS (carried openly): the S1-B2 fiber rows (`sect`/`hfiber`/
`hcoheight`/`hline` at the landed family — the B21 front), the S1
word-route → supply-route conversion (`PairwiseCompositeRealized` at
the model worlds — the B16 front), and the successor-fold channel
(`hT1` — the B22 front; NOT constructed, NOT assumed).  The `hweight`
row is discharged at the landed correspondence.

No `sorry`, no new axioms, no `native_decide`; the CI lane owns the
kernel check. -/
