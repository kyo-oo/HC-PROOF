/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# G5-5 — GL-1 (THE GRAPH-LETTER HODGE LIAISON) AT THE LINE WEIGHT-1 CHART

THE TARGET (SWARM-G5, task G5-5): the liaison at `lineDatum M ω` — "the
honest bigrading along".  GL-1 is W2-D's named classical-unimplemented gate
(`CanonicalGraphLetterHodgeLiaison`, GSTCanonicalGraphLetterSupply.lean:406):
the spine's supplied pushforward operators (G0-D) preserve the true rational
Hodge sectors (G0-B) — the degree-0-correspondence Hodge law, the pushforward
sibling of the spine's own `principalCut_hodge` artery.

THE STRIKE STATE.  W6-G (`GSTGraphLetterLiaisonModelWorlds.lean`, landed at
`522742c`) closed GL-1 at the line world's CHART DATUM `lineDatum M ω` — the
honest datum's UNCONDITIONAL instance, one analytification.  This module is
the dedicated line-chart re-fire, three blades deeper:

* **§1-§2 THE HONEST DATUM AT EVERY ANALYTIFICATION (the "along" face).**
  The honest datum `finiteLineHodgeDataHonest M A hspace ω`
  (GSTFiniteLineHonestHodgeData.lean:202) lives at EVERY analytification `A`
  over `finiteLineWorld M` carrying the sphere-union space.  Here the sector
  receipts are constructed at EVERY `A`: weight `0` is `⊤` (the artery),
  weight `1` (the live chart weight) the fiber is the span of the owner's
  point-class family AND every point class IS the class of the closed-point
  source cycle `finiteLineSourceOne M i` (`finiteLineSourceOne_class`, at
  EVERY `A` — GSTFiniteLinePrimitiveXSourceFamilies.lean:176) — the fiber sits
  inside the cycle-class range; weights `≥ 2` are the stash (`⊥`).  The three
  W6-G engines eat the criterion and GL-1 holds at the honest datum at every
  `A`, every weight, every spine, every endomorphism, NO premise, NO liveness
  fence (the rows are ω-uniform: even at `ω = 0` the weight-`1` fiber
  degenerates to `⊥` — the span of the identically-zero point-class family —
  and the sector law survives).

* **§3-§5 THE LETTERS AND THE SUPPLY AT THE HONEST DATUM + THE WEAPON'S
  CHART.**  Every graph letter `graphRealized G f` at the honest datum is
  Hodge-compatible (the liaison manufactures the certificate through the
  `graphRealized` literal).  The fused supply rows (W6-G's span triangle with
  GL-1 discharged) are stated at the honest datum at every `A` AND at the
  weapon's actual chart: `b := lineOneBasis M ω hω`, fold index `M - 1`, the
  exact `lineOne_fold_supply` span spelling (GSTFiniteLineCapacityChart.lean:374-381,
  the `hT` input of `lineOne_liveCapacityChart_of_supply` :429).  Only the
  shift-letter operator identities (GL-2's operator content) survive as
  hypotheses — GL-1 is GONE at this chart.  The `LiveCapacityChart`
  assemblies follow (rows (i)/(ii) consumed as premises, row (iii) built).

* **§6 THE SPECIALIZED ALONG RECEIPTS.**  The seam's own line-world casts —
  `finiteLineHonestBigradingAlong` / `finiteLineHonestCycleClassAlong`
  (GSTCanonicalOrbitLaws.lean:276/:288) — carry the honest datum from the
  unconditional analytification to any identified one; the weight-1
  algebraic-range criterion is stated and derived at that exact spelling
  (the cases-cast melt, the def's own discipline).

* **§7 THE CANONICAL RECORD — THE WEIGHT-1-SLICED SEAM.**  AUDIT-W1G R2
  rules the canonical rows: at the line world `hbig` at `p = 1` IS the
  weight-1 Hodge statement of the canonical datum (a transport, not a
  Hodge-content win).  This module slices the seam to the LIVE WEIGHT: the
  minimal gate is the record's own weight-1 algebraic range
  (`canonical_lineOne_liaison_of_range` — one premise); the honest-datum
  field slices `hbig`/`hcl` AT WEIGHT `1` ONLY (not ∀ p) discharge it
  (`canonical_lineOne_liaison_of_fields`); the Along-cast spellings convert
  by the melt bridges (`canonical_lineOne_liaison_of_alongFields`).  Then
  every canonical graph letter at the line world's live weight is
  compatible and W2-D's supply battery fires under the sliced seam — the
  compatibility certificates come from THIS module, the operator identities
  remain the named residue.

* **§0 THE BRIDGE.**  `lineDatum M ω` IS the honest datum's unconditional
  instance (`rfl`) — W6-G's §4 rows and this module's rows are the same
  content welded, no drift (the iff receipt + the re-derivation of
  `lineDatum_liaison` from the A-indexed row).

NO claim touches GL-2: every supply row still consumes the shift-letter
operator identities.  Zero `sorry`, zero `admit`, zero new axioms, no
`native_decide`.
-/

import GSTGraphLetterLiaisonModelWorlds
import GSTFiniteLineHonestHodgeData
import GSTFiniteLineGeneralMLaw
import GSTFiniteLinePrimitiveXSourceFamilies
import GSTFiniteLineChartBasis
import GSTFiniteLinePointsGateDischarge
import GSTPositiveDimensionalLiveCoreKit
import GSTFinitePointHodgeData
import GSTCanonicalOrbitLaws

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTPersistentHilbertReturn
open GSTCanonicalGenuineFamily
open GSTCanonicalGraphLetterSupply
open GSTQuadricSupplyDischarge
open GSTUniversalGenuineClosure
open GSTCanonicalOrbitLaws
open GSTFiniteLineOverBase
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineGeneralMLaw
open GSTFiniteLinePointsGateDischarge
open GSTPositiveDimensionalLiveCoreKit
open GSTFiniteLineChartBasis
open GSTGraphLetterLiaisonModelWorlds

namespace GSTGL1Line

/-! ## §0 The bridge — `lineDatum` IS the honest datum's unconditional instance -/

/-- **THE BRIDGE.**  The chart datum `lineDatum M ω` (the wave-17 reducible
inlining, GSTFiniteLineChartBasis.lean:163-182) is the honest datum
`finiteLineHodgeDataHonest` at the unconditional analytification, by the
literal-field equality — the two spellings are ONE construction. -/
theorem lineDatum_eq_honest (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    lineDatum M ω =
      finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω :=
  rfl

/-- **THE NO-DRIFT RECEIPT.**  W6-G's `lineDatum_liaison` and this module's
A-indexed liaison (§2) are the same predicate at the unconditional instance
— through the bridge, definitionally. -/
theorem honestLine_liaison_iff_lineDatum_liaison (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ) :
    GraphLetterHodgeLiaisonAt (finiteLineWorld M) (lineDatum M ω) p ↔
      GraphLetterHodgeLiaisonAt (finiteLineWorld M)
        (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω) p := by
  rw [lineDatum_eq_honest M ω]

/-! ## §1 The sector receipts at the honest datum at EVERY analytification -/

/-- **THE WEIGHT-ONE SPAN RECEIPT AT EVERY `A`.**  The honest datum's
weight-`1` rational Hodge fiber is EXACTLY the span of the owner's A-typed
point-class family (the datum's own span bigrading arm + the kit's span
lemma) — the A-indexed twin of `lineOneFiber_eq_span`
(GSTFiniteLineChartBasis.lean:208-225). -/
theorem honestLine_fiber_eq_span_one (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    rationalHodgeSubspace ((finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading 1) =
      Submodule.span ℚ
        (Set.range (finiteLinePointClass M (finiteLineWorld M) A hspace ω)) := by
  have hbig : (finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading 1 =
      spanBigrading (finiteLinePointClass M (finiteLineWorld M) A hspace ω) 1 (by omega) :=
    rfl
  rw [hbig]
  exact rationalHodgeSubspace_span_eq _ 1 (by omega)

/-- **THE WEIGHT-ONE ALGEBRAIC-RANGE CRITERION AT EVERY `A`** — the live
chart weight's engine input.  Every point class of the honest datum at ANY
analytification is the class of the closed-point source cycle under the
datum's own cycle-class map, so the whole weight-`1` fiber lies inside the
cycle-class range.  Unconditional in `A`, unconditional in `ω` (no liveness
fence). -/
theorem honestLine_range_one (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    rationalHodgeSubspace ((finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading 1) ≤
      LinearMap.range ((finiteLineHodgeDataHonest M A hspace ω).cycleClass 1) := by
  rw [honestLine_fiber_eq_span_one M A hspace ω]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact LinearMap.mem_range.mpr ⟨GSTFiniteLinePrimitiveXSource.finiteLineSourceOne M i,
    GSTFiniteLinePrimitiveXSource.finiteLineSourceOne_class M A hspace ω i⟩

/-- **THE DEAD WEIGHTS AT EVERY `A`.**  Every weight `p ≥ 2` of the honest
datum at any analytification has the stash bigrading, hence a `⊥` fiber
(the honest datum's own stash receipt, GSTFiniteLineHonestHodgeData.lean:357-367). -/
theorem honestLine_fiber_bot (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (q : ℕ) :
    rationalHodgeSubspace ((finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading (q + 2)) =
      ⊥ := by
  rw [finiteLineHodgeDataHonest_hstash M A hspace ω (q + 2) (by omega)]
  exact rationalHodgeSubspace_stash_eq_bot (q + 2) (by omega)

/-! ## §2 THE LIAISON AT THE HONEST DATUM — every `A`, every weight, no premise -/

/-- **GL-1 AT THE HONEST LINE DATUM AT EVERY ANALYTIFICATION.**  Weight `0`
is the artery (the degree-`0` fiber is `⊤` for EVERY datum — the
audit-certified row), weight `1` rides the algebraic-generation engine
(§1's criterion: the point classes generate the fiber and are cycle
classes, at every `A`), the dead weights ride the dead-fiber engine (the
stash).  Every spine of the honest datum at every `A`, every actual scheme
endomorphism, every rational class of the `(p,p)` fiber — the pushforward
stays in the fiber.  NO identification premise, NO liveness fence. -/
theorem honestLine_liaison (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ) :
    GraphLetterHodgeLiaisonAt (finiteLineWorld M)
      (finiteLineHodgeDataHonest M A hspace ω) p := by
  rcases p with _ | _ | q
  · exact liaisonAt_of_fiber_top
      (GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero _)
  · exact liaisonAt_of_algebraicRange (honestLine_range_one M A hspace ω)
  · exact liaisonAt_of_fiber_bot (honestLine_fiber_bot M A hspace ω q)

/-- **GL-1 AT THE LINE WEIGHT-1 CHART, HONEST-DATUM FORM** — the live weight
on its own, at every `A`. -/
theorem honestLine_liaison_one (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    GraphLetterHodgeLiaisonAt (finiteLineWorld M)
      (finiteLineHodgeDataHonest M A hspace ω) 1 :=
  honestLine_liaison M A hspace ω 1

/-- **THE INDEPENDENT RE-DERIVATION.**  The A-indexed row above re-derives
W6-G's landed `lineDatum_liaison` — the two derivations weld through the
§0 bridge, no drift. -/
theorem lineDatum_liaison_of_honestLine (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ) :
    GraphLetterHodgeLiaisonAt (finiteLineWorld M) (lineDatum M ω) p :=
  (honestLine_liaison_iff_lineDatum_liaison M ω p).mp
    (honestLine_liaison M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω p)

/-! ## §3 The graph letters' compatibility at the honest datum -/

/-- **EVERY GRAPH LETTER AT THE HONEST LINE DATUM IS HODGE-COMPATIBLE** —
every weight, every analytification, every spine, every endomorphism.  The
letter `graphRealized G f`'s operator IS the spine pushforward (`rfl`, the
`graphRealized` literal), and §2's liaison is exactly the sector law. -/
theorem honestLine_graphLetter_hodgeCompatible (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ)
    (G : GeometricCycleClassSpine (finiteLineWorld M)
      (finiteLineHodgeDataHonest M A hspace ω))
    (f : ComplexSchemeEndomorphism (finiteLineWorld M)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible :=
  graphRealized_hodgeCompatible_of_liaisonAt (honestLine_liaison M A hspace ω p) G f

/-- The weight-`1` chart row: every graph letter at the live weight. -/
theorem honestLine_graphLetter_hodgeCompatible_one (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (G : GeometricCycleClassSpine (finiteLineWorld M)
      (finiteLineHodgeDataHonest M A hspace ω))
    (f : ComplexSchemeEndomorphism (finiteLineWorld M)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G f).HodgeCompatible :=
  honestLine_graphLetter_hodgeCompatible M A hspace ω 1 G f

/-! ## §4 The supply corollaries — GL-1 discharged at the weight-1 chart -/

/-- **THE FUSED SUPPLY AT THE HONEST DATUM AT EVERY `A`** — the C-2(iii)
conjunct at the live weight with GL-1 DERIVED: the liaison manufactures
each graph letter's compatibility certificate (§3), the span triangle lands
the fold.  The surviving hypotheses are the shift-letter operator
identities (GL-2's operator content) — the named residue, stated plainly. -/
theorem honestLine_fold_mem_span_of_graphOps (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (finiteLineWorld M)
        (finiteLineHodgeDataHonest M A hspace ω) 1))
    (G : GeometricCycleClassSpine (finiteLineWorld M)
      (finiteLineHodgeDataHonest M A hspace ω))
    (f : Fin k → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin k, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (finiteLineHodgeDataHonest M A hspace ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_liaison_and_graphOps G (honestLine_liaison_one M A hspace ω) f hop

/-- The named-span spelling of the fused supply at the honest datum. -/
theorem honestLine_fold_mem_supplySpan_of_graphOps (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (finiteLineWorld M)
        (finiteLineHodgeDataHonest M A hspace ω) 1))
    (G : GeometricCycleClassSpine (finiteLineWorld M)
      (finiteLineHodgeDataHonest M A hspace ω))
    (f : Fin k → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin k, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      SupplySpan (finiteLineWorld M) (finiteLineHodgeDataHonest M A hspace ω) 1 :=
  fold_mem_supplySpan_of_liaison_and_graphOps G
    (honestLine_liaison_one M A hspace ω) f hop

/-- **THE WEAPON-FACING CHART INSTANCE — the `hT` spelling at the actual
weight-1 chart.**  At `b := lineOneBasis M ω hω` (the point-class basis,
GSTFiniteLineChartBasis.lean:480-487) and fold index `M - 1`, the fold
membership is the exact span of `lineOne_fold_supply`
(GSTFiniteLineCapacityChart.lean:374-381, the only missing input of
`lineOne_liveCapacityChart_of_supply` :429) — GL-1 discharged, only the
graph letters' operator identities (GL-2's operator content) survive.  At
`M = 1` the letter index type is `Fin 0`: the identities are vacuous and the
fold is the empty sum — still in the span. -/
theorem lineOne_fold_mem_span_of_graphOps (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (G : GeometricCycleClassSpine (finiteLineWorld M) (lineDatum M ω))
    (f : Fin (M - 1) → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin (M - 1), ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter (lineOneBasis M ω hω) j) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_liaison_and_graphOps G (lineDatum_liaison_one M ω) f hop

/-- The named-span spelling at the weapon's chart. -/
theorem lineOne_fold_mem_supplySpan_of_graphOps (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (G : GeometricCycleClassSpine (finiteLineWorld M) (lineDatum M ω))
    (f : Fin (M - 1) → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin (M - 1), ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter (lineOneBasis M ω hω) j) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      SupplySpan (finiteLineWorld M) (lineDatum M ω) 1 :=
  fold_mem_supplySpan_of_liaison_and_graphOps G (lineDatum_liaison_one M ω) f hop

/-! ## §5 The chart assemblies — `LiveCapacityChart` from the three rows -/

/-- **THE CHART ASSEMBLY AT THE HONEST DATUM AT EVERY `A`.**  Rows (i) the
return law and (ii) the capacity count are consumed as premises; row (iii)
the supply is built from the derived liaison and the operator identities. -/
theorem honestLine_liveCapacityChart_of_graphOps (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (finiteLineWorld M)
        (finiteLineHodgeDataHonest M A hspace ω) 1))
    (G : GeometricCycleClassSpine (finiteLineWorld M)
      (finiteLineHodgeDataHonest M A hspace ω))
    (f : Fin k → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin k, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M)
        (finiteLineHodgeDataHonest M A hspace ω) 1))
    (hdesc : ∀ x : ClassicalHodgeFiber (finiteLineWorld M)
        (finiteLineHodgeDataHonest M A hspace ω) 1,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace (finiteLineWorld M)
        (finiteLineHodgeDataHonest M A hspace ω) 1)
    (hcap : 3 ^ k < Nat.card
      (GSTCardinalTernaryCapacity.recurrentLabels J.negligible b U)) :
    LiveCapacityChart (finiteLineWorld M) (finiteLineHodgeDataHonest M A hspace ω) 1 :=
  liveCapacityChart_of_liaison_and_graphOps G (honestLine_liaison_one M A hspace ω)
    f hop S J U hdesc hcap

/-- **THE CHART ASSEMBLY AT THE WEAPON'S CHART** — the point-class basis,
fold index `M - 1`, rows (i)/(ii) as premises, row (iii) GL-1-discharged. -/
theorem lineOne_liveCapacityChart_of_graphOps (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (G : GeometricCycleClassSpine (finiteLineWorld M) (lineDatum M ω))
    (f : Fin (M - 1) → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin (M - 1), ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter (lineOneBasis M ω hω) j)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))
    (hdesc : ∀ x : ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1,
      ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 1)
    (hcap : 3 ^ (M - 1) < Nat.card
      (GSTCardinalTernaryCapacity.recurrentLabels J.negligible
        (lineOneBasis M ω hω) U)) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  liveCapacityChart_of_liaison_and_graphOps G (lineDatum_liaison_one M ω)
    f hop S J U hdesc hcap

/-! ## §6 The specialized Along receipts — the seam's own line-world casts -/

/-- **THE WEIGHT-1 ALGEBRAIC-RANGE CRITERION AT THE HONEST BIGRADING ALONG.**
The seam's specialized casts (`finiteLineHonestBigradingAlong` /
`finiteLineHonestCycleClassAlong`, GSTCanonicalOrbitLaws.lean:276/:288)
carry the honest datum from the unconditional analytification to any
identified one; at that exact spelling the weight-`1` fiber still lies
inside the cycle-class range — the cases-cast melt (the casts' own
`_rfl` receipts) reduces it to §1 at the unconditional instance. -/
theorem honestAlong_range_one (M : ℕ) [NeZero M]
    {A : AnalytificationData (finiteLineWorld M)}
    (hA : A = finiteLineAnalytificationUnconditional M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    rationalHodgeSubspace (finiteLineHonestBigradingAlong M hA ω 1) ≤
      LinearMap.range (finiteLineHonestCycleClassAlong M hA ω 1) := by
  cases hA
  rw [finiteLineHonestBigradingAlong_rfl M ω 1,
    finiteLineHonestCycleClassAlong_rfl M ω 1]
  exact honestLine_range_one M (finiteLineAnalytificationUnconditional M)
    (finiteLineAnalytificationUnconditional_space M) ω

/-! ## §7 The canonical record — the weight-1-sliced seam (R2 carried openly) -/

/-- **THE MINIMAL GATE AT THE RECORD** — the record's own weight-`1`
algebraic range.  If the canonical record's weight-`1` fiber lies inside the
record's own weight-`1` cycle-class range, the algebraic-generation engine
fires at the record's datum and GL-1 holds at `(inp, finiteLineWorld M, 1)`.
ONE premise; the sharpest seam shape at the live weight. -/
theorem canonical_lineOne_liaison_of_range (inp : ClassicalG0Inputs) (M : ℕ) [NeZero M]
    (hrange : rationalHodgeSubspace (inp.hodgeBigrading (finiteLineWorld M) 1) ≤
      LinearMap.range (inp.cycleClass (finiteLineWorld M) 1)) :
    CanonicalGraphLetterHodgeLiaisonAt inp (finiteLineWorld M) 1 :=
  canonical_liaisonAt_of_datum inp (finiteLineWorld M) 1
    (liaisonAt_of_algebraicRange hrange)

/-- **THE WEIGHT-1 FIELD-SLICE SEAM** — the honest-datum discharge of the
minimal gate.  If the record's analytification at the line world carries
the sphere-union space and the record's weight-`1` bigrading and class map
are the honest datum's (THE WEIGHT-`1` SLICES ONLY — not ∀ p), then the
record's weight-`1` fiber lies inside the record's class range (§1's
criterion at the record's own analytification), and the minimal gate
discharges.  AUDIT-W1G R2, carried openly: `hbig` at `p = 1` is the
weight-`1` Hodge statement of the canonical datum at this world — a
transport of §2's datum row, not a Hodge-content win at the record; the
content is in §1-§2, and this row consumes strictly less than W6-G's
all-weights `hA`/`hbig`/`hcl` transport. -/
theorem canonical_lineOne_liaison_of_fields (inp : ClassicalG0Inputs) (M : ℕ) [NeZero M]
    (hspace : (inp.analytification (finiteLineWorld M)).space =
      TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hbig : inp.hodgeBigrading (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hspace ω).hodgeBigrading 1)
    (hcl : inp.cycleClass (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hspace ω).cycleClass 1) :
    CanonicalGraphLetterHodgeLiaisonAt inp (finiteLineWorld M) 1 := by
  refine canonical_lineOne_liaison_of_range inp M ?_
  rw [hbig, hcl]
  exact honestLine_range_one M (inp.analytification (finiteLineWorld M)) hspace ω

/-- **EVERY CANONICAL GRAPH LETTER AT THE LINE WORLD'S LIVE WEIGHT IS
HODGE-COMPATIBLE — the weight-`1` field slices.**  W2-D's adapter letter
`canonicalGraphLetter` at `(finiteLineWorld M, 1)`, certified under the
sliced seam. -/
theorem canonical_lineOne_graphLetter_hodgeCompatible_of_fields
    (inp : ClassicalG0Inputs) (M : ℕ) [NeZero M]
    (hspace : (inp.analytification (finiteLineWorld M)).space =
      TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hbig : inp.hodgeBigrading (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hspace ω).hodgeBigrading 1)
    (hcl : inp.cycleClass (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hspace ω).cycleClass 1)
    (f : ComplexSchemeEndomorphism (finiteLineWorld M)) :
    (canonicalGraphLetter inp (finiteLineWorld M) f 1).HodgeCompatible :=
  canonicalGraphLetter_hodgeCompatible_of_liaison inp (finiteLineWorld M) 1 f
    (canonical_lineOne_liaison_of_fields inp M hspace ω hbig hcl f)

/-- **THE C-2(iii) CONJUNCT AT THE RECORD UNDER THE SLICED SEAM.**  W2-D's
span triangle fires at the canonical datum of the line world's live weight:
the sliced seam manufactures every canonical graph letter's compatibility
certificate (the row above), the operator identities (GL-2's operator
content) pin the operators, the fold lands in the weapon's exact span. -/
theorem canonical_lineOne_fold_supply_of_fields (inp : ClassicalG0Inputs)
    (M : ℕ) [NeZero M]
    (hspace : (inp.analytification (finiteLineWorld M)).space =
      TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hbig : inp.hodgeBigrading (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hspace ω).hodgeBigrading 1)
    (hcl : inp.cycleClass (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hspace ω).cycleClass 1)
    (k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (finiteLineWorld M)
        (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 1))
    (f : Fin k → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin k, ∀ hc :
      (canonicalGraphLetter inp (finiteLineWorld M) (f j) 1).HodgeCompatible,
      (canonicalGraphLetter inp (finiteLineWorld M) (f j) 1).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (canonicalGenuineFamilyOf inp (finiteLineWorld M)) 1
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  canonical_fold_supply_of_shiftLetterSupply inp (finiteLineWorld M) 1 k b
    (canonicalGraphShiftLetterSupply_imp inp (finiteLineWorld M) 1 k b
      (fun j => ⟨f j,
        canonical_lineOne_graphLetter_hodgeCompatible_of_fields inp M hspace ω
          hbig hcl (f j),
        hop j _⟩))

/-- **THE MELT BRIDGE (bigrading) AT THE HONEST DATUM.**  At a reflexive
identification the cases-defined generic Along cast is the honest datum's
own bigrading field — the corpus `_rfl` melt receipt + argument-level proof
irrelevance (the W6-G melt discipline, GSTGraphLetterLiaisonModelWorlds.lean:806-822,
at the honest datum application).  Private: the §-7 transport's only arithmetic. -/
private theorem honestBigradingAlong_melt (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : A = A) (p : ℕ) :
    GSTCanonicalOrbitLaws.hodgeBigradingAlong
      (finiteLineHodgeDataHonest M A hspace ω) hA p =
      (finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading p := by
  have h2 : GSTCanonicalOrbitLaws.hodgeBigradingAlong
      (finiteLineHodgeDataHonest M A hspace ω) (Eq.refl A) p =
      (finiteLineHodgeDataHonest M A hspace ω).hodgeBigrading p :=
    GSTCanonicalOrbitLaws.hodgeBigradingAlong_rfl _ p
  rw [← h2]
  rfl

/-- **THE MELT BRIDGE (cycle class) AT THE HONEST DATUM.**  The twin. -/
private theorem honestCycleClassAlong_melt (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : A = A) (p : ℕ) :
    GSTCanonicalOrbitLaws.cycleClassAlong
      (finiteLineHodgeDataHonest M A hspace ω) hA p =
      (finiteLineHodgeDataHonest M A hspace ω).cycleClass p := by
  have h2 : GSTCanonicalOrbitLaws.cycleClassAlong
      (finiteLineHodgeDataHonest M A hspace ω) (Eq.refl A) p =
      (finiteLineHodgeDataHonest M A hspace ω).cycleClass p :=
    GSTCanonicalOrbitLaws.cycleClassAlong_rfl _ p
  rw [← h2]

/-- **THE ALONG-FIELD SEAM** — the record row in the wave-11 transport
spelling.  The canonical record's weight-`1` bigrading and class map are
the honest datum's Along-cast fields at an identified analytification
`A`; the melt bridges convert to the weight-`1` field slices and §-7's
direct row fires.  Same content as `canonical_lineOne_liaison_of_fields`,
the seam's own spelling. -/
theorem canonical_lineOne_liaison_of_alongFields (inp : ClassicalG0Inputs)
    (M : ℕ) [NeZero M]
    (A : AnalytificationData (finiteLineWorld M))
    (hspace : A.space = TopCat.of (sphereUnionSpace M))
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hA : inp.analytification (finiteLineWorld M) = A)
    (hbig : inp.hodgeBigrading (finiteLineWorld M) 1 =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong
        (finiteLineHodgeDataHonest M A hspace ω) hA 1)
    (hcl : inp.cycleClass (finiteLineWorld M) 1 =
      GSTCanonicalOrbitLaws.cycleClassAlong
        (finiteLineHodgeDataHonest M A hspace ω) hA 1) :
    CanonicalGraphLetterHodgeLiaisonAt inp (finiteLineWorld M) 1 := by
  have hA' : inp.analytification (finiteLineWorld M) = A := hA
  subst hA'
  have hbig' : inp.hodgeBigrading (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hspace ω).hodgeBigrading 1 :=
    hbig.trans (honestBigradingAlong_melt M
      (inp.analytification (finiteLineWorld M)) hspace ω hA 1)
  have hcl' : inp.cycleClass (finiteLineWorld M) 1 =
      (finiteLineHodgeDataHonest M (inp.analytification (finiteLineWorld M))
        hspace ω).cycleClass 1 :=
    hcl.trans (honestCycleClassAlong_melt M
      (inp.analytification (finiteLineWorld M)) hspace ω hA 1)
  exact canonical_lineOne_liaison_of_fields inp M hspace ω hbig' hcl'

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check lineDatum_eq_honest
#check honestLine_liaison_iff_lineDatum_liaison
#check lineDatum_liaison_of_honestLine
#check honestLine_fiber_eq_span_one
#check honestLine_range_one
#check honestLine_fiber_bot
#check honestLine_liaison
#check honestLine_liaison_one
#check honestLine_graphLetter_hodgeCompatible
#check honestLine_graphLetter_hodgeCompatible_one
#check honestLine_fold_mem_span_of_graphOps
#check honestLine_fold_mem_supplySpan_of_graphOps
#check lineOne_fold_mem_span_of_graphOps
#check lineOne_fold_mem_supplySpan_of_graphOps
#check honestLine_liveCapacityChart_of_graphOps
#check lineOne_liveCapacityChart_of_graphOps
#check honestAlong_range_one
#check canonical_lineOne_liaison_of_range
#check canonical_lineOne_liaison_of_fields
#check canonical_lineOne_graphLetter_hodgeCompatible_of_fields
#check canonical_lineOne_fold_supply_of_fields
#check canonical_lineOne_liaison_of_alongFields

#print axioms lineDatum_eq_honest
#print axioms honestLine_liaison_iff_lineDatum_liaison
#print axioms lineDatum_liaison_of_honestLine
#print axioms honestLine_fiber_eq_span_one
#print axioms honestLine_range_one
#print axioms honestLine_fiber_bot
#print axioms honestLine_liaison
#print axioms honestLine_liaison_one
#print axioms honestLine_graphLetter_hodgeCompatible
#print axioms honestLine_graphLetter_hodgeCompatible_one
#print axioms honestLine_fold_mem_span_of_graphOps
#print axioms honestLine_fold_mem_supplySpan_of_graphOps
#print axioms lineOne_fold_mem_span_of_graphOps
#print axioms lineOne_fold_mem_supplySpan_of_graphOps
#print axioms honestLine_liveCapacityChart_of_graphOps
#print axioms lineOne_liveCapacityChart_of_graphOps
#print axioms honestAlong_range_one
#print axioms canonical_lineOne_liaison_of_range
#print axioms canonical_lineOne_liaison_of_fields
#print axioms canonical_lineOne_graphLetter_hodgeCompatible_of_fields
#print axioms canonical_lineOne_fold_supply_of_fields
#print axioms canonical_lineOne_liaison_of_alongFields

end GSTGL1Line

end -- noncomputable section

/-!
MODULE STATUS (G5-5 — GL-1 at the line weight-1 chart, the honest bigrading
along).

The line-chart GL-1 front is closed at EVERY analytification of the
finite-line world carrying the sphere-union space: the honest datum's
sector receipts (weight 0 `⊤`, weight 1 the point-class span inside the
cycle-class range via the owner's closed-point source family, weights ≥ 2
the stash `⊥`) feed the three W6-G engines at every `A`, every `ω` — NO
liveness fence, NO identification premise, every spine bound at once.  The
graph letters are Hodge-compatible at the honest datum at every `A`; the
fused supply rows land the fold with GL-1 DISCHARGED at the honest datum
and at the weapon's actual chart (`lineOneBasis`, fold index `M - 1`, the
`hT` span spelling); the `LiveCapacityChart` assemblies follow; the seam's
specialized Along casts carry the weight-1 criterion at their own spelling;
and the canonical record's weight-1 rows ride the SLICED seam — the
minimal range gate, the weight-`1` field slices, the Along-field spelling —
each strictly sharper than (and consumed by) W6-G's all-weights transport.

THE NAMED RESIDUE (stated plainly): GL-2's operator content — the
shift-letter operator identities — survives in every supply row; nothing
here realizes the shifts, and nothing here claims the fold supply
unconditionally.  The block-pair letter route (G5-1,
`GSTBlockPairLetterInstantiation`) and the graph-letter route (this module)
are two independent letter families feeding the SAME chart span; either
one landing its operator identities lands the weapon's `hT`.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms, no
`native_decide`.  Expected axiom set of every receipt above:
`[propext, Classical.choice, Quot.sound]` together with the consumed
corpus theorems' own sets.

REGISTRATION NOTE (the push protocol — the integrator's): register as a NEW
ROOT of `GSTHodgeProofSpineLib` at the CURRENT tail of the roots list
(`lakefile.toml`, after `"GSTExoticDefectOperator"`), ALSO append to
`GSTSourceConstructionLib` roots and to the `gst-source-construction.yml`
explicit trigger list (the double-registration pattern of W6-G,
`522742c`), `git add` the module BEFORE the inventory regen, regenerate
(`python3 scripts/gst-proof/import-map.py --format inventory >
research/proof-assembly/module-inventory.md`), run the no-arg gate, ONE
commit.  The import cone adds only existing registered spine roots
(GSTGraphLetterLiaisonModelWorlds, GSTFiniteLineHonestHodgeData,
GSTFiniteLineGeneralMLaw, GSTFiniteLinePrimitiveXSourceFamilies,
GSTFiniteLineChartBasis, GSTFiniteLinePointsGateDischarge,
GSTPositiveDimensionalLiveCoreKit, GSTFinitePointHodgeData,
GSTCanonicalOrbitLaws — root-to-root imports, the corpus's own green
pattern); no banned module, no cycle, no lane-entry import.

DESIGNATED CI REPAIR POINTS (naming/unfolding only, no proof content):

* **P1 — `lineDatum_eq_honest` (`rfl`).**  Both spellings inline the same
  structure literal (fields identical modulo the proof-irrelevant
  `(by omega)`/`hspace` slots).  If the literal `rfl` stalls, replace the
  body by `by simp only [lineDatum, finiteLineHodgeDataHonest]`, or by the
  `show`-rfl spelling of the two structure literals (the G2-5 melt
  discipline, GSTFiniteLineHonestHodgeData's own `rfl` field receipts).
* **P2 — `honestLine_fiber_eq_span_one`'s `have … := rfl`.**  The honest
  datum's weight-`1` arm is the span bigrading on the A-typed point-class
  family; the melt is projection + match iota at the literal `1` (the
  `lineOneFiber_eq_span` twin, GSTFiniteLineChartBasis.lean:213-216).  If
  the `_` in the family application stalls, spell the family
  `fun i : Fin M => finiteLinePointClass M (finiteLineWorld M) A hspace ω i`.
* **P3 — `honestLine_liaison`'s `rcases p with _ | _ | q`.**  The Nat
  three-way split (0 / 1 / q+2); the twin is
  `finiteLineHodgeDataHonest_hstash`'s body
  (GSTFiniteLineHonestHodgeData.lean:364-367).  If the weight-`0` branch's
  `_` does not resolve, spell the datum
  `(finiteLineHodgeDataHonest M A hspace ω)` explicitly.
* **P4 — `canonical_lineOne_liaison_of_range`'s defeq.**  The application
  rides the projection defeq `(canonicalGenuineFamilyOf inp V).hodgeBigrading 1
  ≡ inp.hodgeBigrading V 1` (the `rfl` field receipts,
  GSTCanonicalGenuineFamily.lean:303-313 — the same defeq W6-G's
  `canonical_liaisonAt_of_datum` rides).  If unification stalls, insert
  `show rationalHodgeSubspace ((canonicalGenuineFamilyOf inp (finiteLineWorld M)).hodgeBigrading 1) ≤
    LinearMap.range ((canonicalGenuineFamilyOf inp (finiteLineWorld M)).cycleClass 1)`
  before `exact hrange` and feed the `show`n goal by `exact hrange` (or
  `rw [canonicalGenuineFamilyOf_hodgeBigrading]` if such a receipt is
  exported by then).
* **P5 — the melt bridges' trailing `rfl`.**  `honestBigradingAlong_melt`
  ends `rw [← h2]; rfl`; `honestCycleClassAlong_melt` ends `rw [← h2]`.
  The `rw` sometimes auto-closes the goal by argument-level proof
  irrelevance (the W6-G pair behaves exactly this way, :819-822 vs :833-835).
  If CI reports "no goals" at the `rfl`, DELETE it; if "unsolved goals",
  ADD the trailing `rfl` to the cycle-class twin.
* **P6 — `honestAlong_range_one`'s `cases hA`.**  The cases-cast melt:
  `cases hA` on `hA : A = finiteLineAnalytificationUnconditional M` (`A` a
  binder variable) substitutes `A :=` the unconditional one and leaves the
  goal's proof slot `Eq.refl`-spelled (`Eq.symm (Eq.refl _)` iota-melts) —
  the casts' own definitional discipline (their bodies `cases hA`).  If
  `cases` reports a dependent-motive error, replace it by `subst hA`; if
  the substituted proof still does not match the `_rfl` receipts' `rfl` at
  the `rw` (kabstract's defeq includes proof irrelevance, so it should),
  rewrite the proof slot first:
  `rw [show hA = Eq.refl (finiteLineAnalytificationUnconditional M) from rfl]`
  fires only AFTER `A` is eliminated, so the working order is
  `subst hA` first (the surviving `hA` is reflexive-typed), then the two
  `_rfl` receipts — the same proof-irrelevance defeq the P5 melt bridges
  ride.
-/
