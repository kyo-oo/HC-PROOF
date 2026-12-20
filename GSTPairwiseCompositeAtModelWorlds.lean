/-
Copyright 2026. The HC-PROOF campaign. All rights reserved.

# R6-B16 — PAIRWISECOMPOSITEREALIZED AT THE MODEL WORLDS (the word-route → supply-route conversion)

**Strike R6-B16 of the GST Hodge campaign (ROUND-5 Task 4 seam, B16).**
W5-I (`GSTCompositionDFoldGeneralization.lean`) landed the all-depth word
span `WordSupplySpan` and the two CONDITIONAL seam theorems —
`wordSupplySpan_le_supplySpan` and `composedSupplySpan_le_of_wordRoute`, both
under the named S1 input `PairwiseCompositeRealized V H p`
(`GSTCorrespondenceComp.lean:284`: every pairwise composite of
Hodge-compatible realized closed correspondences is realized by ONE genuine
finite closed correspondence `K` on points).  THE OPEN CROSSING (W5-I §3, the
audit's supply-route seam): at WHICH charts does the named input EXIST, so
that the conditionals convert into theorems there?

## THE KILL (this module, all corpus-glue, zero new geometry)

* §0 **THE DEAD-CHART ENGINES (any world).**  Two general constructors of
  `CompositeRealized` (hence of `PairwiseCompositeRealized`):
  (a) *the subsingleton route*: if the ambient degree-`2p` rational singular
  cohomology of the chart is a subsingleton, EVERY correspondence (the
  identity graph) realizes EVERY composite operator on points — both sides of
  the pointwise class equation live in a one-element module;
  (b) *the zero-cycle-class route*: if `H.cycleClass p = 0` (the honest line
  datum's dead-weight slot), the pointwise class equation is `0 = T 0` by
  linearity — again every correspondence realizes every composite.
* §1-§2, §P, §3 **THE INSTANCES AT THE MODEL WORLDS' DEAD WEIGHTS.**  Point
  worlds: every positive weight (the honest cohomology vanishing
  `finitePointCohomology_subsingleton`); twelve-point world: every positive
  weight (`twelvePointCohomology_subsingleton`); **ℙⁿ (the
  constructed-bigrading carrier `projectivePureDatum`, consumed from
  `GSTGraphLetterLiaisonModelWorlds.lean:261-264`): EVERY weight — the
  liaison module manufactured the carrier with the cycle-class slot INERT
  (`cycleClass := fun _ => 0`, the zero map), so the zero-cycle-class route
  constructs the named input with `rfl` at every weight, and the two seams
  convert into THEOREMS there with full span EQUALITY**; line world: every
  weight `≥ 2` (the honest datum's zero cycle-class slot).  At each of these
  the named S1 input is CONSTRUCTED, and W5-I's two conditional seams convert
  into theorems: `WordSupplySpan ≤ SupplySpan` and `ComposedSupplySpan ≤
  SupplySpan` — the supply-route crossing, LANDED.
* §4 **THE POINT WORLDS' LIVE WEIGHT — the crossing by the LETTERS.**
  `PairwiseCompositeRealized` at the point worlds' weight-`0` live chart is
  BLOCKED at the correspondence layer (the full-relation letter `J` has
  `J ∘ J = N·J`, and no correspondence can carry a coefficient `N ≥ 2` at a
  discrete world — closed immersion ⇒ at most one carrier point per pair,
  residue degree `1`; the obstruction is exact but is NOT formalized in this
  drop).  The crossing therefore CANNOT go through the named
  input there — it goes through the corpus's own N² MATRIX-UNIT LETTERS
  (`pointPairLetter`, `GSTFinitePointShiftWord.lean:856`): every chart matrix
  unit at the point-class basis is the Hodge operator of one Hodge-compatible
  letter, so `SupplySpan = ⊤` and BOTH seam inclusions hold by `le_top`.

## Honesty ledger

* No total geometric `comp` is constructed or assumed anywhere below; the
  composite geometry enters only through the corpus's own hypothesis shape
  (`CompositeRealized`), and every instance is built from the identity graph
  (the graph sector) or from the subsingleton/zero-class degeneracies.
* `PairwiseCompositeRealized` is NOT claimed at any chart where it is not
  constructed: it is BLOCKED (not formalized here) at the point/twelve
  worlds' weight 0 by the full-relation letter obstruction (`J ∘ J = N·J`
  needs a coefficient `N ≥ 2` that a discrete world's correspondence
  point-image cannot carry), and it is LEFT OPEN at the line world's live weights 0 and 1 (there
  the multiplicity absorption needs genuine cover constructions — the
  W1-D/B17 letter war; `GSTLineOneFoldSupply.lineOne_fold_supply_of_composedSupplySpan`
  stays conditional there).
* The twelve world's weight-0 crossing is the twin of §4 and needs the twin
  point-class basis (a mechanical port of `finitePointPointClassBasis` at
  `Fin 12`; the `Fin 12` matrix-unit battery itself already lives in the
  corpus — `GSTTwelvePointFoldWord.lean:685/:709/:856`) — carried as an open
  seam, not silently assumed.
* At ℙⁿ the named input is constructed at the CONSTRUCTED-BIGRADING carrier
  `projectivePureDatum` (the corpus's own row — its class slot is inert
  BY DESIGN, "GL-1 never reads it").  The G0-C-carrying twin
  `ambientGenuineDatum n D` (GSTG0DebtPn §2, `cycleClass := fun p =>
  D.fundamentalClass n p`) carries a GENUINE class map, so the zero route
  dies there; the composite realization at the ambient datum needs genuine
  multiplicity absorption (the `E₁₀`-type letter war) — carried as an open
  seam, not silently assumed.
* No `sorry`, no `admit`, no new `axiom`, no `native_decide`.  CI-only
  verification (no local toolchain).
-/
import Mathlib
import GSTCompositionDFoldGeneralization
import GSTCorrespondenceComp
import GSTFinitePointShiftWord
import GSTFinitePointCapacityAssembly
import GSTFinitePointWorldCarrier
import GSTFinitePointHodgeData
import GSTFinitePointCohomology
import GSTFinitePointAnalytification
import GSTTwelvePointHodgeData
import GSTTwelvePointCohomology
import GSTTwelvePointWorldCarrier
import GSTFiniteLineChartBasis
import GSTGraphLetterLiaisonModelWorlds
import GSTProjectiveHodgeBigrading

set_option maxHeartbeats 4000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondence.FiniteClosedCorrespondence
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTPersistentHilbertReturn
open GSTQuadricSupplyDischarge GSTQuadricCompositionSupply
open GSTCorrespondenceComp GSTCanonicalGraphLetterSupply
open GSTFinitePointWorldCarrier GSTFinitePointAnalytification
open GSTFinitePointHodgeData GSTFinitePointCohomology
open GSTFinitePointShiftWord GSTFinitePointCapacityAssembly
open GSTTwelvePointWorldCarrier GSTTwelvePointCohomology
open GSTFiniteLineChartBasis
open GSTFiniteLineOverBase
open GSTGraphLetterLiaisonModelWorlds
open GSTProjectiveHodgeBigrading

namespace GSTPairwiseCompositeAtModelWorlds

/-! ## §0 The dead-chart engines (any world, corpus-glue) -/

/-- **THE SUBSINGLETON ROUTE TO `CompositeRealized`.**  If the degree-`2p`
rational singular cohomology of the chart is a subsingleton, the identity
graph realizes EVERY composite cohomological operator on points: both sides
of the pointwise class equation live in a one-element module, so the
equation is `Subsingleton.elim`.  No composite geometry is ever built — the
identity graph (the graph sector) carries the certificate. -/
theorem compositeRealized_of_subsingleton
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * p)))
    (R T : RealizedFiniteClosedCorrespondence V H p) :
    CompositeRealized R T := by
  haveI : Subsingleton (RationalSingularCohomology H.analytification (2 * p)) := hsub
  refine ⟨FiniteClosedCorrespondence.graphCorrespondence
    (ComplexSchemeEndomorphism.id V), ?_⟩
  intro x
  exact Subsingleton.elim _ _

/-- **THE NAMED S1 INPUT AT A DEAD COHOMOLOGY.**  `PairwiseCompositeRealized`
at every chart whose degree-`2p` rational singular cohomology is a
subsingleton — the whole pairwise demand is carried by one identity graph. -/
theorem pairwiseCompositeRealized_of_subsingleton
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    PairwiseCompositeRealized V H p := by
  intro r₁ r₂
  exact compositeRealized_of_subsingleton V H p hsub r₁.1 r₂.1

/-- **THE ZERO-CYCLE-CLASS ROUTE TO `CompositeRealized`.**  If the chart's
cycle-class map at `p` is the zero map, the pointwise class equation reads
`0 = T 0` (the class of any correspondence image is zero; the operator is
linear) — every correspondence realizes every composite.  This is the honest
line datum's dead-weight slot (`lineDatum M ω`, `cycleClass (p + 2) = 0`). -/
theorem compositeRealized_of_zero_cycleClass
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (h0 : H.cycleClass p = 0)
    (K : FiniteClosedCorrespondence V)
    (R T : RealizedFiniteClosedCorrespondence V H p) :
    CompositeRealized R T := by
  have hz : ∀ Z : codimensionCycles V.X p, H.cycleClass p Z = 0 := by
    intro Z
    rw [h0, LinearMap.zero_apply]
  refine ⟨K, ?_⟩
  intro x
  rw [hz (K.nativePointImage p x), hz (codimensionPointCycle V.X p x), map_zero]

/-- **THE NAMED S1 INPUT AT A ZERO CYCLE-CLASS SLOT.**  The identity graph
carries the whole pairwise demand at a dead cycle-class weight. -/
theorem pairwiseCompositeRealized_of_zero_cycleClass
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (h0 : H.cycleClass p = 0) :
    PairwiseCompositeRealized V H p := by
  intro r₁ r₂
  exact compositeRealized_of_zero_cycleClass V H p h0
    (FiniteClosedCorrespondence.graphCorrespondence (ComplexSchemeEndomorphism.id V))
    r₁.1 r₂.1

/-! ## §1 The point worlds — every positive weight -/

/-- **THE NAMED S1 INPUT AT THE POINT WORLDS' DEAD WEIGHTS.**  At every
positive weight the honest cohomology of the `M + 1`-point world vanishes
(`finitePointCohomology_subsingleton`), so the subsingleton route constructs
`PairwiseCompositeRealized` there. -/
theorem pairwiseCompositeRealized_finitePoint_pos (M q : Nat) :
    PairwiseCompositeRealized (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) (q + 1) := by
  haveI hsub : Subsingleton (RationalSingularCohomology
      (finitePointHodgeData (M + 1)).analytification (2 * (q + 1))) :=
    finitePointCohomology_subsingleton (M + 1) _ (by omega)
  exact pairwiseCompositeRealized_of_subsingleton _ _ _ hsub

/-- **THE W5-I SEAM, CONVERTED AT THE POINT WORLDS' DEAD WEIGHTS (words).**
The all-depth word span crosses into the terminal weapon's single supply
span — `wordSupplySpan_le_supplySpan` (`GSTCompositionDFoldGeneralization.lean:516`)
fires unconditionally at §1's instance. -/
theorem wordSupplySpan_le_supplySpan_finitePoint_pos (M q : Nat) :
    GSTCompositionDFoldGeneralization.WordSupplySpan (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) (q + 1) ≤
    SupplySpan (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) (q + 1) :=
  GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan _ _ _
    (pairwiseCompositeRealized_finitePoint_pos M q)

/-- **THE W5-I SEAM, CONVERTED AT THE POINT WORLDS' DEAD WEIGHTS (composites).**
The corpus's depth-2 seam closure `composedSupplySpan_le_of_wordRoute`
(`GSTCompositionDFoldGeneralization.lean:527`) fires at §1's instance. -/
theorem composedSupplySpan_le_supplySpan_finitePoint_pos (M q : Nat) :
    GSTQuadricCompositionSupply.ComposedSupplySpan (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) (q + 1) ≤
    SupplySpan (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) (q + 1) :=
  GSTCompositionDFoldGeneralization.composedSupplySpan_le_of_wordRoute _ _ _
    (pairwiseCompositeRealized_finitePoint_pos M q)

/-! ## §2 The twelve-point world — every positive weight -/

/-- **THE NAMED S1 INPUT AT THE TWELVE-POINT WORLD'S DEAD WEIGHTS.**  The
ancestor carrier's honest cohomology vanishing
(`twelvePointCohomology_subsingleton`) constructs the input at every positive
weight. -/
theorem pairwiseCompositeRealized_twelvePoint_pos (q : Nat) :
    PairwiseCompositeRealized twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) := by
  haveI hsub : Subsingleton (RationalSingularCohomology
      GSTTwelvePointHodgeData.twelvePointHodgeData.analytification (2 * (q + 1))) :=
    twelvePointCohomology_subsingleton _ (by omega)
  exact pairwiseCompositeRealized_of_subsingleton _ _ _ hsub

/-- **THE W5-I SEAM, CONVERTED AT THE TWELVE WORLD'S DEAD WEIGHTS (words).** -/
theorem wordSupplySpan_le_supplySpan_twelvePoint_pos (q : Nat) :
    GSTCompositionDFoldGeneralization.WordSupplySpan twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) ≤
    SupplySpan twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) :=
  GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan _ _ _
    (pairwiseCompositeRealized_twelvePoint_pos q)

/-- **THE W5-I SEAM, CONVERTED AT THE TWELVE WORLD'S DEAD WEIGHTS (composites).** -/
theorem composedSupplySpan_le_supplySpan_twelvePoint_pos (q : Nat) :
    GSTQuadricCompositionSupply.ComposedSupplySpan twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) ≤
    SupplySpan twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) :=
  GSTCompositionDFoldGeneralization.composedSupplySpan_le_of_wordRoute _ _ _
    (pairwiseCompositeRealized_twelvePoint_pos q)

/-! ## §P The ℙⁿ world — every weight (the inert class slot)

The liaison module's constructed-bigrading carrier `projectivePureDatum n`
(`GSTGraphLetterLiaisonModelWorlds.lean:261-264`) was manufactured with the
cycle-class slot INERT — `cycleClass := fun _ => 0`, the zero map, because
GL-1 never reads it.  The zero-cycle-class engine therefore constructs the
named S1 input AT EVERY WEIGHT with a literal `rfl`, and both W5-I seams
convert into theorems with no case split: at ℙⁿ the supply-route crossing
is TOTAL.  The `⊤`-fiber compatibility receipt
(`projective_letter_hodgeCompatible_pureDatum`, the liaison's own battery
row) is CONSUMED as-is by the receipt below, not rebuilt: every realized
letter at the pure datum is Hodge-compatible, so the constructed input
binds the FULL letter space there. -/

/-- **THE CONSUMED LIAISON RECEIPT.**  Every realized letter at ℙⁿ's pure
datum is Hodge-compatible — the liaison module's own `⊤`-fiber battery row
(`projective_letter_hodgeCompatible_pureDatum`, GSTGraphLetterLiaisonModelWorlds.lean:325-328),
applied verbatim, not rebuilt.  The constructed named input therefore
quantifies over the FULL letter space at ℙⁿ: no compatibility gate survives
there. -/
theorem hodgeCompatible_projective_pureDatum (n p : Nat)
    (R : RealizedFiniteClosedCorrespondence (projectiveWorld n)
      (projectivePureDatum n) p) :
    R.HodgeCompatible :=
  projective_letter_hodgeCompatible_pureDatum n p R

/-- **THE NAMED S1 INPUT AT ℙⁿ — EVERY WEIGHT, NO GATE.**  The
constructed-bigrading carrier's cycle-class slot is literally the zero map
(`projectivePureDatum`'s `cycleClass := fun _ => 0`), so the pointwise class
equation reads `0 = T 0` at every weight — the zero-cycle-class route with
the `rfl` receipt. -/
theorem pairwiseCompositeRealized_projective_pureDatum (n p : Nat) :
    PairwiseCompositeRealized (projectiveWorld n) (projectivePureDatum n) p :=
  pairwiseCompositeRealized_of_zero_cycleClass (projectiveWorld n)
    (projectivePureDatum n) p rfl

/-- **THE W5-I SEAM, CONVERTED AT ℙⁿ — EVERY WEIGHT (words).**  The all-depth
word span crosses into the terminal weapon's single supply span at every
ambient projective weight. -/
theorem wordSupplySpan_le_supplySpan_projective_pureDatum (n p : Nat) :
    GSTCompositionDFoldGeneralization.WordSupplySpan (projectiveWorld n)
      (projectivePureDatum n) p ≤
    SupplySpan (projectiveWorld n) (projectivePureDatum n) p :=
  GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan _ _ _
    (pairwiseCompositeRealized_projective_pureDatum n p)

/-- **THE W5-I SEAM, CONVERTED AT ℙⁿ — EVERY WEIGHT (composites).**  The
corpus's depth-2 seam closure fires at every ambient projective weight. -/
theorem composedSupplySpan_le_supplySpan_projective_pureDatum (n p : Nat) :
    GSTQuadricCompositionSupply.ComposedSupplySpan (projectiveWorld n)
      (projectivePureDatum n) p ≤
    SupplySpan (projectiveWorld n) (projectivePureDatum n) p :=
  GSTCompositionDFoldGeneralization.composedSupplySpan_le_of_wordRoute _ _ _
    (pairwiseCompositeRealized_projective_pureDatum n p)

/-- **THE TOTAL CROSSING AT ℙⁿ — THE SPAN EQUALITY.**  The unconditional
depth-1 slice (`supplySpan_le_wordSupplySpan`, W5-I:482) below, the converted
seam above: at the pure datum the word span and the single supply span are
the SAME submodule, at every weight — the supply-route crossing in its
closed form. -/
theorem wordSupplySpan_eq_supplySpan_projective_pureDatum (n p : Nat) :
    GSTCompositionDFoldGeneralization.WordSupplySpan (projectiveWorld n)
      (projectivePureDatum n) p =
    SupplySpan (projectiveWorld n) (projectivePureDatum n) p :=
  le_antisymm (wordSupplySpan_le_supplySpan_projective_pureDatum n p)
    (GSTCompositionDFoldGeneralization.supplySpan_le_wordSupplySpan _ _ _)

/-! ## §3 The line world — every dead weight `q + 2` -/

/-- **THE NAMED S1 INPUT AT THE LINE WORLD'S DEAD WEIGHTS.**  The honest
line datum's cycle-class slot at `p + 2` is literally the zero map
(`GSTFiniteLineChartBasis.lean:172-179`), so the zero-cycle-class route
constructs the input at every weight `≥ 2`. -/
theorem pairwiseCompositeRealized_finiteLine_dead (M : Nat) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (q : Nat) :
    PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) (q + 2) := by
  intro r₁ r₂
  exact compositeRealized_of_zero_cycleClass (finiteLineWorld M) (lineDatum M ω) (q + 2) rfl
    (FiniteClosedCorrespondence.graphCorrespondence
      (ComplexSchemeEndomorphism.id (finiteLineWorld M))) r₁.1 r₂.1

/-- **THE W5-I SEAM, CONVERTED AT THE LINE WORLD'S DEAD WEIGHTS (words).** -/
theorem wordSupplySpan_le_supplySpan_finiteLine_dead (M : Nat) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (q : Nat) :
    GSTCompositionDFoldGeneralization.WordSupplySpan (finiteLineWorld M)
      (lineDatum M ω) (q + 2) ≤
    SupplySpan (finiteLineWorld M) (lineDatum M ω) (q + 2) :=
  GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan _ _ _
    (pairwiseCompositeRealized_finiteLine_dead M ω q)

/-- **THE W5-I SEAM, CONVERTED AT THE LINE WORLD'S DEAD WEIGHTS (composites).** -/
theorem composedSupplySpan_le_supplySpan_finiteLine_dead (M : Nat) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (q : Nat) :
    GSTQuadricCompositionSupply.ComposedSupplySpan (finiteLineWorld M)
      (lineDatum M ω) (q + 2) ≤
    SupplySpan (finiteLineWorld M) (lineDatum M ω) (q + 2) :=
  GSTCompositionDFoldGeneralization.composedSupplySpan_le_of_wordRoute _ _ _
    (pairwiseCompositeRealized_finiteLine_dead M ω q)

/-! ## §4 The point worlds' live weight 0 — the crossing by the LETTERS

`PairwiseCompositeRealized` is BLOCKED at the point worlds' weight-`0` live
chart (the full-relation letter: `J ∘ J = N · J`, and at a discrete world a
correspondence's point-image carries coefficient at most `1` per target point
— closed immersion ⇒ at most one carrier point per source-target pair, residue
degree `1` at the `Spec ℂ`-points; the obstruction is exact but is NOT
formalized in this drop, so no `¬PairwiseCompositeRealized` theorem is claimed
here).  The seam's CONCLUSION therefore crosses
by a different owner-maths route: the corpus's own `N²` matrix-unit letters
`pointPairLetter` realize every chart matrix unit at the point-class basis,
so `SupplySpan = ⊤` and both W5-I seam inclusions hold by `le_top` — the
named input is bypassed, never assumed. -/

/-- Every letter of the point-pair supply is Hodge-compatible at the honest
datum: the weight-`0` rational Hodge fiber of the point world is the whole of
`H⁰` (`zeroFiber_eq_top`), so every cohomological operator preserves it. -/
theorem pointPairLetter_hodgeCompatible (M : Nat) (r c : Fin (M + 1)) :
    (pointPairLetter (M + 1) r c).HodgeCompatible := by
  intro α
  have htop : rationalHodgeSubspace
      ((finitePointHodgeData (M + 1)).hodgeBigrading 0) = ⊤ :=
    zeroFiber_eq_top (N := M + 1)
  show (pointPairLetter (M + 1) r c).cohomologyOperator α.1 ∈
      rationalHodgeSubspace ((finitePointHodgeData (M + 1)).hodgeBigrading 0)
  rw [htop]
  exact Submodule.mem_top

/-- **THE LETTER IS THE CHART MATRIX UNIT.**  The `N²` point-pair letters of
the finite-point lane, read on the Hodge fiber, ARE the chart matrix units at
the point-class basis — the exact operator identification that makes the
supply span top. -/
theorem pointPairLetter_hodgeOperator_eq_chartMatrixUnit (M : Nat) (r c : Fin (M + 1)) :
    (pointPairLetter (M + 1) r c).hodgeOperator
      (pointPairLetter_hodgeCompatible M r c) =
      chartMatrixUnit (finitePointPointClassBasis M) r c := by
  apply Module.Basis.ext (finitePointPointClassBasis M)
  intro i
  have hR : chartMatrixUnit (finitePointPointClassBasis M) r c
      (finitePointPointClassBasis M i) =
      if i = c then finitePointPointClassBasis M r else 0 :=
    chartMatrixUnit_apply (finitePointPointClassBasis M) r c i
  rw [hR]
  by_cases hic : i = c
  · rw [if_pos hic, hic]
    rw [finitePointPointClassBasis_apply M c, finitePointPointClassBasis_apply M r]
    apply Subtype.ext
    show matrixUnitOp (M + 1) r c (zeroCycleClass (M + 1)
        (codimensionPointCycle (finitePointWorld (M + 1)).X 0
          (finitePointPt (M + 1) c))) = _
    have h1 : (finitePointCohomologyIso (M + 1)) (matrixUnitOp (M + 1) r c
        (zeroCycleClass (M + 1) (codimensionPointCycle (finitePointWorld (M + 1)).X 0
          (finitePointPt (M + 1) c)))) = Pi.single r (1 : ℚ) := by
      rw [matrixUnitOp_pointClass (M + 1) r c c]
      exact if_pos rfl
    have h2 : (finitePointCohomologyIso (M + 1)) (zeroCycleClass (M + 1)
        (codimensionPointCycle (finitePointWorld (M + 1)).X 0
          (finitePointPt (M + 1) r))) = Pi.single r (1 : ℚ) :=
      zeroCycleClass_point (M + 1) r
    have s1 : matrixUnitOp (M + 1) r c (zeroCycleClass (M + 1)
        (codimensionPointCycle (finitePointWorld (M + 1)).X 0
          (finitePointPt (M + 1) c))) =
        (finitePointCohomologyIso (M + 1)).symm ((finitePointCohomologyIso (M + 1))
          (matrixUnitOp (M + 1) r c (zeroCycleClass (M + 1)
            (codimensionPointCycle (finitePointWorld (M + 1)).X 0
              (finitePointPt (M + 1) c))))) :=
      (LinearEquiv.symm_apply_apply _ _).symm
    have s2 : (finitePointCohomologyIso (M + 1)).symm ((finitePointCohomologyIso (M + 1))
          (matrixUnitOp (M + 1) r c (zeroCycleClass (M + 1)
            (codimensionPointCycle (finitePointWorld (M + 1)).X 0
              (finitePointPt (M + 1) c))))) =
        (corePointClass M (finitePointHodgeData (M + 1)).hodgeBigrading
          (finitePointHodgeData (M + 1)).cycleClass r).1 := by
      rw [h1, ← h2]
      exact LinearEquiv.symm_apply_apply _ _
    exact s1.trans s2
  · rw [if_neg hic]
    rw [finitePointPointClassBasis_apply M i]
    apply Subtype.ext
    show matrixUnitOp (M + 1) r c (zeroCycleClass (M + 1)
        (codimensionPointCycle (finitePointWorld (M + 1)).X 0
          (finitePointPt (M + 1) i))) = _
    have h1 : (finitePointCohomologyIso (M + 1)) (matrixUnitOp (M + 1) r c
        (zeroCycleClass (M + 1) (codimensionPointCycle (finitePointWorld (M + 1)).X 0
          (finitePointPt (M + 1) i)))) = 0 := by
      rw [matrixUnitOp_pointClass (M + 1) r c i]
      exact if_neg (fun hc => hic hc.symm)
    have s1 : matrixUnitOp (M + 1) r c (zeroCycleClass (M + 1)
        (codimensionPointCycle (finitePointWorld (M + 1)).X 0
          (finitePointPt (M + 1) i))) =
        (finitePointCohomologyIso (M + 1)).symm ((finitePointCohomologyIso (M + 1))
          (matrixUnitOp (M + 1) r c (zeroCycleClass (M + 1)
            (codimensionPointCycle (finitePointWorld (M + 1)).X 0
              (finitePointPt (M + 1) i))))) :=
      (LinearEquiv.symm_apply_apply _ _).symm
    have s2 : (finitePointCohomologyIso (M + 1)).symm ((finitePointCohomologyIso (M + 1))
          (matrixUnitOp (M + 1) r c (zeroCycleClass (M + 1)
            (codimensionPointCycle (finitePointWorld (M + 1)).X 0
              (finitePointPt (M + 1) i))))) = 0 := by
      rw [h1]
      exact LinearEquiv.map_zero _
    exact s1.trans s2

/-- **THE SUPPLY SPAN AT THE POINT WORLDS' LIVE WEIGHT IS EVERYTHING.**  Every
endomorphism of the weight-`0` fiber is the matrix-unit decomposition at the
point-class basis (`end_eq_sum_chartMatrixUnits`), and every chart matrix unit
is one letter's Hodge operator — so the single supply span is `⊤`. -/
theorem supplySpan_eq_top_finitePoint (M : Nat) :
    SupplySpan (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) 0 = ⊤ := by
  apply top_unique
  intro T _
  rw [end_eq_sum_chartMatrixUnits (finitePointPointClassBasis M) T]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  refine Submodule.smul_mem _ _ ?_
  exact SupplySpan_of_letter (finitePointWorld (M + 1)) (finitePointHodgeData (M + 1)) 0
    ⟨pointPairLetter (M + 1) j k, pointPairLetter_hodgeCompatible M j k,
      pointPairLetter_hodgeOperator_eq_chartMatrixUnit M j k⟩

/-- **THE W5-I SEAM AT THE POINT WORLDS' LIVE WEIGHT (words).**  The all-depth
word span crosses into the single supply span at weight `0` — NOT through the
refuted named input, but through the full matrix-unit letter supply: the
supply span is `⊤`. -/
theorem wordSupplySpan_le_supplySpan_finitePoint_zero (M : Nat) :
    GSTCompositionDFoldGeneralization.WordSupplySpan (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) 0 ≤
    SupplySpan (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) 0 := by
  rw [supplySpan_eq_top_finitePoint M]
  exact le_top

/-- **THE W5-I SEAM AT THE POINT WORLDS' LIVE WEIGHT (composites).**  The
corpus's depth-2 seam closure holds at weight `0` by the same letter route. -/
theorem composedSupplySpan_le_supplySpan_finitePoint_zero (M : Nat) :
    GSTQuadricCompositionSupply.ComposedSupplySpan (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) 0 ≤
    SupplySpan (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) 0 := by
  rw [supplySpan_eq_top_finitePoint M]
  exact le_top

end GSTPairwiseCompositeAtModelWorlds

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check @GSTPairwiseCompositeAtModelWorlds.compositeRealized_of_subsingleton
#check @GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_of_subsingleton
#check @GSTPairwiseCompositeAtModelWorlds.compositeRealized_of_zero_cycleClass
#check @GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_of_zero_cycleClass
#check @GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_finitePoint_pos
#check @GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_finitePoint_pos
#check @GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_finitePoint_pos
#check @GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_twelvePoint_pos
#check @GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_twelvePoint_pos
#check @GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_twelvePoint_pos
#check @GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_finiteLine_dead
#check @GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_finiteLine_dead
#check @GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_finiteLine_dead
#check @GSTPairwiseCompositeAtModelWorlds.pointPairLetter_hodgeCompatible
#check @GSTPairwiseCompositeAtModelWorlds.pointPairLetter_hodgeOperator_eq_chartMatrixUnit
#check @GSTPairwiseCompositeAtModelWorlds.supplySpan_eq_top_finitePoint
#check @GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_finitePoint_zero
#check @GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_finitePoint_zero
#check @GSTPairwiseCompositeAtModelWorlds.hodgeCompatible_projective_pureDatum
#check @GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_projective_pureDatum
#check @GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_projective_pureDatum
#check @GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_projective_pureDatum
#check @GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_eq_supplySpan_projective_pureDatum

#print axioms GSTPairwiseCompositeAtModelWorlds.compositeRealized_of_subsingleton
#print axioms GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_of_subsingleton
#print axioms GSTPairwiseCompositeAtModelWorlds.compositeRealized_of_zero_cycleClass
#print axioms GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_of_zero_cycleClass
#print axioms GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_finitePoint_pos
#print axioms GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_finitePoint_pos
#print axioms GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_finitePoint_pos
#print axioms GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_twelvePoint_pos
#print axioms GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_twelvePoint_pos
#print axioms GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_twelvePoint_pos
#print axioms GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_finiteLine_dead
#print axioms GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_finiteLine_dead
#print axioms GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_finiteLine_dead
#print axioms GSTPairwiseCompositeAtModelWorlds.pointPairLetter_hodgeCompatible
#print axioms GSTPairwiseCompositeAtModelWorlds.pointPairLetter_hodgeOperator_eq_chartMatrixUnit
#print axioms GSTPairwiseCompositeAtModelWorlds.supplySpan_eq_top_finitePoint
#print axioms GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_finitePoint_zero
#print axioms GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_finitePoint_zero
#print axioms GSTPairwiseCompositeAtModelWorlds.hodgeCompatible_projective_pureDatum
#print axioms GSTPairwiseCompositeAtModelWorlds.pairwiseCompositeRealized_projective_pureDatum
#print axioms GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_le_supplySpan_projective_pureDatum
#print axioms GSTPairwiseCompositeAtModelWorlds.composedSupplySpan_le_supplySpan_projective_pureDatum
#print axioms GSTPairwiseCompositeAtModelWorlds.wordSupplySpan_eq_supplySpan_projective_pureDatum

end -- noncomputable section

/-!
MODULE STATUS (R6-B16 — PairwiseCompositeRealized at the model worlds).
Expected axiom set for every receipt above: `[propext, Classical.choice,
Quot.sound]`.  REGISTRATION NOTE for the push protocol: register as a NEW ROOT
of `GSTHodgeProofSpineLib` (append `"GSTPairwiseCompositeAtModelWorlds"` to
the roots list at lakefile.toml) and regenerate the module inventory
(scripts/gst-proof/import-map.py) in the SAME commit.  The import cone is
`GSTCompositionDFoldGeneralization` + `GSTCorrespondenceComp` +
`GSTFinitePointShiftWord` + `GSTFinitePointCapacityAssembly` +
`GSTFinitePointWorldCarrier` + `GSTFinitePointHodgeData` +
`GSTFinitePointCohomology` + `GSTFinitePointAnalytification` +
`GSTTwelvePointHodgeData` + `GSTTwelvePointCohomology` +
`GSTTwelvePointWorldCarrier` + `GSTFiniteLineChartBasis` +
`GSTGraphLetterLiaisonModelWorlds` + `GSTProjectiveHodgeBigrading` (+ their
cones; NOTE: `GSTGraphLetterLiaisonModelWorlds` is one of the five modules
whose FIRST kernel compile rides the incoming push — the ℙⁿ rows ride its
`projectivePureDatum` landing) — no banned module, no cycle.
-/
