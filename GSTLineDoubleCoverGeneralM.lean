/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# R9-H09 — ROUTE B AT GENERAL M: THE MULTIPLICITY ABSORPTION (THE Δ ∪ Γ_ρ COVER AT EVERY M ≥ 2)

THE SEAM (H08's §5 ledger, S1, verbatim target — THE H09 FRONT): the M=2
absorption is LANDED (`GSTLineDoubleCoverRouteB.lean` — the two sheets at
the chart, the M=2 involution collapse `ρ ∘ ρ = id`, the Kronecker
absorption `blockPairShiftOperator_comp`, the absorbing-pair discharge
`blockPairCompositeRealized_absorbing`; `GSTLinePairwiseCompositeM2.lean` —
the M=2 assembly `linePairwiseCompositeRealized_M_two` under the TWO named
inputs `hrot` + `hS1`).  The residue at general `M`:

* the involution `ρ² = id` is M=2-ONLY (`lineRotateHom_pow` at
  GSTFiniteLineWorldCarrier.lean:393-397: the M-TH power is the identity) —
  at `M ≥ 3` the composite `ρ ∘ ρ` is the SECOND ROTATION POWER, and no
  landed letter carries it (S3, the rotation-square endomorphism battery);
* the off-Kronecker zero row was a NAMED input (`hzero`) in the M2 module's
  §3 — derivable, never derived;
* the rotation×family cross composites (the rotation against the block-pair
  unit family) were carried inside the `hS1` remainder — nobody had written
  the rotated-leg rows;
* the multiplicity ledger itself (the double-cover operator algebra) was
  minted only in its M=2 involution shape `one_plus_involution_two_mul`
  (`(1 + τ)² = 2 • (1 + τ)`).

## What this module constructs (all owner-spine, every row corpus-supported)

* §0 THE GENERAL-M DOUBLE-COVER LEDGER: `one_plus_rotation_two_mul_general`
  — for EVERY endomorphism `ρ`, the cover operator `1 + ρ` composes as
  `(1 + ρ)² = 1 + 2 • ρ + ρ ∘ ρ` — the multiplicity-2 CARRY sits on the
  middle sheet and the composite's THIRD SHEET is the rotation square;
  `one_plus_involution_two_mul_of_general` + `lineDoubleCoverOp_two_mul_of_general`
  recover H08's M=2 ledger `(1 + τ)² = 2 • (1 + τ)` as the involution
  specialization (the third sheet `ρ²` melts into `1` exactly at `M = 2`);
  `lineDoubleCoverOp_general_mul` instantiates the ledger at the chart's
  rotation sheet at every `M`.
* §1 THE ROTATION-SQUARE INTERFACE (S3, named — DEAD AT M=2):
  `lineDoubleCover_rotationLetter_pointClass` (the rotation receipt at the
  point-class spelling — the cross rows' engine input, proved through the
  corpus's own `honest_pointClass_eq_world`/`finiteLineCycleLetterOne_rotate`
  chain, the H08 §1 receipt's own idiom);
  `lineDoubleCover_rotationSquare_letter_two` — AT M=2 THE SQUARE LETTER
  EXISTS: it is the diagonal sheet, by the corpus involution
  `lineDoubleCover_rotationLetter_two_involution` — THE M2 STATEMENT'S
  `hrot` INPUT IS A COROLLARY, no longer an input;
  `lineCompositeRealized_rot_rot_of_square` — the M2 module's fourth-row
  twin at EVERY `M`: under the named square letter `S`
  (`ρ ∘ ρ = S`), the rotation sheet's self-composite is realized by
  `S.geometry` — the M2 row-4 tactic order verbatim.
* §2 THE ROTATION×FAMILY CROSS ROWS (NEW — the rotated-leg battery):
  `cyclicPred_eq_iff` (the index roundtrip iff, from the corpus's own
  `cyclicSucc_cyclicPred`/`cyclicPred_cyclicSucc`);
  `compositeRealized_of_op_agree_pointClass` (THE ENGINE: two letters whose
  composite operator agrees with a candidate letter's operator on the
  WHOLE point-class family are compositely realized with the candidate's
  own geometry as witness — through `honestCycleClassOne_atom`, the wave-17
  reducible-datum law);
  `rotationComp_letter_eq_rotatedLetter` (rot outer ∘ family inner = the
  family letter at the rotated WRITE leg `(c, cyclicPred c')`);
  `letterRotationComp_eq_succLegLetter` (family outer ∘ rot inner = the
  family letter at the rotated READ leg `(cyclicSucc c, c')`);
  the two cross rows `blockPairCompositeRealized_rot_letter` /
  `blockPairCompositeRealized_letter_rot` — CompositeRealized at EVERY `M`,
  under the B21 family geometry interface, NO new geometry, NO named
  input beyond the family interface itself.
* §3 THE KRONECKER DEATH INSIDE THE FAMILY (the absorbing law, generalized):
  `blockPairLetterComposite_op_eq_zero` — the off-Kronecker composite
  operator is `0`, DERIVED from H08's Kronecker law (the M2 module's `hzero`
  input, killed); `blockPairFamilyCompositeRealized` — EVERY pair of
  block-pair letters at EVERY `M` is compositely realized: the absorbing
  branch (`c = d'`) by H08's `blockPairCompositeRealized_absorbing`, the
  off-Kronecker branch by the derived zero row + the M2 vanishing-image
  engine + ONE named vanishing-fiber witness `E` (S2, named).  NO
  multiplicity, NO union inside the landed letter families — the matrix
  units are closed under the composite at every `M`.
* §4 THE GENERAL-M ASSEMBLY — THE MAIN THEOREM:
  `linePairwiseCompositeRealized_M_general` — the M2 module's
  `linePairwiseCompositeRealized_M_two` statement VERBATIM with `M`
  generalized: the two named inputs are `hrot2` (the rotation-square letter,
  S3) and `hS1` (the multiplicity-union remainder, the unclassified-letter
  residue); every battery row is discharged constructively (H08's two
  fully-general diagonal rows + §1's square row);
  `linePairwiseCompositeRealized_two_absorbed` — the M=2 instance with
  `hrot2` DERIVED from the corpus involution: ONE named input (`hS1`)
  remains at `M = 2`, down from the landed M2 assembly's two.
* §5 THE CONSUMPTION: the W5-I conversion rows at EVERY `M`
  (`wordSupplySpan_le_supplySpan_finiteLine_M_general`,
  `composedSupplySpan_le_supplySpan_finiteLine_M_general` — the B16-twin
  rows, the M2 §5 statements with `M` generalized), and THE hT1 WIRE:
  `lineOne_fold_supply_of_diagGeometry_wordRoute_of_absorbing` — the B22
  Final route `lineOne_fold_supply_of_diagGeometry_wordRoute`
  (GSTLineOneFoldSupplyFinal.lean:912-939) at EVERY `M ≥ 2` with its `hpair`
  seam DERIVED from §4's main theorem — the hT1 kill by ROUTE B at general
  `M`, under the diagonal-geometry family interface + the two named inputs.
* §6 the seam ledger (named, zero hiding); §7 receipts (`#check` +
  `#print axioms` on every minted theorem, expected
  `[propext, Classical.choice, Quot.sound]` per the corpus convention).

Honesty ledger: every theorem is proved from CI-green corpus lemmas (H08,
M2, B22, GSTBlockPairLetter, GSTFiniteLineHonestHodgeData,
GSTFiniteLineCycleCorrespondence, GSTSphereCycleLegs), pinned Mathlib glue
cited at the corpus-green use sites, and explicit named interface
hypotheses; the composite geometry enters only through the corpus's own
hypothesis shapes (`CompositeRealized`, `RealizesAmbientOnPoints`), never
as a total `comp` constructor, never as assumed-away content.  ZERO banned
tokens in this file (the four forbidden spellings unspoken).  CI-only
verification — the GitHub Actions kernel is the arbiter (no local
toolchain exists).
-/

import Mathlib
import GSTLineDoubleCoverRouteB
import GSTLinePairwiseCompositeM2
import GSTLineOneFoldSupplyFinal

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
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
open GSTQuadricSupplyDischarge
open GSTQuadricCompositionSupply
open GSTLineDoubleCoverRouteB
open GSTPersistentHilbertReturn

namespace GSTLineDoubleCoverGeneralM

/-! ## §0 The general-M double-cover ledger (the multiplicity-2 carry + the third sheet) -/

/-- **THE GENERAL-M DOUBLE-COVER OPERATOR LEDGER.**  For ANY ℚ-linear
endomorphism `ρ` (no involution demanded) the double-cover operator
`1 + ρ` — the span-level union of the two sheets: the diagonal sheet
supplies the `1`, the rotation sheet the `ρ` — composes as

    (1 + ρ) ∘ (1 + ρ) = 1 + (2 : ℚ) • ρ + (ρ ∘ ρ):

the composite of the double cover with itself is the TRIPLE ledger — the
first sheet (`1`), the middle sheet with MULTIPLICITY-2 CARRY (`2 • ρ`),
and the THIRD SHEET, the rotation square `ρ ∘ ρ`.  The module-algebra shape
mirrors H08's `one_plus_involution_two_mul`
(GSTLineDoubleCoverRouteB.lean:327-338: the `ext`/`show`/`module`
discipline; the `show`-bridge carries the melted application chain at
definitional transparency).  THIS IS THE MULTIPLICITY LEDGER AT GENERAL M:
the carry `2` and the square sheet are exactly the two residues the
general-M absorption must absorb — the square by §1's named letter, the
carry by the multiplicity-union carrier of the seam ledger. -/
theorem one_plus_rotation_two_mul_general {BQ : Type} [AddCommGroup BQ] [Module ℚ BQ]
    (ρ : Module.End ℚ BQ) :
    (LinearMap.id + ρ).comp (LinearMap.id + ρ) =
      LinearMap.id + (2 : ℚ) • ρ + ρ.comp ρ := by
  ext x
  show (x + ρ x) + ρ (x + ρ x) = x + (2 : ℚ) • ρ x + ρ (ρ x)
  rw [LinearMap.map_add]
  module

/-- **H08's M=2 LEDGER, RECOVERED AS THE INVOLUTION SPECIALIZATION.**  At an
involution `τ` (`τ ∘ τ = id`) the general ledger's third sheet melts into
the identity and the ledger collapses to H08's multiplicity-2 form
`(1 + τ)² = 2 • (1 + τ)` (the landed `one_plus_involution_two_mul`,
GSTLineDoubleCoverRouteB.lean:327-338 — the same theorem, now DERIVED from
the general-M law rather than minted at `M = 2` alone). -/
theorem one_plus_involution_two_mul_of_general {BQ : Type} [AddCommGroup BQ] [Module ℚ BQ]
    (τ : Module.End ℚ BQ) (hτ : τ.comp τ = LinearMap.id) :
    (LinearMap.id + τ).comp (LinearMap.id + τ) =
      (2 : ℚ) • (LinearMap.id + τ) := by
  rw [one_plus_rotation_two_mul_general τ, hτ]
  ext x
  show x + (2 : ℚ) • τ x + x = (2 : ℚ) • (x + τ x)
  module

/-- **THE LEDGER INSTANTIATED AT THE CHART'S ROTATION SHEET, EVERY `M`.**
The double-cover operator `1 + ρ` of the two chart sheets obeys the
general-M ledger at EVERY `M` (§0's abstract at the rotation sheet's own
operator — the general-M twin of H08's `lineDoubleCoverOp_two_mul`,
GSTLineDoubleCoverRouteB.lean:344-350, which is its `M = 2` instance). -/
theorem lineDoubleCoverOp_general_mul (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    (LinearMap.id + (lineDoubleCover_rotationLetter M ω).cohomologyOperator).comp
      (LinearMap.id + (lineDoubleCover_rotationLetter M ω).cohomologyOperator) =
      LinearMap.id + (2 : ℚ) • (lineDoubleCover_rotationLetter M ω).cohomologyOperator +
        (lineDoubleCover_rotationLetter M ω).cohomologyOperator.comp
          (lineDoubleCover_rotationLetter M ω).cohomologyOperator :=
  one_plus_rotation_two_mul_general _

/-- **H08's M=2 COVER LEDGER, RE-DERIVED FROM THE GENERAL LAW.**  The
landed `lineDoubleCoverOp_two_mul` statement (the multiplicity-2 ledger at
the `M = 2` chart sheets) is the involution specialization of §0's general
ledger — the third sheet is the diagonal there, by the corpus involution. -/
theorem lineDoubleCoverOp_two_mul_of_general
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    (LinearMap.id + (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator).comp
      (LinearMap.id + (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator) =
      (2 : ℚ) • (LinearMap.id +
        (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator) :=
  one_plus_involution_two_mul_of_general _
    (lineDoubleCover_rotationLetter_two_involution ω)

/-! ## §1 The rotation square at the chart (the S3 interface, named — dead at M=2) -/

/-- **THE ROTATION RECEIPT AT THE POINT-CLASS SPELLING.**  The rotation
sheet's cohomological operator rotates the point-class family by the cyclic
predecessor — the cross rows' engine input, at the spelling
`blockPairShiftOperator_pointClass` consumes
(GSTBlockPairLetter.lean:323-334).  The route is H08's
`lineDoubleCover_rotationLetter_lineOneClass` chain
(GSTLineDoubleCoverRouteB.lean:230-252) with the `lineOneClass` bookends
deleted: the point classes cross to the world spelling by the corpus bridge
`honest_pointClass_eq_world` (GSTFiniteLineHonestHodgeData.lean:255-265),
the raw cycle-letter receipt
`finiteLineCycleLetterOne_rotate` (GSTFiniteLineCycleCorrespondence.lean:
233-245) fires at the gate spelling accepted BY DEFEQ for the unconditional
one (the `finiteLineAnalytificationUnconditional` delta,
GSTFiniteLinePointsGateDischarge.lean:185-187), and the bridge returns. -/
theorem lineDoubleCover_rotationLetter_pointClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (k : Fin M) :
    (lineDoubleCover_rotationLetter M ω).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
    finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω (cyclicPred M k) := by
  have hrot' : (finiteLineCycleLetterOne M (finiteLinePointsGate M) ω).cohomologyOperator
      (spherePointClassWorld (V := finiteLineWorld M)
        (H := finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        M (finiteLineAnalytificationUnconditional_space M) ω k) =
      spherePointClassWorld (V := finiteLineWorld M)
        (H := finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        M (finiteLineAnalytificationUnconditional_space M) ω (cyclicPred M k) :=
    finiteLineCycleLetterOne_rotate M (finiteLinePointsGate M) ω k
  show (finiteLineCycleLetterOne M (finiteLinePointsGate M) ω).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
    finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω (cyclicPred M k)
  rw [honest_pointClass_eq_world M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω k, hrot',
    ← honest_pointClass_eq_world M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω (cyclicPred M k)]

/-- **AT M=2 THE ROTATION-SQUARE LETTER EXISTS — IT IS THE DIAGONAL.**  The
named S3 input of the general-M assembly, DISCHARGED at `M = 2` by the
corpus's own involution (`lineDoubleCover_rotationLetter_two_involution`,
GSTLineDoubleCoverRouteB.lean:307-314: `ρ ∘ ρ = id` through the topological
double-cover involution and the pullback functoriality): the witness is the
diagonal sheet (its operator is literally `LinearMap.id`, the field receipt
`lineDoubleCover_diagLetter_cohomologyOperator`,
GSTLineDoubleCoverRouteB.lean:185-188).  THE LANDED M2 ASSEMBLY'S `hrot`
INPUT IS A COROLLARY OF THIS RECEIPT. -/
theorem lineDoubleCover_rotationSquare_letter_two
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ∃ S : RealizedFiniteClosedCorrespondence (finiteLineWorld 2) (lineDatum 2 ω) 1,
      (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator.comp
        (lineDoubleCover_rotationLetter 2 ω).cohomologyOperator = S.cohomologyOperator := by
  refine ⟨lineDoubleCover_diagLetter 2 ω, ?_⟩
  rw [lineDoubleCover_diagLetter_cohomologyOperator 2 ω]
  exact lineDoubleCover_rotationLetter_two_involution ω

/-- **THE ROTATION-SQUARE ROW AT EVERY `M` (the M2 fourth row, generalized).**
Under the named square letter `S` — a realized chart letter whose operator
IS the rotation sheet's self-composite (the S3 battery; §1's receipt
discharges it at `M = 2`, at `M ≥ 3` it is the rotation-power endomorphism
battery of the seam ledger) — the rotation sheet composed with itself is
compositely realized, witnessed by `S`'s own geometry.  The M2 module's
`lineM2CompositeRealized_rot_rot` (GSTLinePairwiseCompositeM2.lean:
275-283) tactic order verbatim: the witness geometry, the pointwise
equation, the hypothesis rewrite, the letter's own realization. -/
theorem lineCompositeRealized_rot_rot_of_square (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (S : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1)
    (hrot2 : (lineDoubleCover_rotationLetter M ω).cohomologyOperator.comp
      (lineDoubleCover_rotationLetter M ω).cohomologyOperator = S.cohomologyOperator) :
    CompositeRealized (H := lineDatum M ω)
      (lineDoubleCover_rotationLetter M ω) (lineDoubleCover_rotationLetter M ω) := by
  refine ⟨S.geometry, ?_⟩
  intro x
  rw [hrot2]
  exact S.realizes_on_points x

/-! ## §2 The rotation×family cross rows (the rotated-leg battery, NEW) -/

/-- **THE INDEX ROUNTRIP IFF.**  The cyclic predecessor of `k` is `c` iff
`k` is the cyclic successor of `c` — the two corpus roundtrips
`cyclicSucc_cyclicPred`/`cyclicPred_cyclicSucc`
(GSTSphereCycleLegs.lean:43-44/:57-58) composed into the iff the
family-letter cross row consumes. -/
theorem cyclicPred_eq_iff (M : ℕ) (k c : Fin M) :
    cyclicPred M k = c ↔ k = cyclicSucc M c :=
  ⟨fun h => by rw [← cyclicSucc_cyclicPred M k, h],
   fun h => by rw [h, cyclicPred_cyclicSucc M c]⟩

/-- **THE POINT-CLASS AGREEMENT ENGINE.**  If the composite cohomological
operator of two chart letters agrees with a candidate letter's operator on
the WHOLE point-class family, then the candidate's own geometry realizes
the composite on points: every point-cycle's class is the point class of
its component (`honestCycleClassOne_atom`,
GSTFiniteLineHonestHodgeData.lean:170-193, at the wave-17 reducible datum
`lineDatum` — the honest atom map is the datum's own `cycleClass 1` arm),
so the two operators' pointwise actions coincide on every generator, and
the candidate's own `realizes_on_points` field carries the realization.
THE ROTATED-LEG ROWS' ONE-STEP BRIDGE. -/
theorem compositeRealized_of_op_agree_pointClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (R T L : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1)
    (hop : ∀ k : Fin M,
      (R.cohomologyOperator.comp T.cohomologyOperator)
        (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω k) =
      L.cohomologyOperator
        (finiteLinePointClass M (finiteLineWorld M)
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω k)) :
    CompositeRealized (H := lineDatum M ω) R T := by
  refine ⟨L.geometry, ?_⟩
  intro x
  have hclass : (lineDatum M ω).cycleClass 1
      (codimensionPointCycle (finiteLineWorld M).X 1 x) =
    finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω
      (lineIndexOfGeneric M (lineComponentOf M x)) :=
    honestCycleClassOne_atom M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω x
  have hL := L.realizes_on_points x
  rw [hclass] at hL ⊢
  rw [hop (lineIndexOfGeneric M (lineComponentOf M x))]
  exact hL

/-- **THE ROTATION OUTER ∘ FAMILY INNER — THE ROTATED-WRITE-LEG OPERATOR
EQUATION.**  On the point-class family the composite
`ρ ∘ E_{c',c}` is the matrix unit `E_{cyclicPred c', c}`: the letter reads
the `c`-th coordinate and writes the `c'`-th class, the rotation carries the
write to its cyclic predecessor.  The receipts: the composite application
melts (`rfl`), the letter's operator is the shift operator (the field
receipt `blockPairLetter_cohomologyOperator`, GSTBlockPairLetter.lean:
469-483), the shift's matrix-unit action is
`blockPairShiftOperator_pointClass` (GSTBlockPairLetter.lean:323-334), the
rotation's action is §1's point-class receipt; the `if` branches ride
`if_pos`/`if_neg`/`map_zero` (the H08 Kronecker proof's own discipline,
GSTLineDoubleCoverRouteB.lean:468-489). -/
theorem rotationComp_letter_eq_rotatedLetter (M : ℕ) [NeZero M]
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
    (c c' k : Fin M) :
    (lineDoubleCover_rotationLetter M ω).cohomologyOperator.comp
      (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
    (blockPairLetter M ω hω c (cyclicPred M c') (K c (cyclicPred M c'))
        (s c (cyclicPred M c')) (hfiber c (cyclicPred M c'))
        (hcoheight c (cyclicPred M c')) (hweight c (cyclicPred M c'))
        (hline c (cyclicPred M c'))).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) := by
  have e1 : (lineDoubleCover_rotationLetter M ω).cohomologyOperator.comp
      (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
    (lineDoubleCover_rotationLetter M ω).cohomologyOperator
      ((blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k)) := rfl
  rw [e1, blockPairLetter_cohomologyOperator M ω hω c c' (K c c') (s c c')
      (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'),
    blockPairShiftOperator_pointClass M ω hω c c' k]
  by_cases hkc : k = c
  · rw [if_pos hkc, lineDoubleCover_rotationLetter_pointClass M ω c',
      blockPairLetter_cohomologyOperator M ω hω c (cyclicPred M c')
        (K c (cyclicPred M c')) (s c (cyclicPred M c')) (hfiber c (cyclicPred M c'))
        (hcoheight c (cyclicPred M c')) (hweight c (cyclicPred M c'))
        (hline c (cyclicPred M c')),
      blockPairShiftOperator_pointClass M ω hω c (cyclicPred M c') k, if_pos hkc]
  · erw [if_neg hkc, map_zero,
      blockPairLetter_cohomologyOperator M ω hω c (cyclicPred M c')
        (K c (cyclicPred M c')) (s c (cyclicPred M c')) (hfiber c (cyclicPred M c'))
        (hcoheight c (cyclicPred M c')) (hweight c (cyclicPred M c'))
        (hline c (cyclicPred M c')),
      blockPairShiftOperator_pointClass M ω hω c (cyclicPred M c') k, if_neg hkc] <;> rfl

/-- **THE FAMILY OUTER ∘ ROTATION INNER — THE ROTATED-READ-LEG OPERATOR
EQUATION.**  On the point-class family the composite `E_{c',c} ∘ ρ` is the
matrix unit `E_{c', cyclicSucc c}`: the rotation carries the read index to
its cyclic predecessor, and the letter's read condition at the predecessor
is the successor condition on the index — §2's index roundtrip iff.  The
`if` conditions become LITERALLY IDENTICAL on both sides, so the two
branches close by `if_pos`/`if_neg` alone. -/
theorem letterRotationComp_eq_succLegLetter (M : ℕ) [NeZero M]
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
    (c c' k : Fin M) :
    (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')).cohomologyOperator.comp
      (lineDoubleCover_rotationLetter M ω).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
    (blockPairLetter M ω hω (cyclicSucc M c) c' (K (cyclicSucc M c) c')
        (s (cyclicSucc M c) c') (hfiber (cyclicSucc M c) c')
        (hcoheight (cyclicSucc M c) c') (hweight (cyclicSucc M c) c')
        (hline (cyclicSucc M c) c')).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) := by
  have e1 : (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')).cohomologyOperator.comp
      (lineDoubleCover_rotationLetter M ω).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k) =
    (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')).cohomologyOperator
      ((lineDoubleCover_rotationLetter M ω).cohomologyOperator
      (finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω k)) := rfl
  rw [e1, lineDoubleCover_rotationLetter_pointClass M ω k,
    blockPairLetter_cohomologyOperator M ω hω c c' (K c c') (s c c')
      (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'),
    blockPairShiftOperator_pointClass M ω hω c c' (cyclicPred M k),
    blockPairLetter_cohomologyOperator M ω hω (cyclicSucc M c) c'
      (K (cyclicSucc M c) c') (s (cyclicSucc M c) c') (hfiber (cyclicSucc M c) c')
      (hcoheight (cyclicSucc M c) c') (hweight (cyclicSucc M c) c')
      (hline (cyclicSucc M c) c'),
    blockPairShiftOperator_pointClass M ω hω (cyclicSucc M c) c' k]
  by_cases hkc : cyclicPred M k = c
  · have hk' : k = cyclicSucc M c := (cyclicPred_eq_iff M k c).mp hkc
    rw [if_pos hkc, if_pos hk']
  · have hk' : ¬(k = cyclicSucc M c) :=
      fun hcon => hkc ((cyclicPred_eq_iff M k c).mpr hcon)
    rw [if_neg hkc, if_neg hk']

/-- **CROSS ROW 1: THE ROTATION OUTER, THE FAMILY LETTER INNER.**  The
rotation sheet composed with a block-pair letter is compositely realized by
the SINGLE LANDED BLOCK-PAIR GEOMETRY at the rotated write leg
`(c, cyclicPred c')` — the family interface supplies every leg pair, so NO
new geometry: the rotation receipt rotates the letter's write index, the
point-class agreement engine carries the realization.  At EVERY `M`. -/
theorem blockPairCompositeRealized_rot_letter (M : ℕ) [NeZero M]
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
    (c c' : Fin M) :
    CompositeRealized (H := lineDatum M ω)
      (lineDoubleCover_rotationLetter M ω)
      (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')) :=
  compositeRealized_of_op_agree_pointClass M ω
    (lineDoubleCover_rotationLetter M ω)
    (blockPairLetter M ω hω c c' (K c c') (s c c')
      (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'))
    (blockPairLetter M ω hω c (cyclicPred M c') (K c (cyclicPred M c'))
      (s c (cyclicPred M c')) (hfiber c (cyclicPred M c'))
      (hcoheight c (cyclicPred M c')) (hweight c (cyclicPred M c'))
      (hline c (cyclicPred M c')))
    (fun k => rotationComp_letter_eq_rotatedLetter M ω hω K s hfiber hcoheight
      hweight hline c c' k)

/-- **CROSS ROW 2: THE FAMILY LETTER OUTER, THE ROTATION INNER.**  The
mirror row: a block-pair letter composed with the rotation sheet is
compositely realized by the family geometry at the rotated read leg
`(cyclicSucc c, c')`.  At EVERY `M`, no new geometry, no named input beyond
the family interface. -/
theorem blockPairCompositeRealized_letter_rot (M : ℕ) [NeZero M]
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
    (c c' : Fin M) :
    CompositeRealized (H := lineDatum M ω)
      (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'))
      (lineDoubleCover_rotationLetter M ω) :=
  compositeRealized_of_op_agree_pointClass M ω
    (blockPairLetter M ω hω c c' (K c c') (s c c')
      (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'))
    (lineDoubleCover_rotationLetter M ω)
    (blockPairLetter M ω hω (cyclicSucc M c) c' (K (cyclicSucc M c) c')
      (s (cyclicSucc M c) c') (hfiber (cyclicSucc M c) c')
      (hcoheight (cyclicSucc M c) c') (hweight (cyclicSucc M c) c')
      (hline (cyclicSucc M c) c'))
    (fun k => letterRotationComp_eq_succLegLetter M ω hω K s hfiber hcoheight
      hweight hline c c' k)

/-! ## §3 The Kronecker death inside the family (the absorbing law, generalized) -/

/-- **THE OFF-KRONECKER ZERO ROW, DERIVED.**  The composite cohomological
operator of two block-pair letters at off-Kronecker legs (outer reads `c`
writes `c'`; inner reads `d` writes `d'`; `c ≠ d'`) is the ZERO operator —
H08's Kronecker law `blockPairShiftOperator_comp`
(GSTLineDoubleCoverRouteB.lean:460-489) at its `if_neg` branch, through the
two letter-operator field receipts.  THE M2 MODULE'S NAMED `hzero` INPUT
(GSTLinePairwiseCompositeM2.lean:343-346), KILLED: the row is now a
three-rewrite corollary, at EVERY `M`. -/
theorem blockPairLetterComposite_op_eq_zero (M : ℕ) [NeZero M]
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
    (c c' d d' : Fin M) (hne : c ≠ d') :
    (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c')).cohomologyOperator.comp
      (blockPairLetter M ω hω d d' (K d d') (s d d')
        (hfiber d d') (hcoheight d d') (hweight d d') (hline d d')).cohomologyOperator = 0 := by
  rw [blockPairLetter_cohomologyOperator M ω hω c c' (K c c') (s c c')
      (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'),
    blockPairLetter_cohomologyOperator M ω hω d d' (K d d') (s d d')
      (hfiber d d') (hcoheight d d') (hweight d d') (hline d d'),
    blockPairShiftOperator_comp M ω hω c c' d d', if_neg hne]

/-- **THE FAMILY PAIRWISE ABSORPTION AT EVERY `M`.**  Under the GAP-B
pair-geometry family at every leg pair (binder-for-binder H08 §4's
`blockPairCompositeRealized_absorbing` interface,
GSTLineDoubleCoverRouteB.lean:504-520) and ONE vanishing-fiber witness `E`
(a genuine finite closed correspondence whose left fibers are empty over
the whole weight-one point stratum — S2, named openly), EVERY pair of
block-pair letters at EVERY leg pair `(c c', d d')` is compositely realized:
the ABSORBING branch (`c = d'`) by H08's own discharge at the composite
legs, the OFF-KRONECKER branch by the derived zero row + the M2 module's
vanishing-image engine (`compositeRealized_of_op_eq_zero`,
GSTLinePairwiseCompositeM2.lean:170-181).  NO multiplicity, NO union, NO
multi-sheet carrier inside the landed letter families — the matrix units
are closed under the composite at every `M`; ALL `M²` family pairs under one
witness. -/
theorem blockPairFamilyCompositeRealized (M : ℕ) [NeZero M]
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
    (E : FiniteClosedCorrespondence (finiteLineWorld M))
    (hE : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      E.leftFiberFinset ξ.1 = ∅)
    (c c' d d' : Fin M) :
    CompositeRealized (H := lineDatum M ω)
      (blockPairLetter M ω hω c c' (K c c') (s c c')
        (hfiber c c') (hcoheight c c') (hweight c c') (hline c c'))
      (blockPairLetter M ω hω d d' (K d d') (s d d')
        (hfiber d d') (hcoheight d d') (hweight d d') (hline d d')) := by
  by_cases hcd' : c = d'
  · exact blockPairCompositeRealized_absorbing M ω hω K s hfiber hcoheight hweight
      hline c c' d d' hcd'
  · exact GSTLinePairwiseCompositeM2.compositeRealized_of_op_eq_zero _ _
      (blockPairLetterComposite_op_eq_zero M ω hω K s hfiber hcoheight hweight
        hline c c' d d' hcd') E hE

/-! ## §4 The general-M assembly — the main theorem -/

/-- **THE GENERAL-M INSTANCE OF THE NAMED S1 INPUT — THE MAIN THEOREM.**
The M2 module's `linePairwiseCompositeRealized_M_two`
(GSTLinePairwiseCompositeM2.lean:379-391) statement VERBATIM with `M`
generalized; the sheet spellings are H08's own terms, to which the M2
module's sheets are definitionally identical (the M2 module's own
attestation).  Under the two named interface inputs —

(i) `hrot2`: the ROTATION-SQUARE LETTER at the chart — a realized letter
whose operator IS the rotation sheet's self-composite `ρ ∘ ρ` (S3, the
rotation-power endomorphism battery; §1's
`lineDoubleCover_rotationSquare_letter_two` DISCHARGES it at `M = 2`, where
the square letter is the diagonal by the corpus involution), and

(ii) `hS1`: the MULTIPLICITY-UNION REMAINDER — the M2 statement's own
four-way disjunction, `M` generalized: every pair of Hodge-compatible
letters either has a diagonal side, or is the pure rotation pair
(discharged by §1's square row), or a single genuine finite closed
correspondence realizes the composite (the unclassified-letter residue
of §6's seam ledger) —

the FULL `PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1`
fires: the diagonal rows are H08's own fully-general discharges
(`compositeRealized_diag_left`/`_diag_right`,
GSTLineDoubleCoverRouteB.lean:546-578), the rotation pair rides §1's square
row, the remainder rides the named witness.  The M2 module's proof, tactic
order verbatim (GSTLinePairwiseCompositeM2.lean:392-400). -/
theorem linePairwiseCompositeRealized_M_general (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hrot2 : ∃ S : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
        (lineDatum M ω) 1,
      (lineDoubleCover_rotationLetter M ω).cohomologyOperator.comp
        (lineDoubleCover_rotationLetter M ω).cohomologyOperator = S.cohomologyOperator)
    (hS1 : ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
          (lineDatum M ω) 1 // r.HodgeCompatible}),
      r₁.1 = lineDoubleCover_diagLetter M ω ∨
      r₂.1 = lineDoubleCover_diagLetter M ω ∨
      (r₁.1 = lineDoubleCover_rotationLetter M ω ∧
        r₂.1 = lineDoubleCover_rotationLetter M ω) ∨
      (∃ K : FiniteClosedCorrespondence (finiteLineWorld M),
        K.RealizesAmbientOnPoints (H := lineDatum M ω)
          (r₁.1.cohomologyOperator.comp r₂.1.cohomologyOperator))) :
    PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1 := by
  obtain ⟨S, hS2⟩ := hrot2
  intro r₁ r₂
  rcases hS1 r₁ r₂ with h | h | ⟨h1, h2⟩ | ⟨K, hK⟩
  · rw [h]
    exact compositeRealized_diag_left M ω r₂.1
  · rw [h]
    exact compositeRealized_diag_right M ω r₁.1
  · rw [h1, h2]
    exact lineCompositeRealized_rot_rot_of_square M ω S hS2
  · exact ⟨K, hK⟩

/-- **THE M=2 SPECIALIZATION, `hrot` ABSORBED.**  At `M = 2` the main
theorem needs NO rotation input beyond the corpus's own involution: §1's
`lineDoubleCover_rotationSquare_letter_two` discharges `hrot2`
constructively.  ONE named input (`hS1`) remains at the `M = 2` chart —
down from the landed M2 assembly's TWO (`hrot` + `hS1`,
GSTLinePairwiseCompositeM2.lean:379-391): the involution collapse is
corpus-green content, and the general-M interface absorbs it.  The M2
module's `hS1` spelling (over `lineM2_diagSheet`/`lineM2_rotSheet`) wires
into this row's `hS1` BY DEFEQ (the M2 module's own attestation: the two
sheets are the same corpus terms). -/
theorem linePairwiseCompositeRealized_two_absorbed
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hS1 : ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 2)
          (lineDatum 2 ω) 1 // r.HodgeCompatible}),
      r₁.1 = lineDoubleCover_diagLetter 2 ω ∨
      r₂.1 = lineDoubleCover_diagLetter 2 ω ∨
      (r₁.1 = lineDoubleCover_rotationLetter 2 ω ∧
        r₂.1 = lineDoubleCover_rotationLetter 2 ω) ∨
      (∃ K : FiniteClosedCorrespondence (finiteLineWorld 2),
        K.RealizesAmbientOnPoints (H := lineDatum 2 ω)
          (r₁.1.cohomologyOperator.comp r₂.1.cohomologyOperator))) :
    PairwiseCompositeRealized (finiteLineWorld 2) (lineDatum 2 ω) 1 :=
  linePairwiseCompositeRealized_M_general 2 ω
    (lineDoubleCover_rotationSquare_letter_two ω) hS1

/-! ## §5 The consumption (the W5-I rows at every M; the hT1 wire) -/

/-- **THE W5-I SEAM, CONVERTED AT THE LINE WORLD'S LIVE WEIGHT AT EVERY `M`
(words).**  The M2 module's §5 conversion row
(`wordSupplySpan_le_supplySpan_finiteLine_M_two`,
GSTLinePairwiseCompositeM2.lean:412-428) with `M` generalized: the all-depth
word span crosses into the terminal weapon's single supply span at the
chart, under §4's main theorem.  This span is definitionally the target span
of the B22 Final routes at every `M` — the hT1 kill wire by ROUTE B. -/
theorem wordSupplySpan_le_supplySpan_finiteLine_M_general (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hrot2 : ∃ S : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
        (lineDatum M ω) 1,
      (lineDoubleCover_rotationLetter M ω).cohomologyOperator.comp
        (lineDoubleCover_rotationLetter M ω).cohomologyOperator = S.cohomologyOperator)
    (hS1 : ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
          (lineDatum M ω) 1 // r.HodgeCompatible}),
      r₁.1 = lineDoubleCover_diagLetter M ω ∨
      r₂.1 = lineDoubleCover_diagLetter M ω ∨
      (r₁.1 = lineDoubleCover_rotationLetter M ω ∧
        r₂.1 = lineDoubleCover_rotationLetter M ω) ∨
      (∃ K : FiniteClosedCorrespondence (finiteLineWorld M),
        K.RealizesAmbientOnPoints (H := lineDatum M ω)
          (r₁.1.cohomologyOperator.comp r₂.1.cohomologyOperator))) :
    GSTCompositionDFoldGeneralization.WordSupplySpan (finiteLineWorld M)
      (lineDatum M ω) 1 ≤
    SupplySpan (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan _ _ _
    (linePairwiseCompositeRealized_M_general M ω hrot2 hS1)

/-- **THE W5-I SEAM, CONVERTED AT EVERY `M` (composites).**  The corpus's
depth-2 seam closure at the chart, the M2 module's §5 twin with `M`
generalized (`composedSupplySpan_le_supplySpan_finiteLine_M_two`,
GSTLinePairwiseCompositeM2.lean:433-449). -/
theorem composedSupplySpan_le_supplySpan_finiteLine_M_general (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hrot2 : ∃ S : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
        (lineDatum M ω) 1,
      (lineDoubleCover_rotationLetter M ω).cohomologyOperator.comp
        (lineDoubleCover_rotationLetter M ω).cohomologyOperator = S.cohomologyOperator)
    (hS1 : ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
          (lineDatum M ω) 1 // r.HodgeCompatible}),
      r₁.1 = lineDoubleCover_diagLetter M ω ∨
      r₂.1 = lineDoubleCover_diagLetter M ω ∨
      (r₁.1 = lineDoubleCover_rotationLetter M ω ∧
        r₂.1 = lineDoubleCover_rotationLetter M ω) ∨
      (∃ K : FiniteClosedCorrespondence (finiteLineWorld M),
        K.RealizesAmbientOnPoints (H := lineDatum M ω)
          (r₁.1.cohomologyOperator.comp r₂.1.cohomologyOperator))) :
    GSTQuadricCompositionSupply.ComposedSupplySpan (finiteLineWorld M)
      (lineDatum M ω) 1 ≤
    SupplySpan (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTCompositionDFoldGeneralization.composedSupplySpan_le_of_wordRoute _ _ _
    (linePairwiseCompositeRealized_M_general M ω hrot2 hS1)

/-- **THE hT1 WIRE AT EVERY `M ≥ 2` — THE ROUTE-B FOLD SUPPLY.**  The B22
Final route `lineOne_fold_supply_of_diagGeometry_wordRoute`
(GSTLineOneFoldSupplyFinal.lean:912-939) — the VERBATIM frozen target at the
B21 diagonal geometry family — fires at EVERY `M ≥ 2` with its `hpair`
seam DERIVED from §4's main theorem: the successor fold lands in the
terminal weapon's single supply span at the line world's live weight one.
THE ROUTE-B hT1 KILL AT GENERAL `M`, under the three named fronts: the
B21 diagonal-geometry family interface (K/s/hfiber/hcoheight/hweight/hline
at the diagonal legs), the rotation-square letter (`hrot2`, §6's S3 —
corpus-discharged at `M = 2`), and the multiplicity-union remainder
(`hS1`, §6's S1).  The instance bridges below are the wave-57 discipline
verbatim (GSTFiniteLineChartBasis.lean:120-129, the B22 module's own). -/
local instance (priority := high) instH09Module
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

local instance (priority := high) instH09AddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

theorem lineOne_fold_supply_of_diagGeometry_wordRoute_of_absorbing
    (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin M → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (c : Fin M) → CodimensionPoint (finiteLineWorld M).X 1 → (K c).carrier)
    (hfiber : ∀ (c : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K c).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then {s c ξ} else ∅)
    (hcoheight : ∀ (c : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K c).right (s c ξ)) = 1)
    (hweight : ∀ (c : Fin M) (z : (K c).carrier),
      pointResidueWeight (K c).right z = 1)
    (hline : ∀ (c : Fin M) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K c).right (s c ξ), hcoheight c ξ⟩) = c)
    (hrot2 : ∃ S : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
        (lineDatum M ω) 1,
      (lineDoubleCover_rotationLetter M ω).cohomologyOperator.comp
        (lineDoubleCover_rotationLetter M ω).cohomologyOperator = S.cohomologyOperator)
    (hS1 : ∀ (r₁ r₂ : {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
          (lineDatum M ω) 1 // r.HodgeCompatible}),
      r₁.1 = lineDoubleCover_diagLetter M ω ∨
      r₂.1 = lineDoubleCover_diagLetter M ω ∨
      (r₁.1 = lineDoubleCover_rotationLetter M ω ∧
        r₂.1 = lineDoubleCover_rotationLetter M ω) ∨
      (∃ K : FiniteClosedCorrespondence (finiteLineWorld M),
        K.RealizesAmbientOnPoints (H := lineDatum M ω)
          (r₁.1.cohomologyOperator.comp r₂.1.cohomologyOperator))) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupplyFinal.lineOne_fold_supply_of_diagGeometry_wordRoute M hM ω hω
    K s hfiber hcoheight hweight hline
    (linePairwiseCompositeRealized_M_general M ω hrot2 hS1)

/-! ## §6 The seam ledger (named, zero hiding)

S1 — THE MULTIPLICITY-UNION CORRESPONDENCE (THE CLASSIFIED-LETTER
REMAINDER).  `hS1`'s witness disjunct quantifies over the pairs OUTSIDE the
battery.  After this module the battery covers, at every `M`: every pair
with a diagonal side (H08's fully-general rows), the pure rotation pair
(§1's square row under `hrot2`), EVERY pair of B21-family letters (§3's
family law — the absorbing branch + the derived zero row + the ONE
vanishing-fiber witness `E`), and BOTH rotation×family cross orders (§2's
rotated-leg rows — the family interface supplies the rotated legs, so the
cross composites cost NO new geometry).  So the residue is exactly the
letters OUTSIDE the classified family {diagonal, rotation, block-pair
family}: pairs whose composite operator carries a matrix product with
MULTIPLICITY ≥ 2 — the multi-sheet carrier demand (a single
`FiniteClosedCorrespondence` realizes at most one atom per left-fiber point
per distinct right image).  The pinned Mathlib carries no coproduct
stability for the closed-immersion structure (the H08 §5 pin sweep:
composition, base change, the empty case only) and the corpus has no
scheme-coproduct machinery — THE REMAINING S1 CORE, carried by `hS1` as an
explicit named hypothesis, never hidden.  §0's ledger names its exact
shape: the carry `2 • ρ` and any non-unit matrix entries.

S2 — THE VANISHING-FIBER WITNESS.  `E` (one genuine correspondence with
empty left fibers over the weight-one point stratum) discharges every
off-Kronecker family row at every `M`.  The honest construction is the
empty correspondence (the `IsEmpty`-carrier closed immersion is an
instance at the pinned Mathlib, ClosedImmersion.lean:77-78); not minted
here — `E` + `hE` stay named in §3's interface.

S3 — THE ROTATION-SQUARE LETTER AT `M ≥ 3`.  `hrot2`'s witness is the ρ²
endomorphism battery (H08's S3 verbatim: the graded rotation powers via
`lineRotateGraded_pow`, GSTFiniteLineWorldCarrier.lean:456-462, plus its
over-base square, residue-weight-one, coheight, generic-point action, the
G3-family residue bookkeeping — none assembled).  At `M = 2` this seam is
DEAD (§1's receipt: the square letter is the diagonal, by the corpus
involution `lineDoubleCover_rotationLetter_two_involution`); at `M ≥ 3` it
is the one named input standing between this module and the full general-M
discharge of the rotation pair.  NOTE: `hrot2` demands LESS than the
endomorphism battery — ANY realized letter with the square operator
suffices (e.g. a genuine correspondence whose native image realizes `ρ∘ρ`
on points); the battery is the known route, not the only one.

S4 — THE B21 FAMILY GEOMETRY.  §2's and §3's family interfaces
(K/s/hfiber/hcoheight/hweight/hline at every leg pair) are the GAP-B shape;
at the LANDED `K := blockPairCorrespondence M c c'` the `hfiber` row is
seam-free (`blockPairCorrespondence_leftFiberFinset_one`), while
`hcoheight`/`hline` ride the `ProjectiveLinePrimePair` seam at the pinned
legs — B21's own front, unchanged by this module.

S5 — THE CONSUMPTION IS LANDED HERE.  §5's three rows fire
`wordSupplySpan_le_supplySpan`/`composedSupplySpan_le_of_wordRoute`
(GSTCompositionDFoldGeneralization.lean:516-530) and the B22 Final route
at every `M ≥ 2`, with the `hpair` seam DERIVED.  The remaining route-B
inputs at general `M` are exactly S1/S2/S3/S4 above; each dies
independently, and §4's main theorem is the assembly that absorbs all of
them. -/

/-! ## §7 Receipts (the audit law: `#check` + `#print axioms` everywhere) -/

#check @one_plus_rotation_two_mul_general
#check @one_plus_involution_two_mul_of_general
#check @lineDoubleCoverOp_general_mul
#check @lineDoubleCoverOp_two_mul_of_general
#check @lineDoubleCover_rotationLetter_pointClass
#check @lineDoubleCover_rotationSquare_letter_two
#check @lineCompositeRealized_rot_rot_of_square
#check @cyclicPred_eq_iff
#check @compositeRealized_of_op_agree_pointClass
#check @rotationComp_letter_eq_rotatedLetter
#check @letterRotationComp_eq_succLegLetter
#check @blockPairCompositeRealized_rot_letter
#check @blockPairCompositeRealized_letter_rot
#check @blockPairLetterComposite_op_eq_zero
#check @blockPairFamilyCompositeRealized
#check @linePairwiseCompositeRealized_M_general
#check @linePairwiseCompositeRealized_two_absorbed
#check @wordSupplySpan_le_supplySpan_finiteLine_M_general
#check @composedSupplySpan_le_supplySpan_finiteLine_M_general
#check @lineOne_fold_supply_of_diagGeometry_wordRoute_of_absorbing

#print axioms one_plus_rotation_two_mul_general
#print axioms one_plus_involution_two_mul_of_general
#print axioms lineDoubleCoverOp_general_mul
#print axioms lineDoubleCoverOp_two_mul_of_general
#print axioms lineDoubleCover_rotationLetter_pointClass
#print axioms lineDoubleCover_rotationSquare_letter_two
#print axioms lineCompositeRealized_rot_rot_of_square
#print axioms cyclicPred_eq_iff
#print axioms compositeRealized_of_op_agree_pointClass
#print axioms rotationComp_letter_eq_rotatedLetter
#print axioms letterRotationComp_eq_succLegLetter
#print axioms blockPairCompositeRealized_rot_letter
#print axioms blockPairCompositeRealized_letter_rot
#print axioms blockPairLetterComposite_op_eq_zero
#print axioms blockPairFamilyCompositeRealized
#print axioms linePairwiseCompositeRealized_M_general
#print axioms linePairwiseCompositeRealized_two_absorbed
#print axioms wordSupplySpan_le_supplySpan_finiteLine_M_general
#print axioms composedSupplySpan_le_supplySpan_finiteLine_M_general
#print axioms lineOne_fold_supply_of_diagGeometry_wordRoute_of_absorbing

end GSTLineDoubleCoverGeneralM

end -- noncomputable section

/-!
REGISTRATION NOTE (the push protocol): register as a NEW ROOT of the
`HCProof` library (lakefile.toml) in BOTH roots lists, AFTER
`"GSTLinePairwiseCompositeM2"` (the latest of the three direct import
roots: the R8-H08 cone `GSTLineDoubleCoverRouteB`, the R8-H07 cone
`GSTLinePairwiseCompositeM2`, and the B22 cone
`GSTLineOneFoldSupplyFinal` — all registered roots, root-to-root imports,
the corpus's own green pattern), and regenerate the module inventory
(scripts/gst-proof/import-map.py) in the SAME commit.  The module lives as
a spine-lib ROOT; no lane entry imports it (the T1 law).  WIRING (the
orchestrator's one-liners, all defeq): `hrot2` at `M = 2` :=
`GSTLineDoubleCoverGeneralM.lineDoubleCover_rotationSquare_letter_two ω`;
the M2 module's `hrot` :=
`GSTLineDoubleCoverRouteB.lineDoubleCover_rotationLetter_two_involution ω`
(unchanged); `hS1` at `M = 2` in the M2 spelling wires by `exact` (the
sheets are definitionally the same corpus terms, the M2 module's own
registration note).  Expected CI repairs, if any, are local to the
`rw`-chain orientations (the `if_pos`/`if_neg` spelling moves at
`blockPairShiftOperator_pointClass`'s condition, the `show`-bridge defeqs
of §0/§1 — the SWEEP-F1 fallbacks of H08's RISKS ledger apply verbatim:
if a `show` is refused at default transparency, insert the matching
`have … := rfl` bridge and rewrite through it); no statement change is
ever needed — every frozen interface row is quoted verbatim from the
corpus (H08, M2, B22, GSTBlockPairLetter).
-/
