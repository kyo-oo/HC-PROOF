/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.
-/
import Mathlib
import GSTFiniteLineShiftSupply
import GSTBlockPairLetter
import GSTLineOneFoldSupply

/-!
# W2-B — GAP-E PART 2: THE BLOCK-PAIR LETTER'S HODGE OPERATOR IS THE SHIFT LETTER

THE TARGET: GAP-E part 2 — the third frozen name of the block-pair letter
interface (`GSTFiniteLineShiftSupply.lean:609-617`; the W1-E drop contract,
`GSTLineOneFoldSupply.NOTES.md` §3, consumed by the one-application assembly
of §7 there):

    theorem blockPairLetter_hodgeOperator_eq (M : ℕ) [NeZero M]
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
        (j : Fin (M - 1)) :
      (blockPairLetter M ω hω j).hodgeOperator
          (blockPairLetter_hodgeCompatible M ω hω j)
        = shiftLetter (lineOneBasis M ω hω) j

The landed letter (W1-C, `GSTBlockPairLetter.lean`, GAP-E part 1) carries the
GAP-B pair geometry as its named interface (the correspondence `K`, the fiber
section `s`, the four laws `hfiber`/`hcoheight`/`hweight`/`hline`) and its two
legs as free indices `(c, c') : Fin M`.  This module identifies the letter's
`hodgeOperator` — W1-C's matrix unit `E_{c',c}`, acting as
`T (pointClass k) = [k = c] • pointClass c'` — as the CONCRETE shift letter
`shiftLetter (lineOneBasis M ω hω) j` on the chart basis, in EXACTLY the form
W1-E's reduction consumes, and fires W1-E's assembly.

## THE R4 LEG-ORDER PIN (verified against both constructions, stated as law)

`FiniteClosedCorrespondence.left = into ≫ fst` and `right = into ≫ snd`
(`GSTClassicalHodgeFiniteClosedCorrespondence.lean:83-88`), and
`nativePointImage` sums the LEFT fiber while writing RIGHT images with the
RIGHT residue weight (:120-148).  W1-C's interface: `hfiber` — the left fiber
over `x` is a singleton exactly when `x` lies on line `c` (the LEFT leg is
`e_c`); `hline` — the right image lands on line `c'` (the RIGHT leg is
`e_{c'}`).  Hence the letter's operator READS line `c` and WRITES line `c'`:
`T (pointClass k) = [k = c] • pointClass c'`
(`blockPairShiftOperator_pointClass`, `GSTBlockPairLetter.lean:323`).  The
shift letter `shiftLetter b j` reads the coordinate `⟨j.val, _⟩` and writes
`b ⟨j.val + 1, _⟩` (`GSTFiniteLineShiftSupply.lean:123-126`).  THE BRIDGE IS
THEREFORE THE LEG ORDER `(c, c') = (j, j+1)`: read `j`, write `j+1`.  A
swapped pair `(e_{j+1}, e_j)` is the transpose (predecessor) operator and
misses the fold.  This module states the pin as the two index-alignment
hypotheses `hc : c.val = j.val`, `hc' : c'.val = j.val + 1` — so the geometry
may be fed at ANY spelling of the two indices — plus the cast pair
`lineShiftRead M j = ⟨j.val, _⟩`, `lineShiftWrite M j = ⟨j.val + 1, _⟩` (§1),
the exact spellings the §4/§5 family assembly instantiates.

## THE MECHANISM (the last edge of W1-E's span triangle — corpus-green steps)

Two fiber endomorphisms agreeing on a basis are equal (`Module.Basis.ext`,
the corpus's own closer at `GSTFiniteLineShiftSupply.lean:185`).  On the
point-class basis `lineOneBasis M ω hω`:

* the basis vectors ARE the point classes — `lineOneBasis_apply`
  (`GSTFiniteLineChartBasis.lean:491`) composes with the class bridge
  `finiteLineSourceOne_class` (`GSTFiniteLinePrimitiveXSourceFamilies.lean:176`,
  the very receipt the corpus rides at `GSTFiniteLineChartBasis.lean:221`):
  `(b k).1 = pointClass ⟨k.val, _⟩` (§2 below);
* the letter's operator IS W1-C's shift operator
  (`blockPairLetter_cohomologyOperator`, a `rfl` field receipt), whose matrix
  receipt `blockPairShiftOperator_pointClass` is Kronecker at the read index
  and writes the write index's class;
* `shiftLetter_apply` (`GSTFiniteLineShiftSupply.lean:131`) is the SAME
  Kronecker-at-`j`, write-`j+1` action.

Both sides therefore send `b j ↦ b (j+1)` and kill `b k` for `k ≠ j`.  The
`hodgeOperator` application unfolds definitionally —
`(R.hodgeOperator hR) alpha = ⟨R.cohomologyOperator alpha.1, hR alpha⟩` — the
idiom of `quadricRulingLetterC_hodgeOperator`
(`GSTQuadricRulingLetterSupply.lean:607-623`) and the `rfl` of
`diagonalRealized_hodgeOperator_eq_id` (`GSTOrbitTrapFirewall.lean:256-261`);
subtype values are compared by `Subtype.ext` (the same twin's closer); the
index conditions are `Fin.val_inj`; the zero branch is `Submodule.coe_zero`.

## THE ASSEMBLY (W1-E NOTES §7, one application, fired in §5)

`blockPairLetter_fold_supply` applies `GSTLineOneFoldSupply.lineOne_fold_supply`
at the three frozen names, instantiated at the pinned leg order: the chart's
`hT` conjunct (`GSTFiniteLineCapacityChart.lean:374-381`) is DISCHARGED from
the GAP-B geometry family.  `blockPairLetter_liveCapacityChart` rides W1-E's
capstone `lineOne_liveCapacityChart_of_letters` to the ternary
`LiveCapacityChart` row at `(finiteLineWorld M, lineDatum M ω, 1)`.  The
geometry family is the GAP-B instantiation (W1-A's abstract pair constructor
over GAP-A's block embeddings): this module CONSUMES it as hypotheses; it does
not build it.

## THE LEDGER (audit R1/R2/R5, on the record)

The output lives at the chart datum `lineDatum M ω` — one chart's supply row,
a mechanism test of the fold-supply instrument.  No canonical-family claim is
made (the `hbig` transport of AUDIT-W1G §2.3 is not touched), and the coverage
ledger is zero: the full orbit law at this world is ALREADY the corpus's
`native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree`
(`GSTFiniteLinePointsGateDischarge.lean:206-217`), reached by the rotation
letters; the block-pair letters are the first DIRECT supply of the non-ECS
matrix units `E_{j+1,j}`.

Honesty ledger: every theorem is proved from the named interface hypotheses
and CI-green corpus lemmas.  No `sorry`, no new axioms, no `native_decide`.
The module lands as a spine-lib ROOT; no lane entry imports it.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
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
open GSTFiniteLinePrimitiveXSource
open GSTFiniteLineHonestHodgeData
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTPositiveDimensionalLiveCoreKit
open GSTBlockPairNativeImage
open GSTBlockPairLetter
open GSTFiniteLineShiftSupply
open GSTLineOneFoldSupply
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure

namespace GSTBlockPairLetterOperator

/-! ## §1 The shift-index casts (the R4 leg-order pin, as indices) -/

/-- **THE READ INDEX OF THE `j`-TH SHIFT LETTER** — `j` cast up to `Fin M`:
the line the letter READS (the left leg `e_j` of the pinned pair). -/
def lineShiftRead (M : ℕ) [NeZero M] (j : Fin (M - 1)) : Fin M :=
  ⟨j.val, by have hM : 0 < M := Nat.pos_of_neZero M; have := j.isLt; omega⟩

/-- **THE WRITE INDEX OF THE `j`-TH SHIFT LETTER** — `j + 1` cast up to
`Fin M`: the line the letter WRITES (the right leg `e_{j+1}`). -/
def lineShiftWrite (M : ℕ) [NeZero M] (j : Fin (M - 1)) : Fin M :=
  ⟨j.val + 1, by have hM : 0 < M := Nat.pos_of_neZero M; have := j.isLt; omega⟩

/-- The read index carries the value `j` (definitional). -/
theorem lineShiftRead_val (M : ℕ) [NeZero M] (j : Fin (M - 1)) :
    (lineShiftRead M j).val = j.val := rfl

/-- The write index carries the value `j + 1` (definitional). -/
theorem lineShiftWrite_val (M : ℕ) [NeZero M] (j : Fin (M - 1)) :
    (lineShiftWrite M j).val = j.val + 1 := rfl

/-! ## §2 The class bridges (the basis vectors ARE the point classes) -/

/-- **THE CLASS BRIDGE** — the weight-one source class of the chart datum IS
the point class of its index: `finiteLineSourceOne_class` at the unconditional
instantiation (the identical application the corpus rides inside
`lineOneFiber_eq_span`, `GSTFiniteLineChartBasis.lean:221`). -/
theorem lineOneClass_eq_pointClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (i : Fin M) :
    lineOneClass M ω i =
      finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω i :=
  finiteLineSourceOne_class M (finiteLineAnalytificationUnconditional M)
    (finiteLineAnalytificationUnconditional_space M) ω i

/-- **THE BASIS-COE BRIDGE** — the `k`-th chart basis vector's underlying
class is the `k`-th point class (`lineOneBasis_apply` composed with the class
bridge).  This is the coordinate freedom the identification spends: on the
basis, W1-C's matrix receipt and the shift letter's Kronecker receipt meet. -/
theorem lineOneBasis_coe_pointClass (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (k : Fin (M - 1 + 1)) :
    (lineOneBasis M ω hω k).1 =
      finiteLinePointClass M (finiteLineWorld M)
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω
        ⟨k.val, lineCastUp_val_lt M k⟩ := by
  rw [lineOneBasis_apply M ω hω k]
  exact lineOneClass_eq_pointClass M ω ⟨k.val, lineCastUp_val_lt M k⟩

/-! ## §3 THE CORE IDENTIFICATION (GAP-E part 2) -/

/-- **THE LETTER'S HODGE OPERATOR IS THE SHIFT LETTER** — GAP-E part 2, the
third frozen name of the block-pair interface.  W1-C's letter at the pinned
leg order (`(c, c')` aligned to `(j, j+1)` by `hc`/`hc'` — the R4 pin) has
`hodgeOperator` EXACTLY the shift letter `E_{j+1,j}` of the chart basis:
`Module.Basis.ext` on `lineOneBasis M ω hω`, W1-C's matrix-unit receipt on the
letter side, `shiftLetter_apply` on the shift side, the §2 class bridges
joining them, `Subtype.ext` comparing the fiber values, `Fin.val_inj`
matching the index conditions, `Submodule.coe_zero` closing the killed
direction.  This is the per-`j` form of W1-E's
`blockPairLetter_hodgeOperator_eq` hypothesis, geometry-parameterized exactly
as W1-C's letter. -/
theorem blockPairLetter_hodgeOperator_eq (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (j : Fin (M - 1))
    (c c' : Fin M) (hc : c.val = j.val) (hc' : c'.val = j.val + 1)
    (K : FiniteClosedCorrespondence (finiteLineWorld M))
    (s : CodimensionPoint (finiteLineWorld M).X 1 → K.carrier)
    (hfiber : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      K.leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = c then
          Finset.singleton (s ξ) else ∅)
    (hcoheight : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      Order.coheight (K.right (s ξ)) = 1)
    (hweight : ∀ z : K.carrier, pointResidueWeight K.right z = 1)
    (hline : ∀ ξ : CodimensionPoint (finiteLineWorld M).X 1,
      lineIndexOfGeneric M
        (lineComponentOf M ⟨K.right (s ξ), hcoheight ξ⟩) = c') :
    (blockPairLetter M ω hω c c' K s hfiber hcoheight hweight hline).hodgeOperator
      (blockPairLetter_hodgeCompatible M ω hω c c' K s hfiber hcoheight hweight hline) =
      shiftLetter (lineOneBasis M ω hω) j := by
  apply Module.Basis.ext (lineOneBasis M ω hω)
  intro k
  rw [shiftLetter_apply]
  by_cases hk : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (M - 1 + 1)) = k
  · rw [if_pos hk]
    have hkj : k.val = j.val :=
      (congrArg (fun i : Fin (M - 1 + 1) => i.val) hk).symm
    have hkc : (⟨k.val, lineCastUp_val_lt M k⟩ : Fin M) = c :=
      Fin.val_inj.mp (hkj.trans hc.symm)
    have hc'eq : c' =
        ⟨j.val + 1, lineCastUp_val_lt M ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩⟩ :=
      Fin.val_inj.mp (by rw [hc'])
    apply Subtype.ext
    show blockPairShiftOperator M ω hω c c' (lineOneBasis M ω hω k).1 = _
    rw [lineOneBasis_coe_pointClass M ω hω k,
      blockPairShiftOperator_pointClass M ω hω c c'
        ⟨k.val, lineCastUp_val_lt M k⟩,
      if_pos hkc,
      lineOneBasis_coe_pointClass M ω hω ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩]
    exact congrArg (finiteLinePointClass M (finiteLineWorld M)
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω) hc'eq
  · rw [if_neg hk]
    have hkj : k.val ≠ j.val := by
      intro hval
      exact hk (Fin.val_inj.mp hval.symm)
    have hkc : ¬ ((⟨k.val, lineCastUp_val_lt M k⟩ : Fin M) = c) := by
      intro hcon
      exact hkj ((congrArg Fin.val hcon).trans hc)
    apply Subtype.ext
    show blockPairShiftOperator M ω hω c c' (lineOneBasis M ω hω k).1 = _
    rw [lineOneBasis_coe_pointClass M ω hω k,
      blockPairShiftOperator_pointClass M ω hω c c'
        ⟨k.val, lineCastUp_val_lt M k⟩,
      if_neg hkc,
      Submodule.coe_zero]

/-! ## §4 The family supply (W1-E's `ShiftLetterSupply` from the geometry) -/

/-- **THE SHIFT-LETTER SUPPLY FROM THE BLOCK-PAIR GEOMETRY FAMILY.**  Given
the GAP-B geometry family — per `j : Fin (M-1)` the pair correspondence, the
fiber section, and the four laws, at the pinned legs
`(lineShiftRead M j, lineShiftWrite M j)` — every shift letter `E_{j+1,j}` is
the Hodge operator of a Hodge-compatible realized correspondence of the
chart: W1-E's packaged predicate `ShiftLetterSupply`, verbatim. -/
theorem blockPairShiftLetterSupply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          Finset.singleton (s j ξ) else ∅)
    (hcoheight : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K j).right (s j ξ)) = 1)
    (hweight : ∀ (j : Fin (M - 1)) (z : (K j).carrier),
      pointResidueWeight (K j).right z = 1)
    (hline : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K j).right (s j ξ), hcoheight j ξ⟩) =
        lineShiftWrite M j) :
    GSTLineOneFoldSupply.ShiftLetterSupply M ω hω := by
  intro j
  exact ⟨blockPairLetter M ω hω (lineShiftRead M j) (lineShiftWrite M j)
      (K j) (s j) (hfiber j) (hcoheight j) (hweight j) (hline j),
    blockPairLetter_hodgeCompatible M ω hω (lineShiftRead M j) (lineShiftWrite M j)
      (K j) (s j) (hfiber j) (hcoheight j) (hweight j) (hline j),
    blockPairLetter_hodgeOperator_eq M ω hω j (lineShiftRead M j) (lineShiftWrite M j)
      rfl rfl (K j) (s j) (hfiber j) (hcoheight j) (hweight j) (hline j)⟩

/-! ## §5 THE ASSEMBLY (W1-E NOTES §7 — the one application, fired) -/

/-- **THE CHART'S `hT`, DISCHARGED FROM THE LETTERS.**  The verbatim
fold-supply membership of the weight-one line chart
(`GSTFiniteLineCapacityChart.lean:374-381`) from the GAP-B geometry family at
the R4 leg order: W1-E's frozen reduction `lineOne_fold_supply` consumes its
three names, instantiated at the block-pair letters.  The span triangle is
complete: the fold is the shift-letter sum (`fold_eq_sum_shiftLetter`), each
letter operator is a span member (§3), spans absorb sums
(`fold_mem_of_shift_letters`). -/
theorem blockPairLetter_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          Finset.singleton (s j ξ) else ∅)
    (hcoheight : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K j).right (s j ξ)) = 1)
    (hweight : ∀ (j : Fin (M - 1)) (z : (K j).carrier),
      pointResidueWeight (K j).right z = 1)
    (hline : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K j).right (s j ξ), hcoheight j ξ⟩) =
        lineShiftWrite M j) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupply.lineOne_fold_supply M hM ω hω
    (fun j => blockPairLetter M ω hω (lineShiftRead M j) (lineShiftWrite M j)
      (K j) (s j) (hfiber j) (hcoheight j) (hweight j) (hline j))
    (fun j => blockPairLetter_hodgeCompatible M ω hω (lineShiftRead M j)
      (lineShiftWrite M j) (K j) (s j) (hfiber j) (hcoheight j) (hweight j) (hline j))
    (fun j => blockPairLetter_hodgeOperator_eq M ω hω j (lineShiftRead M j)
      (lineShiftWrite M j) rfl rfl (K j) (s j) (hfiber j) (hcoheight j) (hweight j)
      (hline j))

/-- **THE LIVE CAPACITY CHART FROM THE LETTERS** — the ternary row at
`(finiteLineWorld M, lineDatum M ω, 1)` (`LiveCapacityChart`,
`GSTUniversalGenuineClosure.lean:194-208`), riding W1-E's capstone
`lineOne_liveCapacityChart_of_letters` at the same three names. -/
theorem blockPairLetter_liveCapacityChart (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          Finset.singleton (s j ξ) else ∅)
    (hcoheight : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      Order.coheight ((K j).right (s j ξ)) = 1)
    (hweight : ∀ (j : Fin (M - 1)) (z : (K j).carrier),
      pointResidueWeight (K j).right z = 1)
    (hline : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      lineIndexOfGeneric M
        (lineComponentOf M ⟨(K j).right (s j ξ), hcoheight j ξ⟩) =
        lineShiftWrite M j) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTLineOneFoldSupply.lineOne_liveCapacityChart_of_letters M hM ω hω
    (fun j => blockPairLetter M ω hω (lineShiftRead M j) (lineShiftWrite M j)
      (K j) (s j) (hfiber j) (hcoheight j) (hweight j) (hline j))
    (fun j => blockPairLetter_hodgeCompatible M ω hω (lineShiftRead M j)
      (lineShiftWrite M j) (K j) (s j) (hfiber j) (hcoheight j) (hweight j) (hline j))
    (fun j => blockPairLetter_hodgeOperator_eq M ω hω j (lineShiftRead M j)
      (lineShiftWrite M j) rfl rfl (K j) (s j) (hfiber j) (hcoheight j) (hweight j)
      (hline j))

/-! ## §6 Receipts (the audit law: `#check` + `#print axioms` on every theorem) -/

#check @GSTBlockPairLetterOperator.lineShiftRead
#check @GSTBlockPairLetterOperator.lineShiftWrite
#check @GSTBlockPairLetterOperator.lineShiftRead_val
#check @GSTBlockPairLetterOperator.lineShiftWrite_val
#check @GSTBlockPairLetterOperator.lineOneClass_eq_pointClass
#check @GSTBlockPairLetterOperator.lineOneBasis_coe_pointClass
#check @GSTBlockPairLetterOperator.blockPairLetter_hodgeOperator_eq
#check @GSTBlockPairLetterOperator.blockPairShiftLetterSupply
#check @GSTBlockPairLetterOperator.blockPairLetter_fold_supply
#check @GSTBlockPairLetterOperator.blockPairLetter_liveCapacityChart

#print axioms GSTBlockPairLetterOperator.lineShiftRead_val
#print axioms GSTBlockPairLetterOperator.lineShiftWrite_val
#print axioms GSTBlockPairLetterOperator.lineOneClass_eq_pointClass
#print axioms GSTBlockPairLetterOperator.lineOneBasis_coe_pointClass
#print axioms GSTBlockPairLetterOperator.blockPairLetter_hodgeOperator_eq
#print axioms GSTBlockPairLetterOperator.blockPairShiftLetterSupply
#print axioms GSTBlockPairLetterOperator.blockPairLetter_fold_supply
#print axioms GSTBlockPairLetterOperator.blockPairLetter_liveCapacityChart

end GSTBlockPairLetterOperator

end -- noncomputable section

/-! ## STRIKE STATUS (W2-B, GAP-E part 2)

LANDED HERE: the operator identification layer of the block-pair cascade —
the shift-index casts carrying the R4 leg-order pin (§1), the class bridges
identifying the chart basis vectors with the point classes (§2), THE CORE
IDENTIFICATION `blockPairLetter_hodgeOperator_eq`: the letter's `hodgeOperator`
IS the shift letter `shiftLetter (lineOneBasis M ω hω) j` at the pinned legs
`(c, c') = (j, j+1)` (§3), the geometry-family supply of W1-E's packaged
`ShiftLetterSupply` predicate (§4), and the ASSEMBLY: the chart's `hT` fold
membership and the ternary `LiveCapacityChart` row, each ONE application of
W1-E's frozen theorems at the three names (§5).

THE INTERFACE (one, named): the GAP-B geometry family — `K`, `s`, `hfiber`,
`hcoheight`, `hweight`, `hline`, per `j : Fin (M-1)` at the pinned legs — is
the GAP-B deliverable (W1-A's abstract pair constructor over GAP-A's block
embeddings).  Feed it and the fold supply of the weight-one line chart fires;
the `M = 1` boundary is W1-E's zero-fold row.

No `sorry`, no new axioms, no `native_decide`; the CI lane owns the kernel
check. -/
