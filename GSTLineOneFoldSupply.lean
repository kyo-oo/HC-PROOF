/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# WAVE-23 W1-E — THE FOLD-SUPPLY REDUCTION AT THE WEIGHT-ONE LINE CHART

THE TARGET (GSTFiniteLineCapacityChart.lean:374-381, verbatim):

    theorem lineOne_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
        successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
                (lineDatum M ω) 1 // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2))

This module lands THE REDUCTION: the target follows from the letter supply —
the shift-letter operator identifications that W1-D's letter module states.
The final assembly is ONE APPLICATION of `lineOne_fold_supply` (§3) at W1-D's
three frozen names (`blockPairLetter`, `blockPairLetter_hodgeCompatible`,
`blockPairLetter_hodgeOperator_eq` — the names the corpus itself designed at
GSTFiniteLineShiftSupply.lean:243-245 and :586-617, GAP-E).

## The mechanism (twin idiom, corpus-green throughout)

The fold IS the sum of the shift letters `E_{j+1,j}`
(`fold_eq_sum_shiftLetter`, GSTFiniteLineShiftSupply.lean:183), and a sum of
supplied letters lies in the supply span (`fold_mem_of_shift_letters`, :224).
A supplied letter's operator enters the span by the corpus's own letter
receipt (the `SupplySpan_letter` idiom, GSTQuadricSupplyDischarge.lean:59-61:
`Submodule.subset_span (Set.mem_range_self ⟨R, hR⟩)`).  Zero new mechanisms:
the reduction is the span-membership triangle
`fold = ∑ letters` + `each letter ∈ span` + `span is closed under sums`.

## What this module contains (file order)

* §1 THE LETTER-SUPPLY INTERFACE: `ShiftLetterSupply` — GAP-E existentially
  packaged (every shift letter of the point-class basis is the Hodge operator
  of a Hodge-compatible realized closed correspondence of the chart), plus
  the vacuity receipt at `M = 1` (the index type `Fin 0` is empty).
* §2 THE REDUCTION, ALL-`M` FORM: `lineOne_fold_supply_of_shiftLetterSupply` —
  valid on the WHOLE `NeZero M` range; at `M = 1` the supply is vacuous and
  the fold is the empty sum.  No `hM` anywhere in the proof.
* §3 THE FROZEN INTERFACE: `lineOne_fold_supply` — the verbatim target
  signature plus W1-D's three names as hypotheses (the drop-in: the assembly
  is one application).
* §4 THE POINTWISE FORM: basis-value identifications upgrade to operator
  identifications through `Module.Basis.ext` (the corpus's own closer,
  GSTFiniteLineShiftSupply.lean:185).
* §5 THE SINGLE-LETTER FORM: one Hodge-compatible realized correspondence
  whose operator IS the whole fold (the composed `E₁₀`-type route's landing
  shape).
* §6 THE COMPOSED ROUTE: the composition strike's `ComposedSupplySpan` crosses
  into the weapon's span through `PairwiseCompositeRealized`
  (`supplySpan_mem_of_composedSupplySpan`, GSTCorrespondenceComp.lean:312).
* §7 THE `M = 1` ROW: the fold is `0`, in every span (the raw-span twin of the
  corpus's `finiteLine_fold_supply_M_one`, GSTFiniteLineShiftSupply.lean:253).
* §8 THE CAPSTONES: `LiveCapacityChart` at the chart from the letters, both
  ranges (`M ≥ 2` through §3, `M = 1` through §7) — the terminal weapon's
  per-chart row, one application from W1-D's landing.

REGISTRATION NOTE (on CI integration, per the wave-23 registration recipe):
register as a NEW ROOT of `GSTHodgeProofSpineLib` — append `, "GSTLineOneFoldSupply"`
after `"GSTQuadricRulingLetterSupply"` at lakefile.toml:2169 — and regenerate
the module inventory (scripts/gst-proof/import-map.py) in the SAME commit. The
import cone adds only existing registered spine roots (GSTFiniteLineShiftSupply,
GSTCorrespondenceComp, GSTFiniteLineCapacityChart — root-to-root imports, the
corpus's own green pattern) — no banned module, no cycle. STRIKE LAW: this
module is a ROOT; no lane entry imports it (the endgame assembler fires inside
its own root).

Every theorem is a composition of CI-green corpus pieces. No `sorry`, no
`admit`, no new axioms, no `native_decide`.
-/

import GSTFiniteLineShiftSupply
import GSTCorrespondenceComp
import GSTFiniteLineCapacityChart

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTPersistentHilbertReturn
open GSTSphereUnionComponents
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineShiftSupply
open GSTQuadricCompositionSupply
open GSTCorrespondenceComp
open GSTUniversalGenuineClosure

namespace GSTLineOneFoldSupply

/-! ## §1 The letter-supply interface (co-designed with W1-D, GAP-E packaged) -/

/-- **THE SHIFT-LETTER SUPPLY PREDICATE.**  GAP-E of the block-pair design
(GSTFiniteLineShiftSupply.lean:583-617), existentially packaged: every shift
letter `E_{j+1,j}` of the point-class basis `lineOneBasis M ω hω`
(`shiftLetter`, GSTFiniteLineShiftSupply.lean:123) is the Hodge operator of a
Hodge-compatible realized closed correspondence of the weight-one line chart
at the datum `lineDatum M ω`.  This is the exact operator-identification
demand — the geometric route (direct block-pair letters, composed letters, or
any other construction) is free: the reduction consumes only the packaged
identification. -/
def ShiftLetterSupply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    Prop :=
  ∀ j : Fin (M - 1), ∃ R : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
      (lineDatum M ω) 1, ∃ hR : R.HodgeCompatible,
    R.hodgeOperator hR = shiftLetter (lineOneBasis M ω hω) j

/-- **THE `M = 1` VACUITY RECEIPT.**  At the monogenic boundary `M = 1` the
letter index type is `Fin 0`, so the shift-letter supply holds vacuously —
the boundary costs nothing on the supply side. -/
theorem shiftLetterSupply_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    ShiftLetterSupply 1 ω hω := by
  intro j
  exact absurd j.2 (by omega)

/-! ## §2 The reduction, all-`M` form -/

/-- **THE REDUCTION.**  From the shift-letter supply to the fold membership:
the successor fold of the point-class basis lies in the span of the Hodge
operators of the Hodge-compatible realized correspondences of the chart.
The proof is the span triangle: the fold is the sum of the shift letters
(`fold_eq_sum_shiftLetter`), each shift letter is a supplied letter operator
(the hypothesis, enters the span by `Submodule.subset_span` +
`Set.mem_range_self`), and the span is closed under sums
(`fold_mem_of_shift_letters`, GSTFiniteLineShiftSupply.lean:224).

VALID ON THE WHOLE `NeZero M` RANGE: at `M = 1` the supply is vacuous
(`shiftLetterSupply_M_one`) and the fold is the empty sum — the `hM : 2 ≤ M`
pin of the frozen target is a range annotation, not a proof obligation. -/
theorem lineOne_fold_supply_of_shiftLetterSupply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hletters : ShiftLetterSupply M ω hω) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  have hmem : ∀ j : Fin (M - 1),
      shiftLetter (lineOneBasis M ω hω) j ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
              (lineDatum M ω) 1 // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2)) := by
    intro j
    obtain ⟨R, hR, hRop⟩ := hletters j
    rw [← hRop]
    exact Submodule.subset_span (Set.mem_range_self ⟨R, hR⟩)
  exact fold_mem_of_shift_letters (lineOneBasis M ω hω)
    (Submodule.span ℚ (Set.range (fun r :
      {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
          (lineDatum M ω) 1 // r.HodgeCompatible} =>
        r.1.hodgeOperator r.2)))
    (fun j => shiftLetter (lineOneBasis M ω hω) j) hmem (fun j => rfl)

/-! ## §3 The frozen interface — the verbatim target plus W1-D's names -/

/-- **THE FOLD-SUPPLY REDUCTION AT W1-D'S NAMES — the assembly drop-in.**
The verbatim target signature (GSTFiniteLineCapacityChart.lean:374-381) with
the letter module's three frozen names as hypotheses:

* `blockPairLetter` — the block-pair letter at `(c, c') := (j, j+1)`
  (GAP-E's `blockPairLetter M ω hω j`, GSTFiniteLineShiftSupply.lean:586-589);
* `blockPairLetter_hodgeCompatible` — its compatibility certificate
  (:602-604);
* `blockPairLetter_hodgeOperator_eq` — its matrix receipt: the letter's Hodge
  operator IS the shift letter at the point-class basis (:609-617).

Once W1-D's module lands the three names, the assembly is the single
application recorded in the module header. The `hM` pin is consumed for the
range ledger (`0 < M - 1`: the pinned range carries at least one letter
index); the reduction itself is §2's all-`M` theorem. -/
theorem lineOne_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (blockPairLetter : Fin (M - 1) →
      RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1)
    (blockPairLetter_hodgeCompatible : ∀ j : Fin (M - 1),
      (blockPairLetter j).HodgeCompatible)
    (blockPairLetter_hodgeOperator_eq : ∀ j : Fin (M - 1),
      (blockPairLetter j).hodgeOperator (blockPairLetter_hodgeCompatible j) =
        shiftLetter (lineOneBasis M ω hω) j) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  have _hpin : 0 < M - 1 := by omega
  exact lineOne_fold_supply_of_shiftLetterSupply M ω hω
    (fun j => ⟨blockPairLetter j, blockPairLetter_hodgeCompatible j,
      blockPairLetter_hodgeOperator_eq j⟩)

/-! ## §4 The pointwise form (basis values upgrade to operators) -/

/-- **THE POINTWISE-LETTER REDUCTION.**  If each letter's Hodge operator
agrees with its shift letter ON THE POINT-CLASS BASIS VECTORS, the operator
identification follows (`Module.Basis.ext` — two fiber endomorphisms agreeing
on a basis are equal), and §2 closes.  This is the interface form for a
letter module that lands pointwise action receipts instead of operator
equations. -/
theorem lineOne_fold_supply_of_pointwise_letters (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (R : Fin (M - 1) → RealizedFiniteClosedCorrespondence (finiteLineWorld M)
      (lineDatum M ω) 1)
    (hR : ∀ j : Fin (M - 1), (R j).HodgeCompatible)
    (hval : ∀ (j : Fin (M - 1)) (k : Fin (M - 1 + 1)),
      (R j).hodgeOperator (hR j) (lineOneBasis M ω hω k) =
        shiftLetter (lineOneBasis M ω hω) j (lineOneBasis M ω hω k)) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  have hsup : ShiftLetterSupply M ω hω := by
    intro j
    refine ⟨R j, hR j, ?_⟩
    apply Module.Basis.ext (lineOneBasis M ω hω)
    intro k
    exact hval j k
  exact lineOne_fold_supply_of_shiftLetterSupply M ω hω hsup

/-! ## §5 The single-letter form (the composed route's landing shape) -/

/-- **THE SINGLE-LETTER REDUCTION.**  One Hodge-compatible realized closed
correspondence whose Hodge operator IS the whole successor fold supplies the
row immediately (the letter receipt, no decomposition).  This is the landing
shape of a composed `E₁₀`-type construction packaged as a single realized
correspondence (the `comp` constructor of GSTCorrespondenceComp.lean:150
produces exactly such single correspondences from composite geometry). -/
theorem lineOne_fold_supply_of_singleLetter (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (R : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1)
    (hR : R.HodgeCompatible)
    (hRop : R.hodgeOperator hR =
      successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  rw [← hRop]
  exact Submodule.subset_span (Set.mem_range_self ⟨R, hR⟩)

/-! ## §6 The composed route (the composition strike's span crossing) -/

/-- **THE COMPOSED-SPAN CROSSING.**  Under the correspondence-level
composition closure `PairwiseCompositeRealized` (GSTCorrespondenceComp.lean:284
— every pairwise composition of Hodge-compatible realized letters is realized
by a single correspondence), the composition strike's `ComposedSupplySpan`
sits inside the weapon's span (`supplySpan_mem_of_composedSupplySpan`, :312).
A composed supply of the fold — the line-chart analogue of the quadric's
`quadric_offdiag_supply` — therefore lands the target row. -/
theorem lineOne_fold_supply_of_composedSupplySpan (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hpair : PairwiseCompositeRealized (finiteLineWorld M) (lineDatum M ω) 1)
    (hcomp : successorFold (M - 1) (lineOneBasis M ω hω)
        (lineOneBasis M ω hω).coord ∈
      ComposedSupplySpan (finiteLineWorld M) (lineDatum M ω) 1) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTCorrespondenceComp.supplySpan_mem_of_composedSupplySpan (finiteLineWorld M)
    (lineDatum M ω) 1 hpair hcomp

/-! ## §7 The `M = 1` row (the boundary, raw-span spelling) -/

/-- **THE `M = 1` ROW.**  At the monogenic boundary the fold is the zero
operator (`fold_zero_eq`, GSTFiniteLineShiftSupply.lean:205 — at `n = 0` the
fold has no letters), and zero lies in every span.  The raw-span twin of the
corpus's `finiteLine_fold_supply_M_one` (:253-261): the downstream consumers
`finiteLine_one_live_capacity_row` and `lineOne_liveCapacityChart_of_supply`
(GSTFiniteLineCapacityChart.lean:394/:429) take only `[NeZero M]`, so their
`hT` at `M = 1` is discharged by this row. -/
theorem lineOne_fold_supply_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (1 - 1) (lineOneBasis 1 ω hω) (lineOneBasis 1 ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 1)
            (lineDatum 1 ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  have h0 : successorFold (1 - 1) (lineOneBasis 1 ω hω)
      (lineOneBasis 1 ω hω).coord = 0 :=
    fold_zero_eq _
  rw [h0]
  exact Submodule.zero_mem _

/-! ## §8 The capstones — `LiveCapacityChart` from the letters, both ranges -/

/-- **THE CHART ROW FROM THE SUPPLY, ALL `M`.**  Feeding §2 into the consumer
`lineOne_liveCapacityChart_of_supply` (GSTFiniteLineCapacityChart.lean:429):
the full live-capacity configuration at the weight-one line chart, from the
shift-letter supply alone. -/
theorem lineOne_liveCapacityChart_of_shiftLetterSupply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hletters : ShiftLetterSupply M ω hω) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply M ω hω
    (lineOne_fold_supply_of_shiftLetterSupply M ω hω hletters)

/-- **THE CHART ROW FROM W1-D'S NAMES (the pinned range `M ≥ 2`).**  The
terminal weapon's per-chart configuration at the non-monogenic range, one
application from the letter module's landing. -/
theorem lineOne_liveCapacityChart_of_letters (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (blockPairLetter : Fin (M - 1) →
      RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1)
    (blockPairLetter_hodgeCompatible : ∀ j : Fin (M - 1),
      (blockPairLetter j).HodgeCompatible)
    (blockPairLetter_hodgeOperator_eq : ∀ j : Fin (M - 1),
      (blockPairLetter j).hodgeOperator (blockPairLetter_hodgeCompatible j) =
        shiftLetter (lineOneBasis M ω hω) j) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply M ω hω
    (lineOne_fold_supply M hM ω hω blockPairLetter blockPairLetter_hodgeCompatible
      blockPairLetter_hodgeOperator_eq)

/-- **THE CHART ROW AT THE `M = 1` BOUNDARY.**  The zero-fold row of §7
discharges the consumer's `hT` at the monogenic boundary — the chart row
holds at every `NeZero M` once the letters land. -/
theorem lineOne_liveCapacityChart_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    LiveCapacityChart (finiteLineWorld 1) (lineDatum 1 ω) 1 :=
  GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply 1 ω hω
    (lineOne_fold_supply_M_one ω hω)

/-! ## §9 Receipts (the kernel verdict is the arbiter) -/

#check @GSTLineOneFoldSupply.ShiftLetterSupply
#check @GSTLineOneFoldSupply.shiftLetterSupply_M_one
#check @GSTLineOneFoldSupply.lineOne_fold_supply_of_shiftLetterSupply
#check @GSTLineOneFoldSupply.lineOne_fold_supply
#check @GSTLineOneFoldSupply.lineOne_fold_supply_of_pointwise_letters
#check @GSTLineOneFoldSupply.lineOne_fold_supply_of_singleLetter
#check @GSTLineOneFoldSupply.lineOne_fold_supply_of_composedSupplySpan
#check @GSTLineOneFoldSupply.lineOne_fold_supply_M_one
#check @GSTLineOneFoldSupply.lineOne_liveCapacityChart_of_shiftLetterSupply
#check @GSTLineOneFoldSupply.lineOne_liveCapacityChart_of_letters
#check @GSTLineOneFoldSupply.lineOne_liveCapacityChart_M_one

#print axioms GSTLineOneFoldSupply.shiftLetterSupply_M_one
#print axioms GSTLineOneFoldSupply.lineOne_fold_supply_of_shiftLetterSupply
#print axioms GSTLineOneFoldSupply.lineOne_fold_supply
#print axioms GSTLineOneFoldSupply.lineOne_fold_supply_of_pointwise_letters
#print axioms GSTLineOneFoldSupply.lineOne_fold_supply_of_singleLetter
#print axioms GSTLineOneFoldSupply.lineOne_fold_supply_of_composedSupplySpan
#print axioms GSTLineOneFoldSupply.lineOne_fold_supply_M_one
#print axioms GSTLineOneFoldSupply.lineOne_liveCapacityChart_of_shiftLetterSupply
#print axioms GSTLineOneFoldSupply.lineOne_liveCapacityChart_of_letters
#print axioms GSTLineOneFoldSupply.lineOne_liveCapacityChart_M_one

end GSTLineOneFoldSupply

end -- noncomputable section
