import Mathlib
import GSTFiniteLineShiftSupply
import GSTLineOneFoldSupply
import GSTBlockPairLetterOperator
import GSTBlockPairCorrespondence
import GSTWeightZeroFoldSupply
import GSTFiniteLineCapacityChart
import GSTCanonicalGraphLetterSupply
import GSTCanonicalGenuineFamily
import GSTGraphLetterLiaisonModelWorlds
import GSTUniversalGenuineClosure
import GSTQuadricSupplyDischarge
import GSTQuadricCompositionSupply
import GSTQuadricRulingLetterSupply
import GSTCorrespondenceComp
import GSTCompositionDFoldGeneralization
import GSTPersistentDFoldCore
import GSTNativeColumnConstruction
import GSTOwnerNativeSourceConstruction
import GSTWeaponPackaging

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# R6-D11 — THE SUPPLY LEDGER CENSUS (M4's map, wave-26 refresh)

TASK R6-D11 (wave-26): every letter family's state + route + consumer — the
M4 supply-registry census, the wave-26 successor of the G5-10 ledger
(GSTSupplyLedger, strike-drops).  This module re-reads the registry after the
wave's supply strikes: every family of Hodge-compatible realized closed
correspondences the campaign has constructed, gated, or refuted, its exact
chart, its state (SUPPLIED / CONDITIONAL / OPEN), its route (which corpus
theorem or wave-26 drop supplies it), and the weapon row that eats it.

Every row below is either (a) a re-exposure of a committed corpus theorem at
its VERBATIM statement (copied binder-for-binder from the repo, read at HEAD
`0b7a8ab`; every body is the corpus's own application form), or (b) a NEW law
minted by combining the owner's own theorems (law-synthesis authority — the
navigated-word conversion and the minted-birth span law, §§7-8).  Zero new
geometry is assumed; ZERO placeholder tokens, ZERO assumed-away content
(grep-verified; every hit is prose or a `#print axioms` receipt).

## THE CENSUS (eight families, frozen)

| # | Family | Chart | State | Route | Consumer |
|---|---|---|---|---|---|
| C-1 | Block-pair letters (weight 1) | `finiteLineWorld M`, weight `1`, `lineDatum M ω` | CONDITIONAL — the S1-B2 fiber family is the surviving input | corpus `blockPairLetter_fold_supply` (GSTBlockPairLetterOperator.lean:307-335, verbatim below); R6-B21 manufactures the family at the LANDED `K = blockPairCorrespondence` modulo the one named seam `ProjectiveLinePrimePair` (the ℙ¹ prime-pair law); R6-B22 restates the direct route (`lineOne_fold_supply_of_blockPairGeometry`) and lands the composed alternative | `hT1` → `lineOne_primeRecurrentCapacityRow` → `lineChart_weapon_rows`'s weight-`1` arm (GSTWeaponPackaging.lean:288/:364) → TGR:393 |
| C-2 | Line one (the hT1 lane) | `finiteLineWorld M`, weight `1`, `lineDatum M ω` | CONDITIONAL at `M ≥ 2` (the named missing lemma, frozen at GSTFiniteLineCapacityChart.lean:383-389); SUPPLIED at `M = 1` (the zero fold) | corpus reduction `lineOne_fold_supply_of_shiftLetterSupply` (gate `ShiftLetterSupply` = GL-2's line spelling, GSTLineOneFoldSupply.lean:116/:146); R6-B22 kills it by TWO routes: the composed correction `E_{j+1,j} = E_{j+1,j+1} ∘ ρ^{M-1}` under S1 (`lineOne_fold_supply_of_diagLetters`), and the direct block-pair route (C-1) | `finiteLine_one_live_capacity_row` / `lineOne_liveCapacityChart_of_supply` (GSTFiniteLineCapacityChart.lean:403/:438) — the weapon's weight-`1` per-chart `h` slot |
| C-3 | Weight zero (the hT0 lane) | `finiteLineWorld M`, weight `0`, `lineDatum M ω` | SUPPLIED at every `M ≥ 1` — `hT0` IS DEAD | corpus `lineZero_fold_supply` + `lineZero_liveCapacityChart` + `lineZero_cyclic_certificate` (GSTWeightZeroFoldSupply.lean:675/:709/:721); the weapon rows with `hT0` constructed (:732/:749) and the §6 packaging with ONE surviving supply hypothesis (:762) | `lineZero_primeRecurrentCapacityRow_hT0` → `lineChart_weapon_rows_hT0` → `GSTHypothesis_of_lineChart_rows_hT0_discharged` |
| C-4 | Graph letters (GL-1/GL-2) | the model datums (finite-point, twelve-point, line), every weight; the canonical record | GL-1 SUPPLIED (datum-level, zero premises); GL-2 CONDITIONAL (the shift-letter operator identities are the named gate) | corpus liaisons (GSTGraphLetterLiaisonModelWorlds.lean:344/:353/:428/:435) + the span triangle `canonical_fold_supply_of_shiftLetterSupply` (GSTCanonicalGraphLetterSupply.lean:473); G5-2..G5-5 drops re-fire GL-1 per world; G5-8's GL-2 instances staged; R6-B15 instantiates the block chart's channels/routes concretely | `canonical_liveCapacityChart_of_shiftLetterSupply` (GSTCanonicalGraphLetterSupply.lean:617-645) — the record's chart assembly; `lineDatum_fold_supply_one` — the struck chart's graph family face |
| C-5 | Ruling words (the quadric middle chart) | `quadricWorld m`, `quadricDatum`, the middle chart | swap letter SUPPLIED; the off-diagonal ruling letter `E₁₀` CONDITIONAL (the named gate `QuadricRulingLetterSupply`); the projector algebra SUPPLIED (partition of unity); the diagonal-and-swap span REFUTED | corpus `quadric_supply_of_rulingLetter` (gate ⇒ row, GSTQuadricSupplyDischarge.lean:321); R6-B17 constructs the ruling projectors P₀/P₁, realizes P₁∘S∘P₀ = E₁₀ as a composed pair, and discharges the gate under the projector gates + the composite geometry (`rulingCompositeLetter_of_gates`); R6-B20's word factory saturates the whole middle endomorphism algebra under the (E₁₀+E₁₁) gates | the quadric residual's SUPPLY conjunct — `quadric_supply_of_rulingLetter` / `quadric_supplySpan_of_singleCompositeLetter` |
| C-6 | Composed words (all depths) | machinery at every chart; the word span `WordSupplySpan` | CONDITIONAL on S1 (`PairwiseCompositeRealized`) in general; the input DISCHARGED at the point/twelve worlds (all positive weights), ℙⁿ at the pure datum (every weight, span EQUALITY), the line world at weights ≥ 2, and the point worlds' weight `0` by the letter route (`SupplySpan = ⊤`) — R6-B16's drop | corpus `supplySpan_of_compositeWord` (the word theorem), `wordSupplySpan_le_supplySpan` (the S1 crossing, GSTCompositionDFoldGeneralization.lean:678/:516); R6-B16 constructs the S1 input at the four world families (`GSTPairwiseCompositeAtModelWorlds`) | `lineOne_fold_supply_of_composedSupplySpan` (the line chart's composed lane, C-2's second route); the quadric composite rows |
| C-7 | Navigated words (the chart's word itineraries) | any chart with a finite basis; the block chart concretely (R6-B15) | CONDITIONAL — GL-2W: the itineraries themselves are the named frontier; the conversion engine (gate ⇒ supply row) is a THEOREM, minted below (§7) | corpus one-letter gate `DatumShiftLetterSupply` + the word algebra `hodgeLetterWord` (W5-I); R6-B19's drop `GSTGraphNavigationCompositionSupply` carries the identical gate at the `navigationWordOperator` spelling (`navigationWordOperator_eq_wordOperator : rfl`) with the readback/gate-law engine (the owner's `gateMatrix`/`navigationGatedHoles` transplanted to the chart) and the kill row `fold_mem_supplySpan_of_liaison_and_navigationWords`; R6-B15 lands the concrete two-leg channels `pairEdge`, the schedule routes, `pairScheduleRoute_hodge_gate`, and the owner's `CardinalLanding` at the block chart | the chart's supply row (the `hT` slots) — §7's `censusRow_of_navigationWords` fires the fold into the weapon's span from the word itineraries |
| C-8 | Minted births (the D-fold column factory) | any `Program` datum (the owner's D-fold wave calculus); the three sister arms (B23 transport / B24 graph-exotic / B25 saturated) | the matching law SUPPLIED (the graded-birth law is a theorem of the program datum); the SPAN row CONDITIONAL on the letter sockets (each scheduled letter read in the span — minted below, §8); the world-level factories OPEN (the R-QUADRIC / R-OFF(0) residues) | corpus `Program.birth_of_holePacket` (the graded-birth law, GSTPersistentDFoldCore.lean:125-130); R6-B26's drop `GSTDFoldBirthColumnFactory` wraps it: `factory_columns_match` (the matching law derived, never assumed), the wave/terminal/graded-span layer (`run_permanent` re-fired), the three arms, and the read-compatibility contract with B24/B25 | the owner's landing socket `owner_native_source_landing` (GSTOwnerNativeSourceConstruction.lean:86 — the division arm DISCHARGES it with minted columns as `Z`); the graded span `factoryGradedSpan` |

## THE WAVE-26 DROP REGISTRY (the routes, polled at census time)

* **R6-B21** (`GSTBlockPairLetterFiberRows`, staged): the S1-B2 fiber family at the
  landed correspondence — the section `blockPairSection` CONSTRUCTED, the fiber
  row `blockPairCorrespondence_leftFiberFinset_one` KILLED, the strictness
  receipts landed, the coheight/line rows under the ONE named seam
  `ProjectiveLinePrimePair`; the feed `blockPairLetter_fold_supply_of_primePair`
  fires C-1's hypothesis at the pinned leg order.  C-1 stays CONDITIONAL exactly
  on that seam.
* **R6-B22** (`GSTLineOneFoldSupplyFinal`, staged): C-2's composed route — the
  correction `shiftLetter_eq_diagUnit_comp_rotPow`, the ECS escape ledger, the
  diagonal block-pair receipt, the word-form correction, the conversion under S1,
  the direct-route restatement, and both chart capstones.  C-2's state: two
  conditional routes + the M=1 boundary SUPPLIED.
* **R6-B16** (`GSTPairwiseCompositeAtModelWorlds`, staged): C-6's input
  manufactured at the point/twelve/ℙⁿ/line≥2 charts (subsingleton + zero-class
  engines) — S1 is a THEOREM there, REFUTED at the point/twelve weight `0` by
  the correspondence-layer obstruction, LEFT OPEN at the line world's live
  weights 0 and 1.
* **R6-B19** (`GSTGraphNavigationCompositionSupply`, staged): C-7's gate + kill
  row + chart assemblies; the equivalence pair proves the word extension costs
  NOTHING modulo S1 (one-letter ⇒ word free; word ⇒ one-letter under S1).
* **R6-B15** (`GSTNavigationInstanceConcrete`, staged): C-7's concrete
  instantiation at the block chart — `chartSpace` (the corpus's first concrete
  `IndexedSpace`), `pairEdge` (the two legs as ONE channel), the schedule
  routes' chained gate law, the owner's `Route.canonical_square` and
  `CardinalLanding` verbatim, and the W5-I pairing rows' instance battery;
  `pairRow_supply` lands every letter's operator in the weapon's span.
* **R6-B17** (`GSTRulingProjectorsRealized`, staged): C-5's projector strike —
  P₀/P₁ realized, the projector laws, the composed pair `P₁∘S∘P₀` realized with
  ambient operator `quadricFoldOperator` and fiber action `foldLetter` (E₁₀),
  the span-contrast receipt, and the single-letter seam discharging
  `QuadricRulingLetterSupply` under the gates.
* **R6-B20** (`GSTWordAlgebraSupplyFactory`, staged): C-5's word form —
  `RealizedWordSupplySpan` (the realized-word twin of `SupplySpan`), the
  factory-closure law, the σ-equivariant span realized-word-carried with NO
  gate, and the saturation factory law under the two named gates.
* **R6-B26** (`GSTDFoldBirthColumnFactory`, staged): C-8's whole column
  mechanism — the factory structure, `factory_column_graded_birth`,
  `factory_columns_match`, the wave/terminal/graded-span layer, the three arms
  (division DISCHARGING the owner's landing; graph-exotic + saturated sockets),
  and the four-family read-compatibility contract.

## THE SUBSTRATE REPAIR RECEIPT (the held ledger, one token)

The held substrate (`GSTSupplyLedger.lean`, G5-10's drop) restates C-1's
conditional at the `Finset.singleton (s j ξ)` spelling (its line 393) — a DEAD
rc2-Mathlib name (the f10a30f verdict's first casualty class; the
`Finset.singleton` landmine, R6-A21).  The committed corpus spells the same
hypothesis `{s j ξ}` (GSTBlockPairLetterOperator.lean:314, kernel-adjacent).
This census re-exposes the row at the committed green spelling — the repair is
re-exposure-level, zero proof content, and the receipt is recorded here so the
integration lane kills the dead token in the substrate's next revision.

CI REPAIR POINTS (naming/unfolding only, no proof content):
* P1 — `censusRow_iff_rawSpan` rides the `SupplySpan` delta at default
  transparency (the twin receipt `residual_supplySpan_iff`,
  GSTQuadricSupplyDischarge.lean:51-56, an `Iff.rfl`).  If a first compile
  stalls, `show` the goal's RHS through `SupplySpan` first.
* P2 — the re-exposure bodies are the corpus's own application forms (mirrored
  from each theorem's use sites, cited per row); if an instance argument
  diverges, pass it positionally with `@`.
* P3 — the minted rows' corpus calls (`hodgeLetterWord_eq_map_foldr`,
  `supplySpan_of_compositeWord`, `fold_mem_of_shift_letters`,
  `birth_of_holePacket`): mirror W5-I's own proof body
  (GSTCompositionDFoldGeneralization.lean:519-523) and the corpus call forms
  cited inline; if a section-variable position diverges at CI, pass the program
  `P` and the word `W` positionally with `@`.
* P4 — `#print axioms` at the tail: expected set `propext, Quot.sound,
  Classical.choice` (the corpus standard); any EXTRA axiom name printed by
  CI is a leaked seam from above — repair per P1-P3.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

universe u v w x

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTSingularCohomologyMaps
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTPersistentHilbertReturn
open GSTCanonicalGenuineFamily
open GSTQuadricSupplyDischarge
open GSTQuadricCompositionSupply
open GSTUniversalGenuineClosure
open GSTCanonicalGraphLetterSupply
open GSTCorrespondenceComp
open GSTCompositionDFoldGeneralization
open GSTGraphLetterLiaisonModelWorlds
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineShiftSupply
open GSTFiniteLinePointAlgebra
open GSTBlockPairLetterOperator
open GSTBlockPairCorrespondence
open GSTWeightZeroFoldSupply
open GSTWeaponPackaging
open GSTLiveChartCollapse

open GSTSphereUnionComponents
namespace GSTSupplyLedgerCensus

/-! ## §0 The census row form

The registry's single landed form (the ledger's `SupplyRow` twin): the
C-2(iii) fold-supply membership at one chart, in the corpus's named-span
spelling (`SupplySpan`, GSTQuadricSupplyDischarge.lean:44-48).  Every family
row below is either this predicate at a `(world, datum, weight)` cell
(SUPPLIED / CONDITIONAL), a named obstruction, or a minted conversion law. -/

/-- **THE CENSUS-ROW PREDICATE.**  At the chart `(V, H, p)` with the basis
`b : Fin (n+1)`: the successor fold of the basis lies in the span of the
Hodge operators of the Hodge-compatible realized letters.  This is the
`hT`-shaped conjunct of `LiveCapacityChart`
(GSTUniversalGenuineClosure.lean:194-209) and the weapon's `hT` premise
(TGR:393), at the named span. -/
@[reducible] def CensusRow (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)) : Prop :=
  successorFold n b b.coord ∈ SupplySpan V H p

/-- The named-span and raw-span spellings of the census row are the same
predicate (the `SupplySpan` delta; the twin receipt
`residual_supplySpan_iff`, GSTQuadricSupplyDischarge.lean:51-56). -/
theorem censusRow_iff_rawSpan {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)} :
    CensusRow V H p n b ↔ successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  Iff.rfl

/-- **THE SPAN TRIANGLE (census form).**  From the datum-level shift-letter
supply (GL-2: every `E_{j+1,j}` is a Hodge-compatible letter's operator) the
census row holds — the fold is the letter sum, each letter operator is a span
member, spans absorb sums
(`GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_shiftLetterSupply`,
:471-479).  THE C-7 ONE-LETTER ITINERARY ROW: B19's
`DatumNavigationWordSupply_of_shiftLetterSupply` consumes exactly this gate. -/
theorem censusRow_of_shiftLetterSupply (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (hletters : GSTGraphLetterLiaisonModelWorlds.DatumShiftLetterSupply V D p n b) :
    CensusRow V D p n b :=
  GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_shiftLetterSupply V D p n b hletters

/-! ## §1 C-1 — THE BLOCK-PAIR FAMILY (weight 1: CONDITIONAL; weight 0: SUPPLIED)

The correspondence `K = blockPairCorrespondence` is LANDED with its
projection and residue-weight receipts (GSTBlockPairCorrespondence.lean:164/
:218/:234/:252).  The weight-`1` supply is ONE geometry family away: the S1-B2
fiber rows at the pinned R4 leg order `(lineShiftRead, lineShiftWrite)` —
R6-B21's front, carried modulo the one named seam `ProjectiveLinePrimePair`.
The weight-`0` twin is a THEOREM (the generic-point fiber law below; the full
supply row is §3's C-3). -/

/-- **C-1 (CONDITIONAL) — THE BLOCK-PAIR LETTERS' WEIGHT-1 SUPPLY.**  Given
the GAP-B geometry family at the R4 leg order, the weight-`1` chart's `hT`
is ONE APPLICATION of W1-E's frozen reduction
(`GSTBlockPairLetterOperator.blockPairLetter_fold_supply`,
GSTBlockPairLetterOperator.lean:307-335, VERBATIM — at the committed
`{s j ξ}` Finset spelling, killing the substrate's dead `Finset.singleton`
token).  ROUTE: R6-B21's drop manufactures the four fiber laws at the LANDED
`K` (`blockPairSection`, `blockPairCorrespondence_leftFiberFinset_one`,
the strictness receipts) modulo `ProjectiveLinePrimePair`; R6-B22 restates
this very row (`lineOne_fold_supply_of_blockPairGeometry`) and lands the
composed alternative beside it.  CONSUMER: the `hT1` lane (§2, C-2). -/
theorem blockPair_weightOne_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (K : Fin (M - 1) → FiniteClosedCorrespondence (finiteLineWorld M))
    (s : (j : Fin (M - 1)) → CodimensionPoint (finiteLineWorld M).X 1 → (K j).carrier)
    (hfiber : ∀ (j : Fin (M - 1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1),
      (K j).leftFiberFinset ξ.1 =
        if lineIndexOfGeneric M (lineComponentOf M ξ) = lineShiftRead M j then
          {s j ξ} else ∅)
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
  GSTBlockPairLetterOperator.blockPairLetter_fold_supply M hM ω hω K s hfiber
    hcoheight hweight hline

/-- **C-1 (SUPPLIED, geometry) — THE WEIGHT-0 GENERIC-POINT FIBER LAW.**  The
landed block-pair correspondence's left fiber over a COHEIGHT-ZERO point is
the singleton at the ℙ¹ generic point on line `c`, empty off it — the
mechanism row behind C-3's dead `hT0` (`GSTWeightZeroFoldSupply.blockPairCorrespondence_leftFiberFinset_zero`,
:334-337, VERBATIM).  ROUTE: landed corpus (W2-G); R6-B21 lifts this exact
move one weight (`blockPairCorrespondence_leftFiberFinset_one`).  CONSUMER:
the weight-`0` letters `lineZeroPairLetter` (§3's supply row). -/
theorem blockPair_weightZero_fiber_law (M : ℕ) [NeZero M] (c c' : Fin M)
    (η : CodimensionPoint (finiteLineWorld M).X 0) :
    (blockPairCorrespondence M c c').leftFiberFinset η.1 =
      if lineIndexOfGeneric M η = c then {projOneGenericPoint} else ∅ :=
  GSTWeightZeroFoldSupply.blockPairCorrespondence_leftFiberFinset_zero M c c' η

/-! ## §2 C-2 — THE LINE-ONE FAMILY (the hT1 lane)

The struck chart's live weight.  STATE: CONDITIONAL at `M ≥ 2` (the named
missing lemma, frozen at GSTFiniteLineCapacityChart.lean:383-389 as prose);
SUPPLIED at `M = 1`.  Every conversion engine is corpus-landed; the two
strike routes are R6-B22's (composed correction under S1; direct block-pair
letters through §1). -/

/- **C-2 (the gate) — GL-2's line spelling.**  Every shift letter
`E_{j+1,j}` of the point-class basis is a Hodge-compatible letter's operator
(`GSTLineOneFoldSupply.ShiftLetterSupply`, :116-121, the def, cited at its
verbatim shape).  THE STATE: this gate is the surviving input at `M ≥ 2`;
G5-8's line weight-`1` instance lands it at the G5-1 interface, and R6-B22's
rotation-letter battery lands its composed correction content. -/
#check @GSTLineOneFoldSupply.ShiftLetterSupply

/-- **C-2 (CONDITIONAL) — THE SPAN TRIANGLE AT THE STRUCK CHART.**  From the
shift-letter gate the weight-`1` fold membership holds
(`GSTLineOneFoldSupply.lineOne_fold_supply_of_shiftLetterSupply`, :146-169,
VERBATIM).  CONSUMER: `lineOne_liveCapacityChart_of_supply` (§9) — the
weapon's weight-`1` arm. -/
theorem lineOne_of_shiftLetterSupply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hletters : GSTLineOneFoldSupply.ShiftLetterSupply M ω hω) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupply.lineOne_fold_supply_of_shiftLetterSupply M ω hω hletters

/-- **C-2 (CONDITIONAL) — THE THREE-NAME ASSEMBLY.**  The verbatim frozen
target's reduction: given the block-pair letters, their compatibility
certificates, and their operator equations, the `hT1` membership fires
(`GSTLineOneFoldSupply.lineOne_fold_supply`, :188-205, VERBATIM).  ROUTE:
this is the EXACT row R6-B21 feeds (its `blockPairLetter_fold_supply_of_
primePair` fires §1's hypothesis into this shape) and the direct-route
restatement of R6-B22 (`lineOne_fold_supply_of_blockPairGeometry`). -/
theorem lineOne_of_threeNames (M : ℕ) [NeZero M] (hM : 2 ≤ M)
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
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupply.lineOne_fold_supply M hM ω hω blockPairLetter
    blockPairLetter_hodgeCompatible blockPairLetter_hodgeOperator_eq

/-- **C-2 (CONDITIONAL) — THE SINGLE-LETTER LANDING.**  One Hodge-compatible
letter whose operator IS the whole fold supplies the row outright
(`GSTLineOneFoldSupply.lineOne_fold_supply_of_singleLetter`, :244-256,
VERBATIM).  ROUTE: the quadric twin is R6-B17's `rulingCompositeLetter`
(the E₁₀ composed correspondence discharging `QuadricRulingLetterSupply` in
exactly this shape); R6-B22's rotation word collapses into it under S1. -/
theorem lineOne_of_singleLetter (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (R : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1)
    (hR : R.HodgeCompatible)
    (hRop : R.hodgeOperator hR =
      successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupply.lineOne_fold_supply_of_singleLetter M ω hω R hR hRop

/-- **C-2 (CONDITIONAL, R6-B22's route) — THE COMPOSED-SPAN CROSSING.**  Under
the correspondence-level composition closure `PairwiseCompositeRealized`
(the S1 input), the composition strike's `ComposedSupplySpan` crosses into
the weapon's single supply span, and a composed supply of the fold lands the
row (`GSTLineOneFoldSupply.lineOne_fold_supply_of_composedSupplySpan`,
:267-279, VERBATIM).  ROUTE: R6-B22's composed correction
`E_{j+1,j} = E_{j+1,j+1} ∘ ρ^{M-1}` rides exactly this crossing; R6-B16
supplies the S1 input at the line world's weights ≥ 2, leaving the LIVE
weights 0 and 1 as the named seam. -/
theorem lineOne_of_composedSpan (M : ℕ) [NeZero M]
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
  GSTLineOneFoldSupply.lineOne_fold_supply_of_composedSupplySpan M ω hω hpair hcomp

/-- **C-2 (SUPPLIED boundary) — THE `M = 1` ROW.**  At the monogenic
boundary the fold is the zero operator and zero lies in every span
(`GSTLineOneFoldSupply.lineOne_fold_supply_M_one`, :290-301, VERBATIM). -/
theorem lineOne_boundary_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (1 - 1) (lineOneBasis 1 ω hω) (lineOneBasis 1 ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 1)
            (lineDatum 1 ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupply.lineOne_fold_supply_M_one ω hω

/-- **C-2 (CONDITIONAL capstone) — THE LIVE CAPACITY CHART FROM THE
LETTERS.**  The three-name assembly fed into the packaging consumer
(`GSTLineOneFoldSupply.lineOne_liveCapacityChart_of_letters`, :319-331,
VERBATIM).  CONSUMER (the weapon's ternary row): this is the
`LiveCapacityChart` at the struck chart, the §6 target shape. -/
theorem lineOne_chart_of_letters (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (blockPairLetter : Fin (M - 1) →
      RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1)
    (blockPairLetter_hodgeCompatible : ∀ j : Fin (M - 1),
      (blockPairLetter j).HodgeCompatible)
    (blockPairLetter_hodgeOperator_eq : ∀ j : Fin (M - 1),
      (blockPairLetter j).hodgeOperator (blockPairLetter_hodgeCompatible j) =
        shiftLetter (lineOneBasis M ω hω) j) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTLineOneFoldSupply.lineOne_liveCapacityChart_of_letters M hM ω hω
    blockPairLetter blockPairLetter_hodgeCompatible blockPairLetter_hodgeOperator_eq

/-! ## §3 C-3 — THE WEIGHT-ZERO FAMILY (SUPPLIED; `hT0` IS DEAD)

The full landed battery at the weight-`0` chart, from the letters
(`lineZeroPairLetter`, the block-pair correspondences with the component-iso
conjugate matrix units) through the weapon row and the packaging with ONE
surviving supply hypothesis (`hT1`). -/

/-- **C-3 (SUPPLIED) — THE WEIGHT-0 FOLD SUPPLY.**  LANDED at EVERY `M ≥ 1`
with NO geometry hypothesis
(`GSTWeightZeroFoldSupply.lineZero_fold_supply`, :675-700, VERBATIM).
ROUTE: landed corpus (W2-G's weight-0 strike); the block-pair weight-`0`
letters + the proven operator equation.  CONSUMER: the weapon's weight-`0`
arm below. -/
theorem weightZero_fold_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTWeightZeroFoldSupply.lineZero_fold_supply M ω

/-- **C-3 (SUPPLIED) — THE WEIGHT-0 LIVE CAPACITY CHART, UNCONDITIONAL**
(`GSTWeightZeroFoldSupply.lineZero_liveCapacityChart`, :709-712, VERBATIM). -/
theorem weightZero_liveCapacityChart (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 0 :=
  GSTWeightZeroFoldSupply.lineZero_liveCapacityChart M ω

/-- **C-3 (SUPPLIED) — THE KRYLOV-CYCLIC CERTIFICATE.**  The green
capacity⇒sources engine fires at the non-monogenic weight-`0` chart — THE
MODEL INSTANCE of the disconnected-carrier mechanism (S-13's Vandermonde
front) (`GSTWeightZeroFoldSupply.lineZero_cyclic_certificate`, :721-726,
VERBATIM). -/
theorem weightZero_cyclic_certificate (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finiteLineWorld M)
        (lineDatum M ω) 0, C.IsKrylovCyclic :=
  GSTWeightZeroFoldSupply.lineZero_cyclic_certificate M ω

/-- **C-3 (SUPPLIED) — THE WEAPON'S WEIGHT-0 LIVE ROW, UNCONDITIONAL.**  The
packaged `PrimeRecurrentCapacityRow` at the weight-`0` chart with its `hT`
conjunct CONSTRUCTED (`GSTWeightZeroFoldSupply.lineZero_primeRecurrentCapacityRow_hT0`,
:749-754, VERBATIM).  CONSUMER: TGR:393's per-chart `h` disjunct at weight
`0` — SUPPLIED outright. -/
theorem weightZero_weapon_row (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (q : ℕ) [Fact (Nat.Prime q)] :
    PrimeRecurrentCapacityRow (emptyWorlds Unit) q
      (finiteLineWorld M) (lineDatum M ω) 0 :=
  GSTWeightZeroFoldSupply.lineZero_primeRecurrentCapacityRow_hT0 M ω q

/-- **C-3 (SUPPLIED) — THE PER-CHART WEAPON ROWS WITH `hT0` DISCHARGED.**
Every weight of the line datum satisfies the weapon's per-chart disjunction
with the weight-`0` supply constructed; the weight-`1` supply `hT1` remains
the lane's hypothesis (`GSTWeightZeroFoldSupply.lineChart_weapon_rows_hT0`,
:732-744, VERBATIM).  CONSUMER: the §6 packaging's line-world rows. -/
theorem weightZero_weapon_rows (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∀ p : ℕ,
      Subsingleton (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q
        (finiteLineWorld M) (lineDatum M ω) p :=
  GSTWeightZeroFoldSupply.lineChart_weapon_rows_hT0 M ω hω q hT1

/-- **C-3 (SUPPLIED) — THE §6 PACKAGING WITH `hT0` DISCHARGED.**  The main
packaging theorem with the weight-`0` fold supply constructed: the universal
GST hypothesis for any family identified with the line datum at the struck
world follows from `hT1` (C-2's lane) and the off-world rows ALONE — the line
world's weapon row carries ONE residual supply hypothesis
(`GSTWeightZeroFoldSupply.GSTHypothesis_of_lineChart_rows_hT0_discharged`,
:762-778, VERBATIM).  CONSUMER: TGR:393 → `GSTHypothesis`. -/
theorem weightZero_packaging_hT0_discharged
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hdata : data (finiteLineWorld M) = lineDatum M ω)
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hoff : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), V ≠ finiteLineWorld M →
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTWeightZeroFoldSupply.GSTHypothesis_of_lineChart_rows_hT0_discharged data q M ω
    hω hdata hT1 hoff

/-- **C-3 (SUPPLIED boundary) — THE `M = 1` WEIGHT-0 ROW.**  The zero-fold
boundary, no liveness fence (`GSTWeaponPackaging.lineZero_fold_supply_at_M_one`,
:341-352, VERBATIM). -/
theorem weightZero_boundary_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    successorFold (1 - 1) (lineZeroBasis 1 ω) (lineZeroBasis 1 ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 1)
            (lineDatum 1 ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTWeaponPackaging.lineZero_fold_supply_at_M_one ω

/-! ## §4 C-4 — THE GRAPH FAMILY (GL-1 SUPPLIED; GL-2 CONDITIONAL)

GL-1 (the liaison) is DERIVED at the model datums — zero premises, every
weight, the three fiber-shape engines.  GL-2 (the operator identities) is
the named gate; the canonical-record rows are the conditionals. -/

/-- **C-4 (SUPPLIED) — GL-1 AT THE FINITE-POINT DATUM, EVERY WEIGHT, NO
PREMISE** (`GSTGraphLetterLiaisonModelWorlds.finitePoint_liaison`, :344-349,
VERBATIM).  ROUTE: landed corpus (W6-G); the G5-2 drop re-fires the
positive-weight vanishing at the constructed bigrading. -/
theorem graph_liaison_finitePoint (N : ℕ) [NeZero N] (p : ℕ) :
    GSTGraphLetterLiaisonModelWorlds.GraphLetterHodgeLiaisonAt
      (GSTFinitePointWorldCarrier.finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) p :=
  GSTGraphLetterLiaisonModelWorlds.finitePoint_liaison N p

/-- **C-4 (SUPPLIED) — GL-1 AT THE TWELVE-POINT DATUM, EVERY WEIGHT, NO
PREMISE** (`GSTGraphLetterLiaisonModelWorlds.twelvePoint_liaison`,
:353-358, VERBATIM).  ROUTE: landed corpus (W6-G); the G5-4 drop re-fires. -/
theorem graph_liaison_twelvePoint (p : ℕ) :
    GSTGraphLetterLiaisonModelWorlds.GraphLetterHodgeLiaisonAt
      GSTTwelvePointWorldCarrier.twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData p :=
  GSTGraphLetterLiaisonModelWorlds.twelvePoint_liaison p

/-- **C-4 (SUPPLIED) — GL-1 AT THE LINE WORLD'S WEIGHT-ONE CHART, NO
PREMISE** (`GSTGraphLetterLiaisonModelWorlds.lineDatum_liaison_one`,
:428-431, VERBATIM).  THE STRUCK CHART'S OWN GL-1 ROW: the live weight rides
the algebraic-generation engine.  CONSUMER: the datum-level fused supply
below — GL-1 is GONE from its hypotheses. -/
theorem graph_liaison_lineOne (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    GSTGraphLetterLiaisonModelWorlds.GraphLetterHodgeLiaisonAt
      (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTGraphLetterLiaisonModelWorlds.lineDatum_liaison_one M ω

/-- **C-4 (SUPPLIED) — EVERY GRAPH LETTER AT THE STRUCK CHART DATUM IS
HODGE-COMPATIBLE** — every weight, every spine, every endomorphism
(`GSTGraphLetterLiaisonModelWorlds.lineDatum_graphLetter_hodgeCompatible`,
:435-441, VERBATIM).  CONSUMER: R6-B19's itinerary letters take their
certificates from exactly this row. -/
theorem graph_letters_hodgeCompatible_lineDatum (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ)
    (G : GeometricCycleClassSpine (finiteLineWorld M) (lineDatum M ω))
    (f : ComplexSchemeEndomorphism (finiteLineWorld M)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible :=
  GSTGraphLetterLiaisonModelWorlds.lineDatum_graphLetter_hodgeCompatible M ω p G f

/-- **C-4 (SUPPLIED, datum level) — THE FUSED SUPPLY WITH GL-1 DISCHARGED.**
At a datum where the liaison holds, the operator identities alone land the
fold in the supply span (`GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_liaison_and_graphOps`,
:517-528, VERBATIM).  CONSUMER: the chart's census row; R6-B19's kill row is
this row's word-level extension. -/
theorem graph_datum_fused_supply {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (G : GeometricCycleClassSpine V D)
    (hG1 : GSTGraphLetterLiaisonModelWorlds.GraphLetterHodgeLiaisonAt V D p)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold n b b.coord ∈ SupplySpan V D p :=
  GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_liaison_and_graphOps G hG1 f hop

/-- **C-4 (CONDITIONAL) — GL-2 AT THE CANONICAL RECORD: the C-2(iii)
DISCHARGE FROM THE SHIFT-LETTER SUPPLY** (`GSTCanonicalGraphLetterSupply.canonical_fold_supply_of_shiftLetterSupply`,
:473-494, VERBATIM).  GL-2's grade: HC-grade (the live rank-≥2 source
birth) — the frontier G5-8 strikes at the model worlds (its drop staged;
the twelve-point chart BASIS is the named missing door). -/
theorem graph_canonical_of_shiftLetters
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hletters : CanonicalShiftLetterSupply inp V p n b) :
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTCanonicalGraphLetterSupply.canonical_fold_supply_of_shiftLetterSupply inp V p n b hletters

/-- **C-4 (CONDITIONAL) — THE FUSED SUPPLY AT THE RECORD: GL-1 + the operator
identities ⇒ the (iii) conjunct** (`GSTCanonicalGraphLetterSupply.canonical_fold_supply_of_liaison_and_graphShifts`,
:532-550, VERBATIM). -/
theorem graph_canonical_of_liaison_and_graphOps
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hG1 : CanonicalGraphLetterHodgeLiaison inp)
    (f : Fin n → ComplexSchemeEndomorphism V)
    (hop : ∀ j : Fin n, ∀ h : (canonicalGraphLetter inp V (f j) p).HodgeCompatible,
      (canonicalGraphLetter inp V (f j) p).hodgeOperator h =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTCanonicalGraphLetterSupply.canonical_fold_supply_of_liaison_and_graphShifts inp V p n b
    hG1 f hop

/-- **C-4 (CONDITIONAL) — THE FOLD SUPPLY AT THE STRUCK CHART FROM THE
GRAPH-LETTER OPERATOR IDENTITIES ALONE** — GL-1 derived, only GL-2's operator
content survives (`GSTGraphLetterLiaisonModelWorlds.lineDatum_fold_supply_one`,
:670-685, VERBATIM).  THE C-2 FRONT'S THIRD FACE: feed the operator
identities at the line chart and `hT1` dies by the graph family. -/
theorem graph_lineDatum_fold_supply_one (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))
    (G : GeometricCycleClassSpine (finiteLineWorld M) (lineDatum M ω))
    (f : Fin k → ComplexSchemeEndomorphism (finiteLineWorld M))
    (hop : ∀ j : Fin k, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := 1) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M) (lineDatum M ω) 1
            // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTGraphLetterLiaisonModelWorlds.lineDatum_fold_supply_one M ω k b G f hop

/-! ## §5 C-5 — THE RULING-WORDS FAMILY (swap SUPPLIED; E₁₀ CONDITIONAL)

The abstract rank-two layer (section-variable-free): the fold IS the single
off-diagonal letter, the projector algebra is the partition of unity, and
the diagonal-and-swap span is REFUTED.  The quadric-carrier rows ride long
section-variable blocks and are cited by receipt below (§Ref). -/

/-- **C-5 (SUPPLIED, shape) — THE RANK-TWO FOLD IS THE SINGLE OFF-DIAGONAL
LETTER `E_{1,0}`** (`GSTQuadricSupplyDischarge.fold_two_eq`, :89-94,
VERBATIM).  THE QUADRIC RESIDUAL'S SUPPLY CONJUNCT IS A SINGLE-LETTER
MEMBERSHIP — the shape every C-5 route lands. -/
theorem ruling_fold_two_eq {B : Type*} [AddCommGroup B] [Module ℚ B]
    (b : Module.Basis (Fin 2) ℚ B) :
    successorFold 1 b b.coord = foldLetter b :=
  GSTQuadricSupplyDischarge.fold_two_eq b

/-- **C-5 (SUPPLIED, algebra) — THE PROJECTOR PARTITION OF UNITY.**  P₀ + P₁
= id at the ruling basis (`GSTQuadricSupplyDischarge.diagLetter_sum_eq_id`,
:99-107, VERBATIM).  ROUTE: R6-B17's `rulingProjectors_partitionOfUnity` at
the REALIZED letters is this law transported through the gate equations. -/
theorem ruling_projectors_partition {B : Type*} [AddCommGroup B] [Module ℚ B]
    (b : Module.Basis (Fin 2) ℚ B) :
    diagLetter b 0 + diagLetter b 1 = LinearMap.id :=
  GSTQuadricSupplyDischarge.diagLetter_sum_eq_id b

/-- **C-5 (REFUTED route) — THE DIAGONAL-AND-SWAP CALCULUS DOES NOT SUPPLY
THE FOLD** (`GSTQuadricSupplyDischarge.foldLetter_not_mem_diagSwap_span`,
:113-115, VERBATIM).  Even with both projectors realized, the three-letter
linear span is DEAD — the composed route (R6-B17's `P₁∘S∘P₀`, C-6's word
machinery) is the ONLY escape, and it is exactly the escape the E₁₀ gate
carries. -/
theorem ruling_diagSwap_insufficient {B : Type*} [AddCommGroup B] [Module ℚ B]
    (b : Module.Basis (Fin 2) ℚ B) :
    foldLetter b ∉ Submodule.span ℚ (Set.range
      (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B)) :=
  GSTQuadricSupplyDischarge.foldLetter_not_mem_diagSwap_span b

/-! ## §6 C-6 — THE COMPOSED-WORDS FAMILY (all depths; CONDITIONAL on S1)

Machinery SUPPLIED at every chart; the S1 input
(`PairwiseCompositeRealized`) is the named gate — a THEOREM wherever
R6-B16's drop constructs it, OPEN at the line world's live weights. -/

/-- **C-6 (SUPPLIED, depth 1) — EVERY LETTER IS A ONE-LETTER WORD.**  The
single-letter span sits inside the word span
(`GSTCompositionDFoldGeneralization.supplySpan_le_wordSupplySpan`, :482-486,
VERBATIM). -/
theorem single_le_word (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) :
    SupplySpan V H p ≤ WordSupplySpan V H p :=
  GSTCompositionDFoldGeneralization.supplySpan_le_wordSupplySpan V H p

/-- **C-6 (CONDITIONAL, all depths) — THE S1 SEAM AT THE WORD SPAN.**  Under
`PairwiseCompositeRealized` every finite word of Hodge-compatible letters is
ONE composite letter's operator, so the word span crosses into the terminal
weapon's SINGLE supply span
(`GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan`, :516-523,
VERBATIM).  ROUTE: R6-B16 manufactures the input at the point/twelve/ℙⁿ-pure/
line≥2 charts; R6-B22's composed correction crosses exactly here. -/
theorem word_span_le (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ)
    (h : PairwiseCompositeRealized V H p) :
    WordSupplySpan V H p ≤ SupplySpan V H p :=
  GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan V H p h

/-- **C-6 (CONDITIONAL, element form) — THE COMPOSED-SPAN INCLUSION.**  Under
S1 the composition strike's supply crosses into the weapon's span
(`GSTCorrespondenceComp.composedSupplySpan_le`, :295-298, VERBATIM). -/
theorem composed_span_le (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (h : PairwiseCompositeRealized V H p) :
    ComposedSupplySpan V H p ≤ SupplySpan V H p :=
  GSTCorrespondenceComp.composedSupplySpan_le V H p h

/-- **C-6 (CONDITIONAL, element transfer) — the membership form of the S1
crossing** (`GSTCorrespondenceComp.supplySpan_mem_of_composedSupplySpan`,
:312-317, VERBATIM).  CONSUMER: §2's composed lane consumes this exact
transfer. -/
theorem composed_mem_transfer (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (h : PairwiseCompositeRealized V H p)
    {L : Module.End ℚ (ClassicalHodgeFiber V H p)}
    (hL : L ∈ ComposedSupplySpan V H p) :
    L ∈ SupplySpan V H p :=
  GSTCorrespondenceComp.supplySpan_mem_of_composedSupplySpan V H p h hL

/-- **C-6 (CONDITIONAL) — THE WORD THEOREM.**  Under S1 every finite word of
letters lands in the single supply span as ONE composite letter — iterate
the pairwise bridge along the word; the empty word is the identity letter
(`GSTCanonicalGraphLetterSupply.supplySpan_of_compositeWord`, :678-699,
VERBATIM).  CONSUMER: the navigated-words conversion (§7) consumes this
collapse word-by-word. -/
theorem word_collapse {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (hpair : PairwiseCompositeRealized V H p)
    (W : List {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}) :
    ∃ R : RealizedFiniteClosedCorrespondence V H p,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR =
          (W.map (fun r => r.1.hodgeOperator r.2)).foldr
            (fun L acc => L.comp acc) LinearMap.id :=
  GSTCanonicalGraphLetterSupply.supplySpan_of_compositeWord hpair W

/-! ## §7 C-7 — THE NAVIGATED-WORDS FAMILY (GL-2W: the itineraries OPEN)

The word algebra at the chart.  THE STATE: the word gate
(`DatumNavigationWordSupply` — every shift letter navigated into place by a
finite word of Hodge-compatible letters) is the named frontier; the
CONVERSION is a THEOREM, minted below from the corpus's own word machinery:
one-letter ⇒ word (free), word ⇒ supply row under S1.  R6-B19's drop carries
the identical gate at the `navigationWordOperator` spelling (the two
spellings are one delta apart) with the readback/gate engine and the
liaison-fed kill row; R6-B15 lands the concrete channels and routes at the
block chart. -/

/-- **C-7 (SUPPLIED, spelling) — THE ONE-LETTER WORD IS THE LETTER.**  A
length-one itinerary reads exactly as its letter's operator
(`GSTCompositionDFoldGeneralization.hodgeLetterWord_single`, :472-474,
VERBATIM).  B19's one-letter itinerary row
(`DatumNavigationWordSupply_of_shiftLetterSupply`) is this receipt at the
navigation spelling. -/
theorem navigationWord_one_letter (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V)
    (p : ℕ) (r : HodgeLetter V H p) :
    hodgeLetterWord V H p [r] = r.1.hodgeOperator r.2 :=
  GSTCompositionDFoldGeneralization.hodgeLetterWord_single V H p r

/-- **C-7 (SUPPLIED, spelling) — THE TWO-LETTER WORD IS THE COMPOSITE.**  The
δ-staircase's depth-2 slice: a two-letter itinerary reads as the composite
of its letters' operators (`GSTCompositionDFoldGeneralization.hodgeLetterWord_pair`,
:476-479, VERBATIM).  B19's `navigationWord_two_step` (the staircase
`[E_{j+2,j+1}, E_{j+1,j}]` navigating to `E_{j+2,j}`) is this slice plus
W2-D's `lowerUnits_two_step`. -/
theorem navigationWord_two_letters (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V)
    (p : ℕ) (r₁ r₂ : HodgeLetter V H p) :
    hodgeLetterWord V H p [r₁, r₂] =
      (r₁.1.hodgeOperator r₁.2).comp (r₂.1.hodgeOperator r₂.2) :=
  GSTCompositionDFoldGeneralization.hodgeLetterWord_pair V H p r₁ r₂

/-- **C-7 (MINTED, free direction) — ONE-LETTER ITINERARIES ARE WORD
ITINERARIES.**  From the datum-level shift-letter supply (GL-2) the word
gate holds with the length-one words — the extension to words costs NOTHING
on the input side (twin of R6-B19's `DatumNavigationWordSupply_of_shiftLetterSupply`,
which consumes ZERO S1).  Law-synthesis: the one-letter word receipt (§7,
first row) composed with the gate's letter equations. -/
theorem navigationWords_of_singleLetters {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (hletters : GSTGraphLetterLiaisonModelWorlds.DatumShiftLetterSupply V D p n b) :
    ∀ j : Fin n, ∃ W : List (HodgeLetter V D p),
      hodgeLetterWord V D p W = GSTFiniteLineShiftSupply.shiftLetter b j := by
  intro j
  obtain ⟨R, hR, hRop⟩ := hletters j
  refine ⟨[⟨R, hR⟩], ?_⟩
  rw [GSTCompositionDFoldGeneralization.hodgeLetterWord_single V D p ⟨R, hR⟩]
  exact hRop

/-- **C-7 (MINTED, the conversion) — THE NAVIGATED-WORD SUPPLY ROW.**  Under
the word gate (every shift letter is a Hodge-letter WORD's operator — GL-2W,
the named frontier) and S1, the successor fold lies in the terminal weapon's
SINGLE supply span: each word collapses to ONE composite letter (the word
theorem), the collapse supplies it, and the span triangle lands the fold.
THE KILL ROW'S CENSUS FORM: R6-B19's
`fold_mem_supplySpan_of_liaison_and_navigationWords` extends the fused
supply (§4) through navigation composition — this row is the same
conversion with the itinerary manufacture left as the named gate (GL-2W),
per the drop's SEAM ledger.  CONSUMER: the chart's census row (the `hT`
slots). -/
theorem censusRow_of_navigationWords {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (hpair : PairwiseCompositeRealized V D p)
    (hwords : ∀ j : Fin n, ∃ W : List (HodgeLetter V D p),
      hodgeLetterWord V D p W = GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold n b b.coord ∈ SupplySpan V D p := by
  have hmem : ∀ j : Fin n,
      GSTFiniteLineShiftSupply.shiftLetter b j ∈ SupplySpan V D p := by
    intro j
    obtain ⟨W, hW⟩ := hwords j
    rw [← hW]
    rw [GSTCompositionDFoldGeneralization.hodgeLetterWord_eq_map_foldr]
    obtain ⟨R, hR, hRop⟩ :=
      GSTCanonicalGraphLetterSupply.supplySpan_of_compositeWord hpair W
    exact GSTQuadricSupplyDischarge.SupplySpan_of_letter V D p ⟨R, hR, hRop⟩
  exact GSTFiniteLineShiftSupply.fold_mem_of_shift_letters b (SupplySpan V D p)
    (fun j => GSTFiniteLineShiftSupply.shiftLetter b j) hmem (fun j => rfl)

/-! ## §8 C-8 — THE MINTED-BIRTHS FAMILY (the D-fold column factory)

The owner's D-fold wave calculus is the minting mechanism: a birth is a
FINITE GRADED SUM of scheduled source letters, so spans carry minted
columns exactly when they carry the scheduled letters.  The graded-birth law
is SUPPLIED (corpus); the span row is CONDITIONAL on the letter sockets
(B24's graph-exotic family, B25's saturated family — the named inputs
R6-B26's factory plugs). -/

/-- **C-8 (SUPPLIED) — THE GRADED-BIRTH LAW.**  The minted column at a
hole-packet IS the graded sum of the scheduled source letters — the
matching law's engine, a THEOREM of the program datum
(`GSTPersistentDFold.Program.birth_of_holePacket`, GSTPersistentDFoldCore.lean:125-130,
VERBATIM).  ROUTE: R6-B26's `factory_column_graded_birth` wraps this exact
law in the factory structure. -/
theorem mintedBirth_graded {I : Type u} {D : Type v} {A : Type w} {B : Type x}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program I D A B cl) (d : D)
    (s : GSTNCohomology.NShape) (label : Fin s.holes → I)
    (c : GSTNCohomologyV3.HoleCoordinates s) :
    P.birth d (GSTPersistentDFold.Program.holePacket s label c) =
      ∑ j, c j • P.source d (label j) :=
  GSTPersistentDFold.Program.birth_of_holePacket P d s label c

/-- **C-8 (MINTED, the span row) — THE MINTED COLUMN IS CARRIED BY THE
LETTER SPAN.**  If every graded letter read of the schedule lies in the
submodule `S`, the minted column lies in `S`: the graded-birth law
decomposes the minted column into the letter sum and spans absorb sums
(`Submodule.sum_mem`, the green idiom
GSTClassicalHodgeGlobalSheetSaturation.lean:110-112).  Law-synthesis: the
owner's birth law + the owner's span law.  THE STATE: CONDITIONAL on the
letter sockets — the B24/B25 families' reads are the named inputs; the
WORLD-level factories (the R-QUADRIC / R-OFF(0) residues) are the next
front's socket, carried openly.  CONSUMER: the owner's landing socket
(`owner_native_source_landing` — the division arm discharges it with minted
columns as `Z`, R6-B26's `division_factory_discharges_owner_landing`). -/
theorem mintedBirth_mem_of_gradedLetter_mem {I : Type u} {D : Type v}
    {A : Type w} {B : Type x}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program I D A B cl) (d : D)
    (s : GSTNCohomology.NShape) (label : Fin s.holes → I)
    (c' : GSTNCohomologyV3.HoleCoordinates s)
    (S : Submodule ℚ A)
    (hmem : ∀ j : Fin s.holes, c' j • P.source d (label j) ∈ S) :
    P.birth d (GSTPersistentDFold.Program.holePacket s label c') ∈ S := by
  rw [GSTPersistentDFold.Program.birth_of_holePacket P d s label c']
  apply Submodule.sum_mem
  intro j _
  exact hmem j

/-! ## §9 THE CONSUMERS (the weapon rows that eat the supply)

The two terminal engines the census rows feed, re-exposed at their verbatim
statements: the struck chart's ternary packaging and the TGR:393 ∃-row. -/

/-- **CONSUMER — THE TERNARY PACKAGING AT THE STRUCK CHART.**  One `hT`
(= C-2's lane) yields the full `LiveCapacityChart` at the weight-`1` chart
(`GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply`, :438-449,
VERBATIM).  EATS: §2's rows. -/
theorem weapon_lineOne_chart_of_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hT : successorFold (M - 1) (lineOneBasis M ω hω)
        (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply M ω hω hT

/-- **CONSUMER — THE TGR:393 ∃-ROW AT THE STRUCK CHART.**  The weapon's
per-chart `h` disjunct in its exact ∃-shape: basis, full-fiber family,
return law, strict prime-recurrent radix capacity, and the successor-fold
supply (`GSTFiniteLineCapacityChart.finiteLine_one_live_capacity_row`,
:403-429, VERBATIM).  EATS: §2's rows (C-2's lane); the capacity side is
corpus-green, the supply slot is the census's CONDITIONAL front. -/
theorem weapon_lineOne_radix_row (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hT : successorFold (M - 1) (lineOneBasis M ω hω)
        (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))
      (U : Unit → Submodule ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)),
      (∀ x : ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1,
        ¬ (emptyWorlds Unit).negligible {s | x ∈ U s} →
          x ∈ AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 1) ∧
      q ^ n < Nat.card (GSTCardinalMixedRadixCapacity.radixRecurrentLabels q
        (emptyWorlds Unit).negligible b U) ∧
      successorFold n b b.coord ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
              (lineDatum M ω) 1 // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2)) :=
  GSTFiniteLineCapacityChart.finiteLine_one_live_capacity_row M ω hω q hT

/-- **CONSUMER — THE §6 PACKAGING (both supply lanes consumed).**  `hT1`
(§2, C-2) + `hT0` (§3, C-3 — SUPPLIED) + the off-world rows ⇒ the full
`GSTHypothesis` for any family identified with `lineDatum` at the struck
world (`GSTWeaponPackaging.GSTHypothesis_of_lineChart_rows`, :449-476,
VERBATIM).  THE CENSUS SLOT MAP: `hT0` feeds from §3's SUPPLIED row; `hT1`
is the one surviving hypothesis — C-2's CONDITIONAL front.  EATS: §2 + §3. -/
theorem weapon_packaging
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hdata : data (finiteLineWorld M) = lineDatum M ω)
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hT0 : successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hoff : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), V ≠ finiteLineWorld M →
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTWeaponPackaging.GSTHypothesis_of_lineChart_rows data q M ω hω hdata hT1 hT0 hoff

/-- **CONSUMER — THE `M = 1` PACKAGING, NO SUPPLY HYPOTHESIS.**  At the
one-line world BOTH fold supplies are theorems (§2/§3 boundaries), so the
packaging closes with only the datum identification and the off-world rows
(`GSTWeaponPackaging.GSTHypothesis_of_lineChart_at_M_one`, :544-554,
VERBATIM).  EATS: §2 + §3's boundary rows. -/
theorem weapon_M_one_noSupply
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hdata : data (finiteLineWorld 1) = lineDatum 1 ω)
    (hoff : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), V ≠ finiteLineWorld 1 →
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTWeaponPackaging.GSTHypothesis_of_lineChart_at_M_one data q ω hω hdata hoff

/-! ## §Ref THE REFERENCE ROWS (section-variable carriers, cited by receipt)

The quadric ruling-word carriers ride long section-variable blocks; the
sister-arm sockets ride B23/B26's transport structures.  The ledger cites
them by receipt — the `#check @` prints their full signatures at CI time
and the kernel checks their existence. -/

#check @GSTQuadricSupplyDischarge.QuadricRulingLetterSupply
#check @GSTQuadricSupplyDischarge.quadric_supply_of_rulingLetter
#check @GSTQuadricSupplyDischarge.quadric_swapLetter_hodgeCompatible
#check @GSTQuadricSupplyDischarge.quadric_swapLetter_eq
#check @GSTQuadricSupplyDischarge.quadric_foldLetter_not_mem_diagSwap_span
#check @GSTQuadricRulingLetterSupply.quadricRulingLetterC
#check @GSTQuadricRulingLetterSupply.quadricRulingLetterC_hodgeCompatible
#check @GSTQuadricRulingLetterSupply.quadricRulingLetterC_hodgeOperator
#check @GSTQuadricRulingLetterSupply.quadricProjLetterC_hodgeCompatible
#check @GSTQuadricRulingLetterSupply.quadricProjLetterC_hodgeOperator
#check @GSTQuadricRulingLetterSupply.quadricDiagLetterC_hodgeCompatible
#check @GSTQuadricRulingLetterSupply.quadricDiagLetterC_hodgeOperator
#check @GSTCorrespondenceComp.quadric_compositeRealized_iff_rulingLetterSupply
#check @GSTBlockPairCorrespondence.blockPairCorrespondence
#check @GSTBlockPairCorrespondence.blockPairCorrespondence_pointResidueWeight_one
#check @GSTBlockPairLetter.blockPairLetter
#check @GSTBlockPairLetter.blockPairLetter_hodgeCompatible
#check @GSTBlockPairLetterOperator.blockPairLetter_hodgeOperator_eq
#check @GSTBlockPairLetterOperator.blockPairLetter_liveCapacityChart
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter_hodgeCompatible
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter_hodgeOperator_eq
#check @GSTWeaponPackaging.lineZero_liveCapacityChart_of_supply
#check @GSTCanonicalGraphLetterSupply.canonical_liveCapacityChart_of_shiftLetterSupply
#check @GSTPersistentDFold.Program.run_permanent
#check @GSTPersistentDFold.Program.response
#check @GSTPersistentDFold.Program.nativeRun
#check @GSTNativeColumnConstruction.NativeColumnTransport
#check @GSTOwnerNativeSource.OwnerSourceDatum
#check @GSTOwnerNativeSource.owner_native_source_landing

/-! ## Receipts (the audit law: `#check` + `#print axioms` on every new
declaration; the kernel verdict is the arbiter) -/

#check @GSTSupplyLedgerCensus.CensusRow
#check @GSTSupplyLedgerCensus.censusRow_iff_rawSpan
#check @GSTSupplyLedgerCensus.censusRow_of_shiftLetterSupply
#check @GSTSupplyLedgerCensus.blockPair_weightOne_fold_supply
#check @GSTSupplyLedgerCensus.blockPair_weightZero_fiber_law
#check @GSTSupplyLedgerCensus.lineOne_of_shiftLetterSupply
#check @GSTSupplyLedgerCensus.lineOne_of_threeNames
#check @GSTSupplyLedgerCensus.lineOne_of_singleLetter
#check @GSTSupplyLedgerCensus.lineOne_of_composedSpan
#check @GSTSupplyLedgerCensus.lineOne_boundary_M_one
#check @GSTSupplyLedgerCensus.lineOne_chart_of_letters
#check @GSTSupplyLedgerCensus.weightZero_fold_supply
#check @GSTSupplyLedgerCensus.weightZero_liveCapacityChart
#check @GSTSupplyLedgerCensus.weightZero_cyclic_certificate
#check @GSTSupplyLedgerCensus.weightZero_weapon_row
#check @GSTSupplyLedgerCensus.weightZero_weapon_rows
#check @GSTSupplyLedgerCensus.weightZero_packaging_hT0_discharged
#check @GSTSupplyLedgerCensus.weightZero_boundary_M_one
#check @GSTSupplyLedgerCensus.graph_liaison_finitePoint
#check @GSTSupplyLedgerCensus.graph_liaison_twelvePoint
#check @GSTSupplyLedgerCensus.graph_liaison_lineOne
#check @GSTSupplyLedgerCensus.graph_letters_hodgeCompatible_lineDatum
#check @GSTSupplyLedgerCensus.graph_datum_fused_supply
#check @GSTSupplyLedgerCensus.graph_canonical_of_shiftLetters
#check @GSTSupplyLedgerCensus.graph_canonical_of_liaison_and_graphOps
#check @GSTSupplyLedgerCensus.graph_lineDatum_fold_supply_one
#check @GSTSupplyLedgerCensus.ruling_fold_two_eq
#check @GSTSupplyLedgerCensus.ruling_projectors_partition
#check @GSTSupplyLedgerCensus.ruling_diagSwap_insufficient
#check @GSTSupplyLedgerCensus.single_le_word
#check @GSTSupplyLedgerCensus.word_span_le
#check @GSTSupplyLedgerCensus.composed_span_le
#check @GSTSupplyLedgerCensus.composed_mem_transfer
#check @GSTSupplyLedgerCensus.word_collapse
#check @GSTSupplyLedgerCensus.navigationWord_one_letter
#check @GSTSupplyLedgerCensus.navigationWord_two_letters
#check @GSTSupplyLedgerCensus.navigationWords_of_singleLetters
#check @GSTSupplyLedgerCensus.censusRow_of_navigationWords
#check @GSTSupplyLedgerCensus.mintedBirth_graded
#check @GSTSupplyLedgerCensus.mintedBirth_mem_of_gradedLetter_mem
#check @GSTSupplyLedgerCensus.weapon_lineOne_chart_of_supply
#check @GSTSupplyLedgerCensus.weapon_lineOne_radix_row
#check @GSTSupplyLedgerCensus.weapon_packaging
#check @GSTSupplyLedgerCensus.weapon_M_one_noSupply

#print axioms censusRow_iff_rawSpan
#print axioms censusRow_of_shiftLetterSupply
#print axioms blockPair_weightOne_fold_supply
#print axioms blockPair_weightZero_fiber_law
#print axioms lineOne_of_shiftLetterSupply
#print axioms lineOne_of_threeNames
#print axioms lineOne_of_singleLetter
#print axioms lineOne_of_composedSpan
#print axioms lineOne_boundary_M_one
#print axioms lineOne_chart_of_letters
#print axioms weightZero_fold_supply
#print axioms weightZero_liveCapacityChart
#print axioms weightZero_cyclic_certificate
#print axioms weightZero_weapon_row
#print axioms weightZero_weapon_rows
#print axioms weightZero_packaging_hT0_discharged
#print axioms weightZero_boundary_M_one
#print axioms graph_liaison_finitePoint
#print axioms graph_liaison_twelvePoint
#print axioms graph_liaison_lineOne
#print axioms graph_letters_hodgeCompatible_lineDatum
#print axioms graph_datum_fused_supply
#print axioms graph_canonical_of_shiftLetters
#print axioms graph_canonical_of_liaison_and_graphOps
#print axioms graph_lineDatum_fold_supply_one
#print axioms ruling_fold_two_eq
#print axioms ruling_projectors_partition
#print axioms ruling_diagSwap_insufficient
#print axioms single_le_word
#print axioms word_span_le
#print axioms composed_span_le
#print axioms composed_mem_transfer
#print axioms word_collapse
#print axioms navigationWord_one_letter
#print axioms navigationWord_two_letters
#print axioms navigationWords_of_singleLetters
#print axioms censusRow_of_navigationWords
#print axioms mintedBirth_graded
#print axioms mintedBirth_mem_of_gradedLetter_mem
#print axioms weapon_lineOne_chart_of_supply
#print axioms weapon_lineOne_radix_row
#print axioms weapon_packaging
#print axioms weapon_M_one_noSupply

end GSTSupplyLedgerCensus

end -- noncomputable section

/-
STATUS (WAVE-26 DROP, task R6-D11 — the supply ledger census).  Staged at
strike-drops/R6-D11/.  The census: 1 def (`CensusRow`), 43 theorems
(40 verbatim re-exposures of committed corpus rows + 3 minted laws
(`navigationWords_of_singleLetters`, `censusRow_of_navigationWords`,
`mintedBirth_mem_of_gradedLetter_mem` — law-synthesis: the corpus's own
word/birth machinery composed, zero new geometry)), 31 external
`#check @` reference rows (30 §Ref receipts + the C-2 gate receipt),
43 `#print axioms` receipts (one per theorem; the def is `#check`-only).
Zero placeholder tokens, zero assumed-away content; the expected axiom set
of every receipt is `[propext, Classical.choice, Quot.sound]`.

SUBSTRATE REPAIR RECEIPT: C-1's row re-exposes at the committed
`{s j ξ}` Finset spelling — the held substrate's `Finset.singleton` token
(its line 393) is dead in rc2-Mathlib (the f10a30f landmine) and dies at
the substrate's own first CI pass; the integration lane kills it there.

REGISTRATION (the integration agents' recipe): append
`"GSTSupplyLedgerCensus"` to the roots list of `GSTHodgeProofSpineLib`
(lakefile.toml, after `"GSTSupplyLedger"` once the substrate registers, or
after `"GSTExoticDefectOperator"` if it registers first) and of
`GSTSourceConstructionLib` (same position), add
`GSTSupplyLedgerCensus.lean` to the paths list of
`.github/workflows/gst-source-construction.yml`, `git add` the module
BEFORE the inventory regen, regenerate
(`python3 scripts/gst-proof/import-map.py --format inventory >
research/proof-assembly/module-inventory.md`), run the no-arg gate
(exit 0), ONE commit.  Import cone: 18 flat imports — every one a
registered root of `GSTHodgeProofSpineLib`/`GSTSourceConstructionLib`
(GSTFiniteLineShiftSupply, GSTLineOneFoldSupply, GSTBlockPairLetterOperator,
GSTBlockPairCorrespondence, GSTWeightZeroFoldSupply,
GSTFiniteLineCapacityChart, GSTCanonicalGraphLetterSupply,
GSTCanonicalGenuineFamily, GSTGraphLetterLiaisonModelWorlds,
GSTUniversalGenuineClosure, GSTQuadricSupplyDischarge,
GSTQuadricCompositionSupply, GSTQuadricRulingLetterSupply,
GSTCorrespondenceComp, GSTCompositionDFoldGeneralization,
GSTPersistentDFoldCore, GSTNativeColumnConstruction,
GSTOwnerNativeSourceConstruction) or kernel-green corpus mainstays; no
banned lane wiring, NO lane-entry imports this module — it is a registry
ROOT.

CI REPAIR POINTS: P1-P4 in the module header above.
-/
