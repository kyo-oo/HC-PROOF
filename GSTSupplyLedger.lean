import Mathlib
import GSTFiniteLineShiftSupply
import GSTLineOneFoldSupply
import GSTBlockPairLetter
import GSTBlockPairLetterOperator
import GSTBlockPairCorrespondence
import GSTWeightZeroFoldSupply
import GSTFiniteWorldCapacityChart
import GSTCanonicalGraphLetterSupply
import GSTCanonicalGenuineFamily
import GSTGraphLetterLiaisonModelWorlds
import GSTUniversalGenuineClosure
import GSTUniversalClosureHodgeSubsumption
import GSTHypothesisBBHSAssembler
import GSTQuadricSupplyDischarge
import GSTQuadricRulingLetterSupply
import GSTQuadricAntisymmetryDischarge
import GSTCancellerAntisymmetry
import GSTCarryLawFiniteWorld
import GSTCorpusCorrections
import GSTWeightZeroVandermondeDischarge
import GSTWeightZeroUniversalDischarge
import GSTOffWorldWeightZero
import GSTCanonicalOrbitLaws
import GSTWeaponPackaging

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# G5-10 — THE SUPPLY LEDGER (every letter family's state + route, the registry)

TASK G5-10 (SWARM-G5.md): every letter family's state + route after this
group — the supply registry.  This module is the M4 operator-supply registry:
each family of Hodge-compatible realized closed correspondences ("letters")
that the campaign has constructed, gated, or refuted, its exact chart, its
mechanism, and the consumer its supply row feeds.  Every row below is either
(a) a re-exposure of a kernel-adjacent corpus theorem at its verbatim
statement, (b) a definitional (`Iff.rfl` / delta) twin, or (c) a new law
minted by combining the owner's own theorems (law-synthesis authority: the
carry-law non-tension escape, §5).  Zero new geometry is assumed; ZERO
`sorry`/`admit`/`axiom`/`native_decide` (grep-verified; every hit is prose
or a `#print axioms` receipt).

## THE LEDGER (read at HEAD 0b7a8ab, after Group 5's strikes)

| # | Family (letters) | Chart | State | Route / mechanism | Consumer |
|---|---|---|---|---|---|
| S-1 | Diagonal identity letter `diagonalRealized` | EVERY `(V, H, p)` | LANDED, free | the identity graph; operator `= id` (`rfl`) | `supplySpan_id` (§1); rank-one S-2 `letterSupply_of_fin_one_basis` (§1) |
| S-2 | Rank-one diagonal closure | any `finrank = 1` chart | LANDED, free | id letter + every endo of a line is scalar | `universal_GSTHypothesis_of_rank_one_charts` |
| S-3 | Dead-weight zero rows | every subsingleton fiber | LANDED, free | the fold is zero at a subsingleton fiber | the C-2(iii) conjunct never obstructs at a dead weight (§1) |
| S-4 | Weight-0 artery (GL-1 at `p = 0`) | EVERY datum | LANDED, free | the weight-`0` fiber is `⊤` for any bigrading | `liaisonAt_weight_zero` (§1) — every letter compatible at weight 0 |
| S-5 | Rotation letters `finiteLineCycleLetterOne/Zero` | `finiteLineWorld M`, ALL weights, the honest datum | LANDED | the M-cycle graph correspondences; ECS-certified (`isEcs_of_rotate`) | the FULL orbit law `native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree` (§2) — zero coverage gain (W1-G R5) |
| S-6 | Block-pair letters, weight 1 (`blockPairLetter`) | `finiteLineWorld M`, weight `1`, `lineDatum M ω` | OPERATOR ROW LANDED (identification + assembly); the supply is ONE geometry family away — the S1-B2 fiber rows `s`/`hfiber`/`hcoheight`/`hline` at the LANDED `K = blockPairCorrespondence` (G5-1 in flight) | GAP-B instance + GAP-D receipt + W1-E's three-name assembly | `blockPairLetter_fold_supply` (§2) → `hT1` → the chart's `LiveCapacityChart` / weapon row |
| S-7 | Block-pair letters, weight 0 (`lineZeroPairLetter`) | `finiteLineWorld M`, weight `0`, `lineDatum M ω` | LANDED at every `M ≥ 1` — `hT0` IS DEAD | the generic-point fiber law (DISCHARGED at weight 0) + the component-iso matrix unit + the PROVEN operator equation | `lineZero_fold_supply` (§2) → the weight-0 chart, the cyclic certificate, the §6 packaging with `hT0` discharged |
| S-8 | Point-pair letters (`corePointPairLetter`) | `finitePointWorld (M+1)`, weight `0`, `fatDatum` | LANDED | `M` off-diagonal point-pair letters, `coreSuccessorFold_eq_letterSum` | `finite_chart_fold_supply` (§2) → `finite_world_live_capacity_chart` |
| S-9 | Graph letters (`canonicalGraphLetter` / `graphRealized`) | model worlds at their CONSTRUCTED datums | GL-1 LANDED (datum-level, zero premises, every weight — re-fired per world by the G5-2..G5-5 drops at the constructed bigradings); GL-2 (the operator identities) at the rank-≥2 model charts = G5-8's drop (`GSTGL2Instances`, staged at the repo working tree): line weight-0 UNCONDITIONAL, line weight-1 at the G5-1 interface, finite-point weight-0 UNCONDITIONAL + the S-2 face `SupplySpan = ⊤`; the twelve-point chart BASIS is the named missing door (the matrix-unit letters EXIST, `pointPairLetter`, GSTTwelvePointFoldWord.lean:856 — the basis does not; recorded HERE per G5-8's handoff) | three engines (fiber `⊤` / fiber `⊥` / algebraic range) manufacture the compatibility certificates | `shiftLetterSupply_of_liaison_and_graphOps` (§3) → per-world fold supplies (§2) |
| S-10 | Quadric ruling letters (`quadricRulingLetterC`, `quadricProjLetterC`, `quadricRulingSwapLetterC`) | `quadricWorld m`, the middle chart, `quadricDatum` | the SWAP letter LANDED; the off-diagonal ruling letter `E_{1,0}` is the NAMED MISSING LEMMA (gates `QuadricRulingLetterRealized`, `QuadricRulingLetterSupply`); projectors gated (`h₀`/`h₁`) | route C's σ-conjugate class design; the point-swap gate DISCHARGED at the ruling seeds (`GSTQuadricRulingPointSwap`) | `quadric_supply_of_rulingLetter` / `quadric_supplySpan_of_singleCompositeLetter` (§3) — the quadric residual's supply conjunct |
| S-11 | Composed / word letters (`comp` + `ComposedSupplySpan` + `WordSupplySpan`) | conditional machinery, every chart | MACHINERY LANDED; the S1 gate (`PairwiseCompositeRealized`) OPEN in general (the composite geometry NOT derivable — the `Δ ∪ Γ_τ` double cover, GSTCorrespondenceComp.lean:26-40); G5-6's drop (`GSTWordRouteConversion`) converts the route WHERE IT MATTERS: the gate is a THEOREM wherever the degree-`2p` cohomology is subsingleton (finite-point/twelve-point positive weights, the line dead weights), plus the rank-one squeeze and the matrix-unit squeeze — `WordSupplySpan = SupplySpan` at those charts | the `comp` constructor + the span-inclusion reduction + the vanishing discharge | `composedSupplySpan_le` / `supplySpan_mem_of_composedSupplySpan` (§3); `supplySpan_of_compositeWord` |
| S-12 | Chart matrix-unit letters (`chartMatrixUnit` family) | arbitrary charts (the S-2 spanning face) | GATED (`CanonicalMatrixUnitLetterSupply`) | every endo is the double sum of the units; DIAGONAL-ONLY supply REFUTED (`fold_not_mem_span_diagUnits`) — an off-diagonal priming letter is REQUIRED | `canonical_supplySpan_eq_top_of_matrixUnitLetters` (§3) — the BBHS assembler's `hsupply` premise |
| S-13 | Disconnected-carrier per-component letters (π₀ ≥ 2) | weight-`0` charts at disconnected carriers | the Vandermonde ENGINE LANDED conditionally; the MODEL INSTANCE LANDED (S-7 = `lineZero_cyclic_certificate`); G5-7's drop (`GSTDisconnectedSupply`) lands the WORD-FORM engine (the diagonal-distinct realized WORD + the ∃-interface `HasVandermondeWeightZeroWordChart`, the G4-3 coordination) and the per-component projector letters at the `N`-point world (`componentProjectorLetter` + the distinct rational word-weights) | the owner's Vandermonde-Krylov cyclicity: diagonal-distinct letters/words + an all-nonzero augmentation seed | `exists_cyclic_certificate_of_vandermonde_weight_zero` / `weight_zero_vandermonde_family_slice` (§3) |
| S-14 | Monogenic weight-0 rows | monogenic weight-`0` charts | LANDED, free | the empty word with the generating seed — NO letters needed | `weight_zero_cyclic_of_generator` (§3) |
| S-15 | Cancellers / charge letters (`ChargeAntisymmetry` σ-pairs) | the quadric world + the abstract charge layer | ALGEBRA LANDED; the weight-0 quadric instance LANDED (the vanishing `delta = 0` route); the positive-weight GENUINE charge OPEN — `PositiveWeightChargeCondition` is VACUOUS (AUDIT-W4I R3, `positiveWeightChargeCondition_zero_satisfiable`), the corrected shape `PositiveWeightChargeConditionNonvanishing` is the frontier; the NON-TENSION branch = G5-9 in flight (the escape law MINTED here, §5) | the involution pair `x + σ x` is uncharged under antisymmetry ALONE (`canceller_pair_uncharged`); the carrier-swap law upgrades to full antisymmetry | the exotic defect's charge-detection lane (§5) |
| S-16 | Off-world augmented-datum rows | nonempty off-worlds, weight 0 | REFUTED (the negative control) | the zero weight-`0` class map kills every cyclic certificate | `modelWorld_offWorldWeightZero_row_refuted` (§4) — the forced seam of the model-world packaging (`hoff0`) |

## THE GROUP-5 REGISTRY (each sibling task's front, exact interface, post-strike state)

* **G5-1 (hT1 — the S1-B2 fiber rows): IN FLIGHT.**  The four geometry laws at the LANDED
  `K = blockPairCorrespondence M c c'` (the section `s`, the singleton-fiber
  law `hfiber`, `hcoheight`, `hline`; `hweight` already discharged by
  `blockPairCorrespondence_pointResidueWeight_one`).  With the family in
  hand, `blockPairLetter_fold_supply` (§2) is ONE APPLICATION and the
  weight-`1` chart's `hT` dies.  Substrate: `GSTLineBlockEmbedding`'s
  ideal-to-point fiber API + `GSTBlockPairNativeImage` (GAP-D) +
  `lineBlockEmbedding_pointOfOnLine`.  G5-8's drop consumes whatever shape
  lands (`lineOne_shiftLetterSupply_of_letters`, the cast lemma).
* **G5-2..G5-5 (GL-1 at finite-point / ℙⁿ / twelve-point / line): DROPS LANDED**
  (`GSTGL1FinitePoint`, `GSTGL1Projective`, `GSTGL1TwelvePoint`,
  `GSTGL1Line` — at the constructed bigradings, the positive weights, the
  named gate instances; the datum-level rows already in the corpus via
  `GSTGraphLetterLiaisonModelWorlds`, re-exposed in §2).  The drops sit at
  strike-drops/ pending integration and the kernel verdict; the record-level
  transports ride the named seams (`hA` / `hbig` / `hcl`) per the W1-G R2 /
  W2-I R6 discipline.
* **G5-6 (word-route conversion): DROP LANDED** (`GSTWordRouteConversion`):
  the S1 gate is a THEOREM wherever the degree-`2p` cohomology vanishes —
  `PairwiseCompositeRealized` discharged at the finite-point/twelve-point
  positive weights and the line dead weights, the rank-one squeeze, the
  matrix-unit squeeze; `WordSupplySpan = SupplySpan` there.  Pending
  integration + the kernel verdict.
* **G5-7 (disconnected-carrier supply): DROP LANDED**
  (`GSTDisconnectedSupply`): the word-form Vandermonde discharge + the
  per-component projector letters at the `N`-point world + the ∃-interface
  `HasVandermondeWeightZeroWordChart` (G4-3's lane consumes it).  Pending
  integration + the kernel verdict.
* **G5-8 (GL-2 instances at rank ≥ 2): DROP LANDED** (`GSTGL2Instances`,
  staged in the repo working tree): the three GL-2 spellings unified
  (`Iff.rfl`); the line weight-`0` instance UNCONDITIONAL; the line weight-`1`
  instance at the G5-1 interface; the finite-point weight-`0` instance
  UNCONDITIONAL with the NEW operator identification
  (`corePointPairLetter_hodgeOperator_eq_chartMatrixUnit`) landing the S-2
  face `SupplySpan = ⊤` at a model world's chart.  THE TWELVE-POINT BASIS
  DOOR (G5-8's explicit handoff to this ledger): the matrix-unit letters
  EXIST (`pointPairLetter`, GSTTwelvePointFoldWord.lean:856) but the chart
  BASIS does not — the door is named, not constructed.  Pending registration
  + the kernel verdict.
* **G5-9 (carry law non-tension branch): IN FLIGHT.**  The escape law is
  minted HERE (§5: `carry_nonTension_escape`) — an antisymmetric
  NONVANISHING charge can never be invariant; the tension theorem's `hinv`
  premise is the non-tension branch's license.  The strike is the geometric
  instantiation of the non-invariant cancellers at the genuine charge.
* **G5-10 (this ledger): DELIVERED.**

## WHAT A SUPPLY ROW BUYS (§6)

The two terminal consumers: the BBHS strict-converse assembler
(`GSTHypothesis_of_bigradedBetti_and_letter_supply`: BBHS + the FULL span ⇒
`GSTHypothesis`) and the per-chart engines (`lineOne_liveCapacityChart_of_supply`,
`finiteLine_one_live_capacity_row`, the weapon `GSTHypothesis_of_prime_recurrent_capacity`
TGR:393).  The M4 debt after this group: the S-6 geometry family (hT1), the
S-10 ruling-letter realization, the S-15 genuine charge, and the twelve-point
chart basis door — all named, all gated, zero smuggled.  The sibling drops
(G5-2..G5-8) land the rest of the group's fronts pending integration and the
kernel verdict.

CI REPAIR POINTS (naming/unfolding only, no proof content):
* P1 — `supplyRow_iff_rawSpan` rides `SupplySpan`'s delta at default
  transparency; the corpus's own receipt is `residual_supplySpan_iff`
  (GSTQuadricSupplyDischarge.lean:51-56, an `Iff.rfl`).  If a first compile
  stalls, `show` the goal's RHS through `SupplySpan` first.
* P2 — the re-exposure bodies are the corpus's own application forms
  (mirrored from each theorem's use sites, cited per row); if an instance
  argument diverges, pass it positionally with `@`.
* P3 — `#print axioms` at the tail: expected set `propext, Quot.sound,
  Classical.choice` (the corpus standard); any `sorryAx` means a seam above
  bit — repair per P1/P2.
-/

set_option maxHeartbeats 400000000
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
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTProjectivePointsGate
open GSTPersistentHilbertReturn
open GSTCanonicalGenuineFamily
open GSTQuadricSupplyDischarge
open GSTUniversalGenuineClosure
open GSTCanonicalGraphLetterSupply
open GSTGraphLetterLiaisonModelWorlds
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineShiftSupply
open GSTQuadricCompositionSupply
open GSTCorrespondenceComp
open GSTHodgeSingleHypothesisConditional
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLinePointAlgebra
open GSTBlockPairLetter
open GSTBlockPairLetterOperator
open GSTBlockPairCorrespondence
open GSTWeightZeroFoldSupply
open GSTWeaponPackaging
open GSTFiniteWorldCapacityChart
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTHypothesisBBHSAssembler
open GSTUniversalClosureHodgeSubsumption
open GSTQuadricAntisymmetryDischarge
open GSTQuadricWorld
open GSTArbitraryChargeLayer
open GSTCarryLawFiniteWorld
open GSTCorpusCorrections
open GSTWeightZeroVandermondeDischarge
open GSTWeightZeroUniversalDischarge
open GSTOffWorldWeightZero
open GSTLiveChartCollapse

namespace GSTSupplyLedger

/-! ## §0 The ledger row form

The registry's single landed form: the C-2(iii) fold-supply membership at one
chart, in the corpus's named-span spelling (`SupplySpan`,
GSTQuadricSupplyDischarge.lean:44-48).  Every family row below is either this
predicate at a `(world, datum, weight)` cell (LANDED / GATED), a free
consequence engine, or a named refutation. -/

/-- **THE SUPPLY-ROW PREDICATE.**  At the chart `(V, H, p)` with the basis
`b : Fin (n+1)`: the successor fold of the basis lies in the span of the
Hodge operators of the Hodge-compatible realized letters.  This is the
`hT`-shaped conjunct of `LiveCapacityChart`
(GSTUniversalGenuineClosure.lean:194-209) and the weapon's `hT` premise
(TGR:393), at the named span. -/
@[reducible] def SupplyRow (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)) : Prop :=
  successorFold n b b.coord ∈ SupplySpan V H p

/-- The named-span and raw-span spellings of the supply row are the same
predicate (the `SupplySpan` delta; the twin receipt
`residual_supplySpan_iff`, GSTQuadricSupplyDischarge.lean:51-56). -/
theorem supplyRow_iff_rawSpan {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p)} :
    SupplyRow V H p n b ↔ successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  Iff.rfl

/-- **THE SPAN TRIANGLE (ledger form).**  From the datum-level shift-letter
supply (GL-2: every `E_{j+1,j}` is a Hodge-compatible letter's operator) the
supply row holds — the fold is the letter sum, each letter operator is a
span member, spans absorb sums
(`GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_shiftLetterSupply`,
:471-479). -/
theorem supplyRow_of_shiftLetterSupply (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (hletters : GSTGraphLetterLiaisonModelWorlds.DatumShiftLetterSupply V D p n b) :
    SupplyRow V D p n b :=
  GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_shiftLetterSupply V D p n b hletters

/-! ## §1 THE FREE FAMILIES (letters every chart owns)

Four rows are free at EVERY chart of EVERY datum: the diagonal identity
letter (S-1), the rank-one closure (S-2), the dead-weight zero rows (S-3),
and the weight-`0` artery (S-4).  No family below consumes a G0 field, a
spine law, an orbit law, or the weapon's conclusion. -/

/-- **S-1 — THE IDENTITY LETTER IS IN THE SINGLE SUPPLY SPAN AT EVERY
CHART.**  The diagonal correspondence's own Hodge operator, no hypothesis
(`GSTCorrespondenceComp.supplySpan_id`, GSTCorrespondenceComp.lean:258-267). -/
theorem identity_mem_supplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) :
    (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber V H p)) ∈
      SupplySpan V H p :=
  GSTCorrespondenceComp.supplySpan_id V H p

/-- **S-2 — THE S-2 SPANNING FACE IS FREE AT A ONE-DIMENSIONAL CHART.**  At
any chart whose rational Hodge fiber is one-dimensional, the full
letter-operator span statement holds for ANY datum: the diagonal identity
letter is Hodge-compatible, its operator is the identity, and every
endomorphism of a line is a rational multiple of the identity
(`GSTUniversalClosureHodgeSubsumption.letterSupply_of_fin_one_basis`,
:140-185 — the exact `hsupply` premise shape of the BBHS assembler). -/
theorem letterSupply_of_fin_one_basis {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (b : Module.Basis (Fin 1) ℚ (ClassicalHodgeFiber V H p)) :
    ∃ (d : Nat)
      (b' : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
      (ι : Type)
      (R : ι → RealizedFiniteClosedCorrespondence V H p)
      (hR : ∀ i, (R i).HodgeCompatible),
      Submodule.span ℚ
        (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤ :=
  GSTUniversalClosureHodgeSubsumption.letterSupply_of_fin_one_basis b

/-- **S-3a — THE FOLD IS ZERO AT A DEAD WEIGHT.**  At a subsingleton fiber
every endomorphism is zero; the (iii) conjunct can never be the obstruction
at a dead weight (`GSTGraphLetterLiaisonModelWorlds.fold_eq_zero_of_fiber_subsingleton`,
:576-582). -/
theorem fold_eq_zero_of_deadRow {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    successorFold n b b.coord = 0 :=
  GSTGraphLetterLiaisonModelWorlds.fold_eq_zero_of_fiber_subsingleton hsub

/-- **S-3b — THE SUPPLY ROW IS FREE AT A DEAD WEIGHT** (no letters, no
hypotheses; `GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_fiber_subsingleton`,
:585-591). -/
theorem supplyRow_of_deadRow {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    SupplyRow V D p n b :=
  GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_fiber_subsingleton hsub

/-- **S-3c — THE S-2 SPANNING FACE IS FREE AT A DEAD WEIGHT** (the supply
span is the whole — zero — endomorphism algebra;
`GSTGraphLetterLiaisonModelWorlds.supplySpan_eq_top_of_fiber_subsingleton`,
:595-603). -/
theorem supplySpan_eq_top_of_deadRow {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (ClassicalHodgeFiber V D p)) :
    SupplySpan V D p = ⊤ :=
  GSTGraphLetterLiaisonModelWorlds.supplySpan_eq_top_of_fiber_subsingleton hsub

/-- **S-4a — THE WEIGHT-0 ARTERY: GL-1 AT WEIGHT 0, EVERY DATUM, NO
PREMISE.**  The weight-`0` fiber is `⊤` for ANY bigrading
(`rationalHodgeSubspace_eq_top_of_degree_zero`), and a `⊤` fiber is
preserved by every operator (`GSTGraphLetterLiaisonModelWorlds.liaisonAt_weight_zero`,
:200-202). -/
theorem liaisonAt_weight_zero (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) :
    GSTGraphLetterLiaisonModelWorlds.GraphLetterHodgeLiaisonAt V D 0 :=
  GSTGraphLetterLiaisonModelWorlds.liaisonAt_weight_zero V D

/-- **S-4b — EVERY LETTER IS COMPATIBLE AT A `⊤` FIBER.**  At a `⊤` fiber
every realized closed correspondence — graph letter or not — is
Hodge-compatible (`GSTGraphLetterLiaisonModelWorlds.hodgeCompatible_of_fiber_top`,
:245-252). -/
theorem hodgeCompatible_of_fiber_top {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (R : RealizedFiniteClosedCorrespondence V D p)
    (htop : rationalHodgeSubspace (D.hodgeBigrading p) = ⊤) :
    R.HodgeCompatible :=
  GSTGraphLetterLiaisonModelWorlds.hodgeCompatible_of_fiber_top R htop

/-- **S-4c — THE `⊤`-FIBER SUPPLY: THE COMPATIBILITY GATE EVAPORATES.**  At
a `⊤` fiber the supply needs ONLY the operator identities: any realized
letters whose operators ARE the shift letters land the fold
(`GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_fiber_top`,
:562-570). -/
theorem supplyRow_of_fiber_top {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p n : Nat}
    {b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)}
    (htop : rationalHodgeSubspace (D.hodgeBigrading p) = ⊤)
    (R : Fin n → RealizedFiniteClosedCorrespondence V D p)
    (hop : ∀ j : Fin n, (R j).hodgeOperator
      (GSTGraphLetterLiaisonModelWorlds.hodgeCompatible_of_fiber_top (R j) htop) =
      GSTFiniteLineShiftSupply.shiftLetter b j) :
    SupplyRow V D p n b :=
  GSTGraphLetterLiaisonModelWorlds.fold_mem_supplySpan_of_fiber_top htop R hop

/-! ## §2 THE LANDED MODEL-WORLD FAMILIES -/

/-- **S-5 — THE ROTATION LETTERS' FULL ORBIT LAW AT THE LINE WORLD.**  The
two M-cycle letters (`finiteLineCycleLetterOne` at weight `1`,
`finiteLineCycleLetterZero` at weight `0`,
GSTFiniteLineCycleCorrespondence.lean:87/:158) close the COMPLETE native
orbit law at the honest datum — all weights, all `M ≥ 1`, unconditionally
(`native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree`,
GSTFiniteLinePointsGateDischarge.lean:206-217).  LEDGER STAMP (W1-G R5):
this family ALREADY closed the world; the block-pair strike (S-6) is a
mechanism test of the fold-supply instrument, ZERO coverage gain. -/
theorem lineWorld_orbitLaw_of_rotationLetters (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    NativeGSTSingleFoldOrbitLaw (finiteLineWorld M)
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω) :=
  GSTFiniteLinePointsGateDischarge.native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree M ω

/-- **S-5 constraint — EVERY BASIS-ROTATING OPERATOR IS ECS.**  The rotation
letters' operators permute the honest point/component families, so they are
equal-column-sum (`GSTFiniteLineShiftSupply.isEcs_of_rotate`,
GSTFiniteLineShiftSupply.lean:412-427).  This is the certificate that
BARS the rotation family from ever supplying the fold (§4). -/
theorem rotation_letters_areEcs {B : Type*} [AddCommGroup B] [Module ℚ B]
    {m : ℕ} (b : Module.Basis (Fin m) ℚ B)
    (T : Module.End ℚ B) (σ : Fin m → Fin m)
    (hσ : ∀ j, T (b j) = b (σ j)) :
    GSTFiniteLineShiftSupply.IsECS b T :=
  GSTFiniteLineShiftSupply.isEcs_of_rotate b T σ hσ

/-- **S-6 — THE BLOCK-PAIR LETTERS' WEIGHT-1 SUPPLY (the G5-1 conditional
row).**  Given the GAP-B geometry family at the R4 leg order
(`lineShiftRead`/`lineShiftWrite`, the pinned `(j, j+1)`), the weight-`1`
chart's `hT` is ONE APPLICATION of W1-E's frozen reduction
(`GSTBlockPairLetterOperator.blockPairLetter_fold_supply`,
GSTBlockPairLetterOperator.lean:307-335).  THE STATE: the correspondence
`K = blockPairCorrespondence` is LANDED with its projection and weight
receipts (GSTBlockPairCorrespondence.lean:164/:218/:234/:252); the four
fiber laws at weight `1` are the S1-B2 front (G5-1 in flight). -/
theorem blockPairLetter_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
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

/-- **S-7 — THE BLOCK-PAIR LETTERS' WEIGHT-0 SUPPLY: `hT0` IS DEAD.**  The
weight-`0` twin, LANDED at EVERY `M ≥ 1` with NO geometry hypothesis: the
letters are the block-pair correspondences with the component-iso conjugate
matrix units, the generic-point fiber law is a THEOREM at weight `0`
(`blockPairCorrespondence_leftFiberFinset_zero`), and the operator equation
is PROVEN (`lineZeroPairLetter_hodgeOperator_eq`)
(`GSTWeightZeroFoldSupply.lineZero_fold_supply`, :675-700). -/
theorem lineZero_fold_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTWeightZeroFoldSupply.lineZero_fold_supply M ω

/-- **S-7 capstone — the weight-`0` `LiveCapacityChart`, UNCONDITIONAL**
(`GSTWeightZeroFoldSupply.lineZero_liveCapacityChart`, :709-712).  THE
MODEL INSTANCE of the disconnected-carrier weight-`0` mechanism (S-13). -/
theorem lineZero_liveCapacityChart (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 0 :=
  GSTWeightZeroFoldSupply.lineZero_liveCapacityChart M ω

/-- **S-7 packaging — the line world's weapon row carries ONE residual
supply hypothesis, not two** (`GSTWeightZeroFoldSupply.GSTHypothesis_of_lineChart_rows_hT0_discharged`,
:762-778): `hT0` is constructed in, `hT1` is the surviving lane. -/
theorem lineChart_weapon_rows_hT0_discharged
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
  GSTWeightZeroFoldSupply.GSTHypothesis_of_lineChart_rows_hT0_discharged data q M ω hω
    hdata hT1 hoff

/-- **S-8 — THE POINT-PAIR LETTERS AT THE FINITE-POINT WORLD, WEIGHT 0.**
The first non-scalar supply row of the corpus: the nilpotent fold on the
point-class basis is the sum of the `M` genuine off-diagonal point-pair
letters' operators (`GSTFiniteWorldCapacityChart.finite_chart_fold_supply`,
:322-341). -/
theorem finitePoint_chart_fold_supply (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    successorFold M (corePointClassBasis M hbig hcl)
        (corePointClassBasis M hbig hcl).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finitePointWorld (M+1))
            (fatDatum M hbig hcl) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTFiniteWorldCapacityChart.finite_chart_fold_supply M hbig hcl hcl0

/-- **The `M = 1` boundary of the weight-`1` lane** (the zero fold;
`GSTLineOneFoldSupply.lineOne_fold_supply_M_one`, :290-301). -/
theorem lineOne_fold_supply_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (1 - 1) (lineOneBasis 1 ω hω) (lineOneBasis 1 ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 1)
            (lineDatum 1 ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTLineOneFoldSupply.lineOne_fold_supply_M_one ω hω

/-- **The `M = 1` boundary of the weight-`0` lane** (the zero fold, no
liveness fence; `GSTWeaponPackaging.lineZero_fold_supply_at_M_one`,
:341-352). -/
theorem lineZero_fold_supply_at_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    successorFold (1 - 1) (lineZeroBasis 1 ω) (lineZeroBasis 1 ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 1)
            (lineDatum 1 ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTWeaponPackaging.lineZero_fold_supply_at_M_one ω

/-- **S-9 — GL-1 AT THE FINITE-POINT DATUM, EVERY WEIGHT, NO PREMISE**
(`GSTGraphLetterLiaisonModelWorlds.finitePoint_liaison`, :344-349: the
weight-`0` artery + the kernel-certified vanishing). -/
theorem finitePoint_liaison (N : ℕ) [NeZero N] (p : ℕ) :
    GSTGraphLetterLiaisonModelWorlds.GraphLetterHodgeLiaisonAt
      (GSTFinitePointWorldCarrier.finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) p :=
  GSTGraphLetterLiaisonModelWorlds.finitePoint_liaison N p

/-- **S-9 — GL-1 AT THE TWELVE-POINT DATUM, EVERY WEIGHT, NO PREMISE**
(`GSTGraphLetterLiaisonModelWorlds.twelvePoint_liaison`, :353-358). -/
theorem twelvePoint_liaison (p : ℕ) :
    GSTGraphLetterLiaisonModelWorlds.GraphLetterHodgeLiaisonAt
      GSTTwelvePointWorldCarrier.twelvePointWorld
      GSTTwelvePointHodgeData.twelvePointHodgeData p :=
  GSTGraphLetterLiaisonModelWorlds.twelvePoint_liaison p

/-- **S-9 — GL-1 AT THE LINE WORLD'S WEIGHT-ONE CHART, NO PREMISE**
(`GSTGraphLetterLiaisonModelWorlds.lineDatum_liaison_one`, :428-431 — the
live weight riding the algebraic-generation engine). -/
theorem lineDatum_liaison_one (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    GSTGraphLetterLiaisonModelWorlds.GraphLetterHodgeLiaisonAt
      (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTGraphLetterLiaisonModelWorlds.lineDatum_liaison_one M ω

/-- **S-9 — EVERY GRAPH LETTER AT THE LINE WORLD'S CHART DATUM IS
HODGE-COMPATIBLE** — every weight, every spine, every endomorphism
(`GSTGraphLetterLiaisonModelWorlds.lineDatum_graphLetter_hodgeCompatible`,
:435-441). -/
theorem lineDatum_graphLetter_hodgeCompatible (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : ℕ)
    (G : GeometricCycleClassSpine (finiteLineWorld M) (lineDatum M ω))
    (f : ComplexSchemeEndomorphism (finiteLineWorld M)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible :=
  GSTGraphLetterLiaisonModelWorlds.lineDatum_graphLetter_hodgeCompatible M ω p G f

/-- **S-9 fold supply — the weight-`1` line chart from the graph-letter
operator identities ALONE** (GL-1 derived; only GL-2's operator content
survives) (`GSTGraphLetterLiaisonModelWorlds.lineDatum_fold_supply_one`,
:670-685). -/
theorem lineDatum_fold_supply_one (M : ℕ) [NeZero M]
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

/-- **S-9 dead-weight fold supplies — the finite-point datum's positive
weights, NO letters** (`GSTGraphLetterLiaisonModelWorlds.finitePoint_fold_supply_of_vanishing`,
:707-717). -/
theorem finitePoint_fold_supply_of_vanishing (N : ℕ) [NeZero N] (q k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (GSTFinitePointWorldCarrier.finitePointWorld N)
        (GSTFinitePointHodgeData.finitePointHodgeData N) (q + 1))) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (GSTFinitePointWorldCarrier.finitePointWorld N)
            (GSTFinitePointHodgeData.finitePointHodgeData N) (q + 1) // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTGraphLetterLiaisonModelWorlds.finitePoint_fold_supply_of_vanishing N q k b

/-- **S-9 dead-weight fold supplies — the twelve-point twin**
(`GSTGraphLetterLiaisonModelWorlds.twelvePoint_fold_supply_of_vanishing`,
:721-729). -/
theorem twelvePoint_fold_supply_of_vanishing (q k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber GSTTwelvePointWorldCarrier.twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1))) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence GSTTwelvePointWorldCarrier.twelvePointWorld
            GSTTwelvePointHodgeData.twelvePointHodgeData (q + 1) // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  GSTGraphLetterLiaisonModelWorlds.twelvePoint_fold_supply_of_vanishing q k b

/-! ## §3 THE GATED ARBITRARY-WORLD FAMILIES (the named gates, conditional rows)

Every theorem in this section is a CONDITIONAL: the named gate is the
hypothesis, the supply row the conclusion.  The gates are the M4 frontier,
grade-stamped per row. -/

/-- **GL-2 (S-9/S-12 gate) — THE C-2(iii) DISCHARGE AT AN ARBITRARY LIVE
CHART OF THE CANONICAL FAMILY.**  From the shift-letter supply, the span
triangle lands the fold in the weapon's exact supply span
(`GSTCanonicalGraphLetterSupply.canonical_fold_supply_of_shiftLetterSupply`,
:473-494).  GL-2's grade: HC-grade (the live rank-≥2 source birth) — the
frontier G5-8 strikes at the model worlds. -/
theorem canonical_fold_supply_of_shiftLetterSupply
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

/-- **GL-2, graph-letter form implies the letter-agnostic gate**
(`GSTCanonicalGraphLetterSupply.canonicalGraphShiftLetterSupply_imp`,
:519-526). -/
theorem canonicalGraphShiftLetterSupply_imp (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme)
    (p n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hletters : CanonicalGraphShiftLetterSupply inp V p n b) :
    CanonicalShiftLetterSupply inp V p n b :=
  GSTCanonicalGraphLetterSupply.canonicalGraphShiftLetterSupply_imp inp V p n b hletters

/-- **THE FUSED SUPPLY — GL-1 + the operator identities ⇒ the (iii) conjunct**
(`GSTCanonicalGraphLetterSupply.canonical_fold_supply_of_liaison_and_graphShifts`,
:532-550): the liaison manufactures each letter's certificate, the identities
pin the operators, the triangle lands the fold.  This is G5-8's conditional:
at a model world where GL-1 is derived (§2), ONLY the identities survive. -/
theorem canonical_fold_supply_of_liaison_and_graphShifts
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

/-- **The `n = 0` vacuity receipt** — at a one-dimensional chart the
graph-letter supply holds vacuously
(`GSTCanonicalGraphLetterSupply.canonicalGraphShiftLetterSupply_zero`,
:556-562). -/
theorem canonicalGraphShiftLetterSupply_zero (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (b : Module.Basis (Fin (0 + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    CanonicalGraphShiftLetterSupply inp V p 0 b :=
  GSTCanonicalGraphLetterSupply.canonicalGraphShiftLetterSupply_zero inp V p b

/-- **S-12 — THE MATRIX-UNIT LETTER SUPPLY GATE (the S-2 spanning face).**
Every chart matrix unit is a Hodge-compatible letter's operator ⇒ the supply
span is the FULL endomorphism algebra — the exact `hsupply` premise the
BBHS assembler consumes (`GSTCanonicalGraphLetterSupply.canonical_supplySpan_eq_top_of_matrixUnitLetters`,
:580-593).  Generation ledger (§4): the diagonal units alone are REFUTED;
an off-diagonal priming letter is REQUIRED. -/
theorem canonical_supplySpan_eq_top_of_matrixUnitLetters
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hunits : CanonicalMatrixUnitLetterSupply inp V p n b) :
    SupplySpan V (canonicalGenuineFamilyOf inp V) p = ⊤ :=
  GSTCanonicalGraphLetterSupply.canonical_supplySpan_eq_top_of_matrixUnitLetters inp V p n b hunits

/-- **S-12 — hence the fold is supplied under matrix-unit letter supply**
(`GSTCanonicalGraphLetterSupply.canonical_fold_mem_of_matrixUnitLetters`,
:596-603). -/
theorem canonical_supplyRow_of_matrixUnitLetters
    (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (hunits : CanonicalMatrixUnitLetterSupply inp V p n b) :
    SupplyRow V (canonicalGenuineFamilyOf inp V) p n b :=
  GSTCanonicalGraphLetterSupply.canonical_fold_mem_of_matrixUnitLetters inp V p n b hunits

/-- **S-11 — THE S1 SPAN-INCLUSION REDUCTION.**  Under
`PairwiseCompositeRealized` (the corpus's named geometric input — the
fiber-product composite is NOT always a closed immersion,
GSTCorrespondenceComp.lean:26-40), the composition strike's supply crosses
into the terminal weapon's SINGLE supply span
(`GSTCorrespondenceComp.composedSupplySpan_le`, :295-308).  The G5-6
conversion at the model worlds strikes this gate there. -/
theorem composedSupplySpan_le (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (h : GSTCorrespondenceComp.PairwiseCompositeRealized V H p) :
    GSTQuadricCompositionSupply.ComposedSupplySpan V H p ≤ SupplySpan V H p :=
  GSTCorrespondenceComp.composedSupplySpan_le V H p h

/-- **S-11 — the element form of the S1 seam**
(`GSTCorrespondenceComp.supplySpan_mem_of_composedSupplySpan`, :312-318). -/
theorem supplySpan_mem_of_composedSupplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (h : GSTCorrespondenceComp.PairwiseCompositeRealized V H p)
    {L : Module.End ℚ (ClassicalHodgeFiber V H p)}
    (hL : L ∈ GSTQuadricCompositionSupply.ComposedSupplySpan V H p) :
    L ∈ SupplySpan V H p :=
  GSTCorrespondenceComp.supplySpan_mem_of_composedSupplySpan V H p h hL

/-- **S-13 — THE VANDERMONDE DISCONNECTED-CARRIER DISCHARGE (G5-7's
engine).**  One Hodge-compatible letter acting diagonally on a component
basis with DISTINCT rational eigenvalues, plus an all-nonzero augmentation
seed ⇒ the one-letter certificate is Krylov-cyclic — the owner's
Vandermonde-Krylov cyclicity at the components
(`GSTWeightZeroVandermondeDischarge.exists_cyclic_certificate_of_vandermonde_weight_zero`,
:162-230).  Every geometric input is a named hypothesis; the per-component
projector assembly is the G5-7 strike. -/
theorem exists_cyclic_certificate_of_vandermonde_weight_zero
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    {ι : Type} [Fintype ι]
    (B : Module.Basis ι ℚ (RationalSingularCohomology H.analytification 0))
    (R : RealizedFiniteClosedCorrespondence V H 0)
    (hR : R.HodgeCompatible)
    (lam : ι → ℚ)
    (hdist : ∀ i j : ι, lam i = lam j → i = j)
    (hdiag : ∀ i : ι, R.cohomologyOperator (B i) = lam i • B i)
    (Z : codimensionCycles V.X 0)
    (hZ : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0))
    (hseed : ∀ i : ι, (B.repr (H.cycleClass 0 Z)) i ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H 0, C.IsKrylovCyclic :=
  GSTWeightZeroVandermondeDischarge.exists_cyclic_certificate_of_vandermonde_weight_zero
    V H B R hR lam hdist hdiag Z hZ hseed

/-- **S-13 — the family weight-`0` slice**: if every carrier carries the
named Vandermonde configuration, every weight-`0` chart of the family
closes (`GSTWeightZeroVandermondeDischarge.weight_zero_vandermonde_family_slice`,
:257-266). -/
theorem weight_zero_vandermonde_family_slice
    (data : ∀ V : SmoothProjectiveComplexScheme, HodgeBigradedBettiData V)
    (h : ∀ V : SmoothProjectiveComplexScheme,
        GSTWeightZeroVandermondeDischarge.HasVandermondeWeightZeroChart V (data V)) :
    ∀ V : SmoothProjectiveComplexScheme,
      ∃ C : RealizedCorrespondenceKrylovCertificate V (data V) 0, C.IsKrylovCyclic :=
  GSTWeightZeroVandermondeDischarge.weight_zero_vandermonde_family_slice data h

/-- **S-14 — THE MONOGENIC WEIGHT-`0` DISCHARGE, FREE.**  If the fiber is
generated by one genuine seed class, the EMPTY word with that seed is a
Krylov-cyclic certificate — no correspondence letters needed: the operator
supply frontier is empty exactly at the monogenic weight-`0` charts
(`GSTWeightZeroUniversalDischarge.weight_zero_cyclic_of_generator`, :93-107). -/
theorem weight_zero_cyclic_of_generator {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V}
    (Z : codimensionCycles V.X 0)
    (hZhodge : H.cycleClass 0 Z ∈ rationalHodgeSubspace (H.hodgeBigrading 0))
    (hgen : ∀ x : ClassicalHodgeFiber V H 0, ∃ q : ℚ,
      x = q • (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate Z hZhodge).seed) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H 0, C.IsKrylovCyclic :=
  GSTWeightZeroUniversalDischarge.weight_zero_cyclic_of_generator Z hZhodge hgen

/-! ## §4 THE OBSTRUCTION LEDGER (families that CANNOT supply)

The refuted routes, each a theorem: the ECS subalgebra (the rotation and
constant-graph families at positive weight), the diagonal-unit span, the
quadric diagonal-and-swap span, and the off-world weight-`0` rows. -/

/-- **OBSTRUCTION 1 — THE ECS SUBALGEBRA IS CLOSED UNDER COMPOSITION.**  A
composition of equal-column-sum operators is ECS: the column sums multiply
(`GSTFiniteLineShiftSupply.isEcs_comp`, GSTFiniteLineShiftSupply.lean:340-347).
THE KILL: the rotation letters (S-5) and the constant-graph letters are ALL
ECS, so their products never leave ECS. -/
theorem isEcs_comp {B : Type*} [AddCommGroup B] [Module ℚ B] {n : ℕ}
    (b : Module.Basis (Fin n) ℚ B)
    {T S : Module.End ℚ B} (hT : GSTFiniteLineShiftSupply.IsECS b T)
    (hS : GSTFiniteLineShiftSupply.IsECS b S) :
    GSTFiniteLineShiftSupply.IsECS b (T.comp S) :=
  GSTFiniteLineShiftSupply.isEcs_comp b hT hS

/-- **OBSTRUCTION 2 — THE FOLD IS NOT ECS.**  The fold's column sums are
`1, …, 1, 0`: reading at the first basis vector forces the constant `1`,
reading at the last forces `0` (`GSTFiniteLineShiftSupply.fold_not_isEcs`,
:381-392). -/
theorem fold_not_isEcs {B : Type*} [AddCommGroup B] [Module ℚ B] {n : ℕ}
    (hn : 1 ≤ n) (b : Module.Basis (Fin (n + 1)) ℚ B) :
    ¬ GSTFiniteLineShiftSupply.IsECS b (successorFold n b b.coord) :=
  GSTFiniteLineShiftSupply.fold_not_isEcs hn b

/-- **OBSTRUCTION 3 — THE COMPOSITION-ROUTE VERDICT (ABSTRACT).**  A family
of only-ECS letters can NEVER supply the fold through pair compositions:
products cannot escape ECS
(`GSTFiniteLineShiftSupply.fold_not_mem_composed_span_of_isEcs`,
:397-402).  This kills the composed route at the line chart for every
currently-certified letter family — the direct block pair (S-6) needs NO
composition. -/
theorem fold_not_mem_composedSpan_of_isEcs {B : Type*} [AddCommGroup B] [Module ℚ B]
    {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin (n + 1)) ℚ B)
    {ι : Type*} (F : ι → Module.End ℚ B)
    (hF : ∀ i, GSTFiniteLineShiftSupply.IsECS b (F i)) :
    successorFold n b b.coord ∉ Submodule.span ℚ
      (Set.range (fun p : ι × ι => (F p.1).comp (F p.2))) :=
  GSTFiniteLineShiftSupply.fold_not_mem_composed_span_of_isEcs hn b F hF

/-- **OBSTRUCTION 4 — THE OFF-WORLD DATUM FAILS THE ORBIT LAW ITSELF.**  At
any nonempty off-world the weight-`0` class map of the off-world datum is
zero, so no cyclic weight-`0` certificate can exist there and the orbit law
fails outright (`GSTOffWorldWeightZero.offWorldDatum_not_orbitLaw`,
:280-288, riding the corpus's negative control `noOrbitLawForZeroCycleClass`).
The negative control of the whole supply program: at every nonempty
off-world the landed model-world family's weapon-row slot (`hoff0`) cannot
be instantiated (the family-level receipt:
`GSTOffWorldWeightZero.modelWorld_offWorldWeightZero_row_refuted`, :294-307,
cited in §7). -/
theorem offWorldDatum_not_orbitLaw (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ NativeGSTSingleFoldOrbitLaw V (GSTOffWorldWeightZero.offWorldDatum V) :=
  GSTOffWorldWeightZero.offWorldDatum_not_orbitLaw V hne

/-! ## §5 THE CARRY-LAW FAMILY (G5-9's row — the non-tension branch)

The charge route's algebra, the quadric weight-`0` instance, and the NEW
escape law minted here by combining the owner's own tension theorem with
the nonvanishing frontier stamp: an antisymmetric charge that does NOT
vanish can never be invariant under the involution — the tension theorem's
`hinv` premise is exactly the non-tension branch's license. -/

/-- **S-15 — THE CANCELLER PAIR IS UNCHARGED UNDER ANTISYMMETRY ALONE.**
`delta (x + σ x) = 0` from the antisymmetry law, NO invariance hypothesis
(`canceller_pair_uncharged`, GSTCancellerAntisymmetry.lean:38-42).  The
non-tension branch's foundation: the uncharged cancellers exist for every
antisymmetric charge, invariant or not. -/
theorem canceller_pair_uncharged {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T) (h : ChargeAntisymmetry σ delta) (x : Λ) :
    delta (x + σ x) = 0 :=
  GSTCancellerAntisymmetry.canceller_pair_uncharged σ delta h x

/-- **S-15 — THE TENSION THEOREM (the branch's boundary).**  Antisymmetry
AND invariance under the same involution coexist only when the charge
vanishes identically (2-torsion-freeness converts `2 • delta x = 0` into
`delta x = 0`; `AddMonoidHom.ext` concludes)
(`antisymmetry_vs_invariance_tension`, GSTCancellerAntisymmetry.lean:49-61). -/
theorem antisymmetry_vs_invariance_tension {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T)
    (hanti : ChargeAntisymmetry σ delta)
    (hinv : ∀ x, delta (σ x) = delta x)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0) :
    delta = 0 :=
  GSTCancellerAntisymmetry.antisymmetry_vs_invariance_tension σ delta hanti hinv htwo

/-- **S-15 — THE NON-TENSION ESCAPE (NEW LAW, minted here: the tension
theorem + the nonvanishing stamp, law-synthesis).**  An ANTISYMMETRIC,
NONVANISHING charge is NEVER invariant under the involution: the tension
theorem's `hinv` premise fails, the tension does not fire, and the
canceller pair `x + σ x` remains uncharged (§5's first row) WITHOUT any
invariance demand.  This is G5-9's branch license: the genuine charge the
exotic defect consumes lives on the NON-INVARIANT side of the involution —
the charge route relaxes exactly there.  (`hne` is the nonvanishing
conjunct of `PositiveWeightChargeConditionNonvanishing`,
GSTCorpusCorrections.lean:357-364, the corrected frontier shape — the
original `PositiveWeightChargeCondition` is VACUOUS,
`positiveWeightChargeCondition_zero_satisfiable`, :346-349.) -/
theorem carry_nonTension_escape {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T)
    (hanti : ChargeAntisymmetry σ delta)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0)
    (hne : delta ≠ 0) :
    ¬ ∀ x, delta (σ x) = delta x :=
  fun hinv => hne (GSTCancellerAntisymmetry.antisymmetry_vs_invariance_tension
    σ delta hanti hinv htwo)

/-- **S-15 instance — THE ANTISYMMETRY AT THE QUADRIC (weight zero).**  The
corpus's only constructed charge at the quadric is the vanishing
weight-`0` Bockstein; both sides are zero
(`GSTQuadricAntisymmetryDischarge.quadricChargeAntisymmetry_weightZero`,
:197-200 — σ the ruling swap ON THE READ SPACE, the charge's own carrier).
The instance is tension-FREE (the charge vanishes); the GENUINE
positive-weight charge is the frontier. -/
theorem quadricChargeAntisymmetry_weightZero (m ell : ℕ) :
    ChargeAntisymmetry
      (Finsupp.mapDomain.addMonoidHom (GSTQuadricAntisymmetryDischarge.quadricCarrierSwap m 0))
      (weightZeroChargeLayer (quadricWorld m) ell).delta :=
  GSTQuadricAntisymmetryDischarge.quadricChargeAntisymmetry_weightZero m ell

/-- **S-15 instance — the canceller pair at the quadric's weight-`0` read
space is uncharged** (`GSTQuadricAntisymmetryDischarge.quadric_canceller_pair_uncharged`,
:207-211 — `x` on the charge's own carrier, σ the read-space ruling swap). -/
theorem quadric_canceller_pair_uncharged (m ell : ℕ)
    (x : CodimensionPoint (quadricWorld m).X 0 →₀ ZMod ell) :
    (weightZeroChargeLayer (quadricWorld m) ell).delta
      (x + Finsupp.mapDomain.addMonoidHom
        (GSTQuadricAntisymmetryDischarge.quadricCarrierSwap m 0) x) = 0 :=
  GSTQuadricAntisymmetryDischarge.quadric_canceller_pair_uncharged m ell x

/-- **S-15 upgrade — THE CARRIER-SWAP LAW ALONE IS THE FULL ANTISYMMETRY**
on the read space (`Finsupp.induction_linear`: zero, add, single)
(`GSTQuadricAntisymmetryDischarge.chargeAntisymmetry_of_carrierSwapLaw`,
:230-241 — the paren idiom `(A →₀ ZMod ell) →+ T`, the `→₀ … →+` parse
never elaborates).  THE single missing input for a genuine charge: the point-level
law `delta (single (σ c) n) = - delta (single c n)`. -/
theorem chargeAntisymmetry_of_carrierSwapLaw (m p ell : ℕ) {T : Type} [AddCommGroup T]
    (delta : (CodimensionPoint (quadricWorld m).X p →₀ ZMod ell) →+ T)
    (h : GSTQuadricAntisymmetryDischarge.QuadricCarrierSwapChargeLaw m p ell delta) :
    ChargeAntisymmetry
      (Finsupp.mapDomain.addMonoidHom (GSTQuadricAntisymmetryDischarge.quadricCarrierSwap m p))
      delta :=
  GSTQuadricAntisymmetryDischarge.chargeAntisymmetry_of_carrierSwapLaw m p ell delta h

/-- **S-15 — THE CARRY LAW AT THE TRIVIAL DEFECT IS THE ZERO CHARGE** (the
finite-world tension row: `GSTCarryLawFiniteWorld.trivial_defect_carry_iff_charge_zero`,
:60-62).  The carry route's vanishing face. -/
theorem trivial_defect_carry_iff_charge_zero {B T : Type*}
    [AddCommGroup B] [Module ℚ B] [AddCommGroup T]
    (delta : B →+ T) :
    (∀ b, delta ((0 : Module.End ℚ B) b) = delta b) ↔ delta = 0 :=
  GSTCarryLawFiniteWorld.trivial_defect_carry_iff_charge_zero delta

/-- **S-15 — THE GENERAL CARRY FORM.**  For any defect `E`, the carry law
says exactly that the defect displacements `E b - b` are uncharged
(`GSTCarryLawFiniteWorld.carry_iff_charge_preserve`, :67-74).  The
non-tension branch's home: a NON-invariant charge can still carry — the
displacement read is the relaxation. -/
theorem carry_iff_charge_preserve {B T : Type*}
    [AddCommGroup B] [Module ℚ B] [AddCommGroup T]
    (delta : B →+ T) (E : Module.End ℚ B) :
    (∀ b, delta (E b) = delta b) ↔ ∀ b, delta (E b - b) = 0 :=
  GSTCarryLawFiniteWorld.carry_iff_charge_preserve delta E

/-- **S-15 — A NILPOTENT DEFECT CARRYING THE CHARGE FORCES `delta = 0`**
(the precise reduction of obligation E;
`GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing`, :106-111).  The
telescope's two inputs (nilpotence, carry) are jointly satisfiable only by
the zero charge — hence the genuine charge's carry must break somewhere,
and the non-tension branch is where. -/
theorem nilpotent_carry_forces_vanishing {B T : Type*}
    [AddCommGroup B] [Module ℚ B] [AddCommGroup T]
    (delta : B →+ T) (E : Module.End ℚ B)
    (hn : IsNilpotent E) (hcarry : ∀ b, delta (E b) = delta b) :
    delta = 0 :=
  GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta E hn hcarry

/-- **S-15 stamp — `PositiveWeightChargeCondition` IS VACUOUS** (AUDIT-W4I
R3): the landed condition holds at EVERY world, weight, and modulus via the
zero charge — a detection law consuming it without a nonvanishing conjunct
detects nothing (`GSTCorpusCorrections.positiveWeightChargeCondition_zero_satisfiable`,
:346-349). -/
theorem positiveWeightChargeCondition_zero_satisfiable
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    PositiveWeightChargeCondition V p ell :=
  GSTCorpusCorrections.positiveWeightChargeCondition_zero_satisfiable V p ell

/-- **S-15 stamp — the corrected frontier strengthens the original**: the
nonvanishing conjunct's shape drops back to the vacuous condition, so every
consumer of the original consumes the corrected unchanged
(`GSTCorpusCorrections.positiveWeightChargeConditionNonvanishing_implies`,
:371-374). -/
theorem positiveWeightChargeConditionNonvanishing_implies
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (h : GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V p ell) :
    PositiveWeightChargeCondition V p ell :=
  GSTCorpusCorrections.positiveWeightChargeConditionNonvanishing_implies V p ell h

/-! ## §6 THE CONSUMERS (what a supply row buys)

The two terminal engines every landed row feeds, re-exposed at their
verbatim statements. -/

/-- **THE BBHS STRICT-CONVERSE ASSEMBLER (D5).**  BBHS at every world + the
dead-or-full-span supply at every chart ⇒ the full `GSTHypothesis` for the
family (`GSTHypothesisBBHSAssembler.GSTHypothesis_of_bigradedBetti_and_letter_supply`,
:116-144).  The S-12/S-2 rows (§1, §3) are exactly the `hsupply` premise's
live branch; the S-3 rows (§1) its dead branch. -/
theorem GSTHypothesis_of_bigradedBetti_and_letter_supply
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (hbbh : ∀ V, BigradedBettiHodgeStatement V (data V))
    (hsupply : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      ∃ (d : ℕ)
        (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V (data V) p))
        (ι : Type)
        (R : ι → RealizedFiniteClosedCorrespondence V (data V) p)
        (hR : ∀ i, (R i).HodgeCompatible),
      Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTHypothesisBBHSAssembler.GSTHypothesis_of_bigradedBetti_and_letter_supply data hbbh hsupply

/-- **THE ASSEMBLER ROUTE AT THE CANONICAL RECORD: S-1 + S-2 ⇒ the family
law** (`GSTUniversalGenuineClosure.universal_GSTHypothesis_via_assembler_of_inputs`,
:478-484).  The two HC-grade frontier faces as explicit named parameters:
the seed side (`canonical_bigradedBettiHodge`, S-1) and the supply side
(`CanonicalRealizedLetterSupply`, S-2 — the S-12 rows are its per-chart
live branch). -/
theorem universal_GSTHypothesis_via_assembler_of_inputs (inp : ClassicalG0Inputs)
    (hS1 : GSTUniversalGenuineClosure.canonical_bigradedBettiHodge inp)
    (hS2 : GSTUniversalGenuineClosure.CanonicalRealizedLetterSupply inp) :
    GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) :=
  GSTUniversalGenuineClosure.universal_GSTHypothesis_via_assembler_of_inputs inp hS1 hS2

/-- **THE TERNARY PACKAGING AT THE FINITE-LINE WEIGHT-`1` CHART** — one `hT`
(= the S-6 row, §2) from the full `LiveCapacityChart`
(`GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply`, :429-440). -/
theorem lineOne_liveCapacityChart_of_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hT : successorFold (M - 1) (lineOneBasis M ω hω)
        (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTFiniteLineCapacityChart.lineOne_liveCapacityChart_of_supply M ω hω hT

/-- **THE PRIME-RADIX ROW AT THE SAME CHART** — the `∃ n b U` row TGR:393
consumes as its per-chart `h` disjunct
(`GSTFiniteLineCapacityChart.finiteLine_one_live_capacity_row`, :394-420). -/
theorem finiteLine_one_live_capacity_row (M : ℕ) [NeZero M]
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

/-- **THE LINE WORLD'S WEAPON ROW PACKAGING (both fold supplies consumed).**
`hT1` (S-6, §2) + `hT0` (S-7, §2) + the off-world rows ⇒ the full
`GSTHypothesis` for any family identified with `lineDatum` at the struck
world (`GSTWeaponPackaging.GSTHypothesis_of_lineChart_rows`, :449-476).
The §2 packaging above is its `hT0`-discharged twin. -/
theorem GSTHypothesis_of_lineChart_rows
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

/-! ## §7 THE QUADRIC FAMILY + THE COMPOSITION BRIDGE (reference rows)

The quadric letter family's carriers ride long section-variable blocks
(the `quadricDatum`/`quadricRulingBasis` spellings); the ledger cites them
by receipt instead of restating: the ruling letter gate
(`QuadricRulingLetterRealized` ⇒ `QuadricRulingLetterSupply` ⇒ the residual's
supply conjunct, two routes), the swap letter (LANDED), the projector gates,
and the composite-word bridge. -/

#check @GSTQuadricSupplyDischarge.SupplySpan
#check @GSTQuadricSupplyDischarge.QuadricRulingLetterSupply
#check @GSTQuadricSupplyDischarge.quadric_supply_of_rulingLetter
#check @GSTQuadricSupplyDischarge.quadric_swapLetter_hodgeCompatible
#check @GSTQuadricSupplyDischarge.quadric_foldLetter_not_mem_diagSwap_span
#check @GSTQuadricRulingLetterSupply.quadricRulingLetterC
#check @GSTQuadricRulingLetterSupply.quadricRulingLetterC_hodgeCompatible
#check @GSTQuadricRulingLetterSupply.quadricRulingLetterC_hodgeOperator
#check @GSTQuadricRulingLetterSupply.quadric_rulingLetterSupply
#check @GSTQuadricRulingLetterSupply.quadric_supply_of_letterRealized
#check @GSTQuadricRulingLetterSupply.quadric_supplySpan_of_singleCompositeLetter
#check @GSTQuadricRulingLetterSupply.quadric_h₁_of_projLetterRealized
#check @GSTQuadricRulingLetterSupply.quadric_h₀_of_diagLetterRealized
#check @GSTCorrespondenceComp.quadric_compositeRealized_iff_rulingLetterSupply
#check @GSTCorrespondenceComp.quadric_supplySpan_of_singleComposite
#check @GSTCorrespondenceComp.quadric_supplySpan_of_pairwiseComposite
#check @GSTCanonicalGraphLetterSupply.supplySpan_comp_two
#check @GSTCanonicalGraphLetterSupply.supplySpan_of_compositeWord
#check @GSTCanonicalGraphLetterSupply.fold_not_mem_span_diagUnits
#check @GSTCanonicalGraphLetterSupply.diagUnits_comp_diag
#check @GSTCanonicalGraphLetterSupply.chartMatrixUnits_span_eq_top
#check @GSTCanonicalGraphLetterSupply.canonical_liveCapacityChart_of_shiftLetterSupply
#check @GSTCanonicalGraphLetterSupply.canonicalGraphLetter_hodgeCompatible_of_liaison
#check @GSTCanonicalGraphLetterSupply.CanonicalGraphLetterHodgeLiaison
#check @GSTCanonicalGraphLetterSupply.canonicalGraphLetter_maps_algebraicHodgeSubspace
#check @GSTBlockPairCorrespondence.blockPairCorrespondence
#check @GSTBlockPairCorrespondence.blockPairCorrespondence_pointResidueWeight_one
#check @GSTBlockPairCorrespondence.blockPairCorrespondence_left
#check @GSTBlockPairCorrespondence.blockPairCorrespondence_right
#check @GSTBlockPairLetterOperator.blockPairLetter_liveCapacityChart
#check @GSTWeightZeroFoldSupply.lineZero_cyclic_certificate
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter
#check @GSTWeightZeroFoldSupply.lineZeroPairLetter_hodgeOperator_eq
#check @GSTFiniteWorldCapacityChart.finite_world_live_capacity_chart
#check @GSTGraphLetterLiaisonModelWorlds.projective_liaison_pureDatum
#check @GSTGraphLetterLiaisonModelWorlds.projective_liaison_ambientDatum
#check @GSTGraphLetterLiaisonModelWorlds.projective_fold_supply_pureDatum
#check @GSTGraphLetterLiaisonModelWorlds.canonical_line_fold_supply_one
#check @GSTGraphLetterLiaisonModelWorlds.graphRealized_hodgeCompatible_of_liaisonAt
#check @GSTOffWorldWeightZero.offWorldDatum_weightZero_not_cyclic
#check @GSTOffWorldWeightZero.modelWorld_offWorldWeightZero_row_refuted
#check @GSTOffWorldWeightZero.offWorldDatum_not_orbitLaw
#check @GSTOffWorldWeightZero.modelWorld_hoff0_refuted_of_nonempty_offWorld
#check @GSTUniversalClosureHodgeSubsumption.universal_GSTHypothesis_of_rank_one_charts
#check @GSTUniversalClosureHodgeSubsumption.rankOneCharts_of_hodge
#check @GSTWeightZeroUniversalDischarge.weight_zero_cyclic_of_fundamental_generator

/-! ## Receipts (the audit law: `#check` + `#print axioms` on every new
declaration; the kernel verdict is the arbiter) -/

#check @GSTSupplyLedger.SupplyRow
#check @GSTSupplyLedger.supplyRow_iff_rawSpan
#check @GSTSupplyLedger.supplyRow_of_shiftLetterSupply
#check @GSTSupplyLedger.identity_mem_supplySpan
#check @GSTSupplyLedger.letterSupply_of_fin_one_basis
#check @GSTSupplyLedger.fold_eq_zero_of_deadRow
#check @GSTSupplyLedger.supplyRow_of_deadRow
#check @GSTSupplyLedger.supplySpan_eq_top_of_deadRow
#check @GSTSupplyLedger.liaisonAt_weight_zero
#check @GSTSupplyLedger.hodgeCompatible_of_fiber_top
#check @GSTSupplyLedger.supplyRow_of_fiber_top
#check @GSTSupplyLedger.lineWorld_orbitLaw_of_rotationLetters
#check @GSTSupplyLedger.rotation_letters_areEcs
#check @GSTSupplyLedger.blockPairLetter_fold_supply
#check @GSTSupplyLedger.lineZero_fold_supply
#check @GSTSupplyLedger.lineZero_liveCapacityChart
#check @GSTSupplyLedger.lineChart_weapon_rows_hT0_discharged
#check @GSTSupplyLedger.finitePoint_chart_fold_supply
#check @GSTSupplyLedger.lineOne_fold_supply_M_one
#check @GSTSupplyLedger.lineZero_fold_supply_at_M_one
#check @GSTSupplyLedger.finitePoint_liaison
#check @GSTSupplyLedger.twelvePoint_liaison
#check @GSTSupplyLedger.lineDatum_liaison_one
#check @GSTSupplyLedger.lineDatum_graphLetter_hodgeCompatible
#check @GSTSupplyLedger.lineDatum_fold_supply_one
#check @GSTSupplyLedger.finitePoint_fold_supply_of_vanishing
#check @GSTSupplyLedger.twelvePoint_fold_supply_of_vanishing
#check @GSTSupplyLedger.canonical_fold_supply_of_shiftLetterSupply
#check @GSTSupplyLedger.canonicalGraphShiftLetterSupply_imp
#check @GSTSupplyLedger.canonical_fold_supply_of_liaison_and_graphShifts
#check @GSTSupplyLedger.canonicalGraphShiftLetterSupply_zero
#check @GSTSupplyLedger.canonical_supplySpan_eq_top_of_matrixUnitLetters
#check @GSTSupplyLedger.canonical_supplyRow_of_matrixUnitLetters
#check @GSTSupplyLedger.composedSupplySpan_le
#check @GSTSupplyLedger.supplySpan_mem_of_composedSupplySpan
#check @GSTSupplyLedger.exists_cyclic_certificate_of_vandermonde_weight_zero
#check @GSTSupplyLedger.weight_zero_vandermonde_family_slice
#check @GSTSupplyLedger.weight_zero_cyclic_of_generator
#check @GSTSupplyLedger.isEcs_comp
#check @GSTSupplyLedger.fold_not_isEcs
#check @GSTSupplyLedger.fold_not_mem_composedSpan_of_isEcs
#check @GSTSupplyLedger.offWorldDatum_not_orbitLaw
#check @GSTSupplyLedger.canceller_pair_uncharged
#check @GSTSupplyLedger.antisymmetry_vs_invariance_tension
#check @GSTSupplyLedger.carry_nonTension_escape
#check @GSTSupplyLedger.quadricChargeAntisymmetry_weightZero
#check @GSTSupplyLedger.quadric_canceller_pair_uncharged
#check @GSTSupplyLedger.chargeAntisymmetry_of_carrierSwapLaw
#check @GSTSupplyLedger.trivial_defect_carry_iff_charge_zero
#check @GSTSupplyLedger.carry_iff_charge_preserve
#check @GSTSupplyLedger.nilpotent_carry_forces_vanishing
#check @GSTSupplyLedger.positiveWeightChargeCondition_zero_satisfiable
#check @GSTSupplyLedger.positiveWeightChargeConditionNonvanishing_implies
#check @GSTSupplyLedger.GSTHypothesis_of_bigradedBetti_and_letter_supply
#check @GSTSupplyLedger.universal_GSTHypothesis_via_assembler_of_inputs
#check @GSTSupplyLedger.lineOne_liveCapacityChart_of_supply
#check @GSTSupplyLedger.finiteLine_one_live_capacity_row
#check @GSTSupplyLedger.GSTHypothesis_of_lineChart_rows

#print axioms supplyRow_iff_rawSpan
#print axioms supplyRow_of_shiftLetterSupply
#print axioms identity_mem_supplySpan
#print axioms letterSupply_of_fin_one_basis
#print axioms fold_eq_zero_of_deadRow
#print axioms supplyRow_of_deadRow
#print axioms supplySpan_eq_top_of_deadRow
#print axioms liaisonAt_weight_zero
#print axioms hodgeCompatible_of_fiber_top
#print axioms supplyRow_of_fiber_top
#print axioms lineWorld_orbitLaw_of_rotationLetters
#print axioms rotation_letters_areEcs
#print axioms blockPairLetter_fold_supply
#print axioms lineZero_fold_supply
#print axioms lineZero_liveCapacityChart
#print axioms lineChart_weapon_rows_hT0_discharged
#print axioms finitePoint_chart_fold_supply
#print axioms lineOne_fold_supply_M_one
#print axioms lineZero_fold_supply_at_M_one
#print axioms finitePoint_liaison
#print axioms twelvePoint_liaison
#print axioms lineDatum_liaison_one
#print axioms lineDatum_graphLetter_hodgeCompatible
#print axioms lineDatum_fold_supply_one
#print axioms finitePoint_fold_supply_of_vanishing
#print axioms twelvePoint_fold_supply_of_vanishing
#print axioms canonical_fold_supply_of_shiftLetterSupply
#print axioms canonicalGraphShiftLetterSupply_imp
#print axioms canonical_fold_supply_of_liaison_and_graphShifts
#print axioms canonicalGraphShiftLetterSupply_zero
#print axioms canonical_supplySpan_eq_top_of_matrixUnitLetters
#print axioms canonical_supplyRow_of_matrixUnitLetters
#print axioms composedSupplySpan_le
#print axioms supplySpan_mem_of_composedSupplySpan
#print axioms exists_cyclic_certificate_of_vandermonde_weight_zero
#print axioms weight_zero_vandermonde_family_slice
#print axioms weight_zero_cyclic_of_generator
#print axioms isEcs_comp
#print axioms fold_not_isEcs
#print axioms fold_not_mem_composedSpan_of_isEcs
#print axioms offWorldDatum_not_orbitLaw
#print axioms canceller_pair_uncharged
#print axioms antisymmetry_vs_invariance_tension
#print axioms carry_nonTension_escape
#print axioms quadricChargeAntisymmetry_weightZero
#print axioms quadric_canceller_pair_uncharged
#print axioms chargeAntisymmetry_of_carrierSwapLaw
#print axioms trivial_defect_carry_iff_charge_zero
#print axioms carry_iff_charge_preserve
#print axioms nilpotent_carry_forces_vanishing
#print axioms positiveWeightChargeCondition_zero_satisfiable
#print axioms positiveWeightChargeConditionNonvanishing_implies
#print axioms GSTHypothesis_of_bigradedBetti_and_letter_supply
#print axioms universal_GSTHypothesis_via_assembler_of_inputs
#print axioms lineOne_liveCapacityChart_of_supply
#print axioms finiteLine_one_live_capacity_row
#print axioms GSTHypothesis_of_lineChart_rows

end GSTSupplyLedger

end -- noncomputable section

/-
STATUS (WAVE-25 DROP, task G5-10).  Staged at strike-drops/.  The ledger:
every statement is a re-exposure of a corpus theorem at its verbatim
statement, a definitional twin (`Iff.rfl`), or the one new law
(`carry_nonTension_escape`, §5 — the tension theorem + the nonvanishing
stamp, both corpus-green, combined by law-synthesis).  Import cone: 24 flat
imports, every one a registered root of `GSTHodgeProofSpineLib` or
`GSTSourceConstructionLib` or transitively inside the active cone
(`GSTFiniteLinePointsGateDischarge` arrives transitively through the spine
root `GSTCanonicalOrbitLaws`; the quadric ruling-letter cone arrives
through `GSTQuadricRulingLetterSupply`).  No lane-entry imports this module.

REGISTRATION (the integration agents' recipe, the double-registration
pattern): append `"GSTSupplyLedger"` to the roots list of
`GSTHodgeProofSpineLib` (lakefile.toml, after `"GSTExoticDefectOperator"`)
and of `GSTSourceConstructionLib` (after `"GSTExoticDefectOperator"`), and
add `GSTSupplyLedger.lean` to the paths list of
`.github/workflows/gst-source-construction.yml`; regenerate the inventory
AFTER the lakefile edit, git add before regen, both gates exit 0.

CI REPAIR POINTS: P1-P3 in the module header above.
-/
