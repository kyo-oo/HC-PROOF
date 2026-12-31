/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# W3-I — THE CONSTRUCTIBLE-HC WORLD MAP (the registry of landed chart-HC cells)

Audit W2-I grades the last mile as M1 → {M2, M3, M4} → M5 and names M3 as the
mountain: the chart-level Hodge statement — `AlgebraicHodgeSubspace V H p = ⊤`
at the live weights, equivalently `ChartHodgeStatement V H p`
(`GSTStratificationGate.chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top`,
GSTStratificationGate.lean:263-267) — at EVERY live chart of the record's
family.  The W2-E toll (GSTArbitraryWorldReturnLaw.NOTES.md §4) says the C-2
gate's own live branch FORCES that statement at its chart.  So the question
"where is M3 a theorem?" has an exact formal reading: at which `(world, datum,
weight)` cells is `AlgebraicHodgeSubspace = ⊤` already LANDED by the corpus,
with no record debt, no gate, no identification seam — or under exactly which
named seam?

This module is the answer as a reusable registry.  It imports the closed rows
ROOT-TO-ROOT (every dependency a lakefile root), restates every one of them in
the single landed form `HCCellClosed V H p := AlgebraicHodgeSubspace V H p = ⊤`
(§1), and derives the per-world receipts (§2-§7) and the coverage theorem (§8:
the union of the closed cells).  The OPEN cells are named as a definition —
`M3ChartHodgeFrontier` (§9), provably the canonical record's
`canonical_bigradedBettiHodge` — and never discharged.  Nothing here consumes
an unproved Hodge statement; nothing here asserts one.

## The registry (the corpus theorem → the cell it closes)

| # | World | Datum | Weights | Corpus receipt |
|---|---|---|---|---|
| 0 | ANY `V` with `IsEmpty (ComplexPoint V)` | ANY datum | ALL | `GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart` (dead ⇒ closed) |
| 1 | `finitePointWorld (M+1)` | `finitePointHodgeData (M+1)` (honest) | ALL (`0` live, `≥ 1` dead) | `GSTFinitePointCapacityAssembly.finitePoint_chartHodge` + `GSTFinitePointCohomology.finitePointCohomology_subsingleton` |
| 1' | `finitePointWorld (M+1)` | any datum with the honest analytification | `≥ 1` dead; `0` under the genuine-mass-map seam | `finitePointCohomology_subsingleton` + `anyDatum_capacity_sources` |
| 1'' | `finitePointWorld (M+1)` | `canonicalGenuineFamilyOf inp` | `0` under `hA`/`hgenuine` | `GSTAssemblyIntegration.finite_world_residual_row` |
| 2 | `finiteLineWorld M` | `lineDatum M ω` | ALL (`0`,`1` live, `≥ 2` dead) | `GSTWeaponPackaging.lineZero_chartHodgeStatement`, `GSTFiniteLineCapacityChart.lineOne_chartHodgeStatement`, `GSTFiniteLineChartBasis.lineDeadFiber_subsingleton` |
| 3 | `projectiveWorld n` | `ambientGenuineDatum n D` | ALL (`p ≤ n` under G0-B/G0-C gates B, D; `p > n` under B) | `GSTG0DebtPn.ambient_chartHodgeStatement_of_gates`, `ambient_deadWeight_chartHodge` |
| 3' | `projectiveWorld n` | `canonicalGenuineFamilyOf inp` | `p ≤ n` under `hbg`/`hne`/`hrank` | `GSTAmbientSubspaceSource.canonical_ambient_subspace_chartHodge` |
| 4 | `quadricWorld m` | `quadricGateDatum m G3 α β hαβ G5 Z hZne` | ALL under the gate interface (G0, G2, W DISCHARGED; G3, αβ, G5, Z open) | `GSTQuadricFinalAssembly.quadric_world_hodge_closure_of_gates` + `quadricRulingSwapWord_gates` + `GSTQuadricPointsGateDischarge.quadricPointsGate` + `GSTQuadricPathJoined.quadricSpacePathJoined` |
| 5 | `twelvePointWorld` | `twelvePointHodgeData` | ALL (`0` live, `≥ 1` dead) | `GSTTwelvePointLawLanding.twelvePoint_everyHodge` + `GSTTwelvePointHodgeData.deadFiber_subsingleton` |

## The coverage map (closed ⊔ open = M3)

CLOSED (unconditional, at the honest data): rows 0, 1, 2, 5 — every weight of
every zero/one-dimensional constructible world, plus every empty chart.
CLOSED (under named classical gates): rows 3, 4 — the ambient world under the
G0-B/G0-C structures, the quadric world under its gate interface.
CLOSED (under the record's identification seams): rows 1', 1'', 3' — the
canonical family at the model worlds, exactly where the record's fields
IDENTIFY with the honest datum (audit W2-I R6: the seam is an M1 instance).
OPEN: every other cell of `M3ChartHodgeFrontier inp` — the canonical family at
every world not identified with a constructible datum, and every weight not
covered above.  §9's forcing theorem is the registry's own copy of the toll's
gate analysis: a discharge of C-2 closes EVERY finitely-based frontier cell.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

import GSTEmptyChartLaw
import GSTLiveChartCollapse
import GSTStratificationGate
import GSTCanonicalGenuineFamily
import GSTUniversalGenuineClosure
import GSTAssemblyIntegration
import GSTSphereUnionComponents
import GSTSingularCohomologyMaps
import GSTFinitePointWorldCarrier
import GSTFinitePointAnalytification
import GSTFinitePointCohomology
import GSTFinitePointHodgeData
import GSTFinitePointCapacityAssembly
import GSTFiniteLineOverBase
import GSTFiniteLineChartBasis
import GSTFiniteLineCapacityChart
import GSTWeaponPackaging
import GSTProjectiveHodgeBigrading
import GSTG0DebtPn
import GSTAmbientSubspaceSource
import GSTTwelvePointWorldCarrier
import GSTTwelvePointHodgeData
import GSTTwelvePointLawLanding
import GSTQuadricHodgeData
import GSTQuadricFinalAssembly
import GSTQuadricPointsGateDischarge
import GSTQuadricPathJoined
import GSTQuadricMiddlePair
import GSTQuadricMiddlePairPart2
import GSTQuadricSeeds
import GSTQuadricRulingPointSwap
import GSTQuadricRulingWordRouteC

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeExactClayStatement
open GSTStratificationGate
open GSTCanonicalGenuineFamily
open GSTSphereUnionComponents
open GSTSingularCohomologyMaps
-- the world carriers and honest data (the `GSTCanonicalOrbitLawsSiblings`
-- open pattern, CI-green at e3dcaca)
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTProjectiveHodgeBigrading
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding

namespace GSTConstructibleHCRegistry

/-! ## §1 The landed cell form and its transports -/

/-- **THE LANDED FORM OF A CHART-HODGE CELL.**  A cell `(V, H, p)` is CLOSED
when the algebraic Hodge subspace of the chart is the whole rational Hodge
fiber — every rational `(p,p)` class of the chart is a cycle class.  By
`chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top` this is exactly the
chart-level Hodge statement `ChartHodgeStatement V H p`; the audit's M3 is
this predicate at every live chart of the canonical family. -/
def HCCellClosed (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) : Prop :=
  AlgebraicHodgeSubspace V H p = ⊤

/-- The two chart-level wordings of a closed cell coincide. -/
theorem hcCellClosed_iff_chartHodgeStatement
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat) :
    HCCellClosed V H p ↔ ChartHodgeStatement V H p :=
  (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top V H p).symm

/-- Transport: the chart-level Hodge statement closes the cell. -/
theorem hcCellClosed_of_chartHodgeStatement
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (hHC : ChartHodgeStatement V H p) : HCCellClosed V H p :=
  (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top V H p).mp hHC

/-- Transport: a dead chart (subsingleton fiber) closes the cell — the
corpus's free dead-stratum row. -/
theorem hcCellClosed_of_dead
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (hdead : DeadStratum V H p) : HCCellClosed V H p :=
  algebraicHodgeSubspace_eq_top_of_dead_stratum hdead

/-- Transport: honest cohomology vanishing in degree `2p` closes the cell,
whatever the bigrading field is — the fiber is a submodule of the vanished
group (the `coreDeadFiber` / `ambient_deadWeight_subsingleton` idiom). -/
theorem hcCellClosed_of_cohomology_subsingleton
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    HCCellClosed V H p :=
  algebraicHodgeSubspace_eq_top_of_dead_stratum
    (V := V) (H := H) (p := p)
    (⟨fun a b => Subtype.ext (@Subsingleton.elim _ hsub a.1 b.1)⟩ :
      DeadStratum V H p)

/-- Transport: the identification seam.  If a datum identifies with a closed
datum, its cell is closed.  This is the form of audit W2-I's R6: every
canonical-family row at a model world rides identification premises
(`hA`/`hbg`/`hcl` or `hA`/`hgenuine`) that are M1 instances — the transport is
free, the identification is the debt. -/
theorem hcCellClosed_of_datum_eq
    {V : SmoothProjectiveComplexScheme} {H H' : HodgeBigradedBettiData V}
    (h : H = H') (p : Nat) (hcell : HCCellClosed V H' p) :
    HCCellClosed V H p := by
  subst h
  exact hcell

/-- Transport: `EveryHodgeClassIsRationalAlgebraic` (the corpus's elementwise
rational Hodge conjecture) closes EVERY cell of the datum, weight by weight. -/
theorem hcCellClosed_of_everyHodgeClass
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h : EveryHodgeClassIsRationalAlgebraic H) (p : Nat) : HCCellClosed V H p :=
  hcCellClosed_of_chartHodgeStatement
    ((everyHodgeClassIsRationalAlgebraic_iff_stage2G H).mp h p)

/-! ## §2 Row 0 — the empty charts (every datum, every weight) -/

/-- **ROW 0.**  Every chart whose analytification has no complex point is
closed at every weight for EVERY datum: the honest vanishing of every fiber
(`GSTEmptyChartLaw`) through the dead-stratum row. -/
theorem emptyChart_hcCellClosed
    {V : SmoothProjectiveComplexScheme} (hV : IsEmpty (ComplexPoint V))
    (H : HodgeBigradedBettiData V) (p : Nat) : HCCellClosed V H p :=
  hcCellClosed_of_dead
    (GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart hV H p)

/-! ## §3 Rows 1, 1', 1'' — the finite-point world -/

/-- **ROW 1' (dead weights, any datum at the honest analytification).**  The
honest finite-point cohomology vanishes in every positive degree, so every
positive-weight fiber of every datum carrying the honest analytification is
a submodule of a subsingleton. -/
theorem finitePoint_cohomology_subsingleton_of_identification (M : ℕ)
    (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
    (hA : D.analytification = finitePointAnalytification (M+1))
    (p : Nat) (hp : 0 < p) :
    Subsingleton (RationalSingularCohomology D.analytification (2 * p)) := by
  rw [hA]
  exact finitePointCohomology_subsingleton (M+1) (2 * p) (by omega)

/-- **ROW 1' (closed dead cells).** -/
theorem finitePoint_anyDatum_hcCellClosed_of_pos
    (M : ℕ) (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
    (hA : D.analytification = finitePointAnalytification (M+1))
    (p : Nat) (hp : 0 < p) :
    HCCellClosed (finitePointWorld (M+1)) D p :=
  hcCellClosed_of_cohomology_subsingleton
    (finitePoint_cohomology_subsingleton_of_identification M D hA p hp)

/-- **ROW 1' (the weight-`0` cell under the genuine-mass-map seam).**  Any
datum with the honest analytification and the genuine weight-`0` mass map has
every weight-`0` Hodge class equal to the class of a genuine `0`-cycle — the
mass-map decomposition (`anyDatum_capacity_sources`). -/
theorem finitePoint_anyDatum_hcCellClosed_zero
    (M : ℕ) (D : HodgeBigradedBettiData (finitePointWorld (M+1)))
    (hA : D.analytification = finitePointAnalytification (M+1))
    (hgenuine : D.cycleClass 0 =
      GSTFinitePointCapacityAssembly.zeroCycleClassAlong M hA) :
    HCCellClosed (finitePointWorld (M+1)) D 0 := by
  refine hcCellClosed_of_chartHodgeStatement ?_
  intro alpha halpha
  exact LinearMap.mem_range.mpr
    (GSTFinitePointCapacityAssembly.anyDatum_capacity_sources M D hA hgenuine
      ⟨alpha, halpha⟩)

/-- **ROW 1 (the honest datum, every weight, unconditional).**  Weight `0` by
the mass-map decomposition at `finitePointHodgeData (M+1)`
(`finitePoint_chartHodge`); positive weights by the honest vanishing (the
honest datum's analytification IS the honest one, by `rfl`). -/
theorem finitePoint_honest_hcCellClosed (M : ℕ) (p : Nat) :
    HCCellClosed (finitePointWorld (M+1)) (finitePointHodgeData (M+1)) p := by
  by_cases hp : 0 < p
  · exact finitePoint_anyDatum_hcCellClosed_of_pos M (finitePointHodgeData (M+1))
      (finitePointHodgeData_analytification_eq (M+1)) p hp
  · have hp0 : p = 0 := by omega
    subst hp0
    exact hcCellClosed_of_chartHodgeStatement
      (GSTFinitePointCapacityAssembly.finitePoint_chartHodge M)

/-- **ROW 1'' (the canonical record at the finite-point world, weight `0`,
under the two identification premises).**  The first conjunct of the
corpus's residual row. -/
theorem canonical_finitePoint_hcCellClosed (M : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (M+1))
      = finitePointAnalytification (M+1))
    (hgenuine : inp.cycleClass (finitePointWorld (M+1)) 0
      = GSTFinitePointCapacityAssembly.zeroCycleClassAlong M hA) :
    HCCellClosed (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) 0 :=
  (GSTAssemblyIntegration.finite_world_residual_row M inp hA hgenuine).1

/-! ## §4 Row 2 — the finite-line world (every weight of the honest datum) -/

/-- **ROW 2.**  At the honest line datum `lineDatum M ω`, EVERY weight is
closed: weight `0` by the component-span row
(`lineZero_chartHodgeStatement`), weight `1` by the point-class span row
(`lineOne_chartHodgeStatement` — no liveness fence: the chart statement holds
for every `ω`), and every weight `≥ 2` by the honest vanishing
(`lineDeadFiber_subsingleton`).  The first positive-dimensional world whose
entire chart-HC column is landed. -/
theorem finiteLine_hcCellClosed (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (p : Nat) :
    HCCellClosed (finiteLineWorld M) (lineDatum M ω) p := by
  by_cases hp : 1 < p
  · exact hcCellClosed_of_dead (lineDeadFiber_subsingleton M ω p hp)
  · rcases p with _ | p'
    · exact GSTWeaponPackaging.lineZeroAlgebraicHodgeSubspace_eq_top M ω
    · rcases p' with _ | p''
      · exact hcCellClosed_of_chartHodgeStatement
          (GSTFiniteLineCapacityChart.lineOne_chartHodgeStatement M ω)
      · exact absurd (show 1 < p'' + 2 by omega) hp

/-- Row 2, weight `1` — the named receipt `lineOneAlgebraicHodgeSubspace_eq_top`
(the finite-line weight-`1` chart), under its liveness fence. -/
theorem finiteLine_one_hcCellClosed (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    HCCellClosed (finiteLineWorld M) (lineDatum M ω) 1 :=
  GSTFiniteLineCapacityChart.lineOneAlgebraicHodgeSubspace_eq_top M ω hω

/-- Row 2, weight `0` — the named receipt `lineZeroAlgebraicHodgeSubspace_eq_top`. -/
theorem finiteLine_zero_hcCellClosed (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    HCCellClosed (finiteLineWorld M) (lineDatum M ω) 0 :=
  GSTWeaponPackaging.lineZeroAlgebraicHodgeSubspace_eq_top M ω

/-! ## §5 Rows 3, 3' — the ambient projective worlds -/

/-- **ROW 3.**  At the honest ambient datum `ambientGenuineDatum n D`, EVERY
weight is closed under the two G0 structures: `p ≤ n` by the rank-one engine
fed the linear-subspace class (`ambient_chartHodgeStatement_of_gates`), and
`p > n` by the ambient vanishing (`ambient_deadWeight_chartHodge`, from the
G0-B gate alone). -/
theorem projective_hcCellClosed_of_gates
    (B : GSTG0DebtPn.AmbientProjectiveCohomologyData)
    (D : GSTG0DebtPn.AmbientLinearSubspaceClassData) (n p : Nat) :
    HCCellClosed (projectiveWorld n) (GSTG0DebtPn.ambientGenuineDatum n D) p := by
  by_cases hp : p ≤ n
  · exact hcCellClosed_of_chartHodgeStatement
      (GSTG0DebtPn.ambient_chartHodgeStatement_of_gates B D n p hp)
  · exact hcCellClosed_of_chartHodgeStatement
      (GSTG0DebtPn.ambient_deadWeight_chartHodge B n p (by omega) D)

/-- **ROW 3' (the canonical record at ℙⁿ, live weights, under the three
identification premises `hbg`/`hne`/`hrank`).** -/
theorem canonical_projective_hcCellClosed_of_rank_one (n p : Nat) (hp : p ≤ n)
    (inp : ClassicalG0Inputs)
    (hbg : inp.hodgeBigrading (projectiveWorld n) p =
      GSTProjectiveHodgeBigrading.purePPBigrading _ p)
    (hne : (canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass p
      (GSTAmbientSubspaceSource.ambientSubspaceCycle n p hp) ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p) = 1) :
    HCCellClosed (projectiveWorld n) (canonicalGenuineFamilyOf inp (projectiveWorld n)) p :=
  hcCellClosed_of_chartHodgeStatement
    (GSTAmbientSubspaceSource.canonical_ambient_subspace_chartHodge n p hp inp hbg hne hrank)

/-! ## §6 Row 5 — the twelve-point world (every weight) -/

/-- **ROW 5.**  At `twelvePointHodgeData`, EVERY weight is closed: the corpus's
`twelvePoint_everyHodge` is the elementwise rational Hodge conjecture at the
first genuine world (weight `0` through the twenty-six-letter fold-word
certificate; the dead weights are free), transported cell by cell. -/
theorem twelvePoint_hcCellClosed (p : Nat) :
    HCCellClosed twelvePointWorld twelvePointHodgeData p :=
  hcCellClosed_of_everyHodgeClass GSTTwelvePointLawLanding.twelvePoint_everyHodge p

/-- Row 5, the dead-weight receipt: every positive weight of the twelve-point
world is a dead stratum (`H^{2p} = 0`). -/
theorem twelvePoint_dead (p : Nat) (hp : 0 < p) :
    DeadStratum twelvePointWorld twelvePointHodgeData p :=
  GSTTwelvePointHodgeData.deadFiber_subsingleton p hp

/-! ## §7 Row 4 — the quadric world (every even dimension, under the gate interface) -/

/-- **THE GATE-ASSEMBLED QUADRIC DATUM** — the exact datum term of the quadric
front's capstone (`quadric_world_hodge_closure_of_gates`), assembled at the
DISCHARGED points gate `quadricPointsGate m` (G0).  Reducible so every
consumer sees the capstone's own term. -/
@[reducible] def quadricGateDatum (m : ℕ) [NeZero m]
    (G3 : GSTQuadricFinalAssembly.QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (GSTQuadricAnalytification.quadricAnalytificationOfGate m
        (GSTQuadricPointsGateDischarge.quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : GSTQuadricSeeds.QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    HodgeBigradedBettiData (GSTQuadricWorld.quadricWorld m) :=
  GSTQuadricHodgeData.quadricHodgeData m
    (GSTQuadricAnalytification.quadricAnalytificationOfGate m
      (GSTQuadricPointsGateDischarge.quadricPointsGate m))
    (GSTQuadricFinalAssembly.quadricKappa m
      (GSTQuadricPointsGateDischarge.quadricPointsGate m) G3)
    α β Z (GSTQuadricSeeds.quadricRulingSeedA m G5) (GSTQuadricSeeds.quadricRulingSeedB m G5)
    hZne (GSTQuadricSeeds.quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
      (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))

/-- **ROW 4.**  At the gate-assembled quadric datum, EVERY weight is closed
under the quadric front's surviving gate interface — the live-weight homology
gate `G3`, the independent middle pair `α β`, the ruling-lattice gate `G5`,
and the nonvanishing truncation family `Z` — because the three word gates
`W`/`W_hodge`/`hconj` are CONSTRUCTIONS (`quadricRulingSwapWord_gates`) and
the two structural gates `G0`/`G2` are DISCHARGED (`quadricPointsGate`,
`quadricSpacePathJoined`).  The capstone's conclusion is the elementwise
rational Hodge conjecture at the assembled datum; the cell transport closes
every weight. -/
theorem quadric_hcCellClosed_of_gates (m : ℕ) [NeZero m]
    (G3 : GSTQuadricFinalAssembly.QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (GSTQuadricAnalytification.quadricAnalytificationOfGate m
        (GSTQuadricPointsGateDischarge.quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : GSTQuadricSeeds.QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) (p : Nat) :
    HCCellClosed (GSTQuadricWorld.quadricWorld m)
      (quadricGateDatum m G3 α β hαβ G5 Z hZne) p := by
  obtain ⟨W, W_hodge, hconj⟩ :=
    GSTQuadricFinalAssembly.quadricRulingSwapWord_gates m
      (GSTQuadricPointsGateDischarge.quadricPointsGate m) G3 α β hαβ G5 Z hZne
  have hHC := (GSTQuadricFinalAssembly.quadric_world_hodge_closure_of_gates m
    (GSTQuadricPointsGateDischarge.quadricPointsGate m)
    (GSTQuadricPathJoined.quadricSpacePathJoined m) G3 α β hαβ G5 Z hZne
    W W_hodge (fun γ => by
      obtain ⟨h, hh⟩ := hconj γ
      exact hh)).1
  exact hcCellClosed_of_everyHodgeClass hHC p

/-- Row 4's gate ledger, the structural half: the points gate G0 and the
path-joinedness gate G2 are CONSTRUCTED (inhabited) for every `m ≥ 1`. -/
theorem quadric_structural_gates_discharged (m : ℕ) [NeZero m] :
    Nonempty (GSTQuadricAnalytification.QuadricPointsGate m) ∧
      Nonempty (GSTQuadricFinalAssembly.QuadricSpacePathJoined m) :=
  ⟨⟨GSTQuadricPointsGateDischarge.quadricPointsGate m⟩,
    ⟨GSTQuadricPathJoined.quadricSpacePathJoined m⟩⟩

/-! ## §8 THE COVERAGE THEOREM — the union of the unconditional closed cells -/

/-- **THE CONSTRUCTIBLE-HC COVERAGE.**  Four world families have EVERY weight
of their honest data landed, with no gate and no record seam:
the empty charts (row 0), the finite-point worlds (row 1), the finite-line
worlds (row 2), and the twelve-point world (row 5).  This is the exact
unconditional content of the registry; the gated rows 3 and 4 are stated as
their own theorems above (`projective_hcCellClosed_of_gates`,
`quadric_hcCellClosed_of_gates`) because their hypotheses are structures, not
proofs of Prop. -/
theorem constructible_HC_coverage :
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
        IsEmpty (ComplexPoint V) → ∀ p : Nat, HCCellClosed V H p) ∧
    (∀ (M : ℕ) (p : Nat),
        HCCellClosed (finitePointWorld (M+1)) (finitePointHodgeData (M+1)) p) ∧
    (∀ (M : ℕ) [NeZero M] (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
        (p : Nat), HCCellClosed (finiteLineWorld M) (lineDatum M ω) p) ∧
    (∀ p : Nat, HCCellClosed twelvePointWorld twelvePointHodgeData p) :=
  ⟨fun V H hV p => emptyChart_hcCellClosed hV H p,
    fun M p => finitePoint_honest_hcCellClosed M p,
    @finiteLine_hcCellClosed,
    fun p => twelvePoint_hcCellClosed p⟩

/-! ## §9 THE FRONTIER — the open cells, named and never discharged -/

/-- **M3 — THE OPEN FRONTIER.**  Chart-level Hodge at EVERY chart of the
canonical record's family.  This is the mountain: by
`m3ChartHodgeFrontier_iff_canonical_bigradedBettiHodge` it is exactly the
record's `canonical_bigradedBettiHodge` — the rational Hodge conjecture for
the canonical family in Stage-2G normal form (audit W2-I §0 row 6, §2).  The
registry's closed cells are the cells of this predicate already discharged
at the constructible worlds (under the identification seams); every other
cell is open and HC-grade.  This definition is a NAME, not a claim. -/
def M3ChartHodgeFrontier (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    HCCellClosed V (canonicalGenuineFamilyOf inp V) p

/-- **THE FRONTIER IS THE RECORD'S HODGE CONJECTURE.**  Cell by cell, the
frontier is `canonical_bigradedBettiHodge inp`. -/
theorem m3ChartHodgeFrontier_iff_canonical_bigradedBettiHodge
    (inp : ClassicalG0Inputs) :
    M3ChartHodgeFrontier inp ↔
      GSTUniversalGenuineClosure.canonical_bigradedBettiHodge inp :=
  ⟨fun h V p =>
      (hcCellClosed_iff_chartHodgeStatement V (canonicalGenuineFamilyOf inp V) p).mp (h V p),
    fun h V p =>
      (hcCellClosed_iff_chartHodgeStatement V (canonicalGenuineFamilyOf inp V) p).mpr (h V p)⟩

/-- **THE TOLL, REGISTRY FORM.**  A discharge of the C-2 gate closes EVERY
finitely-based cell of the frontier: the monogenic disjunct is the monogenic
stratum (free chart-HC), and the capacity disjunct carries chart-HC through
the collapse `liveCapacityChart_iff`.  This is the W2-E toll's gate analysis
(GSTArbitraryWorldReturnLaw.NOTES.md §4) re-derived from the repo's own roots:
the open cells are not avoidable by any packaging of C-2 — they are C-2's
exact Hodge content. -/
theorem chartHodgeStatement_of_canonical_live_chart_discharge
    (inp : ClassicalG0Inputs)
    (hC2 : GSTUniversalGenuineClosure.canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) :
    ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p := by
  rcases hC2 V p hb with ⟨Z, hZ, hgen⟩ | hcap
  · intro alpha halpha
    obtain ⟨r, hr⟩ := hgen alpha halpha
    refine LinearMap.mem_range.mpr ⟨r • Z, ?_⟩
    rw [map_smul]
    exact hr.symm
  · obtain ⟨n, b, hT, hHC⟩ :=
      (GSTLiveChartCollapse.liveCapacityChart_iff V (canonicalGenuineFamilyOf inp V) p).mp hcap
    exact hHC

/-- The toll in cell form: C-2 closes every finitely-based frontier cell. -/
theorem hcCellClosed_of_canonical_live_chart_discharge
    (inp : ClassicalG0Inputs)
    (hC2 : GSTUniversalGenuineClosure.canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) :
    HCCellClosed V (canonicalGenuineFamilyOf inp V) p :=
  hcCellClosed_of_chartHodgeStatement
    (chartHodgeStatement_of_canonical_live_chart_discharge inp hC2 V p hb)

/-- **A FRONTIER CELL CLOSED BY THE RECORD'S OWN VANISHING.**  If the record's
analytification has subsingleton degree-`2p` cohomology at `V`, the
canonical cell `(V, p)` is dead, hence closed — for every record, with no
identification premise.  The dead column of the frontier is free. -/
theorem m3Frontier_closed_of_dead_record (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hsub : Subsingleton
      (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    HCCellClosed V (canonicalGenuineFamilyOf inp V) p := by
  haveI hsub' : Subsingleton (RationalSingularCohomology
      (canonicalGenuineFamilyOf inp V).analytification (2 * p)) := by
    rw [canonicalGenuineFamilyOf_analytification]
    exact hsub
  exact hcCellClosed_of_cohomology_subsingleton hsub'

/-- **THE SEAM TRANSPORT.**  If the record's datum at `V` identifies with a
datum whose cell is closed (audit W2-I R6: `hA`/`hbg`/`hcl`, `hA`/`hgenuine`,
`hbg`/`hne`/`hrank` — each an M1 instance), the record's cell is closed by
transport.  The transport is free; the identification is the debt. -/
theorem hcCellClosed_of_canonical_identification (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) (h : canonicalGenuineFamilyOf inp V = H)
    (hcell : HCCellClosed V H p) :
    HCCellClosed V (canonicalGenuineFamilyOf inp V) p :=
  hcCellClosed_of_datum_eq h p hcell

/-- **THE FRONTIER UNDER A GLOBAL SEAM.**  If the record identifies with a
family whose EVERY cell is closed, the frontier is discharged.  This is the
exact decomposition of M3 at the record: a global identification (an M1
instance at every world) plus a globally closed family.  No such family is
constructed at arbitrary `V` anywhere in the corpus — the theorem names the
shape of the remaining work, it does not perform it. -/
theorem m3Frontier_of_global_identification (inp : ClassicalG0Inputs)
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (hclosed : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), HCCellClosed V (data V) p)
    (hid : ∀ V : SmoothProjectiveComplexScheme, canonicalGenuineFamilyOf inp V = data V) :
    M3ChartHodgeFrontier inp :=
  fun V p => hcCellClosed_of_datum_eq (hid V) p (hclosed V p)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart
#check GSTFinitePointCohomology.finitePointCohomology_subsingleton
#check GSTFinitePointCapacityAssembly.anyDatum_capacity_sources
#check GSTFinitePointCapacityAssembly.finitePoint_chartHodge
#check GSTFinitePointCapacityAssembly.zeroCycleClassAlong
#check GSTAssemblyIntegration.finite_world_residual_row
#check GSTWeaponPackaging.lineZero_chartHodgeStatement
#check GSTWeaponPackaging.lineZeroAlgebraicHodgeSubspace_eq_top
#check GSTFiniteLineCapacityChart.lineOne_chartHodgeStatement
#check GSTFiniteLineCapacityChart.lineOneAlgebraicHodgeSubspace_eq_top
#check GSTFiniteLineChartBasis.lineDeadFiber_subsingleton
#check GSTG0DebtPn.ambient_chartHodgeStatement_of_gates
#check GSTG0DebtPn.ambient_deadWeight_chartHodge
#check GSTG0DebtPn.ambientGenuineDatum
#check GSTAmbientSubspaceSource.canonical_ambient_subspace_chartHodge
#check GSTTwelvePointLawLanding.twelvePoint_everyHodge
#check GSTTwelvePointHodgeData.deadFiber_subsingleton
#check GSTQuadricFinalAssembly.quadric_world_hodge_closure_of_gates
#check GSTQuadricFinalAssembly.quadricRulingSwapWord_gates
#check GSTQuadricFinalAssembly.quadricKappa
#check GSTQuadricPointsGateDischarge.quadricPointsGate
#check GSTQuadricPathJoined.quadricSpacePathJoined
#check GSTQuadricMiddlePairPart2.quadricMiddlePair_gate
#check GSTQuadricRulingPointSwap.quadricRulingPointSwap
#check GSTLiveChartCollapse.liveCapacityChart_iff
#check GSTUniversalGenuineClosure.canonical_live_chart_discharge
#check GSTUniversalGenuineClosure.canonical_bigradedBettiHodge
#check chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top
#check algebraicHodgeSubspace_eq_top_of_dead_stratum
#check everyHodgeClassIsRationalAlgebraic_iff_stage2G

#check HCCellClosed
#check hcCellClosed_iff_chartHodgeStatement
#check hcCellClosed_of_chartHodgeStatement
#check hcCellClosed_of_dead
#check hcCellClosed_of_cohomology_subsingleton
#check hcCellClosed_of_datum_eq
#check hcCellClosed_of_everyHodgeClass
#check emptyChart_hcCellClosed
#check finitePoint_cohomology_subsingleton_of_identification
#check finitePoint_anyDatum_hcCellClosed_of_pos
#check finitePoint_anyDatum_hcCellClosed_zero
#check finitePoint_honest_hcCellClosed
#check canonical_finitePoint_hcCellClosed
#check finiteLine_hcCellClosed
#check finiteLine_one_hcCellClosed
#check finiteLine_zero_hcCellClosed
#check projective_hcCellClosed_of_gates
#check canonical_projective_hcCellClosed_of_rank_one
#check twelvePoint_hcCellClosed
#check twelvePoint_dead
#check quadricGateDatum
#check quadric_hcCellClosed_of_gates
#check quadric_structural_gates_discharged
#check constructible_HC_coverage
#check M3ChartHodgeFrontier
#check m3ChartHodgeFrontier_iff_canonical_bigradedBettiHodge
#check chartHodgeStatement_of_canonical_live_chart_discharge
#check hcCellClosed_of_canonical_live_chart_discharge
#check m3Frontier_closed_of_dead_record
#check hcCellClosed_of_canonical_identification
#check m3Frontier_of_global_identification
#check GSTHodgeProofSpine.HodgeDataFamily

#print axioms hcCellClosed_of_chartHodgeStatement
#print axioms hcCellClosed_of_dead
#print axioms hcCellClosed_of_cohomology_subsingleton
#print axioms hcCellClosed_of_datum_eq
#print axioms hcCellClosed_of_everyHodgeClass
#print axioms emptyChart_hcCellClosed
#print axioms finitePoint_anyDatum_hcCellClosed_of_pos
#print axioms finitePoint_anyDatum_hcCellClosed_zero
#print axioms finitePoint_honest_hcCellClosed
#print axioms canonical_finitePoint_hcCellClosed
#print axioms finiteLine_hcCellClosed
#print axioms projective_hcCellClosed_of_gates
#print axioms canonical_projective_hcCellClosed_of_rank_one
#print axioms twelvePoint_hcCellClosed
#print axioms quadric_hcCellClosed_of_gates
#print axioms quadric_structural_gates_discharged
#print axioms constructible_HC_coverage
#print axioms m3ChartHodgeFrontier_iff_canonical_bigradedBettiHodge
#print axioms chartHodgeStatement_of_canonical_live_chart_discharge
#print axioms hcCellClosed_of_canonical_live_chart_discharge
#print axioms m3Frontier_closed_of_dead_record
#print axioms hcCellClosed_of_canonical_identification
#print axioms m3Frontier_of_global_identification

end GSTConstructibleHCRegistry

end -- noncomputable section
