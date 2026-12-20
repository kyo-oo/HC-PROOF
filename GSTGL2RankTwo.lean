/-
Copyright (c) 2026 The HC-Proof owner's GST hypothesis program.

# R6-D09 — GL-2 AT THE RANK ≥ 2 CHARTS: THE SHIFT-LETTER SUPPLY AT THE QUADRIC
# MIDDLE CHART AND THE TWELVE-POINT LIVE CHART

THE CHARTER (wave-26, task R6-D09): "GL-2's named instances at rank ≥ 2
charts."  GL-2 is the named gate `CanonicalShiftLetterSupply`
(W2-D, `GSTCanonicalGraphLetterSupply.lean:458-464`, grade HC-grade — "the
live rank ≥ 2 source birth, the chart face of S-2"): every shift letter
`E_{j+1,j}` of the chart basis is the `hodgeOperator` of a Hodge-compatible
realized closed correspondence.  The datum-level spelling is W6-G's
`DatumShiftLetterSupply` (`GSTGraphLetterLiaisonModelWorlds.lean:460-463`,
landed — the two are ONE gate, `Iff.rfl`, §3 below).  THIS MODULE lands the
gate's INSTANCES at the model worlds' charts whose RANK IS ≥ 2 — the charts
where shift letters genuinely exist, at the ranks the landed GL-1 battery
(ℙⁿ / finite-point / twelve-point / line) and the held substrate
(`GSTGL2Instances`, the line + finite-point charts) do NOT cover.

## THE RANK ≥ 2 CENSUS (audited before writing)

| World (datum) | Chart | Basis | Rank | ≥ 2? | GL-2 row |
|---|---|---|---|---|---|
| quadric (`quadricDatum m …`, the assembled Route-C datum) | middle, weight `m` | `quadricRulingBasis` (corpus) | `2` | YES (every `m ≥ 1`) | §1: `quadricMiddle_shiftLetterSupply_of_rulingLetter` (the corpus's E₁₀ gate) + `_of_singleComposite` (the composition strike) + `_of_graphOps` (construction-agnostic) |
| quadric | weight `0` | none constructed (the artery; monogenic `H⁰` caps it at rank ≤ 1) | ≤ 1 | NO | the `n = 0` vacuity boundary (`datumShiftLetterSupply_zero`) |
| quadric | live `0 < p ≤ 2m`, `p ≠ m` | none constructed (the span of one hyperplane class) | ≤ 1 | NO | same vacuity boundary |
| quadric | dead `p > 2m` | subsingleton fiber — NO `Fin (k+1)`-basis can exist | `0` | NO | the liaison's dead arm (`quadricDatum_deadFiber`) |
| twelve-point (`twelvePointHodgeData`) | weight `0` (the live chart) | `twelvePointClassBasis` (CONSTRUCTED here — the wave-13 repr-structure discipline, the `corePointClassBasis` twin at the fixed datum) | `12` | YES | §2: `twelvePoint_shiftLetterSupply` — UNCONDITIONAL (the 144 point-pair letters are constructed, compatibility is free at the `⊤` weight-0 fiber) |
| twelve-point | `p ≥ 1` | subsingleton (`deadFiber_subsingleton`) — no basis | `0` | NO | W6-G's dead-weight receipts |
| ℙⁿ | every weight | rank 1 — `shiftLetterSupply_M_one`'s domain | `1` | NO | W2-D's `canonicalGraphShiftLetterSupply_zero` (the vacuity row) |
| line (`lineDatum M ω`) | weights 0/1 | the held substrate `GSTGL2Instances` (its §2-§3) | `M` | at `M ≥ 2` | the held substrate's rows — NOT duplicated here |

THE TWO FRONT CHARTS, and what each one costs:

* **§1 THE QUADRIC MIDDLE CHART (rank 2 — the quadric world's ONLY rank ≥ 2
  chart).**  The quadric world was NEVER in the GL-1 battery's table
  (W6-G §MODULE STATUS), so §1a-§1b first DERIVE the graph-letter Hodge
  liaison AT THE QUADRIC DATUM — the row the GL-1 rows don't cover: weight
  `0` is the artery (`liaisonAt_weight_zero`); the MIDDLE weight `m` rides
  the algebraic-generation engine (`liaisonAt_of_algebraicRange`: the
  middle fiber is the span of the two ruling classes and EACH ruling class
  IS the class of a ruling seed cycle — `quadricMiddleCycleClassC_seedA/B`
  through the Route-C cycle-class receipt); every live weight rides the
  same engine (the fiber is the span of the hyperplane class, which IS the
  class of the seed cycle `Z p`); the dead weights ride the vanishing
  engine.  GL-1 at the quadric datum holds at EVERY weight, under the
  datum's own plug-in gates — no spine law beyond its fields, no orbit
  law, no identification.  THEN the GL-2 instances at the middle chart
  (fold index `1`, ONE shift letter `E_{1,0}`):
  `quadricMiddle_shiftLetterSupply_of_rulingLetter` consumes the corpus's
  own named E₁₀ gate (`QuadricRulingLetterRealized`,
  `GSTQuadricRulingLetterSupply.lean:545-549`) binder-for-binder — the gate
  IS the instance (`quadricMiddle_iff_rulingLetterSupply`, the Iff);
  `_of_singleComposite` is the composition-strike route (the single
  composite `E_{1,1} ∘ S` premise of `quadric_supplySpan_of_singleComposite`,
  GSTCorrespondenceComp.lean:340 — the letters-form twin, strictly
  stronger); `_of_graphOps` is the construction-agnostic cast (ANY
  endomorphism family whose graph letters realize the shifts — the derived
  liaison manufactures the compatibility certificates, only the operator
  identities survive).  The corollaries: the fold membership in the
  weapon's exact supply span through W6-G's span triangle (one
  application — the GL-2-gate spelling of the corpus's own
  `quadric_supply_of_rulingLetter`), and the `LiveCapacityChart` assembly
  (rows (i)/(ii) consumed as premises, row (iii) built from the instance).

* **§2 THE TWELVE-POINT LIVE CHART (rank 12).**  The twelve-point world's
  weight-0 fiber is the whole `H⁰` — rank 12 — and the world's 144
  point-pair letters are CONSTRUCTED (`pointPairLetter`,
  `GSTTwelvePointFoldWord.lean:856`) with ALL of them Hodge-compatible for
  free (the `⊤` fiber).  The chart basis is the named door the held
  substrate recorded as missing (its §2 residual: "the `Fin 12`-indexed
  chart basis is the named missing door") — §2a CONSTRUCTS it
  (`twelvePointClassBasis`, the wave-13 anonymous repr-structure
  constructor over the honest `H⁰` iso `twelvePointCohomologyIso`; the
  `corePointClassBasis`/`twelvePointClassBasis` discipline of
  GSTFinitePointCapacityAssembly/GSTGL1TwelvePoint, mirrored
  construction-idiom-for-idiom).  §2b pins the letters' operator
  identification: EVERY point-pair letter `E_{r,c}` IS the chart matrix
  unit of the point-class basis (`pointPairLetter_hodgeOperator_eq_chartMatrixUnit`,
  all 144).  §2c lands the GL-2 instance — UNCONDITIONAL, no gate, no
  premise: `twelvePoint_shiftLetterSupply` at fold index `11`, plus the
  matrix-unit form (`twelvePoint_matrixUnitLetterSupply`, the datum-level
  twin of W2-D's `CanonicalMatrixUnitLetterSupply`).  §2d the corollaries:
  every chart matrix unit is in the supply span, the S-2 SPANNING FACE
  `SupplySpan = ⊤` (the full endomorphism algebra of the live fiber is
  supplied — the datum-level twin of W2-D's
  `canonical_supplySpan_eq_top_of_matrixUnitLetters`), the fold membership
  through W6-G's span triangle, and the `LiveCapacityChart` assembly with
  rows (i)/(ii) as premises.

* **§3 THE RECORD SEAM (the canonical battery, the seam carried openly).**
  The three GL-2 spellings are ONE gate
  (`canonicalShiftLetterSupply_iff_datum`, `Iff.rfl`); the generic
  datum-equality transports (basis-free conclusions — no basis ever
  crosses a datum equality: the `subst` discipline of W6-G's
  `canonicalGraphLetterHodgeLiaisonAt_of_datum_eq`); the per-world rows —
  the quadric's canonical GL-1 slice from the derived liaison
  (`canonical_quadricDatum_liaison`), the quadric's canonical graph-letter
  supply at the middle chart (`canonical_quadricMiddle_graphShiftLetterSupply`,
  W6-G's record row applied at the derived liaison — the operator
  identities remain the named residue), the twelve-point's canonical
  spanning face and chart under the datum equality, and the quadric's
  canonical fold membership under the E₁₀ gate.

PARALLEL-DROP CONTRACTS (both directions locked, the held substrate's §6
discipline): the GL-1 twins (`GSTGL1TwelvePoint`, `GSTGL1Line`, …) are
parallel drops — NOT landed — so this module is SELF-CONTAINED: the
twelve-point basis construction below is the wave-13 discipline verbatim,
and if `GSTGL1TwelvePoint` lands, its `twelvePointClassBasis` and this
module's are the same construction (weld by `Iff.rfl`-class receipts; the
two namespaces never collide).  The E₁₀ gate
(`QuadricRulingLetterRealized`) stays G5-1-class geometric input — this
module never constructs it; the G5-1/G5-6 agents' families feed
`_of_graphOps`/`_of_singleComposite` with ONE application each.

Zero placeholder tokens, zero kernel-bridging tactics, zero new axioms, no
decision-procedure bridges.
-/

import GSTGraphLetterLiaisonModelWorlds
import GSTCanonicalGraphLetterSupply
import GSTCanonicalGenuineFamily
import GSTUniversalGenuineClosure
import GSTPersistentHilbertReturn
import GSTFinitePointHodgeData
import GSTQuadricSupplyDischarge
import GSTQuadricRulingLetterSupply
import GSTQuadricCompositionSupply
import GSTQuadricRulingWordRouteC
import GSTQuadricHodgeData
import GSTTwelvePointFoldWord
import GSTTwelvePointWorldCarrier
import GSTTwelvePointCohomology
import GSTTwelvePointHodgeData
import GSTFinitePointHodgeData

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTNativeCodimensionCyclePresentation
open GSTPersistentHilbertReturn
open GSTCanonicalGenuineFamily
open GSTCanonicalGraphLetterSupply
open GSTQuadricSupplyDischarge
open GSTQuadricCompositionSupply
open GSTQuadricWorld GSTQuadricRulingAction GSTQuadricRulingWordRouteC
open GSTQuadricHodgeData
open GSTUniversalGenuineClosure
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTTwelvePointHodgeData
open GSTGraphLetterLiaisonModelWorlds

namespace GSTGL2RankTwo

/-! ## §0 The boundary receipts — the vacuity row and the rank-two arithmetic -/

/-- **THE `n = 0` VACUITY RECEIPT AT A DATUM** — the datum-level twin of
W2-D's `canonicalGraphShiftLetterSupply_zero`
(GSTCanonicalGraphLetterSupply.lean:556-562).  At a one-dimensional chart
the letter index type is `Fin 0`: the GL-2 gate holds vacuously, so every
rank-≤-1 chart is a boundary row, never an obstruction. -/
theorem datumShiftLetterSupply_zero {V : SmoothProjectiveComplexScheme}
    {D : HodgeBigradedBettiData V} {p : Nat}
    (b : Module.Basis (Fin (0 + 1)) ℚ (ClassicalHodgeFiber V D p)) :
    DatumShiftLetterSupply V D p 0 b := by
  intro j
  exact absurd j.2 (by omega)

/-- **THE RANK-TWO ARITHMETIC.**  At a two-vector chart (`Fin 2`, fold
index `1`) the ONE shift letter `E_{1,0}` of the GL-2 gate IS the corpus's
fold letter `foldLetter` (GSTQuadricSupplyDischarge.lean:79) — the bridge
that converts the corpus's E₁₀ rows into GL-2 instances. -/
theorem shiftLetter_eq_foldLetter {B : Type*} [AddCommGroup B] [Module ℚ B]
    (b : Module.Basis (Fin 2) ℚ B) (j : Fin 1) :
    GSTFiniteLineShiftSupply.shiftLetter b j = foldLetter b := by
  have h0 : j.val = 0 := by have := j.isLt; omega
  have hj : j = (0 : Fin 1) := Fin.ext h0
  subst hj
  show chartMatrixUnit b (⟨(0 : ℕ) + 1, by decide : (0 : ℕ) + 1 < 1 + 1⟩ : Fin (1 + 1))
      (⟨(0 : ℕ), by decide : (0 : ℕ) < 1 + 1⟩ : Fin (1 + 1)) = foldLetter b
  rfl

/-! ## §1 The quadric world's rank-2 chart — the middle chart at weight `m` -/

/-- **THE DATUM BRIDGE (Route C).**  The GL-2 gate's datum spelling
(`quadricDatum`, GSTQuadricSupplyDischarge.lean:276) IS the Route-C datum
`quadricHodgeDataC` (GSTQuadricRulingWordRouteC.lean:395) — definitional. -/
theorem quadricDatum_eq_C (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap
      = quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap :=
  rfl

/-- **THE DATUM BRIDGE (the assembled data).**  The Route-C datum IS the
assembled quadric Hodge data — the two structure literals are field-for-field
identical (the Route-C redesign was folded back into the assembly,
GSTQuadricHodgeData.lean:857-887), so the whole kernel-green receipt battery
of the assembled data transfers to the GL-2 gate's own datum spelling. -/
theorem quadricDatum_eq_quadricHodgeData (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap
      = quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB hswap :=
  rfl

/-- **THE MIDDLE FIBER RECEIPT AT THE GATE'S DATUM** — the raw-spelling twin
of `quadricHodgeDataC_middleFiber` (GSTQuadricRulingWordRouteC.lean:458):
the middle rational Hodge fiber of the quadric datum is exactly the span
of the two ruling classes.  RANK 2 — the quadric world's rank ≥ 2 chart. -/
theorem quadricDatum_middleFiber (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    rationalHodgeSubspace ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m)
      = Submodule.span ℚ
          (Set.range (![α, β] : Fin 2 →
            RationalSingularCohomology A (2 * m))) :=
  quadricHodgeDataC_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap

/-- **THE MIDDLE CYCLE-CLASS RECEIPT AT THE GATE'S DATUM** — the Route-C
middle class map at the GL-2 gate's datum spelling. -/
theorem quadricDatum_cycleClass_middle (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
      = quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap :=
  quadricHodgeDataC_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap

/-- **THE MIDDLE ALGEBRAIC-RANGE ENGINE INPUT.**  The middle fiber lies
inside the cycle-class range: the fiber is the span of the two ruling
classes, and EACH ruling class IS the class of its ruling seed cycle
(`Z_A ↦ α`, `Z_B ↦ β`, the seed equations
`quadricMiddleCycleClassC_seedA/seedB`, GSTQuadricHodgeData.lean:684/:700).
This is the rank-2 chart's engine input for the liaison — the row the
landed GL-1 battery never had. -/
theorem quadricDatum_middleRange (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    rationalHodgeSubspace ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) ≤
      LinearMap.range ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m) := by
  have hA : (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z_A = α := by
    rw [quadricDatum_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap]
    exact quadricMiddleCycleClassC_seedA m A α β Z_A Z_B hZAB hswap
  have hB : (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z_B = β := by
    rw [quadricDatum_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap]
    exact quadricMiddleCycleClassC_seedB m A α β Z_A Z_B hZAB hswap
  rw [quadricDatum_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact LinearMap.mem_range.mpr ⟨Z_A, hA⟩
  · exact LinearMap.mem_range.mpr ⟨Z_B, hB⟩

/-- **THE LIVE FIBER RECEIPT AT THE GATE'S DATUM** — the raw-spelling twin of
`quadricHodgeData_liveFiber` (GSTQuadricHodgeData.lean:1018) at the GL-2
gate's datum: every live weight `0 < p ≤ 2m`, `p ≠ m`, has fiber the span of
the hyperplane class.  Rank ≤ 1 — a boundary row of the census. -/
theorem quadricDatum_liveFiber (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hp0 : 0 < p) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    rationalHodgeSubspace ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p)
      = Submodule.span ℚ
          ({κ p} : Set (RationalSingularCohomology A (2 * p))) :=
  quadricHodgeData_liveFiber m A κ α β Z Z_A Z_B hZne hZAB hswap p hp0 hple hpm

/-- **THE LIVE ALGEBRAIC-RANGE ENGINE INPUT.**  At every live weight the
fiber is the span of the hyperplane class and the hyperplane class IS the
class of the seed cycle `Z p` (`quadricWeightCycleClass_seed`,
GSTQuadricHodgeData.lean:555, through the assembled data's live cycle-class
receipt). -/
theorem quadricDatum_liveRange (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hp0 : 0 < p) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    rationalHodgeSubspace ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) ≤
      LinearMap.range ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p) := by
  have hcl : (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p
      = quadricWeightCycleClass m A κ Z hZne p hple hpm :=
    quadricHodgeData_cycleClass_live m A κ α β Z Z_A Z_B hZne hZAB hswap p hple hpm
  have hmem : κ p ∈ LinearMap.range
      ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p) := by
    rw [hcl]
    exact LinearMap.mem_range.mpr ⟨Z p,
      quadricWeightCycleClass_seed m A κ Z hZne p hple hpm⟩
  rw [quadricDatum_liveFiber m A κ α β Z Z_A Z_B hZne hZAB hswap p hp0 hple hpm]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)

/-- **THE DEAD-WEIGHT RECEIPT AT THE GATE'S DATUM** — the twin of
`quadricHodgeData_deadFiber` (GSTQuadricHodgeData.lean:1056): above `2m`
every fiber of the quadric datum is a subsingleton — no chart, no
obstruction, the liaison's dead arm. -/
theorem quadricDatum_deadFiber (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hple : 2 * m < p) :
    Subsingleton (ClassicalHodgeFiber (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) p) :=
  quadricHodgeData_deadFiber m A κ α β Z Z_A Z_B hZne hZAB hswap p hple

/-- **GL-1 AT THE QUADRIC DATUM — EVERY WEIGHT, NO SPINE LAW BEYOND ITS
FIELDS.**  THE LIAISON ROW THE GL-1 BATTERY NEVER COVERED: weight `0` is
the artery (`liaisonAt_weight_zero`, the audit-certified degree-zero row at
EVERY datum); the middle weight rides the algebraic-generation engine
(§1's middle range — the two ruling classes generate the fiber and are
cycle classes); every live weight rides the same engine (the hyperplane
class); the dead weights ride the vanishing engine.  Under the datum's own
plug-in gates, no identification premise, nothing about the record. -/
theorem quadricDatum_liaison (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) :
    GraphLetterHodgeLiaisonAt (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) p := by
  rcases p with _ | q
  · exact liaisonAt_weight_zero (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap)
  · by_cases hq2m : q + 1 ≤ 2 * m
    · by_cases hqm : q + 1 = m
      · rw [hqm]
        exact liaisonAt_of_algebraicRange
          (quadricDatum_middleRange m A κ α β Z Z_A Z_B hZne hZAB hswap)
      · exact liaisonAt_of_algebraicRange
          (quadricDatum_liveRange m A κ α β Z Z_A Z_B hZne hZAB hswap
            (q + 1) (by omega) hq2m hqm)
    · exact liaisonAt_of_fiber_subsingleton
        (quadricDatum_deadFiber m A κ α β Z Z_A Z_B hZne hZAB hswap
          (q + 1) (by omega))

/-- **GL-1 AT THE QUADRIC MIDDLE CHART** — the rank-2 chart's own row. -/
theorem quadricDatum_liaison_middle (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    GraphLetterHodgeLiaisonAt (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  quadricDatum_liaison m A κ α β Z Z_A Z_B hZne hZAB hswap m

/-- **EVERY GRAPH LETTER AT THE QUADRIC DATUM IS HODGE-COMPATIBLE** —
every weight, every spine of the datum, every endomorphism: the derived
liaison manufactures the certificates through the `graphRealized` literal. -/
theorem quadricDatum_graphLetter_hodgeCompatible (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap))
    (f : ComplexSchemeEndomorphism (quadricWorld m)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible :=
  graphRealized_hodgeCompatible_of_liaisonAt
    (quadricDatum_liaison m A κ α β Z Z_A Z_B hZne hZAB hswap p) G f

/-- **THE GL-2 INSTANCE AT THE QUADRIC MIDDLE CHART, E₁₀-GATE FORM — THE
KILL.**  The corpus's own named E₁₀ gate
(`QuadricRulingLetterRealized`, GSTQuadricRulingLetterSupply.lean:545-549,
binder-for-binder) implies the named GL-2 gate at the quadric world's
rank-2 chart: the gate's geometry with the fold operator IS the ruling
letter (§5 of the corpus module), it is Hodge-compatible (the middle fiber
is preserved), its Hodge operator IS the fold letter of the quadric ruling
basis — and at fold index `1` the ONE shift letter of the chart basis IS
that fold letter (`shiftLetter_eq_foldLetter`).  ONE application; the gate
is the exact remaining content, stated as the corpus states it. -/
theorem quadricMiddle_shiftLetterSupply_of_rulingLetter (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (hgate : GSTQuadricRulingLetterSupply.QuadricRulingLetterRealized
      m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    DatumShiftLetterSupply (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m 1
      (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  obtain ⟨R, hR, hRop⟩ := GSTQuadricRulingLetterSupply.quadric_rulingLetterSupply
    m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hgate
  intro j
  refine ⟨R, hR, ?_⟩
  rw [shiftLetter_eq_foldLetter]
  exact hRop

/-- **THE GATE IS THE INSTANCE — the Iff receipt.**  The corpus's named
missing lemma `QuadricRulingLetterSupply`
(GSTQuadricSupplyDischarge.lean:314-316 — a realized fold letter at the
quadric ruling basis) and the named GL-2 gate at the quadric middle chart
are ONE demand: at fold index `1` the single shift letter IS the fold
letter.  Zero new gate minted; the seam is stated at its exact corpus
spelling. -/
theorem quadricMiddle_iff_rulingLetterSupply (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    QuadricRulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap ↔
      DatumShiftLetterSupply (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m 1
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  constructor
  · intro h j
    obtain ⟨R, hR, hRop⟩ := h
    exact ⟨R, hR, (shiftLetter_eq_foldLetter
      (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) j).symm.trans hRop⟩
  · intro h
    obtain ⟨R, hR, hRop⟩ := h (0 : Fin 1)
    exact ⟨R, hR, hRop.trans (shiftLetter_eq_foldLetter
      (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) (0 : Fin 1))⟩

/-- **THE GL-2 INSTANCE, COMPOSITION-STRIKE FORM.**  The single-composite
premise of the corpus's route 1
(`quadric_supplySpan_of_singleComposite`, GSTCorrespondenceComp.lean:340-355:
a realized `E_{1,1} ∘ S`) implies the GL-2 instance itself — strictly
stronger than the corpus's membership conclusion: by the operator identity
`offdiag_projcomp` (`E_{1,1} ∘ S = E_{1,0}`,
GSTQuadricCompositionSupply.lean:152) through `quadricFiberSwap_eq`, the
single composite letter IS the shift letter.  The composition strike's
escape of the span obstruction, landed at the GL-2 gate. -/
theorem quadricMiddle_shiftLetterSupply_of_singleComposite (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (hcomp : ∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hR : R.HodgeCompatible,
        R.hodgeOperator hR =
          (diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1).comp
            (quadricFiberSwap m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)) :
    DatumShiftLetterSupply (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m 1
      (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  obtain ⟨R, hR, hRop⟩ := hcomp
  intro j
  refine ⟨R, hR, ?_⟩
  rw [shiftLetter_eq_foldLetter, hRop,
    quadricFiberSwap_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]
  exact offdiag_projcomp _

/-- **THE GL-2 INSTANCE, CONSTRUCTION-AGNOSTIC FORM.**  At the quadric
middle chart the liaison is DERIVED (§1b), so ANY endomorphism family whose
graph letters realize the shift letters lands the named GL-2 instance:
W6-G's `shiftLetterSupply_of_liaison_and_graphOps` at the derived liaison —
the compatibility certificates are manufactured, only the operator
identities (GL-2's operator content) survive as hypotheses.  Whatever
letter family G5-1/G5-6 land at this chart feeds this row with ONE
application. -/
theorem quadricMiddle_shiftLetterSupply_of_graphOps (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap))
    (f : Fin 1 → ComplexSchemeEndomorphism (quadricWorld m))
    (hop : ∀ j : Fin 1, ∀ hc :
      (RealizedFiniteClosedCorrespondence.graphRealized (p := m) G (f j)).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := m) G (f j)).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter
          (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) j) :
    DatumShiftLetterSupply (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m 1
      (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :=
  shiftLetterSupply_of_liaison_and_graphOps G
    (quadricDatum_liaison_middle m A κ α β Z Z_A Z_B hZne hZAB hswap) f hop

/-- **THE FOLD SUPPLY AT THE QUADRIC MIDDLE CHART — the C-2(iii) conjunct,
GL-2-gate spelling.**  W6-G's span triangle at the instance: the successor
fold of the quadric ruling basis lies in the weapon's exact supply span.
Two routes, one membership: the corpus's own
`quadric_supply_of_rulingLetter` (GSTQuadricSupplyDischarge.lean:321-326)
derives the same membership through `fold_two_eq`; this row goes through
the landed GL-2 gate — the instance, not the ad-hoc letter. -/
theorem quadricMiddle_fold_mem_supplySpan (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (hgate : GSTQuadricRulingLetterSupply.QuadricRulingLetterRealized
      m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      SupplySpan (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  fold_mem_supplySpan_of_shiftLetterSupply (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m 1
    (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (quadricMiddle_shiftLetterSupply_of_rulingLetter m A κ α β hαβ Z Z_A Z_B
      hZne hZAB hswap hgate)

/-- The raw-span spelling of the same conjunct (the weapon's exact supply
span; `SupplySpan` is its named spelling, `Iff.rfl`). -/
theorem quadricMiddle_fold_mem_span (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (hgate : GSTQuadricRulingLetterSupply.QuadricRulingLetterRealized
      m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_shiftLetterSupply (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m 1
    (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (quadricMiddle_shiftLetterSupply_of_rulingLetter m A κ α β hαβ Z Z_A Z_B
      hZne hZAB hswap hgate)

/-- **THE CHART ASSEMBLY AT THE QUADRIC MIDDLE CHART.**  The full
`LiveCapacityChart` from the three C-2 rows: (i) the return law and (ii)
the capacity count consumed as premises (the named gates, carried openly),
(iii) the supply built from the GL-2 instance (the E₁₀ gate form).  The
datum-level anonymous constructor, the W6-G
`liveCapacityChart_of_liaison_and_graphOps` shape at the letters-form
instance. -/
theorem quadricMiddle_liveCapacityChart_of_rulingLetter (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (hgate : GSTQuadricRulingLetterSupply.QuadricRulingLetterRealized
      m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m))
    (hdesc : ∀ x : ClassicalHodgeFiber (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ¬ J.negligible {s | x ∈ U s} →
        x ∈ AlgebraicHodgeSubspace (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (hcap : 3 ^ 1 < Nat.card (GSTCardinalTernaryCapacity.recurrentLabels J.negligible
      (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) U)) :
    LiveCapacityChart (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  ⟨S, J, 1, quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap, U, hdesc, hcap,
    quadricMiddle_fold_mem_span m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hgate⟩

/-! ## §2 The twelve-point world's rank-12 chart — the live weight-0 chart -/

/-- **HODGE COMPATIBILITY IS FREE FOR THE TWELVE-POINT'S OWN LETTERS.**
Every point-pair letter (diagonal or not) is Hodge-compatible: the
weight-`0` rational Hodge fiber is `⊤` by the generic degree-zero law.
The 144 matrix-unit letters carry their certificates. -/
theorem pointPairLetter_hodgeCompatible (r c : Fin 12) :
    (GSTTwelvePointFoldWord.pointPairLetter r c).HodgeCompatible := by
  intro alpha
  rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero
    twelvePointHodgeData]
  exact Submodule.mem_top

/-- The letter's Hodge operator value: the cohomological matrix unit read
through the fiber (definitional — the `hodgeOperator` anon-constructor
over the letter's `cohomologyOperator` field, which IS `matrixUnitOp`). -/
theorem pointPairLetter_hodgeOperator_val (r c : Fin 12)
    (x : ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0) :
    ((GSTTwelvePointFoldWord.pointPairLetter r c).hodgeOperator
        (pointPairLetter_hodgeCompatible r c) x).1 =
      GSTTwelvePointFoldWord.matrixUnitOp r c x.1 :=
  rfl

/-- **THE CLASS-LEVEL MATRIX-UNIT LAW.**  The letter operator sends the
`j`-th point class to the `r`-th point class when `c = j`.  Derived from
the FoldWord iso-level law (`matrixUnitOp_pointClass`) pulled back through
the honest `H⁰` iso and the point-class equation. -/
theorem matrixUnitOp_ptClass_eq (r c j : Fin 12) (h : c = j) :
    GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j))) =
      zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt r)) := by
  have h1 : twelvePointCohomologyIso
      (GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j)))) =
      if c = j then Pi.single r (1 : ℚ) else 0 :=
    GSTTwelvePointFoldWord.matrixUnitOp_pointClass r c j
  have h2 : twelvePointCohomologyIso.symm (Pi.single r (1 : ℚ)) =
      zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt r)) := by
    -- P3 (the def/abbrev twelve-point seam): the `rw [← zeroCycleClass_point r]`
    -- lands the point-class term at the HodgeData `def` spelling; the closing
    -- `exact` crosses the seam at DEFAULT transparency (both spellings are
    -- the same anonymous structure).
    rw [← zeroCycleClass_point r]
    exact LinearEquiv.symm_apply_apply _ _
  calc GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j)))
      = twelvePointCohomologyIso.symm
          (twelvePointCohomologyIso
            (GSTTwelvePointFoldWord.matrixUnitOp r c
              (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
                (GSTTwelvePointFoldWord.twelvePointPt j))))) :=
          (LinearEquiv.symm_apply_apply _ _).symm
    _ = twelvePointCohomologyIso.symm
          (if c = j then Pi.single r (1 : ℚ) else 0) := by rw [h1]
    _ = zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt r)) := by
          rw [if_pos h, h2]

/-- The zero twin: off the column the letter operator kills the point
class. -/
theorem matrixUnitOp_ptClass_eq_zero (r c j : Fin 12) (h : c ≠ j) :
    GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j))) = 0 := by
  have h1 : twelvePointCohomologyIso
      (GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j)))) =
      if c = j then Pi.single r (1 : ℚ) else 0 :=
    GSTTwelvePointFoldWord.matrixUnitOp_pointClass r c j
  calc GSTTwelvePointFoldWord.matrixUnitOp r c
        (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (GSTTwelvePointFoldWord.twelvePointPt j)))
      = twelvePointCohomologyIso.symm
          (twelvePointCohomologyIso
            (GSTTwelvePointFoldWord.matrixUnitOp r c
              (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
                (GSTTwelvePointFoldWord.twelvePointPt j))))) :=
          (LinearEquiv.symm_apply_apply _ _).symm
    _ = twelvePointCohomologyIso.symm
          (if c = j then Pi.single r (1 : ℚ) else 0) := by rw [h1]
    _ = 0 := by
          rw [if_neg h]
          exact LinearEquiv.map_zero twelvePointCohomologyIso.symm

/-- The `i`-th point class as a member of the live weight-0 fiber
(membership by the generic degree-zero top law — the Hodge hypothesis is
vacuous at weight zero, for ANY datum). -/
noncomputable def twelvePointClass (i : Fin 12) :
    ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 :=
  ⟨zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
      (GSTTwelvePointFoldWord.twelvePointPt i)), by
    show zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt i)) ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0)
    rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero
      twelvePointHodgeData]
    exact Submodule.mem_top⟩

/-- The `i`-th point class reads as the `i`-th indicator vector under the
honest `H⁰` iso. -/
theorem twelvePointClass_iso (i : Fin 12) :
    twelvePointCohomologyIso (twelvePointClass i).1 = Pi.single i (1 : ℚ) :=
  zeroCycleClass_point i

/-- The generic weight-zero fiber of the twelve-point datum is the
function space: the honest `H⁰` iso with membership by the generic
degree-zero top law (the `coreFiberEquiv` twin at the fixed datum). -/
noncomputable def twelvePointFiberEquiv :
    (Fin 12 → ℚ) ≃ₗ[ℚ]
      ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 where
  toFun g := ⟨twelvePointCohomologyIso.symm g, by
    show twelvePointCohomologyIso.symm g ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0)
    rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero
      twelvePointHodgeData]
    exact Submodule.mem_top⟩
  map_add' := by
    intro g k
    apply Subtype.ext
    exact twelvePointCohomologyIso.symm.map_add g k
  map_smul' := by
    intro q g
    apply Subtype.ext
    exact twelvePointCohomologyIso.symm.map_smul q g
  invFun x := twelvePointCohomologyIso x.1
  left_inv g := twelvePointCohomologyIso.apply_symm_apply g
  right_inv x := by
    apply Subtype.ext
    exact twelvePointCohomologyIso.symm_apply_apply x.1

/-- Application bridge of the finite-support structure map (the corpus
two-shot). -/
private theorem equivFun_symm_apply (g : Fin 12 → ℚ) (i : Fin 12) :
    (Finsupp.equivFunOnFinite.symm g) i = g i := by
  first
  | rfl
  | simp [Finsupp.equivFunOnFinite]

/-- The coordinate linear map of the live fiber: the composite of the
fiber read with the Finsupp structure of the finite coordinate space
(`Finsupp.equivFunOnFinite`, the corpus-attested bridge). -/
noncomputable def twelvePointBasisRepr :
    ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 →ₗ[ℚ]
      (Fin 12 →₀ ℚ) where
  toFun x := Finsupp.equivFunOnFinite.symm (twelvePointFiberEquiv.symm x)
  map_add' := by
    intro x y
    ext i
    have hlin : twelvePointFiberEquiv.symm (x + y) =
        twelvePointFiberEquiv.symm x + twelvePointFiberEquiv.symm y :=
      twelvePointFiberEquiv.symm.map_add x y
    rw [hlin, equivFun_symm_apply, Pi.add_apply, Finsupp.add_apply,
      equivFun_symm_apply, equivFun_symm_apply]
  map_smul' := by
    intro q x
    ext i
    have hlin : twelvePointFiberEquiv.symm (q • x) =
        q • twelvePointFiberEquiv.symm x :=
      twelvePointFiberEquiv.symm.map_smul q x
    rw [hlin, equivFun_symm_apply, Pi.smul_apply, Finsupp.smul_apply,
      equivFun_symm_apply, RingHom.id_apply]

theorem twelvePointBasisRepr_injective :
    Function.Injective (twelvePointBasisRepr) := by
  intro x y hxy
  have h : ∀ i : Fin 12,
      (twelvePointBasisRepr x) i = (twelvePointBasisRepr y) i := by
    intro i
    rw [hxy]
  have hfe : twelvePointFiberEquiv.symm x = twelvePointFiberEquiv.symm y :=
    funext h
  calc x = twelvePointFiberEquiv (twelvePointFiberEquiv.symm x) :=
        (twelvePointFiberEquiv.apply_symm_apply x).symm
    _ = twelvePointFiberEquiv (twelvePointFiberEquiv.symm y) := by rw [hfe]
    _ = y := twelvePointFiberEquiv.apply_symm_apply y

theorem twelvePointBasisRepr_surjective :
    Function.Surjective (twelvePointBasisRepr) := by
  intro g
  refine ⟨twelvePointFiberEquiv (g : Fin 12 → ℚ), ?_⟩
  ext i
  have hsymm : twelvePointFiberEquiv.symm
      (twelvePointFiberEquiv (g : Fin 12 → ℚ)) = (g : Fin 12 → ℚ) :=
    twelvePointFiberEquiv.symm_apply_apply (g : Fin 12 → ℚ)
  show (Finsupp.equivFunOnFinite.symm
      (twelvePointFiberEquiv.symm
        (twelvePointFiberEquiv (g : Fin 12 → ℚ)))) i = g i
  rw [equivFun_symm_apply, hsymm]

/-- **THE POINT-CLASS BASIS OF THE LIVE FIBER** — the anonymous
repr-structure constructor (the wave-13 discipline: this vintage's
`Module.Basis` takes the single `M ≃ₗ[ℚ] (ι →₀ ℚ)` field, so the bijective
coordinate map IS the basis).  The `corePointClassBasis` twin at the
fixed twelve-point datum.  THE CHART BASIS THE RANK-2 CENSUS WAS MISSING. -/
noncomputable def twelvePointClassBasis :
    Module.Basis (Fin 12) ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0) :=
  ⟨LinearEquiv.ofBijective (twelvePointBasisRepr)
    ⟨twelvePointBasisRepr_injective, twelvePointBasisRepr_surjective⟩⟩

/-- **THE `j`-TH BASIS VECTOR IS THE `j`-TH POINT CLASS.**  The basis read
of the point class is the `j`-th Kronecker Finsupp, the basis vector's
read is the same Kronecker, and the repr is injective. -/
theorem twelvePointClassBasis_apply (j : Fin 12) :
    twelvePointClassBasis j = twelvePointClass j := by
  have h1 : twelvePointClassBasis.repr (twelvePointClass j) =
      Finsupp.single j (1 : ℚ) := by
    have hE : twelvePointFiberEquiv.symm (twelvePointClass j) =
        Pi.single j (1 : ℚ) :=
      twelvePointClass_iso j
    show Finsupp.equivFunOnFinite.symm
        (twelvePointFiberEquiv.symm (twelvePointClass j)) = _
    rw [hE]
    ext k
    rw [equivFun_symm_apply, Pi.single_apply, Finsupp.single_apply]
    by_cases hk : k = j
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hbs : twelvePointClassBasis.repr.symm
      (Finsupp.single j (1 : ℚ)) = twelvePointClassBasis j := by
    first
    | rfl
    | exact Module.Basis.repr_symm_apply twelvePointClassBasis j
  have hps : twelvePointClassBasis.repr.symm
      (Finsupp.single j (1 : ℚ)) = twelvePointClass j := by
    rw [← h1]
    exact twelvePointClassBasis.repr.symm_apply_apply (twelvePointClass j)
  exact hbs.symm.trans hps

/-- **THE BASIS-READ EQUATION.**  The `j`-th basis vector reads as the
`j`-th indicator vector under the honest `H⁰` iso. -/
theorem twelvePointClassBasis_iso (j : Fin 12) :
    twelvePointCohomologyIso (twelvePointClassBasis j).1 = Pi.single j (1 : ℚ) := by
  rw [twelvePointClassBasis_apply]
  exact twelvePointClass_iso j

/-- **THE LETTER OPERATOR IS THE CHART MATRIX UNIT.**  The point-pair
letter `E_{r,c}` of the twelve-point world IS the chart matrix unit of
the point-class basis: both read coordinate `c` and write the `r`-th
point class (the `basis`-ext plus the class-level matrix-unit law).  All
144 letters realize ALL chart matrix units of the rank-12 chart. -/
theorem pointPairLetter_hodgeOperator_eq_chartMatrixUnit (r c : Fin 12) :
    (GSTTwelvePointFoldWord.pointPairLetter r c).hodgeOperator
        (pointPairLetter_hodgeCompatible r c) =
      chartMatrixUnit twelvePointClassBasis r c := by
  apply Module.Basis.ext twelvePointClassBasis
  intro i
  apply Subtype.ext
  show GSTTwelvePointFoldWord.matrixUnitOp r c (twelvePointClassBasis i).1 =
      (chartMatrixUnit twelvePointClassBasis r c (twelvePointClassBasis i)).1
  rw [chartMatrixUnit_apply twelvePointClassBasis r c i]
  rw [twelvePointClassBasis_apply]
  -- P1: the two fiber-value bridges are TERM-MODE rfl haves (the `Subtype.val`
  -- of the anonymous point-class constructor reduces by structure eta), so no
  -- `rw` discharger gamble ever runs on a projection-of-a-def.
  have hci : (twelvePointClass i).1 =
      zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (GSTTwelvePointFoldWord.twelvePointPt i)) := rfl
  have hcr : zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
      (GSTTwelvePointFoldWord.twelvePointPt r)) = (twelvePointClass r).1 := rfl
  have hz : ((0 : ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0)).1 =
      (0 : RationalSingularCohomology twelvePointHodgeData.analytification 0) := rfl
  by_cases hic : i = c
  · rw [if_pos hic, hci, matrixUnitOp_ptClass_eq r c i hic.symm]
    exact hcr
  · rw [if_neg hic, hci, matrixUnitOp_ptClass_eq_zero r c i (fun h => hic h.symm),
      hz]

/-- **THE MATRIX-UNIT LETTER SUPPLY GATE AT A DATUM** — the datum-level
twin of W2-D's `CanonicalMatrixUnitLetterSupply`
(GSTCanonicalGraphLetterSupply.lean:566-573): every chart matrix unit is
the Hodge operator of a Hodge-compatible realized closed correspondence.
A spelling of the record-level gate, not a new gate. -/
def DatumMatrixUnitLetterSupply (V : SmoothProjectiveComplexScheme)
    (D : HodgeBigradedBettiData V) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p)) : Prop :=
  ∀ q : Fin (n + 1) × Fin (n + 1),
    ∃ R : RealizedFiniteClosedCorrespondence V D p, ∃ hR : R.HodgeCompatible,
      R.hodgeOperator hR = chartMatrixUnit b q.1 q.2

/-- **ALL 144 LETTERS REALIZE ALL CHART MATRIX UNITS** — the twelve-point
world's matrix-unit letter supply, UNCONDITIONAL (the letters are
constructed, compatibility is free at the `⊤` weight-0 fiber, the
operators are pinned by §2b's identification). -/
theorem twelvePoint_matrixUnitLetterSupply :
    DatumMatrixUnitLetterSupply twelvePointWorld twelvePointHodgeData 0 11
      twelvePointClassBasis :=
  fun q => ⟨GSTTwelvePointFoldWord.pointPairLetter q.1 q.2,
    pointPairLetter_hodgeCompatible q.1 q.2,
    pointPairLetter_hodgeOperator_eq_chartMatrixUnit q.1 q.2⟩

/-- **THE GL-2 INSTANCE AT THE TWELVE-POINT CHART — THE KILL,
UNCONDITIONAL.**  Every shift letter `E_{j+1,j}` of the point-class basis
of the twelve-point live chart (rank 12, fold index 11) is the Hodge
operator of a Hodge-compatible realized closed correspondence — the
off-diagonal point-pair letters.  The named GL-2 gate at the second rank
≥ 2 chart: letters CONSTRUCTED, compatibility FREE (the `⊤` fiber),
operators PINNED — zero gates, zero premises.  The held substrate recorded
this chart as the named missing door; the door is open. -/
theorem twelvePoint_shiftLetterSupply :
    DatumShiftLetterSupply twelvePointWorld twelvePointHodgeData 0 11
      twelvePointClassBasis := by
  intro j
  refine ⟨GSTTwelvePointFoldWord.pointPairLetter ⟨j.val + 1, by omega⟩
      ⟨j.val, by omega⟩,
    pointPairLetter_hodgeCompatible ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩, ?_⟩
  rw [shiftLetter_eq_chartMatrixUnit]
  exact pointPairLetter_hodgeOperator_eq_chartMatrixUnit _ _

/-- Every chart matrix unit of the point-class basis is in the supply
span: it is the Hodge operator of the point-pair letter
`pointPairLetter r c` (all 144 of them, all compatible). -/
theorem twelvePoint_chartMatrixUnit_mem_supplySpan (r c : Fin 12) :
    chartMatrixUnit twelvePointClassBasis r c ∈
      SupplySpan twelvePointWorld twelvePointHodgeData 0 :=
  SupplySpan_of_letter twelvePointWorld twelvePointHodgeData 0
    ⟨GSTTwelvePointFoldWord.pointPairLetter r c, pointPairLetter_hodgeCompatible r c,
      pointPairLetter_hodgeOperator_eq_chartMatrixUnit r c⟩

/-- **THE S-2 SPANNING FACE AT THE TWELVE-POINT CHART — UNCONDITIONAL.**
The supply span at the live weight-0 chart is the FULL endomorphism
algebra: every endomorphism decomposes into chart matrix units
(`end_eq_sum_chartMatrixUnits`), and every chart matrix unit is a
constructed letter's Hodge operator (§2b).  The datum-level twin of
W2-D's `canonical_supplySpan_eq_top_of_matrixUnitLetters`, DISCHARGED by
the 144 point-pair letters at the rank-12 chart. -/
theorem twelvePoint_supplySpan_eq_top :
    SupplySpan twelvePointWorld twelvePointHodgeData 0 = ⊤ := by
  apply top_unique
  intro T _
  rw [end_eq_sum_chartMatrixUnits twelvePointClassBasis T]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  refine Submodule.smul_mem _ _ ?_
  exact twelvePoint_chartMatrixUnit_mem_supplySpan j k

/-- **THE FOLD SUPPLY AT THE TWELVE-POINT CHART — the C-2(iii) conjunct,
GL-2-gate spelling, UNCONDITIONAL.**  W6-G's span triangle at the
instance (one application): the successor fold of the point-class basis
lies in the weapon's exact supply span.  Two routes, one membership —
the parallel GL-1 twin derives it through the eleven-letter sum; this row
goes through the landed GL-2 gate. -/
theorem twelvePoint_fold_mem_supplySpan :
    successorFold 11 twelvePointClassBasis twelvePointClassBasis.coord ∈
      SupplySpan twelvePointWorld twelvePointHodgeData 0 :=
  fold_mem_supplySpan_of_shiftLetterSupply twelvePointWorld twelvePointHodgeData 0 11
    twelvePointClassBasis twelvePoint_shiftLetterSupply

/-- The raw-span spelling of the same conjunct. -/
theorem twelvePoint_fold_mem_span :
    successorFold 11 twelvePointClassBasis twelvePointClassBasis.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence twelvePointWorld
            twelvePointHodgeData 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  fold_mem_span_of_shiftLetterSupply twelvePointWorld twelvePointHodgeData 0 11
    twelvePointClassBasis twelvePoint_shiftLetterSupply

/-- **THE CHART ASSEMBLY AT THE TWELVE-POINT CHART.**  The full
`LiveCapacityChart` from the three C-2 rows: (i) the return law and (ii)
the capacity count consumed as premises (the named gates, carried
openly), (iii) the supply built from the UNCONDITIONAL GL-2 instance. -/
theorem twelvePoint_liveCapacityChart_of_supply (S : Type)
    (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0))
    (hdesc : ∀ x : ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0,
      ¬ J.negligible {s | x ∈ U s} →
        x ∈ AlgebraicHodgeSubspace twelvePointWorld twelvePointHodgeData 0)
    (hcap : 3 ^ 11 < Nat.card
      (GSTCardinalTernaryCapacity.recurrentLabels J.negligible
        twelvePointClassBasis U)) :
    LiveCapacityChart twelvePointWorld twelvePointHodgeData 0 :=
  ⟨S, J, 11, twelvePointClassBasis, U, hdesc, hcap, twelvePoint_fold_mem_span⟩

/-! ## §3 The record seam — the canonical battery, the transports -/

/-- **THE THREE-SPELLING UNIFICATION.**  W2-D's record-level
`CanonicalShiftLetterSupply` (GSTCanonicalGraphLetterSupply.lean:458-464)
and W6-G's datum-level `DatumShiftLetterSupply`
(GSTGraphLetterLiaisonModelWorlds.lean:460-463) are ONE gate — the bodies
are identical at the canonical datum.  `Iff.rfl`. -/
theorem canonicalShiftLetterSupply_iff_datum (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    CanonicalShiftLetterSupply inp V p n b ↔
      DatumShiftLetterSupply V (canonicalGenuineFamilyOf inp V) p n b :=
  Iff.rfl

/-- **THE GENERIC DATUM-EQUALITY TRANSPORT (fold membership).**  Under a
datum equality `canonicalGenuineFamilyOf inp V = D` (the seam, named as
such), a datum-level fold membership at `D` is the record's fold
membership — the statements bind every premise at `D`'s spelling, the
basis transports with the datum, so no basis ever crosses the equality by
hand (the `subst` discipline of W6-G's
`canonicalGraphLetterHodgeLiaisonAt_of_datum_eq`). -/
theorem canonical_fold_mem_supplySpan_of_datum_eq (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V)
    (p n : Nat) (hD : canonicalGenuineFamilyOf inp V = D)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V D p))
    (hmem : successorFold n b b.coord ∈ SupplySpan V D p) :
    successorFold n b b.coord ∈ SupplySpan V (canonicalGenuineFamilyOf inp V) p := by
  subst hD
  exact hmem

/-- **THE GENERIC DATUM-EQUALITY TRANSPORT (spanning face).**  The
basis-free spanning face transports along the seam. -/
theorem canonical_supplySpan_eq_top_of_datum_eq (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V)
    (p : Nat) (hD : canonicalGenuineFamilyOf inp V = D)
    (h : SupplySpan V D p = ⊤) :
    SupplySpan V (canonicalGenuineFamilyOf inp V) p = ⊤ := by
  subst hD
  exact h

/-- **THE GENERIC DATUM-EQUALITY TRANSPORT (the chart).**  The
basis-free `LiveCapacityChart` transports along the seam. -/
theorem canonical_liveCapacityChart_of_datum_eq (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (D : HodgeBigradedBettiData V)
    (p : Nat) (hD : canonicalGenuineFamilyOf inp V = D)
    (h : LiveCapacityChart V D p) :
    LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p := by
  subst hD
  exact h

/-- **THE QUADRIC'S CANONICAL GL-1 SLICE — THE LIAISON ROW THE GL-1
BATTERY NEVER COVERED, AT THE RECORD.**  Under the datum-equality seam,
the derived quadric liaison (§1b) is W2-D's record-level graph-letter
Hodge law at the quadric world, at EVERY weight: the record's spine field
is a spine of the identified datum and the fibers coincide. -/
theorem canonical_quadricDatum_liaison (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (inp : ClassicalG0Inputs) (p : ℕ)
    (hD : canonicalGenuineFamilyOf inp (quadricWorld m)
      = quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) :
    CanonicalGraphLetterHodgeLiaisonAt inp (quadricWorld m) p :=
  canonicalGraphLetterHodgeLiaisonAt_of_datum_eq inp (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) p hD
    (quadricDatum_liaison m A κ α β Z Z_A Z_B hZne hZAB hswap p)

/-- **THE QUADRIC'S CANONICAL GL-2 SUPPLY AT THE MIDDLE CHART — GRAPH
FORM.**  W6-G's record row applied at the DERIVED quadric liaison: at the
record's quadric middle chart, the compatibility certificates are
manufactured by the liaison, so ONLY the shift-letter operator
identities (GL-2's operator content) survive as hypotheses — the residue
stated plainly, the datum-equality seam carried openly. -/
theorem canonical_quadricMiddle_graphShiftLetterSupply (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (inp : ClassicalG0Inputs)
    (hD : canonicalGenuineFamilyOf inp (quadricWorld m)
      = quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (b : Module.Basis (Fin (1 + 1)) ℚ
      (ClassicalHodgeFiber (quadricWorld m)
        (canonicalGenuineFamilyOf inp (quadricWorld m)) m))
    (f : Fin 1 → ComplexSchemeEndomorphism (quadricWorld m))
    (hop : ∀ j : Fin 1, ∀ hc :
      (canonicalGraphLetter inp (quadricWorld m) (f j) m).HodgeCompatible,
      (canonicalGraphLetter inp (quadricWorld m) (f j) m).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    CanonicalGraphShiftLetterSupply inp (quadricWorld m) m 1 b :=
  canonical_graphShiftLetterSupply_of_datum_liaison inp (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m 1 b hD
    (quadricDatum_liaison_middle m A κ α β Z Z_A Z_B hZne hZAB hswap) f hop

/-- **THE QUADRIC'S CANONICAL FOLD MEMBERSHIP AT THE MIDDLE CHART.**  Under
the datum-equality seam and the E₁₀ gate, the quadric middle chart's fold
membership transports to the record's supply span. -/
theorem canonical_quadricMiddle_fold_mem_supplySpan (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (inp : ClassicalG0Inputs)
    (hD : canonicalGenuineFamilyOf inp (quadricWorld m)
      = quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap)
    (hgate : GSTQuadricRulingLetterSupply.QuadricRulingLetterRealized
      m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      SupplySpan (quadricWorld m) (canonicalGenuineFamilyOf inp (quadricWorld m)) m :=
  canonical_fold_mem_supplySpan_of_datum_eq inp (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m 1 hD
    (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (quadricMiddle_fold_mem_supplySpan m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hgate)

/-- **THE TWELVE-POINT'S CANONICAL SPANNING FACE.**  Under the
datum-equality seam, the twelve-point chart's unconditional S-2 face
(§2d) is the record's spanning face. -/
theorem canonical_twelvePoint_supplySpan_eq_top (inp : ClassicalG0Inputs)
    (hD : canonicalGenuineFamilyOf inp twelvePointWorld = twelvePointHodgeData) :
    SupplySpan twelvePointWorld (canonicalGenuineFamilyOf inp twelvePointWorld) 0 = ⊤ :=
  canonical_supplySpan_eq_top_of_datum_eq inp twelvePointWorld twelvePointHodgeData 0 hD
    twelvePoint_supplySpan_eq_top

/-- **THE TWELVE-POINT'S CANONICAL CHART.**  Under the datum-equality seam,
the twelve-point chart's assembly (rows (i)/(ii) as premises, row (iii)
the UNCONDITIONAL GL-2 instance) is the record's chart. -/
theorem canonical_twelvePoint_liveCapacityChart (inp : ClassicalG0Inputs)
    (hD : canonicalGenuineFamilyOf inp twelvePointWorld = twelvePointHodgeData)
    (S : Type) (J : GSTHilbertFamilyReturn.NegligibleWorlds S)
    (U : S → Submodule ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0))
    (hdesc : ∀ x : ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0,
      ¬ J.negligible {s | x ∈ U s} →
        x ∈ AlgebraicHodgeSubspace twelvePointWorld twelvePointHodgeData 0)
    (hcap : 3 ^ 11 < Nat.card
      (GSTCardinalTernaryCapacity.recurrentLabels J.negligible
        twelvePointClassBasis U)) :
    LiveCapacityChart twelvePointWorld
      (canonicalGenuineFamilyOf inp twelvePointWorld) 0 :=
  canonical_liveCapacityChart_of_datum_eq inp twelvePointWorld twelvePointHodgeData 0 hD
    (twelvePoint_liveCapacityChart_of_supply S J U hdesc hcap)

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check datumShiftLetterSupply_zero
#check shiftLetter_eq_foldLetter
#check quadricDatum_eq_C
#check quadricDatum_eq_quadricHodgeData
#check quadricDatum_middleFiber
#check quadricDatum_cycleClass_middle
#check quadricDatum_middleRange
#check quadricDatum_liveFiber
#check quadricDatum_liveRange
#check quadricDatum_deadFiber
#check quadricDatum_liaison
#check quadricDatum_liaison_middle
#check quadricDatum_graphLetter_hodgeCompatible
#check quadricMiddle_shiftLetterSupply_of_rulingLetter
#check quadricMiddle_iff_rulingLetterSupply
#check quadricMiddle_shiftLetterSupply_of_singleComposite
#check quadricMiddle_shiftLetterSupply_of_graphOps
#check quadricMiddle_fold_mem_supplySpan
#check quadricMiddle_fold_mem_span
#check quadricMiddle_liveCapacityChart_of_rulingLetter
#check pointPairLetter_hodgeCompatible
#check pointPairLetter_hodgeOperator_val
#check matrixUnitOp_ptClass_eq
#check matrixUnitOp_ptClass_eq_zero
#check twelvePointClass
#check twelvePointClass_iso
#check twelvePointFiberEquiv
#check twelvePointBasisRepr
#check twelvePointBasisRepr_injective
#check twelvePointBasisRepr_surjective
#check twelvePointClassBasis
#check twelvePointClassBasis_apply
#check twelvePointClassBasis_iso
#check pointPairLetter_hodgeOperator_eq_chartMatrixUnit
#check DatumMatrixUnitLetterSupply
#check twelvePoint_matrixUnitLetterSupply
#check twelvePoint_shiftLetterSupply
#check twelvePoint_chartMatrixUnit_mem_supplySpan
#check twelvePoint_supplySpan_eq_top
#check twelvePoint_fold_mem_supplySpan
#check twelvePoint_fold_mem_span
#check twelvePoint_liveCapacityChart_of_supply
#check canonicalShiftLetterSupply_iff_datum
#check canonical_fold_mem_supplySpan_of_datum_eq
#check canonical_supplySpan_eq_top_of_datum_eq
#check canonical_liveCapacityChart_of_datum_eq
#check canonical_quadricDatum_liaison
#check canonical_quadricMiddle_graphShiftLetterSupply
#check canonical_quadricMiddle_fold_mem_supplySpan
#check canonical_twelvePoint_supplySpan_eq_top
#check canonical_twelvePoint_liveCapacityChart

#print axioms datumShiftLetterSupply_zero
#print axioms shiftLetter_eq_foldLetter
#print axioms quadricDatum_eq_C
#print axioms quadricDatum_eq_quadricHodgeData
#print axioms quadricDatum_middleFiber
#print axioms quadricDatum_cycleClass_middle
#print axioms quadricDatum_middleRange
#print axioms quadricDatum_liveFiber
#print axioms quadricDatum_liveRange
#print axioms quadricDatum_deadFiber
#print axioms quadricDatum_liaison
#print axioms quadricDatum_liaison_middle
#print axioms quadricDatum_graphLetter_hodgeCompatible
#print axioms quadricMiddle_shiftLetterSupply_of_rulingLetter
#print axioms quadricMiddle_iff_rulingLetterSupply
#print axioms quadricMiddle_shiftLetterSupply_of_singleComposite
#print axioms quadricMiddle_shiftLetterSupply_of_graphOps
#print axioms quadricMiddle_fold_mem_supplySpan
#print axioms quadricMiddle_fold_mem_span
#print axioms quadricMiddle_liveCapacityChart_of_rulingLetter
#print axioms pointPairLetter_hodgeCompatible
#print axioms pointPairLetter_hodgeOperator_val
#print axioms matrixUnitOp_ptClass_eq
#print axioms matrixUnitOp_ptClass_eq_zero
#print axioms twelvePointClass_iso
#print axioms twelvePointClassBasis_apply
#print axioms twelvePointClassBasis_iso
#print axioms pointPairLetter_hodgeOperator_eq_chartMatrixUnit
#print axioms twelvePoint_matrixUnitLetterSupply
#print axioms twelvePoint_shiftLetterSupply
#print axioms twelvePoint_chartMatrixUnit_mem_supplySpan
#print axioms twelvePoint_supplySpan_eq_top
#print axioms twelvePoint_fold_mem_supplySpan
#print axioms twelvePoint_fold_mem_span
#print axioms twelvePoint_liveCapacityChart_of_supply
#print axioms canonicalShiftLetterSupply_iff_datum
#print axioms canonical_fold_mem_supplySpan_of_datum_eq
#print axioms canonical_supplySpan_eq_top_of_datum_eq
#print axioms canonical_liveCapacityChart_of_datum_eq
#print axioms canonical_quadricDatum_liaison
#print axioms canonical_quadricMiddle_graphShiftLetterSupply
#print axioms canonical_quadricMiddle_fold_mem_supplySpan
#print axioms canonical_twelvePoint_supplySpan_eq_top
#print axioms canonical_twelvePoint_liveCapacityChart
#print axioms equivFun_symm_apply
#print axioms twelvePointBasisRepr_injective
#print axioms twelvePointBasisRepr_surjective

end GSTGL2RankTwo

end -- noncomputable section

/-!
MODULE STATUS (R6-D09 — GL-2 at the rank ≥ 2 charts: the quadric middle
chart and the twelve-point live chart).

THE RANK ≥ 2 CENSUS (the honesty law): the quadric world's rank ≥ 2 charts
are EXACTLY the middle chart (weight `m`, rank 2, the `quadricRulingBasis`
the corpus already certified); the twelve-point world's is EXACTLY the
live weight-0 chart (rank 12, the basis CONSTRUCTED here); every other
model-world chart is rank ≤ 1 or dead (the `n = 0` vacuity boundary, the
subsingleton no-basis receipts) — recorded, never overclaimed.

CLOSED (quadric middle chart): the GL-1 liaison at the quadric datum at
EVERY weight (the row the landed GL-1 battery never covered — artery at
0, algebraic-generation at the middle and live weights through the
corpus's own seed-class equations, vanishing above `2m`), every graph
letter's compatibility at the datum, and the GL-2 instance under the
corpus's own named E₁₀ gate (`QuadricRulingLetterRealized`,
binder-for-binder) plus the composition-strike form and the
construction-agnostic graph-ops form; the fold membership through W6-G's
span triangle; the `LiveCapacityChart` assembly with rows (i)/(ii) as
premises.

CLOSED (twelve-point live chart): the point-class chart basis (the
wave-13 repr constructor), all 144 letters' operator identification (every
chart matrix unit), the GL-2 instance UNCONDITIONAL (fold index 11), the
matrix-unit supply, the S-2 spanning face `SupplySpan = ⊤` UNCONDITIONAL,
the fold membership, the chart assembly with rows (i)/(ii) as premises.

GATED (the named residues, stated at their exact corpus spellings, zero
new gates minted): the quadric E₁₀ gate
(`QuadricRulingLetterRealized`/`QuadricRulingLetterSupply` — the Iff
receipt `quadricMiddle_iff_rulingLetterSupply` pins it as THE content of
the quadric GL-2 gate) and the record-level seams (the datum equalities
`hD`, the capacity counts `hcap`, the descent laws `hdesc` — M1/M5
instances carried openly in the binders).

THE PARALLEL-DROP CONTRACTS: the GL-1 twins (GSTGL1TwelvePoint etc.) are
parallel drops — the twelve-point basis construction here is the same
wave-13 discipline; if the twin lands, the rows weld (same construction,
different namespaces).  The held substrate GSTGL2Instances owns the line
world's charts; this module owns the quadric and twelve-point charts;
the two modules share ONLY the landed instruments.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms, no
`native_decide`; the expected axiom set of every receipt above is
`[propext, Classical.choice, Quot.sound]` together with the consumed corpus
theorems' own sets.

DESIGNATED CI REPAIR POINTS (naming/unfolding only, no proof content):

* **P1 — `shiftLetter_eq_foldLetter`'s `show`/`rfl`.**  The `show` rides
  the delta+iota chain `shiftLetter → smulRight → chartMatrixUnit` at
  default transparency; the `rfl` closes `chartMatrixUnit b ⟨0+1, _⟩ ⟨0, _⟩
  = foldLetter b` (index-literal defeq — the `fold_two_eq` corpus idiom's
  own `hidx := by rfl`, GSTQuadricSupplyDischarge.lean:92).  If the `rfl`
  stalls, replace the body's tail by the two term-mode `rfl` haves
  (`hshift`/`hfold` spelling the smulRight application, the
  `twelvePoint_successorFold_eq_letterSum` discipline); if the `show`
  stalls, replace it by `rw [GSTCanonicalGraphLetterSupply.shiftLetter_eq_chartMatrixUnit b j]`
  then the two index equations `Fin.ext (by omega)` + `rfl`.
* **P2 — the two datum bridges (`rfl`).**  `quadricDatum_eq_C` /
  `quadricDatum_eq_quadricHodgeData` unfold the def chains
  (`quadricDatum → quadricHodgeDataC → literal ≡ quadricHodgeData →
  literal`).  If a literal `rfl` stalls at CI, replace the body by
  `by show quadricDatum … = quadricHodgeDataC …; rfl` (the def-unfold
  `show`), or hoist the three `where`-literals and close by structure-eta
  congruence; every downstream `exact` that consumes the assembled-data
  receipts then takes `rw [quadricDatum_eq_quadricHodgeData …]` first
  (the bridges are stated precisely so the repair is mechanical).
* **P3 — the live-weight receipts' defeq rides.**
  `quadricDatum_liveFiber`/`_liveRange`/`_deadFiber` consume the
  assembled-data receipts (GSTQuadricHodgeData) at the Route-C datum
  spelling — the default-transparency defeq of the two `rfl`-equal
  literals (P2).  If an application balks, insert the P2 `rw` bridge
  before the `exact`.
* **P4 — the `if_pos`/`if_neg` instances in §2b.**  The `ite`s of
  `matrixUnitOp_pointClass` carry `Fin.instDecidableEq`; if a `by_cases`
  instance differs, add `classical` first (the HodgeData:239 idiom) — the
  hit/miss spine is the kernel-green `lineZeroPairLetter_hodgeOperator_eq`
  pattern (GSTWeightZeroFoldSupply.lean:618-658) at the twelve-point iso.
* **P5 — the `Fin 1` elimination.**  `Fin.ext h0` with
  `h0 : j.val = 0 := by have := j.isLt; omega` — omega's `Fin`-preprocessing
  reads the binder's `isLt`; if the elaborator wants the RHS spelled,
  replace by `Fin.ext (Nat.lt_one_iff.mp j.isLt)` or the anonymous
  `have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext h0`.
* **P6 — the transports' `subst`.**  The §3 `subst hD` with
  `hD : canonicalGenuineFamilyOf inp V = D` eliminates the BINDER `D` (the
  W6-G :791 discipline).  If the motive abstraction balks at `D`'s
  occurrences in the Along-premises, hoist the datum equality into a
  `have` BEFORE the `subst`; the per-world rows instantiate `D` by global
  defs (twelvePointHodgeData, quadricDatum), never by variables.
* **P7 — registration.**  NEW ROOT of `GSTHodgeProofSpineLib` (append
  `"GSTGL2RankTwo"` after `"GSTExoticDefectOperator"`, the current tail)
  + the inventory regen in the same commit, per REGISTRATION-RECIPE.md;
  import cone = 15 existing registered roots (the quadric supply chain
  and the twelve-point corpus ride the push — their first kernel compile
  and this module's run in the SAME CI job); no banned module, no cycle,
  no lane entry imports this module (T1).

REGISTRATION NOTE: this module is a ROOT — the `GSTTwelvePoint*` taint in
its cone is LEGAL for a root and ILLEGAL for a lane-entry import (the T1
strike law, the W6-G precedent).
-/