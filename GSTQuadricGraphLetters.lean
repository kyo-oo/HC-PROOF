/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# R6-E08 — THE QUADRIC GRAPH-LETTER LIAISON (the ruling graph's letter supply at the quadric world)

THE TARGET: the QUADRIC WORLD'S ROW of `GSTGraphLetterLiaisonModelWorlds.lean`
(W6-G) — the per-world liaison table whose quadric line was the named missing
row — plus the supply corollary: the quadric fold supplied by the RULING
GRAPH'S LETTERS, i.e. GL-1 at the quadric world discharged into the corpus's
own named gate `QuadricRulingLetterSupply` (GSTQuadricSupplyDischarge.lean:314).

THE LIAISON (GL-1 at the quadric datum `quadricDatum m A κ α β Z Z_A Z_B hZne
hZAB hswap` — Route C's `quadricHodgeDataC`, the ruling seeds threaded through
the seed-swap gate) is DERIVED at EVERY weight from the datum's own fiber
SHAPES, with NO premise beyond the datum's construction inputs:

* weight `0`: the fiber is `⊤` (the stash's forced top — the weight-zero
  artery, certified for every datum);
* the middle weight `m` (the ruling chart): the fiber is the span of the two
  ruling classes `α β` (the middle fiber receipt), and BOTH ruling classes ARE
  cycle classes — `class Z_A = α`, `class Z_B = β` (the Route C seed equations
  through the seed-swap gate) — so the WHOLE middle sector lies inside the
  cycle-class range and the ALGEBRAIC-GENERATION ENGINE fires: the ruling
  graph's pushforwards preserve the middle sector because every middle Hodge
  class is the class of a ruling cycle;
* every live weight `0 < p ≤ 2m`, `p ≠ m`: the fiber is the span of the
  hyperplane class `κ p`, and `κ p` IS the class of the seed cycle `Z p` —
  algebraic generation again;
* every dead weight `2m < p`: the fiber is `⊥` (the stash) — the dead-fiber
  engine.

This is the quadric twin of the line world's `lineDatum_sector_criterion`
(W6-G §4): there the point classes generated the fiber; HERE the RULING SEED
CLASSES generate the middle fiber — the ruling graph's own letters are the
algebraic face of the quadric world.

## What is PROVED here (the drop's kill shape)

* §0 the datum's shape receipts at `quadricDatum` (the fibers at every weight;
  the middle/live seed-class equations — the ruling seeds' classes ARE the
  ruling classes and the hyperplane classes ARE the seed classes; the C-datum
  live cycle-class twin).
* §1 THE SECTOR CRITERION + THE LIAISON: `quadricDatum_sector_criterion`
  (every weight's fiber is `⊤` / `⊥` / inside the cycle-class range) and
  `quadricDatum_liaison` — GL-1 at the quadric datum at EVERY weight, for
  EVERY spine, every endomorphism, every rational class.  The quadric row of
  the W6-G table.
* §2 THE GRAPH LETTERS' HODGE-COMPATIBLE ROWS: every graph letter at the
  quadric datum is Hodge-compatible (`graphRealized_hodgeCompatible_of_liaisonAt`
  at the derived liaison); the RULING INVOLUTION'S graph letter (the ruling
  graph's own letter, `graphRealized G (quadricRulingInvolution m)` at the
  middle chart); the realized ruling-swap letter row (the corpus receipt
  `quadric_swapLetter_hodgeCompatible`, restated in the battery).
* §3 THE SUPPLY COROLLARY — GL-1 AT THE QUADRIC WORLD: the graph-letter
  operator-identity gate `QuadricRulingGraphLetterOps` (some endomorphism's
  graph letter has Hodge operator `E_{1,0} = foldLetter (quadricRulingBasis …)`
  — the operator content alone, compatibility NOT hypothesized) implies the
  corpus's named gate `QuadricRulingLetterSupply` — the liaison MANUFACTURES
  the compatibility certificate — and hence the QUADRIC FOLD SUPPLY
  (`quadric_supply_of_rulingLetter`: `successorFold 1 (quadricRulingBasis …)
  ∈ SupplySpan`), in both the named-span and the raw-span (the weapon's
  C-2(iii) conjunct) spellings; the `LiveCapacityChart` assembly at the
  quadric middle chart follows.
* §4 THE CANONICAL RECORD ROWS (the seam carried openly): under the three
  wave-11 field identifications `hA`/`hbig`/`hcl` at the quadric world, the
  record-level gate `CanonicalGraphLetterHodgeLiaisonAt inp (quadricWorld m) p`
  holds at every weight (the transport `canonical_liaisonAt_of_fieldIdentification`
  over the derived datum-level liaison); every canonical graph letter at the
  quadric world is Hodge-compatible; and W2-D's supply battery fires — the
  canonical datum's successor fold at the quadric middle chart lies in the
  weapon's exact supply span, with ONLY the shift-letter operator identities
  (GL-2) surviving.  GL-1 is GONE at the quadric world.

NO claim is made that the operator-identity gate holds for any particular
endomorphism: the corpus's σ-asymmetry verdict (GSTQuadricRulingLetterSupply's
strike status) rules the retraction geometry; this module's kill is that
WHENEVER a graph letter realizes the fold operator, the supply lands with the
compatibility manufactured — the GL-1 half of the quadric frontier is CLOSED.
Zero `sorry`, zero `admit`, zero new axioms, no `native_decide`.
-/

import GSTGraphLetterLiaisonModelWorlds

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
open GSTQuadricSupplyDischarge
open GSTUniversalGenuineClosure
open GSTCanonicalGraphLetterSupply
open GSTCanonicalOrbitLaws
open GSTProjectiveHodgeBigrading
open GSTG0DebtPn
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTQuadricWorld
open GSTQuadricRulingInvolution
open GSTQuadricRulingAction
open GSTQuadricRulingWordRouteC
open GSTGraphLetterLiaisonModelWorlds

-- NOTE (the ambiguity law): `GSTQuadricHodgeData` is DELIBERATELY NOT opened.
-- Its Route C redesign twins (`QuadricRulingSeedSwap`, `quadricMiddleCycleClassC`,
-- `quadricRulingOneFunctional`, `quadricRulingPush`) are duplicated in
-- `GSTQuadricRulingWordRouteC` (opened above — the spellings `quadricDatum`'s
-- own binders use), so every `GSTQuadricHodgeData.*` name below is fully
-- qualified and every Route C name is the opened one.
--
-- The quadric datum of this module is the corpus's `quadricDatum`
-- (GSTQuadricSupplyDischarge.lean:276) — Route C's `quadricHodgeDataC`
-- (GSTQuadricRulingWordRouteC.lean:395-417) — at the ruling-seed data: the
-- analytification `A`, the hyperplane-class family `κ`, the two ruling
-- classes `α β`, the seed-cycle family `Z` with the two ruling seeds
-- `Z_A Z_B`, the seed nonvanishing `hZne`, the seed independence `hZAB`, and
-- the SEED-SWAP gate `hswap` (the σ-compatibility of the two ruling seeds at
-- the cycle level).

namespace GSTQuadricGraphLetters

/-! ## §0 The quadric datum's shape receipts (the fibers, the seed classes) -/

/-- **THE ANALYTIFICATION RECEIPT** — the quadric datum's analytification is
the supplied one (definitional; the Route C field `analytification := A`). -/
theorem quadricDatum_analytification (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).analytification = A :=
  rfl

/-- **THE MIDDLE FIBER RECEIPT AT THE QUADRIC DATUM** — the middle-weight
rational Hodge fiber of `quadricDatum` is exactly the rational span of the two
ruling classes (the verbatim twin of `quadricHodgeDataC_middleFiber`,
GSTQuadricRulingWordRouteC.lean:458-476 — the datum's bigrading is
`quadricBigrading`, the middle slot is the span bigrading on `![α, β]`). -/
theorem quadricDatum_middleFiber (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    rationalHodgeSubspace
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading m) =
      Submodule.span ℚ
        (Set.range (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m))) := by
  show rationalHodgeSubspace (GSTQuadricHodgeData.quadricBigrading m A κ α β m) = _
  rw [GSTQuadricHodgeData.quadricBigrading_middle m A κ α β]
  exact GSTPositiveDimensionalLiveCoreKit.rationalHodgeSubspace_span_eq
    (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) m (Nat.pos_of_neZero m)

/-- **THE WEIGHT-ZERO FIBER RECEIPT AT THE QUADRIC DATUM** — the fiber is the
forced top (the stash's `(0,0)` slot is everything: the constants).  The
weight-zero artery's fiber shape, at the quadric datum's own spelling (the
twin of `quadricHodgeData_zeroFiber`, GSTQuadricHodgeData.lean:1039-1052). -/
theorem quadricDatum_zeroFiber (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    rationalHodgeSubspace
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading 0) = ⊤ := by
  show rationalHodgeSubspace (GSTQuadricHodgeData.quadricBigrading m A κ α β 0) = ⊤
  rw [GSTQuadricHodgeData.quadricBigrading_zero m A κ α β]
  exact GSTQuadricHodgeData.rationalHodgeSubspace_stash_zero
    (RationalSingularCohomology A (2 * 0))

/-- **THE LIVE FIBER RECEIPT AT THE QUADRIC DATUM** — at every live weight
`0 < p ≤ 2m`, `p ≠ m`, the fiber is exactly the rational span of the
hyperplane class (the twin of `quadricHodgeData_liveFiber`,
GSTQuadricHodgeData.lean:1018-1035). -/
theorem quadricDatum_liveFiber (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hp0 : 0 < p) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    rationalHodgeSubspace
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) =
      Submodule.span ℚ ({κ p} : Set (RationalSingularCohomology A (2 * p))) := by
  show rationalHodgeSubspace (GSTQuadricHodgeData.quadricBigrading m A κ α β p) = _
  rw [GSTQuadricHodgeData.quadricBigrading_live m A κ α β p hp0 hple hpm,
    GSTPositiveDimensionalLiveCoreKit.rationalHodgeSubspace_span_eq
      (fun _ : Fin 1 => κ p) p hp0,
    GSTQuadricHodgeData.range_const_fin1 (κ p)]

/-- **THE DEAD FIBER RECEIPT AT THE QUADRIC DATUM** — above `2m` every fiber
is honestly dead (the stash; the twin of `quadricHodgeData_deadFiber`'s `⊥`
row, GSTQuadricHodgeData.lean:1056-1074). -/
theorem quadricDatum_deadFiber (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hple : 2 * m < p) :
    rationalHodgeSubspace
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) = ⊥ := by
  show rationalHodgeSubspace (GSTQuadricHodgeData.quadricBigrading m A κ α β p) = ⊥
  rw [GSTQuadricHodgeData.quadricBigrading_dead m A κ α β p hple]
  exact GSTPositiveDimensionalLiveCoreKit.rationalHodgeSubspace_stash_eq_bot p (by omega)

/-- **THE C-DATUM LIVE CYCLE-CLASS TWIN** — at every live weight the C-datum's
cycle-class map is the seed-functional reading (the verbatim twin of
`quadricHodgeData_cycleClass_live`, GSTQuadricHodgeData.lean:930-958, at
`quadricHodgeDataC`: the C-design changes only the MIDDLE slot). -/
theorem quadricHodgeDataC_cycleClass_live (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p =
      GSTQuadricHodgeData.quadricWeightCycleClass m A κ Z hZne p hple hpm := by
  have h1 : (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p =
      ((fun (p : ℕ) =>
        if hpnm : p = m then
          Eq.rec (motive := fun q _ =>
              codimensionCycles (quadricWorld m).X q →ₗ[ℚ]
                RationalSingularCohomology A (2 * q))
            (quadricMiddleCycleClassC m A α β Z_A Z_B hZAB hswap)
            hpnm.symm
        else if hple : p ≤ 2 * m then
          GSTQuadricHodgeData.quadricWeightCycleClass m A κ Z hZne p hple hpnm
        else
          0) p) := rfl
  rw [h1]
  dsimp only
  split_ifs with hA hB
  all_goals first
    | rfl
    | (exfalso; omega)

/-- **THE FIRST RULING SEED'S CLASS IS THE FIRST RULING CLASS** —
`class Z_A = α` at the quadric datum (the Route C seed equation through the
seed-swap gate: the ONE functional reads `1` on `Z_A`, and its σ-conjugate
reads `φ (σ_* Z_A) = φ Z_B = 0`).  This is the middle sector's algebraic
generator receipt: the first ruling class IS a cycle class. -/
theorem quadricDatum_cycleClass_seedA (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z_A = α := by
  show (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z_A = α
  rw [quadricHodgeDataC_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap]
  exact quadricMiddleCycleClassC_seedA m A α β Z_A Z_B hZAB hswap

/-- **THE SECOND RULING SEED'S CLASS IS THE SECOND RULING CLASS** —
`class Z_B = β` (the mirror, through the gate's back half). -/
theorem quadricDatum_cycleClass_seedB (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z_B = β := by
  show (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Z_B = β
  rw [quadricHodgeDataC_cycleClass_middle m A κ α β Z Z_A Z_B hZne hZAB hswap]
  exact quadricMiddleCycleClassC_seedB m A α β Z_A Z_B hZAB hswap

/-- **THE LIVE SEED'S CLASS IS THE HYPERPLANE CLASS** — at every live weight,
`class (Z p) = κ p` at the quadric datum (the seed-functional reading's seed
equation, `quadricWeightCycleClass_seed`, GSTQuadricHodgeData.lean:555-567, at
the C-datum's live slot).  Every live sector's generator IS a cycle class. -/
theorem quadricDatum_cycleClass_seed (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p (Z p) = κ p := by
  show (quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p (Z p) = κ p
  rw [quadricHodgeDataC_cycleClass_live m A κ α β Z Z_A Z_B hZne hZAB hswap p hple hpm]
  exact GSTQuadricHodgeData.quadricWeightCycleClass_seed m A κ Z hZne p hple hpm

/-! ## §1 The sector criterion and the liaison — GL-1 at the quadric world -/

/-- **THE QUADRIC SECTOR CRITERION.**  At the quadric datum every weight's
rational Hodge fiber has one of the three shapes the W6-G engines consume:

* weight `0`: `⊤` — the weight-zero artery (the forced top);
* the middle weight `m` (the ruling chart): the fiber is the span of the two
  ruling classes, and BOTH are cycle classes (`class Z_A = α`,
  `class Z_B = β`) — the fiber lies inside the cycle-class range;
* every live weight `0 < p ≤ 2m`, `p ≠ m`: the fiber is the span of the
  hyperplane class, and `κ p` is the class of the seed cycle `Z p` — inside
  the cycle-class range again;
* every dead weight `2m < p`: `⊥` — the stash.

The quadric twin of `lineDatum_sector_criterion` (GSTGraphLetterLiaisonModelWorlds.lean:391-412):
there the point classes generated the fiber; here the RULING SEED CLASSES
generate the middle fiber.  The construction itself — no orbit law, no
capacity, no package. -/
theorem quadricDatum_sector_criterion (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) :
    rationalHodgeSubspace
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) = ⊤ ∨
      rationalHodgeSubspace
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) = ⊥ ∨
      rationalHodgeSubspace
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).hodgeBigrading p) ≤
        LinearMap.range ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass p) := by
  by_cases hp0 : p = 0
  · rw [hp0]
    exact Or.inl (quadricDatum_zeroFiber m A κ α β Z Z_A Z_B hZne hZAB hswap)
  · by_cases hpm : p = m
    · rw [hpm]
      refine Or.inr (Or.inr ?_)
      rw [quadricDatum_middleFiber m A κ α β Z Z_A Z_B hZne hZAB hswap]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact LinearMap.mem_range.mpr
          ⟨Z_A, quadricDatum_cycleClass_seedA m A κ α β Z Z_A Z_B hZne hZAB hswap⟩
      · exact LinearMap.mem_range.mpr
          ⟨Z_B, quadricDatum_cycleClass_seedB m A κ α β Z Z_A Z_B hZne hZAB hswap⟩
    · by_cases hple : p ≤ 2 * m
      · refine Or.inr (Or.inr ?_)
        rw [quadricDatum_liveFiber m A κ α β Z Z_A Z_B hZne hZAB hswap p (by omega) hple hpm]
        apply Submodule.span_le.mpr
        intro x hx
        have hx' : x = κ p := Set.mem_singleton_iff.mp hx
        rw [hx']
        exact LinearMap.mem_range.mpr
          ⟨Z p, quadricDatum_cycleClass_seed m A κ α β Z Z_A Z_B hZne hZAB hswap p hple hpm⟩
      · exact Or.inr (Or.inl
          (quadricDatum_deadFiber m A κ α β Z Z_A Z_B hZne hZAB hswap p (by omega)))

/-- **GL-1 AT THE QUADRIC DATUM — EVERY WEIGHT, NO PREMISE.**  The quadric
world's row of the W6-G liaison table: for EVERY geometric cycle-class spine
`G` of the quadric datum, every actual scheme endomorphism `f`, and every
rational class `alpha` of the `(p,p)` fiber, the spine's supplied pushforward
operator (G0-D) sends `alpha` back into the fiber (G0-B).  The sector
criterion feeds the three W6-G engines — purity at weight `0`, ALGEBRAIC
GENERATION at the middle weight (the ruling seeds' classes ARE the ruling
classes) and at every live weight (the seed cycle's class IS the hyperplane
class), the dead-fiber engine above `2m`.  (Twin of `lineDatum_liaison`,
GSTGraphLetterLiaisonModelWorlds.lean:419-425.) -/
theorem quadricDatum_liaison (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (p : ℕ) :
    GraphLetterHodgeLiaisonAt (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) p := by
  rcases quadricDatum_sector_criterion m A κ α β Z Z_A Z_B hZne hZAB hswap p with h | h | h
  · exact liaisonAt_of_fiber_top h
  · exact liaisonAt_of_fiber_bot h
  · exact liaisonAt_of_algebraicRange h

/-- **GL-1 AT THE QUADRIC MIDDLE CHART — THE RULING CHART'S OWN ROW.**  The
live weight on its own: the middle weight where the two ruling classes span
the fiber and the ruling seeds' classes generate it. -/
theorem quadricDatum_liaison_middle (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    GraphLetterHodgeLiaisonAt (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  quadricDatum_liaison m A κ α β Z Z_A Z_B hZne hZAB hswap m

/-- **THE WEIGHT-ZERO ARTERY AT THE QUADRIC DATUM** — the audit-certified row
(`liaisonAt_weight_zero`: the degree-`0` fiber is `⊤` for EVERY datum), at the
quadric world's own spelling. -/
theorem quadricDatum_liaison_zero (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    GraphLetterHodgeLiaisonAt (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) 0 :=
  quadricDatum_liaison m A κ α β Z Z_A Z_B hZne hZAB hswap 0

/-! ## §2 The ruling graph's letters — the HodgeCompatible rows -/

/-- **EVERY GRAPH LETTER AT THE QUADRIC DATUM IS HODGE-COMPATIBLE** — every
weight, every spine of the quadric datum, every endomorphism: the letter's
operator IS the spine pushforward (`rfl`, the `graphRealized` literal), and
the derived liaison manufactures its compatibility certificate (the W6-G
manufacturer `graphRealized_hodgeCompatible_of_liaisonAt` at the quadric
row).  THE RULING GRAPH'S LETTERS' HODGE-COMPATIBLE ROW. -/
theorem quadricDatum_graphLetter_hodgeCompatible (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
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

/-- **THE RULING INVOLUTION'S GRAPH LETTER IS HODGE-COMPATIBLE** — at the
middle chart (the ruling chart), for every spine of the quadric datum: the
graph letter of `quadricRulingInvolution m` (the ruling graph's OWN letter —
the geometric carrier of the realized ruling swap,
GSTQuadricRulingInvolution.lean:427-437) preserves the middle Hodge sector.
The liaison row behind the corpus's realized ruling-swap word: the swap
operator's middle-fiber stability (`quadricRulingSwapWordC_hodge`) is the
operator-level face; here the SPINE-level pushforward of the involution is
pinned for every spine at once. -/
theorem quadricDatum_involution_graphLetter_hodgeCompatible (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap)) :
    (RealizedFiniteClosedCorrespondence.graphRealized (p := m) G
      (quadricRulingInvolution m)).HodgeCompatible :=
  quadricDatum_graphLetter_hodgeCompatible m A κ α β Z Z_A Z_B hZne hZAB hswap m G
    (quadricRulingInvolution m)

/-- **THE REALIZED RULING-SWAP LETTER IS HODGE-COMPATIBLE** — the corpus's own
realized ruling letter (the involution's graph correspondence with the middle
swap operator, NO spine: `quadricRulingSwapLetterC`,
GSTQuadricRulingWordRouteC.lean:552-568) at the quadric datum: the corpus
receipt `quadric_swapLetter_hodgeCompatible`
(GSTQuadricSupplyDischarge.lean:287-292, through the W_hodge machinery),
restated as the realized-letter row of this battery. -/
theorem quadricDatum_swapLetter_hodgeCompatible (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).HodgeCompatible :=
  quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap

/-! ## §3 The supply corollary — the quadric fold supplied by the ruling graph's letters -/

/-- **THE RANK-TWO FOLD RECEIPT AT THE QUADRIC CHART** — the successor fold of
the quadric ruling basis is the single off-diagonal letter `E_{1,0}`
(`fold_two_eq`, GSTQuadricSupplyDischarge.lean:89-96): the weapon's C-2(iii)
conjunct and the supply's letter are the SAME operator at rank two. -/
theorem quadricDatum_fold_eq_foldLetter (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord =
      foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :=
  fold_two_eq _

/-- **THE GRAPH-LETTER OPERATOR-IDENTITY GATE AT THE QUADRIC MIDDLE CHART.**
Some endomorphism's graph letter has Hodge operator the fold letter
`E_{1,0} = foldLetter (quadricRulingBasis …)` of the quadric ruling basis —
the OPERATOR CONTENT alone: the compatibility certificate is NOT hypothesized
(it is manufactured by the derived liaison in the kill below).  This is the
GL-2 residue at the quadric middle chart, in the W6-G ∀-operator-identity
form (`shiftLetterSupply_of_liaison_and_graphOps`' hypothesis shape,
GSTGraphLetterLiaisonModelWorlds.lean:498-510); the W2-D ∃-certificate form
(`CanonicalGraphShiftLetterSupply`'s) is derivable from it by the liaison. -/
def QuadricRulingGraphLetterOps (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap)) : Prop :=
  ∃ f : ComplexSchemeEndomorphism (quadricWorld m),
    ∀ hc : (RealizedFiniteClosedCorrespondence.graphRealized (p := m) G f).HodgeCompatible,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := m) G f).hodgeOperator hc =
        foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)

/-- **THE KILL — GL-1 AT THE QUADRIC WORLD MANUFACTURES THE NAMED SUPPLY.**
The graph-letter operator identity (the gate above) implies the corpus's named
missing lemma `QuadricRulingLetterSupply` (GSTQuadricSupplyDischarge.lean:314-316):
the graph letter IS a realized closed correspondence, its Hodge-compatibility
certificate is MANUFACTURED by the derived quadric liaison
(`graphRealized_hodgeCompatible_of_liaisonAt` at the middle-chart row —
`class Z_A = α`, `class Z_B = β` generate the middle sector, so the algebraic
engine carries the sector law), and the operator identity pins the operator
to `E_{1,0}`.  The compatibility half of the quadric supply frontier is
CLOSED: only the operator identity — WHICH endomorphism's graph letter acts
as the fold — survives as the named seam. -/
theorem quadric_rulingLetterSupply_of_graphLetterOps (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap))
    (hops : QuadricRulingGraphLetterOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap G) :
    QuadricRulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap := by
  obtain ⟨f, hop⟩ := hops
  exact ⟨RealizedFiniteClosedCorrespondence.graphRealized (p := m) G f,
    graphRealized_hodgeCompatible_of_liaisonAt
      (quadricDatum_liaison_middle m A κ α β Z Z_A Z_B hZne hZAB hswap) G f,
    hop _⟩

/-- **THE SUPPLY-CERTIFICATE FORM** — the W2-D ∃-certificate spelling of the
same gate (a Hodge-compatible graph letter with the fold operator) gives the
named supply by pure unpacking (the certificate already inside).  Recorded
for interface completeness with `CanonicalGraphShiftLetterSupply`'s shape
(GSTCanonicalGraphLetterSupply.lean:509-516). -/
theorem quadric_rulingLetterSupply_of_graphLetterSupply (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap))
    (hsup : ∃ f : ComplexSchemeEndomorphism (quadricWorld m),
      ∃ hc : (RealizedFiniteClosedCorrespondence.graphRealized (p := m) G f).HodgeCompatible,
        (RealizedFiniteClosedCorrespondence.graphRealized (p := m) G f).hodgeOperator hc =
          foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)) :
    QuadricRulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap := by
  obtain ⟨f, hc, hop⟩ := hsup
  exact ⟨RealizedFiniteClosedCorrespondence.graphRealized (p := m) G f, hc, hop⟩

/-- **THE QUADRIC FOLD SUPPLIED BY THE RULING GRAPH'S LETTERS — GL-1 AT THE
QUADRIC WORLD, THE SUPPLY COROLLARY.**  The graph-letter operator identity at
the quadric middle chart implies the residual's SUPPLY conjunct at the quadric
chart: `successorFold 1 (quadricRulingBasis …) ∈ SupplySpan` — through the
corpus's own reduction `quadric_supply_of_rulingLetter`
(GSTQuadricSupplyDischarge.lean:318-326: at rank two the fold IS the single
letter `E_{1,0}`, and a supplied letter's operator lies in the span).  GL-1
is DERIVED at this world; the compatibility is manufactured; the operator
identity is the only hypothesis. -/
theorem quadric_fold_supply_of_graphLetterOps (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap))
    (hops : QuadricRulingGraphLetterOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap G) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      SupplySpan (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m :=
  quadric_supply_of_rulingLetter m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    (quadric_rulingLetterSupply_of_graphLetterOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap G hops)

/-- **THE RAW-SPAN SPELLING** — the same conjunct in the terminal weapon's
exact supply span (the third conjunct of `LiveCapacityChart`,
GSTUniversalGenuineClosure.lean:194-209; `SupplySpan` is its named spelling,
`residual_supplySpan_iff`'s `Iff.rfl`, GSTQuadricSupplyDischarge.lean:51-56).
The C-2(iii) row at the quadric middle chart, supplied by the ruling graph's
letters. -/
theorem quadric_fold_mem_span_of_graphLetterOps (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap))
    (hops : QuadricRulingGraphLetterOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap G) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  quadric_fold_supply_of_graphLetterOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap G hops

/-- **THE CHART ASSEMBLY AT THE QUADRIC MIDDLE CHART.**  The `LiveCapacityChart`
of the quadric datum at the middle weight from rows (i) the return law and
(ii) the capacity count (consumed as premises) plus (iii) this module's supply
(the ruling graph's letters' fold supply).  The quadric-datum twin of W2-D's
`canonical_liveCapacityChart_of_shiftLetterSupply` and W6-G's
`liveCapacityChart_of_liaison_and_graphOps` — the per-chart live branch of the
C-2 row at the ruling chart. -/
theorem quadricDatum_liveCapacityChart_of_graphLetterOps (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (G : GeometricCycleClassSpine (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap))
    (hops : QuadricRulingGraphLetterOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap G)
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
    quadric_fold_mem_span_of_graphLetterOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap G hops⟩

/-! ## §4 The canonical record rows — the seam carried openly -/

/-- **GL-1 AT THE QUADRIC WORLD, CANONICAL FORM — THE THREE FIELD
IDENTIFICATIONS.**  Under `hA`, `hbig`, `hcl` (the wave-11 field equations of
the packaging seam — the exact premises of `canonical_orbitLaw_of_identification`
and W6-G's `canonical_liaisonAt_of_fieldIdentification`), GL-1 holds at the
canonical datum of the quadric world at EVERY weight.  AUDIT-W1G R2, carried
openly: `hbig` at `p = m` is the middle-weight Hodge statement of the canonical
datum at this world (the true bigrading of the split quadric IS the
constructed ruling-chart one) — this row is a TRANSPORT of the datum-level
liaison (§1), not a Hodge-content win at the record.  The quadric twin of
`canonical_line_liaison` (GSTGraphLetterLiaisonModelWorlds.lean:968-978). -/
theorem canonical_quadric_liaison (m : ℕ) [NeZero m] (inp : ClassicalG0Inputs)
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (hA : inp.analytification (quadricWorld m) =
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).analytification)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (quadricWorld m) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) hA q)
    (hcl : ∀ q : ℕ, inp.cycleClass (quadricWorld m) q =
      GSTCanonicalOrbitLaws.cycleClassAlong
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) hA q)
    (p : ℕ) :
    CanonicalGraphLetterHodgeLiaisonAt inp (quadricWorld m) p :=
  canonical_liaisonAt_of_fieldIdentification inp (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) p hA hbig hcl
    (quadricDatum_liaison m A κ α β Z Z_A Z_B hZne hZAB hswap p)

/-- **EVERY CANONICAL GRAPH LETTER AT THE QUADRIC WORLD IS
HODGE-COMPATIBLE** — the canonical record's graph letters at the quadric
world, at every weight, under the three field identifications (W2-D's
`canonicalGraphLetter_hodgeCompatible_of_liaison` consuming the transported
record-level gate). -/
theorem canonical_quadric_graphLetter_hodgeCompatible (m : ℕ) [NeZero m]
    (inp : ClassicalG0Inputs)
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (hA : inp.analytification (quadricWorld m) =
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).analytification)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (quadricWorld m) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) hA q)
    (hcl : ∀ q : ℕ, inp.cycleClass (quadricWorld m) q =
      GSTCanonicalOrbitLaws.cycleClassAlong
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) hA q)
    (p : ℕ) (f : ComplexSchemeEndomorphism (quadricWorld m)) :
    (canonicalGraphLetter inp (quadricWorld m) f p).HodgeCompatible :=
  canonicalGraphLetter_hodgeCompatible_of_liaison inp (quadricWorld m) p f
    (canonical_quadric_liaison m inp A κ α β Z Z_A Z_B hZne hZAB hswap hA hbig hcl p f)

/-- **THE FOLD SUPPLY AT THE QUADRIC WORLD, CANONICAL FORM — W2-D's BATTERY
FIRES AT THE RULING CHART.**  The C-2(iii) conjunct at the canonical datum of
the quadric world's middle chart: the liaison is transported along the three
field identifications (§4), so W2-D's
`canonical_fold_supply_of_shiftLetterSupply` fires and ONLY the shift-letter
operator identities (GL-2) survive — GL-1 is GONE at the quadric world.  The
quadric twin of `canonical_line_fold_supply_one`
(GSTGraphLetterLiaisonModelWorlds.lean:1190-1215). -/
theorem canonical_quadric_fold_supply (m : ℕ) [NeZero m] (inp : ClassicalG0Inputs)
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
    (hswap : QuadricRulingSeedSwap m Z_A Z_B)
    (hA : inp.analytification (quadricWorld m) =
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).analytification)
    (hbig : ∀ q : ℕ, inp.hodgeBigrading (quadricWorld m) q =
      GSTCanonicalOrbitLaws.hodgeBigradingAlong
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) hA q)
    (hcl : ∀ q : ℕ, inp.cycleClass (quadricWorld m) q =
      GSTCanonicalOrbitLaws.cycleClassAlong
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) hA q)
    (k : Nat)
    (b : Module.Basis (Fin (k + 1)) ℚ
      (ClassicalHodgeFiber (quadricWorld m)
        (canonicalGenuineFamilyOf inp (quadricWorld m)) m))
    (f : Fin k → ComplexSchemeEndomorphism (quadricWorld m))
    (hop : ∀ j : Fin k, ∀ hc :
      (canonicalGraphLetter inp (quadricWorld m) (f j) m).HodgeCompatible,
      (canonicalGraphLetter inp (quadricWorld m) (f j) m).hodgeOperator hc =
        GSTFiniteLineShiftSupply.shiftLetter b j) :
    successorFold k b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (quadricWorld m)
            (canonicalGenuineFamilyOf inp (quadricWorld m)) m // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) :=
  canonical_fold_supply_of_shiftLetterSupply inp (quadricWorld m) m k b
    (canonicalGraphShiftLetterSupply_imp inp (quadricWorld m) m k b
      (fun j => ⟨f j,
        canonical_quadric_graphLetter_hodgeCompatible m inp A κ α β Z Z_A Z_B hZne hZAB hswap
          hA hbig hcl m (f j),
        hop j _⟩))

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check quadricDatum_analytification
#check quadricDatum_middleFiber
#check quadricDatum_zeroFiber
#check quadricDatum_liveFiber
#check quadricDatum_deadFiber
#check quadricHodgeDataC_cycleClass_live
#check quadricDatum_cycleClass_seedA
#check quadricDatum_cycleClass_seedB
#check quadricDatum_cycleClass_seed
#check quadricDatum_sector_criterion
#check quadricDatum_liaison
#check quadricDatum_liaison_middle
#check quadricDatum_liaison_zero
#check quadricDatum_graphLetter_hodgeCompatible
#check quadricDatum_involution_graphLetter_hodgeCompatible
#check quadricDatum_swapLetter_hodgeCompatible
#check quadricDatum_fold_eq_foldLetter
#check QuadricRulingGraphLetterOps
#check quadric_rulingLetterSupply_of_graphLetterOps
#check quadric_rulingLetterSupply_of_graphLetterSupply
#check quadric_fold_supply_of_graphLetterOps
#check quadric_fold_mem_span_of_graphLetterOps
#check quadricDatum_liveCapacityChart_of_graphLetterOps
#check canonical_quadric_liaison
#check canonical_quadric_graphLetter_hodgeCompatible
#check canonical_quadric_fold_supply

#print axioms quadricDatum_analytification
#print axioms quadricDatum_middleFiber
#print axioms quadricDatum_zeroFiber
#print axioms quadricDatum_liveFiber
#print axioms quadricDatum_deadFiber
#print axioms quadricHodgeDataC_cycleClass_live
#print axioms quadricDatum_cycleClass_seedA
#print axioms quadricDatum_cycleClass_seedB
#print axioms quadricDatum_cycleClass_seed
#print axioms quadricDatum_sector_criterion
#print axioms quadricDatum_liaison
#print axioms quadricDatum_liaison_middle
#print axioms quadricDatum_liaison_zero
#print axioms quadricDatum_graphLetter_hodgeCompatible
#print axioms quadricDatum_involution_graphLetter_hodgeCompatible
#print axioms quadricDatum_swapLetter_hodgeCompatible
#print axioms quadricDatum_fold_eq_foldLetter
#print axioms quadric_rulingLetterSupply_of_graphLetterOps
#print axioms quadric_rulingLetterSupply_of_graphLetterSupply
#print axioms quadric_fold_supply_of_graphLetterOps
#print axioms quadric_fold_mem_span_of_graphLetterOps
#print axioms quadricDatum_liveCapacityChart_of_graphLetterOps
#print axioms canonical_quadric_liaison
#print axioms canonical_quadric_graphLetter_hodgeCompatible
#print axioms canonical_quadric_fold_supply

end GSTQuadricGraphLetters

end -- noncomputable section

/-!
MODULE STATUS (R6-E08 — the quadric graph-letter liaison; the ruling graph's
letter supply at the quadric world).

THE QUADRIC WORLD'S ROW of the W6-G per-world liaison table is LANDED:

| World (datum) | Row | Mechanism | Premises |
|---|---|---|---|
| quadric, weight 0 | `quadricDatum_liaison_zero` | the weight-0 fiber is `⊤` (the artery) | NONE |
| quadric, middle weight `m` (the ruling chart) | `quadricDatum_liaison_middle` | ALGEBRAIC GENERATION: the middle fiber is the span of the two ruling classes and `class Z_A = α`, `class Z_B = β` (the Route C seed equations through the seed-swap gate) | the datum's own construction inputs |
| quadric, live weights `0 < p ≤ 2m`, `p ≠ m` | `quadricDatum_liaison` | algebraic generation: the fiber is the span of `κ p` and `class (Z p) = κ p` | NONE beyond the datum's inputs |
| quadric, dead weights `2m < p` | `quadricDatum_liaison` | the dead-fiber engine (the stash `⊥`) | NONE beyond the datum's inputs |

The ruling graph's letters' HodgeCompatible rows follow (every graph letter
at the quadric datum, every spine, every endomorphism, every weight; the
ruling involution's own graph letter at the middle chart; the realized
ruling-swap letter row), and the supply corollary lands: the graph-letter
operator identity `QuadricRulingGraphLetterOps` (WHICH endomorphism's graph
letter acts as `E_{1,0}` — the GL-2 residue, the σ-asymmetry seam) implies
the corpus's named `QuadricRulingLetterSupply` with the compatibility
MANUFACTURED by the derived liaison, hence the quadric fold supply
(`successorFold 1 (quadricRulingBasis …) ∈ SupplySpan`, both spellings) and
the `LiveCapacityChart` assembly at the ruling chart.  The canonical record
rows transport everything along the three wave-11 field identifications
(`hA`/`hbig`/`hcl` — the M1 seam, carried openly); W2-D's supply battery fires
at the quadric world with GL-1 GONE.

THE ONE NAMED SEAM: the operator identity itself — no endomorphism of the
quadric world has graph letter `E_{1,0}` pinned by the corpus (the
σ-asymmetry verdict, GSTQuadricRulingLetterSupply's strike status: only
`a • id + b • swap` operators close unconditionally, and `E_{1,0}` breaks the
involution); the retraction route (`QuadricRulingLetterRealized`) and the
B17 projector-composite route are the other faces of the same operator demand.
This module closes the COMPATIBILITY half and hands the OPERATOR half forward.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms, no
`native_decide`; the expected axiom set of every receipt above is
`[propext, Classical.choice, Quot.sound]` together with the consumed corpus
theorems' own sets.

REGISTRATION NOTE (the push protocol): register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTQuadricGraphLetters"` to the roots list
at lakefile.toml — the append point follows `"GSTGraphLetterLiaisonModelWorlds"`)
and regenerate the module inventory (scripts/gst-proof/import-map.py) in the
SAME commit.  The import cone is the single registered root
`GSTGraphLetterLiaisonModelWorlds` (root-to-root import, the corpus's own
green pattern) — it already carries the whole quadric cone
(GSTQuadricSupplyDischarge → GSTQuadricFinalAssembly → GSTQuadricRulingWordRouteC,
GSTQuadricHodgeData, GSTQuadricRulingInvolution, GSTQuadricRulingAction, …)
and the W2-D supply battery (GSTCanonicalGraphLetterSupply,
GSTFiniteLineShiftSupply); no banned module, no cycle.
-/
