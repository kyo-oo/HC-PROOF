/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# SWARM W2-2 — THE FINITE-LINE CAPACITY CHART (DRAFT MODULE)

The three world-system rows for the terminal weapon
`GSTCardinalTernaryGeometryReturn.GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:393-422) at the finite-line weight-`1`
chart `(V, data, p, b, n) := (finiteLineWorld M, lineDatum M ω, 1,
lineOneBasis M ω hω, M - 1)` (GSTFiniteLineChartBasis.lean:480-487).

Design receipts: `/home/z/my-project/swarm-receipts/W1-A3.md` (the non-circular
returnLaw) and `/home/z/my-project/swarm-receipts/W1-A6.md` (the capacity
bound).  Every moving part below is a composition of CI-green corpus pieces;
ZERO `sorry`, ZERO `admit`, ZERO new axioms.

## The world system (W1-A3 §4.1, W1-A6 §5)

```
S      := Unit
J      := GSTLiveChartCollapse.emptyWorlds Unit     (negligible := (· = ∅))
n      := M - 1                                     (NeZero M)
b      := lineOneBasis M ω hω                       (wave-20 basis, Fin (M-1+1))
U      := fun _ : Unit => ⊤                          (full-fiber constant family)
```

## The three rows delivered

* **ROW 1 — CHART ALGEBRAICITY (the returnLaw content).**  Every honest
  weight-one source class `lineOneClass M ω i` is DEFEQ a genuine
  codimension-`1` point-cycle class (`finiteLineSourceOne M i` IS
  `codimensionPointCycle (finiteLineWorld M).X 1 ⟨lineClosedPointAt M i, _⟩`
  by `rfl`, GSTFiniteLinePrimitiveXSourceFamilies.lean:145-148), hence lies in
  the atomic span `pointCycleClassSpan`; the fiber-span receipt
  `lineOneFiber_eq_span` (GSTFiniteLineChartBasis.lean:208-225) then gives the
  chart-level Hodge statement `ChartHodgeStatement`, which
  `chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top`
  (GSTStratificationGate.lean:263) converts to
  `AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 1 = ⊤`.
  Chain: `lineOne_pointCycleClass_mem` → `lineOne_chartHodgeStatement` →
  `lineOneAlgebraicHodgeSubspace_eq_top`.  NOT CIRCULAR: the weight-`1`
  bigrading of `lineDatum` is *defined* as the span of the honest closed-point
  classes (the `spanBigrading` construction), so the algebraicity is inherited
  from the datum's own construction — nothing is assumed (W1-A3 Part 4.2).
* **ROW 2 — THE RADIX CAPACITY ROWS.**  The radix-`q` twins of the certified
  ternary `constant_top_labels` / `constant_top_capacity_count` /
  `constant_top_capacity_count_lt` (GSTFiniteWorldCapacityChart.lean:121-173):
  at `J := emptyWorlds Unit` and the constant-`⊤` family, ALL `q ^ M` radix
  labels are recurrent (`nativeRadixSpace_of_top`, GSTCardinalMixedRadix
  Capacity.lean:197 — NeZero only, no primality), the exact count is
  `q ^ (n+1)` (Equiv + `Nat.card_congr` + `Fintype.card_pi` + `ZMod.card`),
  and `q ^ n < q ^ (n+1)` for prime `q` (`Nat.pow_lt_pow_right`).  Chart rows:
  `lineOne_radix_capacity_count` (`= q ^ M`) and `lineOne_prime_recurrent_
  capacity` (`q ^ (M-1) < …`).
* **ROW 3 — THE WORLD-SYSTEM RETURNLAW ROW.**  At `U := fun _ => ⊤` with
  `emptyWorlds`, the supporting world set `{s | x ∈ ⊤}` is `univ ≠ ∅`, hence
  never negligible, so the return law reduces EXACTLY to
  `x ∈ AlgebraicHodgeSubspace … 1` — which ROW 1 proves is `⊤`-membership.
  Clone of `finite_chart_return_law` (GSTFiniteWorldCapacityChart.lean:285-298).

## Honesty ledger (W1-A3 §4.5, W1-A6 §7)

1. The successor-fold operator supply (the weapon's `hT` conjunct) is NOT
   claimed: it is the off-diagonal letter front (GSTFiniteLineChartBasis.lean
   footer :985-1009, routes (a) the component-subscheme cascade, (b) the
   residue-field route).  It enters the assembled rows below ONLY as an
   explicit hypothesis, never as a `sorry`.
2. The family packaging (a `GSTHodgeProofSpine.HodgeDataFamily` `data` with
   `data (finiteLineWorld M)` identified with `lineDatum M ω`) is NOT claimed;
   the C-1 finiteness transport it needs is already green
   (`anyDatum_chart_finiteness`, GSTFiniteLineChartBasis.lean:770-807).
3. Weight `0` twin rows (through `lineZeroFiber_eq_span` and
   `finiteLineSourceZero`) are unconditional and left to a sibling lane — this
   module carries only the weight-`1` chart.

REGISTRATION NOTE (on CI integration): copy into the carrier as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTFiniteLineCapacityChart"` to the roots
list at lakefile.toml) and regenerate the module inventory
(scripts/gst-proof/import-map.py) in the SAME commit.  The import cone adds
only existing registered roots (GSTFiniteLineChartBasis,
GSTFiniteLinePrimitiveXSourceFamilies, GSTClassicalHodgeAtomicSpan,
GSTStratificationGate, GSTClassicalHodgeRankFreeArsenalIrreducibility,
GSTCardinalMixedRadixCapacity, GSTLiveChartCollapse,
GSTFiniteWorldCapacityChart) — no banned module, no cycle.
-/

import Mathlib
import GSTFiniteLineChartBasis
import GSTFiniteLinePrimitiveXSourceFamilies
import GSTClassicalHodgeAtomicSpan
import GSTStratificationGate
import GSTClassicalHodgeRankFreeArsenalIrreducibility
import GSTCardinalMixedRadixCapacity
import GSTLiveChartCollapse
import GSTFiniteWorldCapacityChart

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTStratificationGate
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryCapacity
open GSTCardinalTernaryGeometryReturn
open GSTCardinalMixedRadixCapacity
open GSTFiniteWorldCapacityChart
open GSTSphereUnionComponents
open GSTFiniteLineOverBase
open GSTFiniteLinePointAlgebra
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePrimitiveXSource
open GSTFiniteLineChartBasis

namespace GSTFiniteLineCapacityChart

/-! ## §1 Row 1 — chart algebraicity at the finite-line weight-`1` chart -/

/-- **ROW 1, STEP 1: every honest weight-one source class is a genuine
codimension-`1` point-cycle class.**  The `i`-th line's closed-point source
cycle `finiteLineSourceOne M i` is DEFEQ the unit codimension-`1` point cycle
at `lineClosedPointAt M i` (its definition IS that cycle,
GSTFiniteLinePrimitiveXSourceFamilies.lean:145-148), so its class
`lineOneClass M ω i` is a `pointCycleClassSet 1` element by `rfl`, hence a
member of the atomic span `pointCycleClassSpan`
(GSTClassicalHodgeAtomicSpan.lean:40-51).  This is the honest algebraicity
atom: the source cycles are literally unit point cycles. -/
theorem lineOne_pointCycleClass_mem (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (i : Fin M) :
    lineOneClass M ω i ∈
      pointCycleClassSpan 1 ((lineDatum M ω).cycleClass 1) := by
  -- `finiteLineSourceOne M i = codimensionPointCycle (finiteLineWorld M).X 1
  --   ⟨lineClosedPointAt M i, lineClosedPointAt_coheight M i⟩` DEFEQ (rfl),
  --   and `lineOneClass M ω i` is by definition the class of that cycle
  --   (an `abbrev`, GSTFiniteLineChartBasis.lean:200-203).
  have hmem : lineOneClass M ω i ∈
      pointCycleClassSet 1 ((lineDatum M ω).cycleClass 1) :=
    ⟨⟨lineClosedPointAt M i, lineClosedPointAt_coheight M i⟩, rfl⟩
  exact Submodule.subset_span hmem

/-- **ROW 1, STEP 2: the chart-level Hodge statement at the finite-line
weight-`1` chart.**  The weight-`1` rational Hodge fiber of the honest line
datum is EXACTLY the span of the honest closed-point source classes
(`lineOneFiber_eq_span`, GSTFiniteLineChartBasis.lean:208-225 — the bigrading
was CONSTRUCTED as the span bigrading of the honest point classes), each of
which is a genuine point-cycle class (`lineOne_pointCycleClass_mem`), and the
atomic span sits inside the full cycle-class range unconditionally
(`pointCycleClassSpan_le_cycleClass_range`,
GSTClassicalHodgeAtomicSpan.lean:105-108).  Hence every rational `(1,1)`
class of the chart is the class of an actual codimension-`1` cycle. -/
theorem lineOne_chartHodgeStatement (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ChartHodgeStatement (finiteLineWorld M) (lineDatum M ω) 1 := by
  show rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 1) ≤
    LinearMap.range ((lineDatum M ω).cycleClass 1)
  rw [lineOneFiber_eq_span M ω]
  refine Submodule.span_le.mpr ?_
  intro y hy
  rcases Set.mem_range.mp hy with ⟨i, rfl⟩
  -- FALLBACK for CI (direct range witness, one defeq only):
  --   exact ⟨finiteLineSourceOne M i, rfl⟩
  exact (pointCycleClassSpan_le_cycleClass_range 1 ((lineDatum M ω).cycleClass 1))
    (lineOne_pointCycleClass_mem M ω i)

/-- **ROW 1, STEP 3: chart-level algebraicity (the returnLaw content).**
Through `chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top`
(GSTStratificationGate.lean:263-267), the chart-level Hodge statement is
exactly `AlgebraicHodgeSubspace = ⊤`: every rational `(1,1)` class of the
chart is algebraic.  At the honest line datum this is UNCONDITIONAL — the
content reduces to the three certified pieces `lineOneFiber_eq_span` +
`finiteLineSourceOne = codimensionPointCycle …` + the atomic-span bridge, so
no unproven Hodge-theoretic identification is smuggled in (W1-A3 §4.2). -/
theorem lineOneAlgebraicHodgeSubspace_eq_top (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 1 = ⊤ :=
  (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top (finiteLineWorld M)
    (lineDatum M ω) 1).mp (lineOne_chartHodgeStatement M ω)

/-! ## §2 Row 2 (generic) — the radix-`q` capacity rows at a top constant family -/

section RadixRows

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- **ROW 2, STEP 1 (generic): ALL RADIX-`q` RESIDUE PATTERNS ARE RECURRENT AT
A TOP CONSTANT FAMILY.**  With the coarsest legitimate negligible-world
structure (`emptyWorlds Unit`: only the empty world set is negligible) and
the constant world family `U s = ⊤` on a full-fiber submodule, every radix
label `v : Fin (n+1) → ZMod q` is recurrent: the native radix space of the
top submodule is the whole label space (`nativeRadixSpace_of_top`,
GSTCardinalMixedRadixCapacity.lean:197-205 — `NeZero q` only, NO primality),
so each label's supporting world set is the nonempty single world, and
`emptyWorlds` calls exactly `∅` negligible.  The radix-`q` twin of
`constant_top_labels` (GSTFiniteWorldCapacityChart.lean:121-144), with no
`nativeResidueSpace_eq_radix` bridge needed — `radixRecurrentLabels` already
reads `nativeRadixSpace`. -/
theorem radix_constant_top_labels {n : ℕ} (q : ℕ) [NeZero q]
    (b : Module.Basis (Fin (n + 1)) ℚ W) :
    radixRecurrentLabels q (emptyWorlds Unit).negligible b
      (fun _ : Unit => (⊤ : Submodule ℚ W)) = Set.univ := by
  have htop : nativeRadixSpace q b (⊤ : Submodule ℚ W) = ⊤ :=
    nativeRadixSpace_of_top q b
  have hres : ∀ v : Fin (n + 1) → ZMod q,
      v ∈ nativeRadixSpace q b (⊤ : Submodule ℚ W) := by
    intro v
    rw [htop]
    exact Submodule.mem_top
  ext v
  constructor
  · intro _
    exact Set.mem_univ v
  · intro _
    show ¬ (emptyWorlds Unit).negligible
      {s : Unit | v ∈ nativeRadixSpace q b
        ((fun _ : Unit => (⊤ : Submodule ℚ W)) s)}
    intro hneg
    change {s : Unit | v ∈ nativeRadixSpace q b
      ((fun _ : Unit => (⊤ : Submodule ℚ W)) s)} = ∅ at hneg
    have hm : () ∈ {s : Unit | v ∈ nativeRadixSpace q b
        ((fun _ : Unit => (⊤ : Submodule ℚ W)) s)} := hres v
    rw [hneg] at hm
    exact absurd hm (by simp)

/-- **ROW 2, STEP 2 (generic): THE EXACT CAPACITY COUNT AT A TOP CONSTANT
FAMILY.**  The recurrent-label population of `radix_constant_top_labels` is
the entire label space `Fin (n+1) → ZMod q`, so its cardinality is exactly
`q ^ (n+1)` — one full radix digit above the proper-subspace capacity
`q ^ n` of `prime_capacity` (GSTCardinalMixedRadixCapacity.lean:165).  The
radix-`q` twin of `constant_top_capacity_count`
(GSTFiniteWorldCapacityChart.lean:150-166): the explicit `Equiv` with the
full Fintype label space, `Nat.card_congr`,
`Nat.card_eq_fintype_card` + `Fintype.card_pi` + `ZMod.card` +
`Finset.prod_const`. -/
theorem radix_constant_top_capacity_count {n : ℕ} (q : ℕ) [NeZero q]
    (b : Module.Basis (Fin (n + 1)) ℚ W) :
    Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible b
      (fun _ : Unit => (⊤ : Submodule ℚ W))) = q ^ (n + 1) := by
  have hmem : ∀ v : Fin (n + 1) → ZMod q,
      v ∈ radixRecurrentLabels q (emptyWorlds Unit).negligible b
        (fun _ : Unit => (⊤ : Submodule ℚ W)) := by
    intro v
    rw [radix_constant_top_labels q b]
    exact Set.mem_univ v
  let e : (Fin (n + 1) → ZMod q) ≃
      radixRecurrentLabels q (emptyWorlds Unit).negligible b
        (fun _ : Unit => (⊤ : Submodule ℚ W)) :=
    { toFun := fun v => ⟨v, hmem v⟩
      invFun := fun v => v.1
      left_inv := fun v => rfl
      right_inv := fun v => Subtype.ext rfl }
  rw [← Nat.card_congr e]
  -- FALLBACK for CI (the `prime_capacity` counting idiom,
  -- GSTCardinalMixedRadixCapacity.lean:174): derive via
  -- `Module.card_eq_pow_finrank (K := ZMod q)` + `ZMod.card`.
  simp [Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card, Finset.prod_const]

/-- **ROW 2, STEP 3 (generic): THE STRICT RADIX CAPACITY COUNT AT PRIME
`q`.**  `q ^ n < q ^ (n+1)` by one radix digit — needs only `1 < q` (from
`Nat.Prime q`) and `n < n+1`.  The radix-`q` twin of
`constant_top_capacity_count_lt` (GSTFiniteWorldCapacityChart.lean:169-173),
the capacity conjunct of the weapon at ANY chart fed this world system. -/
theorem radix_constant_top_capacity_lt {n : ℕ} (q : ℕ) [NeZero q]
    [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n + 1)) ℚ W) :
    q ^ n < Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible b
      (fun _ : Unit => (⊤ : Submodule ℚ W))) := by
  rw [radix_constant_top_capacity_count q b]
  exact Nat.pow_lt_pow_right (Nat.Prime.one_lt (Fact.out : Nat.Prime q))
    (Nat.lt_succ_self n)

end RadixRows

/-! ## §3 Row 2 at the chart — the radix capacity rows on the weight-one line basis -/

/-- **THE EXACT RADIX CAPACITY COUNT AT THE FINITE-LINE WEIGHT-`1` CHART.**
On the wave-20 point-class basis `lineOneBasis M ω hω : Module.Basis
(Fin (M-1+1)) ℚ (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)`
(the weapon's existential instantiates `n := M - 1` by `rfl` on `M-1+1`), the
full-fiber world family carries ALL `q ^ M` radix labels. -/
theorem lineOne_radix_capacity_count (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [NeZero q] :
    Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible
      (lineOneBasis M ω hω)
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)))) = q ^ M := by
  have hM : 0 < M := Nat.pos_of_neZero M
  have hidx : M - 1 + 1 = M := by omega
  rw [radix_constant_top_capacity_count q (lineOneBasis M ω hω), hidx]

/-- **ROW 2 AT THE CHART: THE STRICT PRIME RECURRENT CAPACITY (the weapon's
`hcap` conjunct).**  `q ^ (M-1) < q ^ M`: the recurrent population exceeds
the `prime_capacity` ceiling by exactly one radix digit.  Needs only
`1 < q` (primality) and `NeZero M`; `M ≥ 2` is additionally available for
the non-monogenicity pin (`lineOne_capacity_forced`,
GSTFiniteLineChartBasis.lean:699) but is NOT needed here (W1-A6 §5.4). -/
theorem lineOne_prime_recurrent_capacity (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)] :
    q ^ (M - 1) < Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible
      (lineOneBasis M ω hω)
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)))) := by
  rw [lineOne_radix_capacity_count M ω hω q]
  exact Nat.pow_lt_pow_right (Nat.Prime.one_lt (Fact.out : Nat.Prime q))
    (by have := Nat.pos_of_neZero M; omega)

/-! ## §4 Row 3 — the world-system returnLaw row at `U := fun _ => ⊤` -/

/-- **ROW 3, HONEST-CONTENT ROW: THE SUPPORTING WORLD SET IS NEVER
NEGLIGIBLE.**  At the full-fiber constant family on the single `Unit` world,
every class's supporting world set `{s | x ∈ ⊤}` is nonempty, hence not
`emptyWorlds`-negligible (`negligible X ↔ X = ∅`).  This documents that ROW 3
is NOT vacuous: the return law's premise holds for every class, so the law
reduces exactly to chart-level algebraicity (W1-A3 Part 3(a)). -/
theorem lineOne_world_support_nonnegligible (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (x : ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1) :
    ¬ (emptyWorlds Unit).negligible
      {s : Unit | x ∈ (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))) s} := by
  intro hneg
  change {s : Unit | x ∈ (fun _ : Unit => (⊤ : Submodule ℚ
    (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))) s} = ∅ at hneg
  -- Twin idiom (GSTFiniteWorldCapacityChart.lean:128-142, BUILT-green at
  -- f10a30f): pin the genuine Submodule-membership `x ∈ ⊤` with every type
  -- argument concrete FIRST, then feed that term into the world-set
  -- membership `have` through the setOf-beta defeq (`() ∈ {s | x ∈ U s}`
  -- unfolds to `x ∈ U ()`).  Feeding `Submodule.mem_top` directly at the
  -- Set-membership type unifies `M := Unit` from the element `()` and leaves
  -- the `Module ?R Unit` instance search stuck — the f10a30f :341:4 verdict.
  have htopx : x ∈ (⊤ : Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)) :=
    Submodule.mem_top
  have hm : () ∈ {s : Unit | x ∈ (fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))) s} := htopx
  rw [hneg] at hm
  exact absurd hm (by simp)

/-- **ROW 3: THE ARITHMETIC WORLDTRACE RETURN LAW (the weapon's `hdesc`
conjunct) AT THE FINITE-LINE WEIGHT-`1` CHART.**  With the single world
`Unit`, the coarsest negligible-world structure, and the full-fiber world
family `U s = ⊤` on the line chart, every class returned non-negligibly often
(i.e. every class whatsoever, by `lineOne_world_support_nonnegligible`) is
algebraic: the world-system content of the return law is EXACTLY the
chart-level Hodge statement `lineOneAlgebraicHodgeSubspace_eq_top` — the
non-circular theorem of ROW 1 (W1-A3 §4.3; clone of `finite_chart_return_law`,
GSTFiniteWorldCapacityChart.lean:285-298). -/
theorem lineOne_returnLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    ∀ x : ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1,
      ¬ (emptyWorlds Unit).negligible
        {s : Unit | x ∈ (fun _ : Unit => (⊤ : Submodule ℚ
          (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1))) s} →
        x ∈ AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 1 := by
  intro x _
  rw [lineOneAlgebraicHodgeSubspace_eq_top M ω hω]
  exact Submodule.mem_top

/-! ## §5 The assembled world-system rows (the letter supply enters as a
named hypothesis — never as a `sorry`) -/

/-- **MISSING LEMMA (THE ONE REMAINING PER-CHART INPUT, named precisely).**
The successor-fold operator supply at the finite-line weight-`1` chart — the
off-diagonal letter front (W1-A3 §4.5, W1-A6 §7.3, the
GSTFiniteLineChartBasis.lean footer :985-1009 "NAMED NEXT STRIKES"):

```
theorem lineOne_fold_supply (M : ℕ) [NeZero M] (hM : 2 ≤ M)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))
```

The fold is the nilpotent matrix-unit sum `∑ E_{j+1,j}`; every
currently-certified letter family (rotation graph, diagonal,
constant-endomorphism graphs) spans only the equal-column-sum matrices, and
the fold's column sums are `1` vs `0` — outside that span.  The two designed
construction routes: (a) the component-subscheme cascade (the block closed
immersion `e_c : ℙ¹ ⟶ (finiteLineWorld M).X` through `IsZariskiLocalAtTarget.
of_iSup_eq_top` + the GSTFiniteLinePointAlgebra block-quotient algebra; the
pair correspondence `(e_c, const)` with the constant leg through a complex
point, `GSTGeometricRealizationStage2F:51`); (b) the residue-field route
(`[κ(x) : ℂ] = 1` at closed points, uncertified in Mathlib).  The substrate
algebra is `wave67_C2_chart_battle.lean`'s `linePartner`/`blockEval`. -/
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
      q ^ n < Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible
        b U) ∧
      successorFold n b b.coord ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
              (lineDatum M ω) 1 // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2)) :=
  ⟨M - 1, lineOneBasis M ω hω,
    fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)),
    lineOne_returnLaw M ω hω, lineOne_prime_recurrent_capacity M ω hω q, hT⟩

/-- **THE TERNARY LIVE-CAPACITY-CHART PACKAGING AT THE FINITE-LINE WEIGHT-`1`
CHART (given the letter supply).**  Chart-level algebraicity (ROW 1) plus the
successor-fold supply give the full ternary `LiveCapacityChart` existential at
this chart with `S := Unit`, `J := emptyWorlds Unit`, `n := M-1`,
`b := lineOneBasis M ω hω`, `U := fun _ => ⊤` — the finite-line twin of
`finite_world_live_capacity_chart` (GSTFiniteWorldCapacityChart.lean:348-361),
here at the FIRST positive-weight non-monogenic chart of the corpus. -/
theorem lineOne_liveCapacityChart_of_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hT : successorFold (M - 1) (lineOneBasis M ω hω)
        (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 1 :=
  liveCapacityChart_of_algebraic_top_and_supply (finiteLineWorld M)
    (lineDatum M ω) 1 (M - 1) (lineOneBasis M ω hω)
    (lineOneAlgebraicHodgeSubspace_eq_top M ω hω) hT

/-! ## §6 The remaining packaging gap (named, NOT claimed here)

Feeding `finiteLine_one_live_capacity_row` into
`GSTHypothesis_of_prime_recurrent_capacity` (GSTCardinalTernaryGeometry
Return.lean:393-422) requires a `GSTHodgeProofSpine.HodgeDataFamily` `data`
with `data (finiteLineWorld M)` identified with `lineDatum M ω`, so that the
weapon's `∀ V p` hypothesis can be fed at `V := finiteLineWorld M`,
`p := 1` with `b := lineOneBasis M ω hω` (the C-1 finiteness premise is
ALREADY discharged there: `anyDatum_chart_finiteness`,
GSTFiniteLineChartBasis.lean:770-807, whose weight-`1` row is `Or.inr
⟨M - 1, ⟨lineOneBasis M ω hω⟩⟩`; and `canonical_finiteLine_chart_finiteness`,
:818-824, at the canonical genuine family).  The dead weights `p ≥ 2` at
this world are `lineDeadFiber_subsingleton` (GSTFiniteLineChartBasis.lean:725,
used at :807).  Weight `0` is the `lineZeroBasis` twin of everything above
(`finiteLineSourceZero` is a codimension-`0` point cycle, so the weight-`0`
chart Hodge statement is unconditional — W1-A3 §4.6).  With the
`lineOne_fold_supply` gap of §5 discharged, that packaging closes the
chart's disjunct-II row of the weapon.
-/

end GSTFiniteLineCapacityChart

end -- noncomputable section
