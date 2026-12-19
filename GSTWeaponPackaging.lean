/-
Copyright (c) 2026. The HC-Proof campaign. All rights reserved.

# W1-F — THE §6 WEAPON PACKAGING: THE FINITE-LINE CHART ROW FED INTO THE
# TERMINAL WEAPON `GSTHypothesis_of_prime_recurrent_capacity`

The §6 packaging of `GSTFiniteLineCapacityChart.lean:442-459`: feed the
finite-line chart row into the family weapon
`GSTCardinalTernaryGeometryReturn.GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:393-422). The weapon consumes, for a
`GSTHodgeProofSpine.HodgeDataFamily` `data`, a per-chart hypothesis

  ∀ V p, Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
    ∃ n b U, (descent) ∧ q ^ n < card (radixRecurrentLabels …) ∧
      successorFold n b b.coord ∈ span (hodgeOperators of the
      Hodge-compatible realized letters)

and returns `GSTHodgeProofSpine.GSTHypothesis data`. This module CONSTRUCTS the
`finiteLineWorld M` rows of that hypothesis from the corpus's green pieces:

* weight `1` — the corpus row `finiteLine_one_live_capacity_row`
  (GSTFiniteLineCapacityChart.lean:394-420), its ONLY non-green input being the
  fold supply `hT1` (the campaign's named missing lemma, §5 of that module —
  it enters here as an explicit hypothesis, never as anything else);
* weight `0` — the `lineZeroBasis` twin of everything above, CONSTRUCTED here
  in full: the chart-level Hodge statement (the generic-point atoms are
  literal codimension-`0` point cycles, so the statement is unconditional),
  the radix-`q` capacity rows, the return law, and the assembled live row; its
  ONLY non-green input is the weight-`0` fold supply `hT0` (the twin supply);
* weights `p ≥ 2` — the dead-chart disjunct, `lineDeadFiber_subsingleton`
  (GSTFiniteLineChartBasis.lean:725-746);
* `M = 1` — BOTH fold supplies are green: the fold at index `0` is the zero
  operator (`line_fold_zero_eq`), and zero lies in every span. The `M = 1`
  corollary of the main theorem carries NO supply hypothesis at all.

The family layer: `linePatchedFamily` (§4) is a CONSTRUCTED family whose value
at `finiteLineWorld M` IS `lineDatum M ω` (a theorem, not a premise) and whose
value at every other world is the base family's; the main packaging theorem is
stated for an arbitrary `data` under the datum identification
`hdata : data (finiteLineWorld M) = lineDatum M ω` (the exact premise §6
names), so both the patched constructor and the canonical family (under its
field identifications) instantiate it.

Every moving part is a composition of CI-green corpus pieces. ZERO placeholder
tokens, ZERO kernel-bridging tactics, ZERO new axioms; the expected axiom set
of every receipt below is `[propext, Classical.choice, Quot.sound]`.

## The world system

The weapon fixes ONE negligible-world structure `(S, J)` for its whole `∀ V p`
hypothesis. This packaging runs at the corpus's coarsest legitimate system
`S := Unit`, `J := emptyWorlds Unit` (GSTLiveChartCollapse.lean:105-121) — the
system of every certified collapse row in the corpus
(`liveCapacityChart_of_algebraic_top_and_supply`,
GSTFiniteWorldCapacityChart.lean:230-244). Off-line-world rows must therefore
realize on the same single-world system; that is a constraint on the residual
hypothesis `hoff`, recorded in the lane notes.

REGISTRATION NOTE (on CI integration): copy into the carrier as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTWeaponPackaging"` to the roots list at
lakefile.toml) and regenerate the module inventory
(scripts/gst-proof/import-map.py) in the SAME commit. The import cone adds
only existing registered roots (GSTFiniteLineCapacityChart,
GSTCardinalTernaryGeometryReturn, GSTCanonicalGenuineFamily,
GSTHodgeProofSpine) — no banned module, no cycle.
-/

import Mathlib
import GSTFiniteLineCapacityChart
import GSTCardinalTernaryGeometryReturn
import GSTCanonicalGenuineFamily
import GSTHodgeProofSpine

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
open GSTHilbertFamilyReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryCapacity
open GSTCardinalMixedRadixCapacity
open GSTFiniteWorldCapacityChart
open GSTSphereUnionComponents
open GSTFiniteLineOverBase
open GSTFiniteLinePointAlgebra
open GSTFiniteLinePrimitiveXSource
open GSTFiniteLineChartBasis
open GSTFiniteLineCapacityChart

namespace GSTWeaponPackaging

/-! ## §1 The weight-`0` twin rows at the finite-line chart

The `lineZeroBasis` twin of the weight-`1` rows of
`GSTFiniteLineCapacityChart` (§§1-5 there), constructed in full. Weight `0`
needs no liveness fence: the weight-`0` datum never touches the sphere class
(`lineZeroBasis` is unconditional, GSTFiniteLineChartBasis.lean:513-519). -/

/-- **ROW 0, STEP 1: every weight-zero source class is a genuine
codimension-`0` point-cycle class.**  The `i`-th line's generic-point source
cycle `finiteLineSourceZero M i` IS the unit codimension-`0` point cycle at
`lineGenericPoint M i` (its definition is that cycle,
GSTFiniteLinePrimitiveXSourceFamilies.lean:137-140), so its class
`lineZeroClass M ω i` is a `pointCycleClassSet 0` element by `rfl`, hence a
member of the atomic span `pointCycleClassSpan`
(GSTClassicalHodgeAtomicSpan.lean:40-51).  The verbatim weight-`0` twin of
`lineOne_pointCycleClass_mem` (GSTFiniteLineCapacityChart.lean:142-153). -/
theorem lineZero_pointCycleClass_mem (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (i : Fin M) :
    lineZeroClass M ω i ∈
      pointCycleClassSpan 0 ((lineDatum M ω).cycleClass 0) := by
  -- `finiteLineSourceZero M i = codimensionPointCycle (finiteLineWorld M).X 0
  --   ⟨lineGenericPoint M i, lineGenericPoint_coheight M i⟩` by unfolding
  --   (GSTFiniteLinePrimitiveXSourceFamilies.lean:137-140), and
  --   `lineZeroClass M ω i` is by definition the class of that cycle
  --   (an `abbrev`, GSTFiniteLineChartBasis.lean:193-196).
  have hmem : lineZeroClass M ω i ∈
      pointCycleClassSet 0 ((lineDatum M ω).cycleClass 0) :=
    ⟨⟨lineGenericPoint M i, lineGenericPoint_coheight M i⟩, rfl⟩
  exact Submodule.subset_span hmem

/-- **ROW 0, STEP 2: the chart-level Hodge statement at weight `0`.**  The
weight-`0` rational Hodge fiber of the line datum is EXACTLY the span of the
component source classes (`lineZeroFiber_eq_span`,
GSTFiniteLineChartBasis.lean:249-265 — the degree-`0` top law plus the
certified component span), each of which is a genuine point-cycle class
(`lineZero_pointCycleClass_mem`), and the atomic span sits inside the full
cycle-class range unconditionally
(`pointCycleClassSpan_le_cycleClass_range`,
GSTClassicalHodgeAtomicSpan.lean:105-108).  UNCONDITIONAL — the verbatim
weight-`0` twin of `lineOne_chartHodgeStatement`
(GSTFiniteLineCapacityChart.lean:165-177). -/
theorem lineZero_chartHodgeStatement (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ChartHodgeStatement (finiteLineWorld M) (lineDatum M ω) 0 := by
  show rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 0) ≤
    LinearMap.range ((lineDatum M ω).cycleClass 0)
  rw [lineZeroFiber_eq_span M ω]
  refine Submodule.span_le.mpr ?_
  intro y hy
  rcases Set.mem_range.mp hy with ⟨i, rfl⟩
  -- FALLBACK for CI (direct range witness, one defeq only):
  --   exact (LinearMap.mem_range).mpr ⟨finiteLineSourceZero M i, rfl⟩
  exact (pointCycleClassSpan_le_cycleClass_range 0 ((lineDatum M ω).cycleClass 0))
    (lineZero_pointCycleClass_mem M ω i)

/-- **ROW 0, STEP 3: weight-`0` chart-level algebraicity.**  Through
`chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top`
(GSTStratificationGate.lean:263-267): the weight-`0` algebraic Hodge subspace
of the line chart is the whole fiber.  UNCONDITIONAL — the twin of
`lineOneAlgebraicHodgeSubspace_eq_top`
(GSTFiniteLineCapacityChart.lean:187-191), with the liveness fence deleted
(weight `0` never touches the sphere class). -/
theorem lineZeroAlgebraicHodgeSubspace_eq_top (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 0 = ⊤ :=
  (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top (finiteLineWorld M)
    (lineDatum M ω) 0).mp (lineZero_chartHodgeStatement M ω)

/-- **ROW 0, CAPACITY: the exact radix capacity count at weight `0`.**  On the
component-class basis `lineZeroBasis M ω : Module.Basis (Fin (M-1+1)) ℚ
(ClassicalHodgeFiber … 0)` and the full-fiber constant world family, ALL
`q ^ M` radix labels are recurrent — the generic engine
`radix_constant_top_capacity_count` (GSTFiniteLineCapacityChart.lean:248-269)
instantiated at the weight-`0` fiber.  The twin of
`lineOne_radix_capacity_count` (:294-303). -/
theorem lineZero_radix_capacity_count (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (q : ℕ) [NeZero q] :
    Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible
      (lineZeroBasis M ω)
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0)))) = q ^ M := by
  have hM : 0 < M := Nat.pos_of_neZero M
  have hidx : M - 1 + 1 = M := by omega
  rw [radix_constant_top_capacity_count q (lineZeroBasis M ω), hidx]

/-- **ROW 0, CAPACITY: the strict prime recurrent capacity at weight `0`**
(the weapon's `hcap` conjunct at the weight-`0` chart).  `q ^ (M-1) < q ^ M`:
one radix digit, primality only.  The twin of
`lineOne_prime_recurrent_capacity` (GSTFiniteLineCapacityChart.lean:311-320). -/
theorem lineZero_prime_recurrent_capacity (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (q : ℕ) [Fact (Nat.Prime q)] :
    q ^ (M - 1) < Nat.card (radixRecurrentLabels q (emptyWorlds Unit).negligible
      (lineZeroBasis M ω)
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0)))) := by
  rw [lineZero_radix_capacity_count M ω q]
  exact Nat.pow_lt_pow_right (Nat.Prime.one_lt (Fact.out : Nat.Prime q))
    (by have := Nat.pos_of_neZero M; omega)

/-- **ROW 0, RETURN LAW (the weapon's `hdesc` conjunct at weight `0`).**  With
the single world `Unit`, the coarsest negligible-world structure, and the
full-fiber family `U s = ⊤`, every class is returned non-negligibly often,
and every class is algebraic by `lineZeroAlgebraicHodgeSubspace_eq_top`.  The
twin of `lineOne_returnLaw` (GSTFiniteLineCapacityChart.lean:354-363),
unconditional. -/
theorem lineZero_returnLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ∀ x : ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0,
      ¬ (emptyWorlds Unit).negligible
        {s : Unit | x ∈ (fun _ : Unit => (⊤ : Submodule ℚ
          (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0))) s} →
        x ∈ AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 0 := by
  intro x _
  rw [lineZeroAlgebraicHodgeSubspace_eq_top M ω]
  exact Submodule.mem_top

/-- **THE WEAPON'S LIVE-ROW DISJUNCT AT ONE CHART.**  The exact ∃-shape of the
hypothesis of `GSTHypothesis_of_prime_recurrent_capacity`
(GSTCardinalTernaryGeometryReturn.lean:396-405), packaged as one name so the
per-world discharge ledger reads chart-by-chart: a finite fiber basis, a
per-world submodule family, the non-negligible-return descent law, the strict
prime-recurrent radix capacity, and the successor-fold operator supply. -/
def PrimeRecurrentCapacityRow {S : Type*} (J : NegligibleWorlds S) (q : ℕ) [NeZero q]
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)),
    (∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} →
        x ∈ AlgebraicHodgeSubspace V H p) ∧
    q ^ n < Nat.card (radixRecurrentLabels q J.negligible b U) ∧
    successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))

/-- **ROW 0 ASSEMBLED: the weapon's live row at the weight-`0` finite-line
chart, given the weight-`0` fold supply.**  The twin of
`finiteLine_one_live_capacity_row` (GSTFiniteLineCapacityChart.lean:394-420):
chart-level algebraicity (ROW 0) plus the component-class basis plus the
capacity rows plus the supply conjunct. -/
theorem lineZero_primeRecurrentCapacityRow (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hT : successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    PrimeRecurrentCapacityRow (emptyWorlds Unit) q
      (finiteLineWorld M) (lineDatum M ω) 0 :=
  ⟨M - 1, lineZeroBasis M ω,
    fun _ : Unit => (⊤ : Submodule ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0)),
    lineZero_returnLaw M ω, lineZero_prime_recurrent_capacity M ω q, hT⟩

/-- **ROW 0, LIVE-CAPACITY-CHART FORM: the ternary `LiveCapacityChart` at the
weight-`0` finite-line chart, given the supply.**  The twin of
`lineOne_liveCapacityChart_of_supply` (GSTFiniteLineCapacityChart.lean:429-440)
through the generic collapse constructor
`liveCapacityChart_of_algebraic_top_and_supply`
(GSTFiniteWorldCapacityChart.lean:230-244). -/
theorem lineZero_liveCapacityChart_of_supply (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hT : successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    LiveCapacityChart (finiteLineWorld M) (lineDatum M ω) 0 :=
  liveCapacityChart_of_algebraic_top_and_supply (finiteLineWorld M)
    (lineDatum M ω) 0 (M - 1) (lineZeroBasis M ω)
    (lineZeroAlgebraicHodgeSubspace_eq_top M ω) hT

/-- **ROW 1 IN WEAPON FORM: the corpus's weight-`1` live row, restated at the
packaging's row name.**  `finiteLine_one_live_capacity_row`
(GSTFiniteLineCapacityChart.lean:394-420) IS the weapon's ∃-shape at
`S := Unit`, `J := emptyWorlds Unit`; the restatement is definitional. -/
theorem lineOne_primeRecurrentCapacityRow (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hT : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    PrimeRecurrentCapacityRow (emptyWorlds Unit) q
      (finiteLineWorld M) (lineDatum M ω) 1 :=
  finiteLine_one_live_capacity_row M ω hω q hT

/-! ## §2 The `M = 1` rows — both fold supplies are green

At `M = 1` the fold index is `0` and the successor fold is the ZERO operator;
zero lies in every span. Both supply conjuncts of the weapon's row are
therefore theorems at `M = 1`, and the packaging closes that chart with NO
supply hypothesis. The fold-zero computation is the local twin of the shift
lane's `fold_zero_eq` (GSTFiniteLineShiftSupply.lean §1; restated here so this
module's import cone carries no draft lane). -/

/-- **THE FOLD AT INDEX `0` IS ZERO.**  The sum defining `successorFold 0`
runs over `Fin 1` and every summand's successor index condition
`i.val + 1 < 0 + 1` is false, so the fold kills every vector. -/
theorem line_fold_zero_eq {B : Type*} [AddCommGroup B] [Module ℚ B]
    (b : Module.Basis (Fin (0 + 1)) ℚ B) :
    successorFold 0 b b.coord = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [successorFold_apply]
  have hno : ∀ i : Fin (0 + 1), ¬ (i.val + 1 < 0 + 1) := by
    intro i
    have := i.isLt
    omega
  simp [hno]

/-- **THE WEIGHT-`1` FOLD SUPPLY AT `M = 1` (GREEN).**  The fold is zero and
zero lies in the letter-operator span — the supply conjunct of the weapon's
weight-`1` row holds unconditionally at the one-line world. -/
theorem lineOne_fold_supply_at_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    successorFold (1 - 1) (lineOneBasis 1 ω hω) (lineOneBasis 1 ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 1)
            (lineDatum 1 ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  have h0 : successorFold (1 - 1) (lineOneBasis 1 ω hω)
      (lineOneBasis 1 ω hω).coord = 0 :=
    line_fold_zero_eq (lineOneBasis 1 ω hω)
  rw [h0]
  exact Submodule.zero_mem _

/-- **THE WEIGHT-`0` FOLD SUPPLY AT `M = 1` (GREEN).**  The weight-`0` twin,
unconditional (no liveness fence at weight `0`). -/
theorem lineZero_fold_supply_at_M_one
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    successorFold (1 - 1) (lineZeroBasis 1 ω) (lineZeroBasis 1 ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld 1)
            (lineDatum 1 ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  have h0 : successorFold (1 - 1) (lineZeroBasis 1 ω)
      (lineZeroBasis 1 ω).coord = 0 :=
    line_fold_zero_eq (lineZeroBasis 1 ω)
  rw [h0]
  exact Submodule.zero_mem _

/-! ## §3 The per-chart weapon rows at the finite-line world

The `∀ p` disjunction of the weapon's hypothesis at
`(finiteLineWorld M, lineDatum M ω)`: dead weights `p ≥ 2` through the
subsingleton disjunct, live weights `0` and `1` through the constructed rows. -/

/-- **THE FINITE-LINE WORLD'S WEAPON ROWS.**  Given the two fold supplies at
the line chart, every weight of the line datum satisfies the weapon's
per-chart disjunction: weight `0` by the constructed twin row, weight `1` by
the corpus row, weights `≥ 2` by the dead-fiber subsingleton. -/
theorem lineChart_weapon_rows (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hT1 : successorFold (M - 1) (lineOneBasis M ω hω) (lineOneBasis M ω hω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 1 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)))
    (hT0 : successorFold (M - 1) (lineZeroBasis M ω) (lineZeroBasis M ω).coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence (finiteLineWorld M)
            (lineDatum M ω) 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∀ p : ℕ,
      Subsingleton (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q
        (finiteLineWorld M) (lineDatum M ω) p := by
  intro p
  rcases p with _ | k
  · exact Or.inr (lineZero_primeRecurrentCapacityRow M ω q hT0)
  · rcases k with _ | k'
    · exact Or.inr (lineOne_primeRecurrentCapacityRow M ω hω q hT1)
    · exact Or.inl (lineDeadFiber_subsingleton M ω (k' + 1 + 1) (by omega))

/-! ## §4 The family layer — the line-patched family constructor

A CONSTRUCTED `HodgeDataFamily` whose value at `finiteLineWorld M` IS
`lineDatum M ω`: the identification §6 demands, delivered as a theorem. The
transport along the world equality is frozen inside the definition (a
dependent-if over the classical decidability of the world equation); at the
line world the equality is reflexive, the cast's proof is definitionally
`Eq.refl` (definitional proof irrelevance), and the cast melts. -/

open Classical in
/-- **THE LINE-PATCHED FAMILY.**  The base family with its value at
`finiteLineWorld M` replaced by the line datum `lineDatum M ω`, transported
along the world equality. -/
noncomputable def linePatchedFamily (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (base : GSTHodgeProofSpine.HodgeDataFamily) :
    GSTHodgeProofSpine.HodgeDataFamily :=
  fun V =>
    if h : V = finiteLineWorld M then
      cast (congrArg HodgeBigradedBettiData h.symm) (lineDatum M ω)
    else base V

/-- **THE IDENTIFICATION AT THE LINE WORLD.**  The patched family's value at
`finiteLineWorld M` is the line datum — the §6 identification premise,
discharged by construction.  At the reflexive world equation the dependent-if
selects the then-branch (`dif_pos rfl`) and the cast's equality proof is
definitionally reflexive, so the cast melts at default transparency. -/
theorem linePatchedFamily_at_lineWorld (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (base : GSTHodgeProofSpine.HodgeDataFamily) :
    linePatchedFamily M ω base (finiteLineWorld M) = lineDatum M ω := by
  -- FALLBACK for CI (explicit unfold, same melt):
  --   simp only [linePatchedFamily, dif_pos rfl]
  --   rfl
  exact dif_pos rfl

/-- **THE BASE VALUES OFF THE LINE WORLD.**  At every other world the patched
family IS the base family (`dif_neg`). -/
theorem linePatchedFamily_off_lineWorld (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (base : GSTHodgeProofSpine.HodgeDataFamily)
    (V : SmoothProjectiveComplexScheme) (hV : V ≠ finiteLineWorld M) :
    linePatchedFamily M ω base V = base V := by
  exact dif_neg hV

/-! ## §5 THE PACKAGING THEOREMS — the line-chart rows fed into the weapon -/

/-- **THE §6 PACKAGING (MAIN THEOREM).**  Given

* a `HodgeDataFamily` `data` identified with the line datum at the struck
  line world (`hdata`),
* the weight-`1` fold supply `hT1` (the campaign's named missing lemma at
  this chart — an explicit hypothesis, never anything else),
* the weight-`0` fold supply `hT0` (the twin supply),
* the weapon's per-chart rows at every OTHER world (`hoff` — the residual
  frontier, stated in the weapon's own disjunction shape at the same
  single-world system),

the weapon `GSTHypothesis_of_prime_recurrent_capacity` fires and yields the
universal GST hypothesis for `data`. The line world's `∀ p` rows are
CONSTRUCTED (§3); everything else is the weapon's own conversion. -/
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
  GSTCardinalTernaryGeometryReturn.GSTHypothesis_of_prime_recurrent_capacity
    data q (emptyWorlds Unit)
    (fun V p => by
      by_cases hV : V = finiteLineWorld M
      · subst hV
        rw [hdata]
        exact lineChart_weapon_rows M ω hω q hT1 hT0 p
      · exact hoff V p hV)

/-- **THE CANONICAL-FAMILY FORM (the §6 target statement, verbatim shape).**
At the canonical genuine family of an input record, under the datum
identification at the struck line world (the three-field identification seam
of `GSTCanonicalOrbitLaws.lean:196-218` and
`GSTFiniteLineChartBasis.lean:818-833`), the same packaging yields the
canonical family's GST hypothesis. -/
theorem canonical_GSTHypothesis_of_lineChart_rows
    (inp : GSTCanonicalGenuineFamily.ClassicalG0Inputs)
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hdata : GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp
        (finiteLineWorld M) = lineDatum M ω)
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
      Subsingleton (ClassicalHodgeFiber V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q V
        (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V) p) :
    GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) :=
  GSTHypothesis_of_lineChart_rows
    (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) q M ω hω
    hdata hT1 hT0 hoff

/-- **THE PATCHED-FAMILY FORM (NO identification premise).**  At the
constructed family `linePatchedFamily M ω base`, the identification is the
theorem `linePatchedFamily_at_lineWorld`, and the off-line-world rows are the
base family's rows verbatim (`linePatchedFamily_off_lineWorld`). -/
theorem GSTHypothesis_of_patchedFamily
    (q : ℕ) [Fact (Nat.Prime q)]
    (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (base : GSTHodgeProofSpine.HodgeDataFamily)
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
      Subsingleton (ClassicalHodgeFiber V (base V) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q V (base V) p) :
    GSTHodgeProofSpine.GSTHypothesis (linePatchedFamily M ω base) := by
  apply GSTHypothesis_of_lineChart_rows (linePatchedFamily M ω base) q M ω hω
    (linePatchedFamily_at_lineWorld M ω base) hT1 hT0
  intro V p hV
  rw [linePatchedFamily_off_lineWorld M ω base V hV]
  exact hoff V p hV

/-- **THE `M = 1` COROLLARY — NO SUPPLY HYPOTHESIS.**  At the one-line world
both fold supplies are theorems (§2), so the packaging closes with only the
datum identification and the off-world rows. -/
theorem GSTHypothesis_of_lineChart_at_M_one
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hdata : data (finiteLineWorld 1) = lineDatum 1 ω)
    (hoff : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ), V ≠ finiteLineWorld 1 →
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      PrimeRecurrentCapacityRow (emptyWorlds Unit) q V (data V) p) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  GSTHypothesis_of_lineChart_rows data q 1 ω hω hdata
    (lineOne_fold_supply_at_M_one ω hω) (lineZero_fold_supply_at_M_one ω) hoff

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check lineZero_pointCycleClass_mem
#check lineZero_chartHodgeStatement
#check lineZeroAlgebraicHodgeSubspace_eq_top
#check lineZero_radix_capacity_count
#check lineZero_prime_recurrent_capacity
#check lineZero_returnLaw
#check PrimeRecurrentCapacityRow
#check lineZero_primeRecurrentCapacityRow
#check lineZero_liveCapacityChart_of_supply
#check lineOne_primeRecurrentCapacityRow
#check line_fold_zero_eq
#check lineOne_fold_supply_at_M_one
#check lineZero_fold_supply_at_M_one
#check lineChart_weapon_rows
#check linePatchedFamily
#check linePatchedFamily_at_lineWorld
#check linePatchedFamily_off_lineWorld
#check GSTHypothesis_of_lineChart_rows
#check canonical_GSTHypothesis_of_lineChart_rows
#check GSTHypothesis_of_patchedFamily
#check GSTHypothesis_of_lineChart_at_M_one

#print axioms lineZero_pointCycleClass_mem
#print axioms lineZero_chartHodgeStatement
#print axioms lineZeroAlgebraicHodgeSubspace_eq_top
#print axioms lineZero_radix_capacity_count
#print axioms lineZero_prime_recurrent_capacity
#print axioms lineZero_returnLaw
#print axioms lineZero_primeRecurrentCapacityRow
#print axioms lineZero_liveCapacityChart_of_supply
#print axioms lineOne_primeRecurrentCapacityRow
#print axioms line_fold_zero_eq
#print axioms lineOne_fold_supply_at_M_one
#print axioms lineZero_fold_supply_at_M_one
#print axioms lineChart_weapon_rows
#print axioms linePatchedFamily
#print axioms linePatchedFamily_at_lineWorld
#print axioms linePatchedFamily_off_lineWorld
#print axioms GSTHypothesis_of_lineChart_rows
#print axioms canonical_GSTHypothesis_of_lineChart_rows
#print axioms GSTHypothesis_of_patchedFamily
#print axioms GSTHypothesis_of_lineChart_at_M_one

end GSTWeaponPackaging

end -- noncomputable section

/-!
MODULE STATUS (W1-F — the §6 weapon packaging). New content: the full
weight-`0` twin-row battery at the finite-line chart (the point-cycle
membership, the chart Hodge statement, the algebraic-top law, the radix
capacity rows, the return law, the assembled weapon row, the
live-capacity-chart form); the weapon's per-chart row packaged as one name
(`PrimeRecurrentCapacityRow`); the `M = 1` green supply rows (fold-zero); the
per-chart weapon-row disjunction at the line datum; the line-patched family
constructor with its identification and off-world equations; and the four
packaging theorems (generic, canonical-family, patched-family, `M = 1`).
ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms; the
expected axiom set of every `#print axioms` receipt above is
`[propext, Classical.choice, Quot.sound]`.

DESIGNATED CI REPAIR POINTS (pre-planned, declared):

* `linePatchedFamily_at_lineWorld`: the primary proof is `exact dif_pos rfl`
  (the dependent-if's then-branch at the reflexive world equation; the cast's
  equality proof is definitionally `Eq.refl` by definitional proof
  irrelevance, so the cast melts at default transparency). If the defeq check
  stalls at the frozen decidable instance, close by
  `simp only [linePatchedFamily, dif_pos rfl]` then `rfl`.
* `lineZero_pointCycleClass_mem` / `lineZero_chartHodgeStatement`: verbatim
  twins of the CI-green weight-`1` bodies
  (GSTFiniteLineCapacityChart.lean:142-177); the direct range witness
  `(LinearMap.mem_range).mpr ⟨finiteLineSourceZero M i, rfl⟩` is the recorded
  fallback for the chart statement.
* `lineChart_weapon_rows`' dead branch: the goal's weight spelling after the
  double `rcases` is `k' + 1 + 1`; the lemma is applied at that exact spelling
  with the positivity closed by `omega`.
* The weapon application: `subst hV` then `rw [hdata]` — the rewrite's motive
  abstracts the datum uniformly (every occurrence of `data (finiteLineWorld M)`
  sits at a datum argument position), so the rewrite is type-correct; the
  rows are then `lineChart_weapon_rows` at the goal's own `p`.

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTWeaponPackaging"` to the roots list at
lakefile.toml) and regenerate the module inventory (scripts/gst-proof/
import-map.py) in the SAME commit. The import cone adds only the four existing
registered roots named in the module header; no banned module, no cycle.
-/
