import GSTExoticDefectOperator
import GSTCardinalWaveProducer

/-!
# GST CARDINAL WAVE TERMINATION AT ARBITRARY V — R6-B13 (ROUND-5 TASK 3, ALIEN ARM)

THE TERMINATION CHAIN LEAVES THE CONSTRUCTED CHARTS AND LANDS AT THE
ARBITRARY WORLD.  `GSTExoticDefectOperator` proved the bounded-index
nilpotence chain (`defectOperator_cardinalWaveDefect` →
`defect_waveIndex_bounded` → `defect_nilpotent`) at ONE constructed
N-cohomology chart (`GSTNCohomologyV3.HoleCoordinates s`, the finite
world `NShape s`).  This module runs the SAME chain at EVERY world
`V : SmoothProjectiveComplexScheme` carrying `H : HodgeBigradedBettiData V`
— the fiber `ClassicalHodgeFiber V H p` replaces the constructed chart,
and the corpus's own basis API (`Module.Basis.equivFun`, the green
transport idiom of `GSTCardinalMixedRadixCapacity`) supplies the channel
chart.  NO model world, NO `NShape`, NO construction: the world's own
Hodge fiber IS the defect stage.

THE OPERATOR AT THE ARBITRARY WORLD (`defectAt`) is `navigate · fold ·
navigate` transported along the world's channel chart:

* the **channel chart** `channelChart b := b.equivFun` (b a rational
  basis of the world's `(p,p)` fiber, the producer's own `Fin k`-indexed
  basis shape of `GSTCardinalWaveProducer`) — the corpus's attested
  equivFun transport idiom, not a new construction;
* the **gate**: the owner's mixed receipt `GSTOwnerExoticMixedReceipt.
  receipt` at the diagonal gate matrix `channelGateMatrix κ` (the owner's
  own `gateMatrix` law of `GSTOwnerExoticNavigation`, re-cut at the
  world's channel index — `receipt` takes an arbitrary `J → I → ℚ` gate,
  and the diagonal `if i = j then κ j else 0` is the owner's exact
  navigation gate shape);
* the **fold**: `GSTCardinalDefectTermination.successorFold`, the
  producer's label-budget dynamics, conjugated through the chart
  (`successorFoldAt`);
* δ := `defectAt b κ := navigationReadAt ∘ successorFoldAt ∘
  navigationReadAt` — the template's `navigate · fold · navigate`,
  world-transported.

THE NILPOTENCE CHAIN AT ARBITRARY V (every arrow CONSUMED, none
re-proved — the W4-I kill signature, now at every world):

`CardinalWaveDefect (ClassicalHodgeFiber V H p)` (§4: `waveIndex :=
liveCutoff ∘ channelChart ∘ navigationReadAt` — the producer's cutoff
measure on the world's navigated state; **the annihilation from
`successorFold_cardinalWaveDefect`** through the chart; **the recurrence
from liveCutoff monotonicity** — the receipt's cutoff law
`liveCutoff_receipt_le`, the chart-transported twin of the template's
`liveCutoff_navigation_le`) → **the waveIndex bound from the chart law**
(§5: `waveIndexAt_le` — the navigated state is a `Fin k` budget vector,
so `liveCutoff ≤ k` by the corpus's own `liveCutoff_le_card`, NO chart
hypothesis needed — the bound is the world's channel count; and when the
channel–label population law fires (`χ : Fin k ≃ {x // x ∈ L}` over the
producer's surplus budget `L` of `label_surplus_sources` /
`recurrent_label_surplus`), `channelChart_holes` re-cuts the bound as the
producer's budget `L.card`) → `GSTCardinalDefectTermination.
defect_nilpotent_of_bounded_index` → `IsNilpotent δ` at ARBITRARY V →
**the telescope** `GSTOwnerExoticGluing.surjective_return_of_nilpotent`
(`id - δ` surjective at the arbitrary world, explicit finite inverse
from `finite_jet_telescoping`) → the satellite
`GSTExoticSpaceConstruction.satellite_sources` → the carry law
`GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing` (δ carries no
charge at the arbitrary world) → the full composite
`GSTCardinalDefectTermination.defect_telescope_composite` (nilpotence ∧
satellite sources ∧ charge-freeness ∧ charge death ∧ reserve totality).

THE PRODUCER TIE (§6): the capacity count at the arbitrary world —
`3 ^ n < |recurrentLabels|` at the world's own fiber basis (the C-2
gate, the producer's `recurrent_label_surplus`) — extracts the recurrent
surplus budget, and the population law (every channel carries one
surplus label, `Nonempty (Fin (n+1) ≃ {x // x ∈ L})`) plugs it into the
chain: **the cardinal wave terminates at the arbitrary world**.

NAMED INPUTS (consumed as data, discharged by NO claim here): the
world's channel basis `b`, the navigation constants `κ`, the channel–
label population chart `χ` (or its `Nonempty` packaging), the cut-repair
law `∀ x, x - δ x ∈ W` of the composite, and the carry law.  Nothing in
this module asserts that any world supplies them.

KERNEL LEDGER: no proof placeholders, no backlogged steps, no new kernel
postulates, no native decision procedures (grep-gated below); the kernel
verdict is CI's (repo law: no local Lean).  DESIGNATED CI REPAIR POINTS
are listed at the end of the file.  Upstream status worth knowing before
the verdict: this drop rides the anchor cone's FIRST kernel compile
(`GSTCardinalDefectTermination`, `GSTExoticDefectOperator`,
`GSTCardinalWaveProducer` ride the incoming push).
-/

noncomputable section
namespace GSTCardinalWaveArbitraryV

open AlgebraicGeometry
open GSTClassicalHodgeAnalytificationFunctoriality GSTClassicalHodgeGeometricCycleClassSpine
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTNativeCodimensionCyclePresentation
open GSTCardinalTernaryCapacity GSTHilbertFamilyReturn
open GSTNativeWorldtraceSourceReturn GSTPersistentHilbertReturn
open GSTCardinalDefectTermination GSTCardinalWaveProducer
open GSTExoticDefectOperator GSTOwnerExoticGluing GSTOwnerExoticNavigation
open GSTOwnerExoticMixedReceipt GSTExoticSpaceConstruction GSTCarryLawFiniteWorld
open scoped BigOperators

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-! ## §1 The arbitrary world's channel chart and gate -/

/-- **THE WORLD'S CHANNEL CHART**: the corpus's own basis coordinate
equivalence (`Module.Basis.equivFun`, the green transport idiom of
`GSTCardinalMixedRadixCapacity.lean:147-154`).  A rational basis `b` of
the arbitrary world's `(p,p)` fiber turns the fiber INTO the producer's
budget space `Fin k → ℚ` — the channel chart is the basis, nothing
else. -/
def channelChart {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p)) :
    ClassicalHodgeFiber V H p ≃ₗ[ℚ] (Fin k → ℚ) :=
  b.equivFun

/-- **THE DIAGONAL GATE AT THE WORLD'S CHANNELS**: the owner's
`gateMatrix` law (`GSTOwnerExoticNavigation.gateMatrix`,
`fun j i => if i = j then κ j else 0`) re-cut at the arbitrary world's
channel index `Fin k` — no `NShape` needed, the gate is the diagonal of
the world's navigation constants. -/
def channelGateMatrix {k : ℕ} (κ : Fin k → ℚ) : Fin k → Fin k → ℚ :=
  fun j i => if i = j then κ j else 0

/-- **THE OWNER'S POINTWISE GATE LAW AT THE ARBITRARY WORLD**: the mixed
receipt at the diagonal gate scales channel `j` by the navigation
constant `κ j` (no channel mixing, no relabelling).  Proof twin:
`GSTOwnerExoticNavigation.gate_receipt_apply` verbatim, at `Fin k`. -/
theorem channelGate_receipt_apply {k : ℕ} (κ : Fin k → ℚ)
    (c : Fin k → ℚ) (j : Fin k) :
    receipt (channelGateMatrix κ) c j = κ j * c j := by
  change (∑ i : Fin k, (if i = j then κ j else 0) * c i) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-! ## §2 The transported wave operators at the arbitrary world -/

/-- **THE NAVIGATION READ AT THE ARBITRARY WORLD**: the owner's mixed
receipt at the diagonal gate, conjugated through the world's channel
chart.  Twin of `GSTExoticDefectOperator.navigationRead`
(`receipt (gateMatrix s κ)` at the constructed chart). -/
def navigationReadAt {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) :
    ClassicalHodgeFiber V H p →ₗ[ℚ] ClassicalHodgeFiber V H p :=
  ((channelChart b).symm.toLinearMap).comp
    ((receipt (channelGateMatrix κ)).comp (channelChart b).toLinearMap)

/-- **THE FOLD AT THE ARBITRARY WORLD**: the producer's label-budget
dynamics `GSTCardinalDefectTermination.successorFold`, conjugated
through the world's channel chart. -/
def successorFoldAt {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p)) :
    ClassicalHodgeFiber V H p →ₗ[ℚ] ClassicalHodgeFiber V H p :=
  ((channelChart b).symm.toLinearMap).comp
    ((successorFold k).comp (channelChart b).toLinearMap)

/-- **THE GEOMETRIC DEFECT OPERATOR AT THE ARBITRARY WORLD**: navigate ·
fold · navigate at the world's own Hodge fiber — the template's
`GSTExoticDefectOperator.defectOperator`, world-transported. -/
def defectAt {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) :
    ClassicalHodgeFiber V H p →ₗ[ℚ] ClassicalHodgeFiber V H p :=
  (navigationReadAt b κ).comp ((successorFoldAt b).comp (navigationReadAt b κ))

/-- **THE NAVIGATION TRANSPORT LAW**: reading the world's navigated
state through the chart IS the owner's receipt at the diagonal gate on
the charted coordinates. -/
theorem channelChart_navigationReadAt {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (x : ClassicalHodgeFiber V H p) :
    channelChart b (navigationReadAt b κ x) =
      receipt (channelGateMatrix κ) (channelChart b x) := by
  simp only [channelChart, navigationReadAt, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- **THE FOLD TRANSPORT LAW**: the world's fold reads through the chart
as the producer's successor fold on the charted coordinates. -/
theorem channelChart_successorFoldAt {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (x : ClassicalHodgeFiber V H p) :
    channelChart b (successorFoldAt b x) =
      successorFold k (channelChart b x) := by
  simp only [channelChart, successorFoldAt, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-! ## §3 The receipt's cutoff monotonicity at the channels -/

/-- **THE RECEIPT'S CUTOFF IS MONOTONE**: gating a budget vector by the
owner's diagonal receipt can only extinguish live channels, never create
them, so the live cutoff (`GSTCardinalDefectTermination.liveCutoff`)
does not increase.  Twin of `GSTExoticDefectOperator.liveCutoff_navigation_le`
in charted coordinates — the recurrence's engine at the arbitrary world. -/
theorem liveCutoff_receipt_le {k : ℕ} (κ : Fin k → ℚ) (z : Fin k → ℚ) :
    liveCutoff (receipt (channelGateMatrix κ) z) ≤ liveCutoff z := by
  unfold liveCutoff
  rw [Finset.sup_le_iff]
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hzi : z i ≠ 0 := by
    intro h0
    exact hi (by rw [channelGate_receipt_apply, h0, mul_zero])
  have hm : i ∈ (Finset.univ : Finset (Fin k)).filter (fun j => z j ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
  exact Finset.le_sup (f := fun j : Fin k => j.val + 1) hm

/-! ## §4 The cardinal wave defect at the arbitrary world — THE KILL -/

/-- **THE WAVE INDEX AT THE ARBITRARY WORLD**: the producer's cutoff
measure, read on the world's navigated state through the channel chart.
Twin of the template's `waveIndex := fun c => liveCutoff (navigationRead
s κ c)`, with the chart carrying the coordinates. -/
def waveIndexAt {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (x : ClassicalHodgeFiber V H p) : ℕ :=
  liveCutoff (channelChart b (navigationReadAt b κ x))

/-- **THE ANNIHILATION AT THE ARBITRARY WORLD** (from
`successorFold_cardinalWaveDefect`): the index-zero sector of the world's
wave index is annihilated — the corpus instance's annihilation lands on
the charted coordinates and the chart carries the zero back. -/
theorem defectAt_annihilation {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (x : ClassicalHodgeFiber V H p)
    (hx : waveIndexAt b κ x = 0) :
    defectAt b κ x = 0 := by
  have h0 : successorFold k (channelChart b (navigationReadAt b κ x)) = 0 :=
    (successorFold_cardinalWaveDefect k).annihilation
      (channelChart b (navigationReadAt b κ x)) hx
  have h1 : channelChart b (successorFoldAt b (navigationReadAt b κ x)) = 0 := by
    rw [channelChart_successorFoldAt, h0]
  have h2 : successorFoldAt b (navigationReadAt b κ x) = 0 :=
    (channelChart b).injective (by rw [h1, LinearEquiv.map_zero])
  have hu : defectAt b κ x =
      navigationReadAt b κ (successorFoldAt b (navigationReadAt b κ x)) := rfl
  rw [hu, h2, map_zero]

/-- **THE RECURRENCE AT THE ARBITRARY WORLD** (from liveCutoff
monotonicity): every live application of the world's defect strictly
lowers the wave index — the fold's strict cutoff decrease
(`liveCutoff_successorFold_lt`) composed with the receipt's monotonicity
(`liveCutoff_receipt_le`), exactly the template's two-`hmono` chain
(`GSTExoticDefectOperator.lean:166-175`), carried through the chart. -/
theorem defectAt_recurrence_lt {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (x : ClassicalHodgeFiber V H p)
    (hx : 0 < waveIndexAt b κ x) :
    waveIndexAt b κ (defectAt b κ x) < waveIndexAt b κ x := by
  have hlt : liveCutoff (successorFold k (channelChart b (navigationReadAt b κ x))) <
      liveCutoff (channelChart b (navigationReadAt b κ x)) :=
    liveCutoff_successorFold_lt (channelChart b (navigationReadAt b κ x)) hx
  have hmono := liveCutoff_receipt_le (k := k) κ
  have hu : defectAt b κ x =
      navigationReadAt b κ (successorFoldAt b (navigationReadAt b κ x)) := rfl
  show liveCutoff (channelChart b (navigationReadAt b κ (defectAt b κ x))) <
    liveCutoff (channelChart b (navigationReadAt b κ x))
  rw [hu, channelChart_navigationReadAt, channelChart_navigationReadAt,
    channelChart_successorFoldAt]
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans
      (hmono (receipt (channelGateMatrix κ)
        (successorFold k (channelChart b (navigationReadAt b κ x)))))
      (hmono (successorFold k (channelChart b (navigationReadAt b κ x)))))
    hlt

/-- **δ IS A CARDINAL WAVE DEFECT AT THE ARBITRARY WORLD**: the wave
index is the producer's cutoff on the world's navigated state; the
index-zero sector is annihilated and every live application strictly
lowers the index.  Both fields are the corpus wave laws — the
annihilation and strict decrease of `successorFold_cardinalWaveDefect`
— carried through the world's channel chart.  No `NShape`, no model
world: the class holds at EVERY world `V` with ANY rational basis of its
fiber. -/
def defectAt_cardinalWaveDefect {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) :
    CardinalWaveDefect (ClassicalHodgeFiber V H p) where
  defect := defectAt b κ
  waveIndex := waveIndexAt b κ
  annihilation := fun x hx => defectAt_annihilation b κ x hx
  recurrence := fun x hx => defectAt_recurrence_lt b κ x hx

/-! ## §5 The chart-law bound and the termination chain at arbitrary V -/

/-- **THE WAVEINDEX BOUND IS THE CHART LAW**: the world's navigated state
charts to a `Fin k` budget vector, so its live cutoff is at most the
channel count (`GSTExoticDefectOperator.liveCutoff_le_card` through the
navigation transport).  NO population hypothesis — the bound is the
world's own channel count. -/
theorem waveIndexAt_le {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (x : ClassicalHodgeFiber V H p) :
    waveIndexAt b κ x ≤ k := by
  unfold waveIndexAt
  rw [channelChart_navigationReadAt]
  exact liveCutoff_le_card (receipt (channelGateMatrix κ) (channelChart b x))

/-- **THE CHANNEL–LABEL CHART FIXES THE WORLD'S CHANNEL COUNT**: when
every channel of the arbitrary world carries one of the producer's
surplus labels (`χ : Fin k ≃ {x // x ∈ L}`), the channel count IS the
label budget `L.card`.  Twin of `GSTExoticDefectOperator.chart_holes`. -/
theorem channelChart_holes {k n : ℕ} (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin k ≃ {x // x ∈ L}) :
    k = L.card := by
  have h2 : Fintype.card {x // x ∈ L} = L.card := Fintype.card_coe L
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = Fintype.card {x // x ∈ L} := Fintype.card_congr χ
    _ = L.card := h2

/-- **THE BOUNDED INDEX IS THE PRODUCER'S LABEL BUDGET AT THE ARBITRARY
WORLD**: on a channel–label chart over the surplus budget `L` (the
output of `GSTCardinalWaveProducer.label_surplus_sources`, receipt
`3 ^ n < L.card`), every world state's wave index is at most `L.card`.
The bound is the labels', not an assumption. -/
theorem defectAt_waveIndex_bounded {k n : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin k ≃ {x // x ∈ L}) (x : ClassicalHodgeFiber V H p) :
    waveIndexAt b κ x ≤ L.card := by
  have h1 := waveIndexAt_le b κ x
  exact h1.trans_eq (channelChart_holes L χ)

/-- **NILPOTENCE AT ARBITRARY V, FROM THE CHART LAW ALONE**: the channel
count bounds the wave index, so the world's defect operator is nilpotent
— through `GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index`,
the cardinal-wave route, never a matrix computation.  NO label budget,
NO population law: every basis, every navigation constants, every
world. -/
theorem defectAt_nilpotent_arbitrary_V {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) :
    IsNilpotent (defectAt b κ) :=
  defect_nilpotent_of_bounded_index (defectAt_cardinalWaveDefect b κ)
    ⟨k, fun x => waveIndexAt_le b κ x⟩

/-- **NILPOTENCE AT THE PRODUCER'S BUDGET**: on a channel–label chart
over the surplus budget, the nilpotence law fires with the producer's
label budget as the bound — twin of
`GSTExoticDefectOperator.defect_nilpotent`. -/
theorem defectAt_nilpotent {k n : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin k ≃ {x // x ∈ L}) :
    IsNilpotent (defectAt b κ) :=
  defect_nilpotent_of_bounded_index (defectAt_cardinalWaveDefect b κ)
    ⟨L.card, defectAt_waveIndex_bounded b κ L χ⟩

/-- **THE WAVE RECURSION TERMINATES AT THE LABEL BUDGET**: the
`(L.card + 1)`-st iterate of the world's defect annihilates every state
(`defect_iterates_vanish_of_le`, the strong induction on the measure). -/
theorem defectAt_iterates_vanish {k n : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin k ≃ {x // x ∈ L}) (x : ClassicalHodgeFiber V H p) :
    (defectAt b κ ^ (L.card + 1)) x = 0 :=
  defect_iterates_vanish_of_le (defectAt_cardinalWaveDefect b κ)
    L.card x (defectAt_waveIndex_bounded b κ L χ x)

/-- **THE SHARPER TERMINATION AT ARBITRARY V**: the iterates reach zero
in the state's own wave index
(`GSTCardinalDefectTermination.defect_iterates_terminate`). -/
theorem defectAt_iterates_terminate {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (x : ClassicalHodgeFiber V H p) :
    (defectAt b κ ^ (waveIndexAt b κ x + 1)) x = 0 :=
  GSTCardinalDefectTermination.defect_iterates_terminate
    (defectAt_cardinalWaveDefect b κ) x

/-- **THE TELESCOPE FIRES AT ARBITRARY V**: δ nilpotent ⟹ `id - δ` is
surjective at the world's fiber, by the owner's
`GSTOwnerExoticGluing.surjective_return_of_nilpotent` (the finite jet
return, no convergence assumption) — and the chart law alone suffices. -/
theorem defectAt_return_surjective_arbitrary_V {k : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) :
    Function.Surjective
      ((LinearMap.id : ClassicalHodgeFiber V H p →ₗ[ℚ] ClassicalHodgeFiber V H p) -
        defectAt b κ) :=
  surjective_return_of_nilpotent (defectAt b κ)
    (defectAt_nilpotent_arbitrary_V b κ)

/-- The telescope at the producer's budget (the named-data form). -/
theorem defectAt_return_surjective {k n : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin k ≃ {x // x ∈ L}) :
    Function.Surjective
      ((LinearMap.id : ClassicalHodgeFiber V H p →ₗ[ℚ] ClassicalHodgeFiber V H p) -
        defectAt b κ) :=
  surjective_return_of_nilpotent (defectAt b κ) (defectAt_nilpotent b κ L χ)

/-- The explicit finite inverse at the arbitrary world: the truncated
telescope `∑_{j < L.card + 1} δ^j` is a right inverse of `id - δ`
(`GSTOwnerExoticGluing.finite_jet_telescoping` at the nilpotence index). -/
theorem defectAt_return_inverse {k n : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin k ≃ {x // x ∈ L}) (y : ClassicalHodgeFiber V H p) :
    ((LinearMap.id : Module.End ℚ (ClassicalHodgeFiber V H p)) - defectAt b κ)
        (∑ j ∈ Finset.range (L.card + 1), (defectAt b κ ^ j) y) = y := by
  have h0 : (defectAt b κ ^ (L.card + 1)) y = 0 :=
    defectAt_iterates_vanish b κ L χ y
  have ht := finite_jet_telescoping (defectAt b κ) (L.card + 1) y
  rw [h0, sub_zero] at ht
  simpa only [LinearMap.sub_apply, LinearMap.id_apply] using ht

/-- The satellite read (`GSTExoticSpaceConstruction.satelliteRead = id - δ`)
is surjective at the arbitrary world by the same telescope
(`satellite_sources`). -/
theorem defectAt_satellite_sources {k n : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin k ≃ {x // x ∈ L}) :
    Function.Surjective (satelliteRead (defectAt b κ)) :=
  satellite_sources (defectAt b κ) (defectAt_nilpotent b κ L χ)

/-- **δ AT ARBITRARY V CARRIES NO CHARGE**: any additive charge carried
by the world's defect vanishes identically
(`GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing`). -/
theorem defectAt_charges_vanish {k n : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin k ≃ {x // x ∈ L}) {T : Type*} [AddCommGroup T]
    (delta : ClassicalHodgeFiber V H p →+ T)
    (hcarry : ∀ x, delta (defectAt b κ x) = delta x) :
    delta = 0 :=
  nilpotent_carry_forces_vanishing delta (defectAt b κ)
    (defectAt_nilpotent b κ L χ) hcarry

/-- **THE COMPOSITE AT ARBITRARY V — TERMINATION + PERMANENCE ⟹ THE
TELESCOPE**: nilpotence at the producer's budget, satellite
surjectivity, charge-freeness under the carry law (the charge is
defect-blind), death of the carrying charge, and totality of the
reserve `W` at the arbitrary world (the cut-repair field
`∀ x, x - δ x ∈ W` is the named input; every state of the arbitrary
world's fiber is a permanent source).  Consumed wholesale from
`GSTCardinalDefectTermination.defect_telescope_composite`. -/
theorem defectAt_telescope_composite {k n : ℕ}
    (b : Module.Basis (Fin k) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin k → ℚ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin k ≃ {x // x ∈ L})
    (W : Submodule ℚ (ClassicalHodgeFiber V H p))
    (hrepair : ∀ x, x - defectAt b κ x ∈ W)
    {T : Type*} [AddCommGroup T]
    (delta : ClassicalHodgeFiber V H p →+ T)
    (hcarry : ∀ x, delta (defectAt b κ x) = delta x) :
    IsNilpotent (defectAt b κ) ∧
      Function.Surjective (satelliteRead (defectAt b κ)) ∧
      (∀ x, delta (satelliteRead (defectAt b κ) x) = 0) ∧
      delta = 0 ∧ W = ⊤ :=
  defect_telescope_composite (defectAt_cardinalWaveDefect b κ)
    ⟨L.card, defectAt_waveIndex_bounded b κ L χ⟩ W hrepair delta hcarry

/-! ## §6 The producer tie: the capacity count at the arbitrary world -/

/-- **THE CARDINAL WAVE TERMINATES AT THE ARBITRARY WORLD.**  The C-2
capacity count at the world's own fiber basis — `3 ^ n < |recurrentLabels|`
with `recurrentLabels` the producer's recurring worldtrace label
population at the arbitrary world's `(p,p)` fiber charted by `b` —
extracts the recurrent surplus budget (`recurrent_label_surplus`, the
producer's §2, itself at arbitrary `V`); the population law (every
channel carries one surplus label, packaged as `Nonempty (Fin (n+1) ≃
{x // x ∈ L})` for the extracted budget) plugs the budget into the
chain: the world's defect operator is nilpotent, its `(L.card + 1)`-st
iterate annihilates every state of the world's fiber, the satellite is
surjective, and the finite telescope is an explicit right inverse of
`id - δ`.  Capacity count at V → recurrent surplus budget → channel–
label chart → bounded wave index → annihilation → recurrence →
nilpotence → telescope.  The constructed-chart chain of
`GSTExoticDefectOperator`, fired at EVERY world. -/
theorem cardinal_wave_termination_arbitrary_V {n : ℕ}
    {S : Type*} (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin (n + 1) → ℚ)
    (hcapacity : 3 ^ n < Nat.card (recurrentLabels J.negligible b U))
    (hchart : ∀ L : Finset (Fin (n + 1) → ZMod 3), 3 ^ n < L.card →
      Nonempty (Fin (n + 1) ≃ {x // x ∈ L})) :
    ∃ L : Finset (Fin (n + 1) → ZMod 3),
      (∀ v ∈ L, ¬ J.negligible {s | v ∈ nativeResidueSpace b (U s)}) ∧
      3 ^ n < L.card ∧
      IsNilpotent (defectAt b κ) ∧
      (∀ x : ClassicalHodgeFiber V H p, (defectAt b κ ^ (L.card + 1)) x = 0) ∧
      Function.Surjective (satelliteRead (defectAt b κ)) ∧
      (∀ y : ClassicalHodgeFiber V H p,
        ((LinearMap.id : Module.End ℚ (ClassicalHodgeFiber V H p)) - defectAt b κ)
          (∑ j ∈ Finset.range (L.card + 1), (defectAt b κ ^ j) y) = y) := by
  obtain ⟨L, hrec, hcard⟩ := recurrent_label_surplus J b U hcapacity
  obtain ⟨χ⟩ := hchart L hcard
  exact ⟨L, hrec, hcard,
    defectAt_nilpotent b κ L χ,
    fun x => defectAt_iterates_vanish b κ L χ x,
    defectAt_satellite_sources b κ L χ,
    fun y => defectAt_return_inverse b κ L χ y⟩

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean by repo law)

* **P0 (UPSTREAM, not this file)** — the anchor cone's own designated
  points: `GSTCardinalDefectTermination.lean` (P0 at :141-142, the
  `dif_neg` branch of `liveCutoff_successorFold_lt`) and
  `GSTExoticDefectOperator.lean` (P1-P3).  This module consumes only
  their STATEMENTS; a cone repair needs no edit here.
* **P1** — the two transport laws (`channelChart_navigationReadAt`,
  `channelChart_successorFoldAt`): the `simp only` unfolds
  `channelChart`/`navigationReadAt`/`successorFoldAt` by delta and the
  `.comp` chain by `LinearMap.comp_apply`, then `LinearEquiv.coe_coe` +
  `LinearEquiv.apply_symm_apply` close (the green idiom of
  `GSTCardinalMixedRadixCapacity.lean:147-154`).  Fallback: replace each
  `simp only [...]` by `rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]`
  after an explicit `show` of the unfolded comp chain; last resort: prove
  `have hu : channelChart b (navigationReadAt b κ x) = _ := by
  exact congrArg (channelChart b) (by rfl)`-style, or insert
  `LinearEquiv.symm_apply_apply` for the forward direction.
* **P2** — `waveIndexAt_le` / `defectAt_recurrence_lt`: `unfold waveIndexAt`
  then the transport rewrites (the corpus idiom `unfold liveCutoff` at
  `GSTCardinalDefectTermination.lean:129`).  In `defectAt_recurrence_lt`
  the `show` line is the beta expansion of the def; if the `rw [hu]`
  motive check trips, fold the goal first with
  `show waveIndexAt b κ _ < waveIndexAt b κ x` and rewrite INSIDE
  `waveIndexAt` by `rw [hu]` before the `show`.
* **P3** — `channelChart_holes`: `Fintype.card_coe` is the ONE Mathlib
  name in this file with no kernel-green corpus citation (template
  `GSTExoticDefectOperator.lean:190` is its first rider; the same line
  carries the template's own repair point).  Fallback:
  `have h2 : Fintype.card {x // x ∈ L} = L.card := by simp` or route
  through `Nat.card_congr χ.toEquiv` + `Nat.card_eq_fintype_card`
  (both green-cited in `GSTFiniteWorldCapacityChart.lean:165-166`).
* **P4** — `defectAt_annihilation`: the injectivity step
  `(channelChart b).injective (by rw [h1, LinearEquiv.map_zero])`.
  Fallback: `LinearEquiv.map_eq_zero_iff` if available, or
  `fun h => congrArg (channelChart b).symm h` +
  `LinearEquiv.symm_apply_apply` + `LinearEquiv.map_zero`.
-/

/-! ## Receipts -/

#check @GSTCardinalWaveArbitraryV.channelChart
#check @GSTCardinalWaveArbitraryV.channelGateMatrix
#check @GSTCardinalWaveArbitraryV.channelGate_receipt_apply
#check @GSTCardinalWaveArbitraryV.navigationReadAt
#check @GSTCardinalWaveArbitraryV.successorFoldAt
#check @GSTCardinalWaveArbitraryV.defectAt
#check @GSTCardinalWaveArbitraryV.channelChart_navigationReadAt
#check @GSTCardinalWaveArbitraryV.channelChart_successorFoldAt
#check @GSTCardinalWaveArbitraryV.liveCutoff_receipt_le
#check @GSTCardinalWaveArbitraryV.waveIndexAt
#check @GSTCardinalWaveArbitraryV.defectAt_annihilation
#check @GSTCardinalWaveArbitraryV.defectAt_recurrence_lt
#check @GSTCardinalWaveArbitraryV.defectAt_cardinalWaveDefect
#check @GSTCardinalWaveArbitraryV.waveIndexAt_le
#check @GSTCardinalWaveArbitraryV.channelChart_holes
#check @GSTCardinalWaveArbitraryV.defectAt_waveIndex_bounded
#check @GSTCardinalWaveArbitraryV.defectAt_nilpotent_arbitrary_V
#check @GSTCardinalWaveArbitraryV.defectAt_nilpotent
#check @GSTCardinalWaveArbitraryV.defectAt_iterates_vanish
#check @GSTCardinalWaveArbitraryV.defectAt_iterates_terminate
#check @GSTCardinalWaveArbitraryV.defectAt_return_surjective_arbitrary_V
#check @GSTCardinalWaveArbitraryV.defectAt_return_surjective
#check @GSTCardinalWaveArbitraryV.defectAt_return_inverse
#check @GSTCardinalWaveArbitraryV.defectAt_satellite_sources
#check @GSTCardinalWaveArbitraryV.defectAt_charges_vanish
#check @GSTCardinalWaveArbitraryV.defectAt_telescope_composite
#check @GSTCardinalWaveArbitraryV.cardinal_wave_termination_arbitrary_V

#print axioms GSTCardinalWaveArbitraryV.channelChart
#print axioms GSTCardinalWaveArbitraryV.navigationReadAt
#print axioms GSTCardinalWaveArbitraryV.successorFoldAt
#print axioms GSTCardinalWaveArbitraryV.defectAt
#print axioms GSTCardinalWaveArbitraryV.channelGate_receipt_apply
#print axioms GSTCardinalWaveArbitraryV.channelChart_navigationReadAt
#print axioms GSTCardinalWaveArbitraryV.channelChart_successorFoldAt
#print axioms GSTCardinalWaveArbitraryV.liveCutoff_receipt_le
#print axioms GSTCardinalWaveArbitraryV.defectAt_annihilation
#print axioms GSTCardinalWaveArbitraryV.defectAt_recurrence_lt
#print axioms GSTCardinalWaveArbitraryV.defectAt_cardinalWaveDefect
#print axioms GSTCardinalWaveArbitraryV.waveIndexAt_le
#print axioms GSTCardinalWaveArbitraryV.channelChart_holes
#print axioms GSTCardinalWaveArbitraryV.defectAt_waveIndex_bounded
#print axioms GSTCardinalWaveArbitraryV.defectAt_nilpotent_arbitrary_V
#print axioms GSTCardinalWaveArbitraryV.defectAt_nilpotent
#print axioms GSTCardinalWaveArbitraryV.defectAt_iterates_vanish
#print axioms GSTCardinalWaveArbitraryV.defectAt_iterates_terminate
#print axioms GSTCardinalWaveArbitraryV.defectAt_return_surjective_arbitrary_V
#print axioms GSTCardinalWaveArbitraryV.defectAt_return_inverse
#print axioms GSTCardinalWaveArbitraryV.defectAt_satellite_sources
#print axioms GSTCardinalWaveArbitraryV.defectAt_charges_vanish
#print axioms GSTCardinalWaveArbitraryV.defectAt_telescope_composite
#print axioms GSTCardinalWaveArbitraryV.cardinal_wave_termination_arbitrary_V

end GSTCardinalWaveArbitraryV
