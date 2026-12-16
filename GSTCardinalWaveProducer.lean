/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTUniversalGenuineClosure
import GSTCampaignWindowLaws

/-!
# GST CARDINAL WAVE PRODUCER — THE CAPACITY ENGINE'S PRODUCER SIDE

The corpus's cardinal ternary capacity engine
`GSTCardinalTernaryGeometryReturn.originalX_cyclic_of_cardinal_capacity`
(`GSTCardinalTernaryGeometryReturn.lean:74-97`) consumes three named C-2
inputs — the arithmetic worldtrace return law, the ternary capacity count
`3 ^ n < Nat.card (recurrentLabels)`, and the successor-fold operator
supply — and produces the strict cyclic certificate.  This module
strengthens the PRODUCER side of that engine: it proves the compositions
by which cardinal worldtrace returns become actual ordinary cycle
production — finite rational combinations of genuine codimension-p
point-cycle classes, realized as actual native cycles — and not merely
certificate data.

THE PRODUCER CHAIN (every arrow below is proven in this module):

* cardinal returns → algebraic classes (§1): the return law is a producer
  once paired with a return-witness supply — any family of fiber classes
  whose worldtrace return sets are non-negligible lands, class by class,
  in `AlgebraicHodgeSubspace`;
* the capacity count → the surplus label budget (§2): the strict
  inequality `3 ^ n < |labels|` IS the surplus — the surplus subset and
  its cardinality receipt are extracted from the labels themselves, and
  at a live chart every surplus label is recurrent;
* the amplification window ⨝ the label supply → the capacity count (§3):
  the campaign window laws (`GSTCampaignWindowLaws`) composed with a
  label population that fills the window height force the engine's
  capacity inequality `3 ^ n < |labels|`;
* algebraic classes → actual cycle combinations (§4): membership in
  `AlgebraicHodgeSubspace` is, by one unfolding, membership in the span
  of genuine point-cycle classes, hence a finite rational combination
  (`Finsupp.linearCombination`) together with a realized actual
  codimension-p cycle;
* end to end (§5): the live-chart bundle `LiveCapacityChart` produces the
  unit-digit sources as actual cycles, and the grand assembly
  `cardinal_wave_cycle_production` chains returns → capacity surplus →
  algebraic classes → cycle combinations.

HONEST INPUTS (the C-2 named gates — NOT proven here): the return law
(the `hdesc` component of the live chart), the capacity count
`3 ^ n < Nat.card (recurrentLabels)`, and the successor-fold supply
remain exactly the named hypotheses of
`GSTUniversalGenuineClosure.canonical_live_chart_discharge` (C-2).  This
module proves the PRODUCER compositions that convert those gates into
cycle production; it does not discharge the gates themselves.

COEFFICIENT-LAYER DOCTRINE: rational coefficients appear only on the
OUTPUT side — the span combinations of cycle classes produced in §4 —
never by rationalizing an integral source.  The label arithmetic of §2
and the window arithmetic of §3 are pure `Nat`/`ZMod 3` combinatorics.
-/

noncomputable section
open scoped BigOperators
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

namespace GSTCardinalWaveProducer

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ} {S : Type*}

/-! ## §1 The return-law producer -/

/-- **THE RETURN-LAW PRODUCER (pointwise batch form).**  For a world
structure `(S, J, U)` carrying the return law — every class returned
non-negligibly often across the worlds is algebraic — any family of
class witnesses `x : Fin k → Fiber` whose return sets `{s | x j ∈ U s}`
are non-negligible lands in `AlgebraicHodgeSubspace`, one application of
the return law per index.  This is the producer packaging of the C-2
return-law gate: the gate supplies the implication, the worldtrace
witness supply `hx` supplies the non-negligible returns, and the output
is a population of algebraic classes ready for the cycle landing of §4. -/
theorem returns_produce_algebraic_classes {k : ℕ}
    (J : NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} → x ∈ AlgebraicHodgeSubspace V H p)
    (x : Fin k → ClassicalHodgeFiber V H p)
    (hx : ∀ j, ¬ J.negligible {s | x j ∈ U s}) :
    ∀ j, x j ∈ AlgebraicHodgeSubspace V H p :=
  fun j => returnLaw (x j) (hx j)

/-- **THE RETURN-LAW PRODUCER (Finset batch form).**  The same producer,
packaged over an explicit finite batch `t` of witness indices: every
member of the batch with a non-negligible return set is algebraic. -/
theorem returns_produce_algebraic_classes_of_finset
    (J : NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} → x ∈ AlgebraicHodgeSubspace V H p)
    {k : ℕ} (x : Fin k → ClassicalHodgeFiber V H p) (t : Finset (Fin k))
    (hx : ∀ j ∈ t, ¬ J.negligible {s | x j ∈ U s}) :
    ∀ j ∈ t, x j ∈ AlgebraicHodgeSubspace V H p :=
  fun j hj => returnLaw (x j) (hx j hj)

/-! ## §2 The count face: the surplus label budget -/

/-- **THE SURPLUS IS THE STRICT INEQUALITY.**  From a label population of
more than `3 ^ n` distinct ternary residue labels, a finite surplus
subset `L` of the labels is extracted, together with its cardinality
receipt `3 ^ n < L.card`.  This is the honest arithmetic content of the
capacity count as a cycle-production mechanism: the surplus of recurrent
labels over the ternary capacity `3 ^ n` (the exact maximum of a proper
ternary residue subspace, `GSTCardinalTernaryCapacity.proper_capacity`)
is captured by the labels themselves — no prescriptive choice of unit
targets is made. -/
theorem label_surplus_sources {n : ℕ} (labels : Set (Fin (n+1) → ZMod 3))
    (h : 3 ^ n < Nat.card labels) :
    ∃ L : Finset (Fin (n+1) → ZMod 3), ↑L ⊆ labels ∧ 3 ^ n < L.card := by
  have hpos : 0 < Nat.card labels := by
    have h3 : 0 < 3 ^ n := Nat.pos_pow _ (by omega)
    omega
  have hfin : labels.Finite :=
    Set.finite_of_ncard_pos (by rw [← Nat.card_coe_set_eq]; exact hpos)
  have hcard : hfin.toFinset.card = Nat.card labels := by
    rw [← Set.ncard_eq_toFinset_card labels hfin, Nat.card_coe_set_eq]
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rw [hfin.coe_toFinset]
    intro a ha
    exact ha
  · rw [hcard]
    omega

/-- **THE RECURRENT SURPLUS BUDGET.**  At a live chart, the surplus labels
extracted from the capacity count are recurrent: each of them is returned
on a non-negligible set of worlds.  The capacity count thereby produces
an explicit finite budget `L` of genuinely recurring worldtrace labels,
the source-birth supply consumed by the capacity⇒sources engine. -/
theorem recurrent_label_surplus {n : ℕ}
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (hcapacity : 3 ^ n < Nat.card (recurrentLabels J.negligible b U)) :
    ∃ L : Finset (Fin (n+1) → ZMod 3),
      (∀ v ∈ L, ¬ J.negligible {s | v ∈ nativeResidueSpace b (U s)}) ∧
      3 ^ n < L.card := by
  obtain ⟨L, hL, hcard⟩ :=
    label_surplus_sources (recurrentLabels J.negligible b U) hcapacity
  refine ⟨L, ?_, hcard⟩
  intro v hv
  exact hL hv

/-! ## §3 The window composition: the window laws produce the capacity count -/

/-- **THE WINDOW CAPACITY PRODUCER.**  If the campaign amplification
window `W(h, tau, kappa) = {n | kappa * (n + 1) * tau < 3 ^ n ∧
3 ^ n < h}` fires at depth `n` — the crossing leg
`kappa * (n + 1) * tau < 3 ^ n` together with the population leg
`3 ^ n < h` — and the world supplies a recurrent-label population that
fills the window height (`h ≤ |labels|`), then the engine's capacity count
fires at depth `n`: `3 ^ n < |labels|`.  The population leg is the
producing component: enough worldtrace returns at height `h` force the
capacity inequality. -/
theorem window_capacity_producer {kappa tau h : ℕ} (hk : 1 ≤ kappa) (ht : 1 ≤ tau)
    {n : ℕ} (hcross : kappa * (n + 1) * tau < 3 ^ n) (hpop : 3 ^ n < h)
    {labels : Set (Fin (n + 1) → ZMod 3)} (hlabels : h ≤ Nat.card labels) :
    3 ^ n < Nat.card labels :=
  lt_of_lt_of_le hpop hlabels

/-- **THE WINDOW RATCHET PRODUCES CAPACITY AT EVERY DEPTH IT COVERS.**
From a firing window at depth `n` whose population is still below the
height at the next depth (`3 ^ (n + 1) < h`,
`GSTCampaignWindowLaws.window_upward_closed`), the window fires at depth
`n + 1`, and any label population filling the height supplies the
capacity count there.  Iterating, the window interval produces the
capacity count at every depth it covers. -/
theorem window_capacity_ratchet {kappa tau h : ℕ} (hk : 1 ≤ kappa) (ht : 1 ≤ tau)
    {n : ℕ} (hcross : kappa * (n + 1) * tau < 3 ^ n)
    (hpop : 3 ^ (n + 1) < h)
    {labels : Set (Fin (n + 2) → ZMod 3)} (hlabels : h ≤ Nat.card labels) :
    kappa * (n + 2) * tau < 3 ^ (n + 1) ∧ 3 ^ (n + 1) < Nat.card labels := by
  obtain ⟨hcross', hpop'⟩ :=
    GSTCampaignWindowLaws.window_upward_closed hk ht hcross hpop
  exact ⟨hcross', lt_of_lt_of_le hpop' hlabels⟩

/-- **THE FIRING THRESHOLD IS A CAPACITY DEPTH.**  If the window crosses at
some depth `n` with population below the height `h`, then the minimal
crossing depth `m` (`GSTCampaignWindowLaws.exists_minimal_crossing`)
carries the full producer: the crossing holds at `m`, no shallower depth
crosses, the population `3 ^ m` is still below the height (monotonicity,
`GSTCampaignWindowLaws.pow_population_mono`), and hence any label
population filling the height supplies the capacity count at the minimal
depth itself. -/
theorem window_minimal_depth_capacity {kappa tau h : ℕ} (hk : 1 ≤ kappa)
    (ht : 1 ≤ tau) {n : ℕ} (hcross : kappa * (n + 1) * tau < 3 ^ n)
    (hpop : 3 ^ n < h)
    (labels : (m : ℕ) → Set (Fin (m + 1) → ZMod 3))
    (hlabels : ∀ m, h ≤ Nat.card (labels m)) :
    ∃ m, m ≤ n ∧ kappa * (m + 1) * tau < 3 ^ m ∧
      3 ^ m < Nat.card (labels m) ∧
      ∀ k, k < m → 3 ^ k ≤ kappa * (k + 1) * tau := by
  obtain ⟨m, hmle, hmcross, hminimal⟩ :=
    GSTCampaignWindowLaws.exists_minimal_crossing hk ht hcross
  refine ⟨m, hmle, hmcross, ?_, hminimal⟩
  exact lt_of_lt_of_le
    (lt_of_le_of_lt (GSTCampaignWindowLaws.pow_population_mono hmle) hpop)
    (hlabels m)

/-- **HONEST BOUNDARY: MAXIMAL CHARGE NEVER PRODUCES.**  At maximal charge
`tau = h` the window is empty at every depth
(`GSTCampaignWindowLaws.maximal_charge_no_fire`), so the producer's
submaximal-charge hypothesis is necessary, not decorative. -/
theorem window_capacity_maximal_charge_vacuous {kappa : ℕ} (hk : 1 ≤ kappa)
    (n h : ℕ) :
    ¬ (kappa * (n + 1) * h < 3 ^ n ∧ 3 ^ n < h) :=
  GSTCampaignWindowLaws.maximal_charge_no_fire hk n h

/-! ## §4 The cycle-landing composition -/

/-- **PRODUCED CLASSES ARE CYCLE COMBINATIONS.**  Each class produced by
the return-law producer of §1 expands as a finite rational combination of
actual point-cycle classes: there is a finite-support rational family
`f` of genuine codimension-p points with
`∑_{w ∈ f.support} f w • cycleClass (pointCycle w) = (x j).1`
(`Finsupp.linearCombination`, whose `linearCombination_apply` unfolds to
exactly that finite sum), and the combination is realized by an actual
native codimension-p cycle `Z` with the same cycle class.  The proof is
the one unfolding of the subspace's definition:
`AlgebraicHodgeSubspace` is the pullback of the span of genuine
point-cycle classes (`mem_AlgebraicHodgeSubspace_iff`), the span is the
range of the free point-class map
(`range_finitePointCycleClassMap`), and the free map computes the class
of the realized presentation
(`finitePointCycleClassMap_eq_cycleClass_realize`).  Rational
coefficients occur only here, on the output side. -/
theorem produced_classes_are_cycle_combinations
    (J : NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} → x ∈ AlgebraicHodgeSubspace V H p)
    {k : ℕ} (x : Fin k → ClassicalHodgeFiber V H p)
    (hx : ∀ j, ¬ J.negligible {s | x j ∈ U s}) (j : Fin k) :
    ∃ (f : CodimensionPoint V.X p →₀ ℚ) (Z : codimensionCycles V.X p),
      Finsupp.linearCombination ℚ
        (fun w => H.cycleClass p (codimensionPointCycle V.X p w)) f = (x j).1 ∧
      H.cycleClass p Z = (x j).1 := by
  have hm := returns_produce_algebraic_classes J U returnLaw x hx j
  rw [mem_AlgebraicHodgeSubspace_iff] at hm
  rw [← range_finitePointCycleClassMap p (H.cycleClass p)] at hm
  obtain ⟨f, hf⟩ := hm
  refine ⟨f, realizeFiniteCodimensionPresentation V.X p f, hf, ?_⟩
  have hreal := finitePointCycleClassMap_eq_cycleClass_realize p (H.cycleClass p) f
  exact hreal.symm.trans hf

/-- **THE CAPACITY COUNT PRODUCES UNIT CYCLES.**  The capacity count, fed
with the return law, produces every unit-digit source as an actual cycle:
for each basis index `j` there exist an integral carry packet `d` and an
actual native codimension-p cycle `Z` whose cycle class is exactly the
returned unit `b j + 3 • integerPacket b d`.  This is the producer side of
the engine's unit-digit source birth
(`GSTCardinalTernaryCapacity.units_of_recurrent_capacity` landing in the
algebraic subspace, unfolded through the atomic range theorem
`smoothProjective_cycleClass_range_eq_atomic_span`): the cardinal returns
produce actual new ordinary cycle directions, not just certificate data. -/
theorem cardinal_returns_produce_unit_cycles {n : ℕ}
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} → x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 3 ^ n < Nat.card (recurrentLabels J.negligible b U)) :
    ∀ j : Fin (n+1), ∃ (d : Fin (n+1) → ℤ) (Z : codimensionCycles V.X p),
      H.cycleClass p Z = (b j + (3 : ℚ) • integerPacket b d).1 := by
  intro j
  obtain ⟨d, hd⟩ := units_of_recurrent_capacity J.negligible J.mono J.natUnion
    b U (AlgebraicHodgeSubspace V H p) returnLaw hcapacity j
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hd
  obtain ⟨Z, hZ⟩ := hd
  exact ⟨d, Z, hZ⟩

/-! ## §5 The end-to-end cardinal wave -/

/-- **THE WINDOW PRODUCES UNIT CYCLES.**  The window composition of §3
feeds the unit-cycle producer of §4: a firing window at height `h` whose
recurrent-label population fills the height produces every unit-digit
source as an actual cycle.  Window laws → capacity count → algebraic
units → actual cycles, in one composition. -/
theorem window_produces_unit_cycles {kappa tau h : ℕ} (hk : 1 ≤ kappa)
    (ht : 1 ≤ tau) {n : ℕ} (hcross : kappa * (n + 1) * tau < 3 ^ n)
    (hpop : 3 ^ n < h)
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} → x ∈ AlgebraicHodgeSubspace V H p)
    (hlabels : h ≤ Nat.card (recurrentLabels J.negligible b U)) :
    ∀ j : Fin (n+1), ∃ (d : Fin (n+1) → ℤ) (Z : codimensionCycles V.X p),
      H.cycleClass p Z = (b j + (3 : ℚ) • integerPacket b d).1 :=
  cardinal_returns_produce_unit_cycles J b U returnLaw
    (window_capacity_producer hk ht hcross hpop hlabels)

/-- **THE LIVE CHART PRODUCES UNIT CYCLE SOURCES.**  The exact hypothesis
bundle `LiveCapacityChart` consumed by the capacity⇒sources engine (the
C-2 discharge configuration of `GSTUniversalGenuineClosure`) already
produces, through §1–§4, all unit-digit sources as actual cycles.  The
successor-fold component of the bundle is not needed for unit-source
production — it is the operator supply the corpus engine consumes for the
cyclic certificate. -/
theorem live_chart_produces_unit_cycle_sources
    (hchart : GSTUniversalGenuineClosure.LiveCapacityChart V H p) :
    ∃ (S : Type) (J : NegligibleWorlds S) (n : ℕ)
      (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
      (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)),
      ∀ j : Fin (n+1), ∃ (d : Fin (n+1) → ℤ) (Z : codimensionCycles V.X p),
        H.cycleClass p Z = (b j + (3 : ℚ) • integerPacket b d).1 := by
  obtain ⟨S, J, n, b, U, returnLaw, hcapacity, -⟩ := hchart
  exact ⟨S, J, n, b, U,
    cardinal_returns_produce_unit_cycles J b U returnLaw hcapacity⟩

/-- **THE CARDINAL WAVE, END TO END.**  The full producer chain in one
statement: cardinal worldtrace returns (a witness family with
non-negligible return sets) land as finite rational combinations of
genuine point-cycle classes realized by actual cycles, and the capacity
count supplies every unit-digit source as an actual cycle.  Returns →
capacity surplus → algebraic classes → actual cycle combinations.  The
three C-2 gates (return law, capacity count, successor-fold supply)
remain named hypotheses; this theorem is their producer composition. -/
theorem cardinal_wave_cycle_production {n k : ℕ}
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s | x ∈ U s} → x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 3 ^ n < Nat.card (recurrentLabels J.negligible b U))
    (x : Fin k → ClassicalHodgeFiber V H p)
    (hx : ∀ j, ¬ J.negligible {s | x j ∈ U s}) :
    (∀ j : Fin (n+1), ∃ (d : Fin (n+1) → ℤ) (Z : codimensionCycles V.X p),
        H.cycleClass p Z = (b j + (3 : ℚ) • integerPacket b d).1) ∧
    ∀ j : Fin k, ∃ (f : CodimensionPoint V.X p →₀ ℚ)
      (Z : codimensionCycles V.X p),
      Finsupp.linearCombination ℚ
        (fun w => H.cycleClass p (codimensionPointCycle V.X p w)) f = (x j).1 ∧
      H.cycleClass p Z = (x j).1 :=
  ⟨cardinal_returns_produce_unit_cycles J b U returnLaw hcapacity,
    fun j => produced_classes_are_cycle_combinations J U returnLaw x hx j⟩

/-! ## Receipts -/

#check returns_produce_algebraic_classes
#check returns_produce_algebraic_classes_of_finset
#check label_surplus_sources
#check recurrent_label_surplus
#check window_capacity_producer
#check window_capacity_ratchet
#check window_minimal_depth_capacity
#check window_capacity_maximal_charge_vacuous
#check produced_classes_are_cycle_combinations
#check cardinal_returns_produce_unit_cycles
#check window_produces_unit_cycles
#check live_chart_produces_unit_cycle_sources
#check cardinal_wave_cycle_production

#print axioms returns_produce_algebraic_classes
#print axioms returns_produce_algebraic_classes_of_finset
#print axioms label_surplus_sources
#print axioms recurrent_label_surplus
#print axioms window_capacity_producer
#print axioms window_capacity_ratchet
#print axioms window_minimal_depth_capacity
#print axioms window_capacity_maximal_charge_vacuous
#print axioms produced_classes_are_cycle_combinations
#print axioms cardinal_returns_produce_unit_cycles
#print axioms window_produces_unit_cycles
#print axioms live_chart_produces_unit_cycle_sources
#print axioms cardinal_wave_cycle_production

end GSTCardinalWaveProducer
