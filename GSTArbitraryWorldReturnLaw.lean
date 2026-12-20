/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTCardinalTernaryGeometryReturn
import GSTLiveChartCollapse
import GSTCanonicalGenuineFamily

/-!
# THE ARBITRARY-WORLD RETURN LAW — C-2(i) AT ARBITRARY LIVE CHARTS (Wave 23, W2-E)

The named gate C-2 of the universal closure
(`GSTUniversalGenuineClosure.canonical_live_chart_discharge`) asks, at every
non-monogenic live chart of the canonical genuine family, for the full
live-chart capacity configuration `LiveCapacityChart V H p`
(`GSTUniversalGenuineClosure.lean:194-209`): a world type `S`, a
negligible-world structure `J`, a finite fiber basis `b`, a per-world submodule
family `U`, and THREE conjuncts — (i) the arithmetic worldtrace return law,
(ii) the ternary recurrent-label capacity count `3 ^ n < |recurrentLabels|`,
(iii) the strict successor-fold operator supply.

This module isolates conjunct (i) — the C-2(i) return law — as a standalone
proposition `WorldtraceReturnLaw V H p S J U` and proves its complete law at
ARBITRARY charts `(V, H, p)` over ARBITRARY world systems `(S, J)`.  The two
landed ROW-3 instances — `finite_chart_return_law`
(`GSTFiniteWorldCapacityChart.lean:285-298`, the finite-point world) and
`lineOne_returnLaw` (`GSTFiniteLineCapacityChart.lean:354-363`, the finite-line
weight-`1` chart) — are the single-chart specializations of §3 and §5 below.

## The worldtrace return law, isolated (§1)

`WorldtraceReturnLaw V H p S J U` is EXACTLY the first conjunct of
`LiveCapacityChart V H p` (`GSTUniversalGenuineClosure.lean:202-204`) and
EXACTLY the `returnLaw` premise of the green capacity-⇒-sources engine
(`GSTCardinalTernaryGeometryReturn.originalX_sources_of_cardinal_capacity`,
`:31-54`): every class `x` of the chart's rational Hodge fiber whose supporting
world set `{s | x ∈ U s}` is not `J`-negligible lies in the algebraic Hodge
subspace `AlgebraicHodgeSubspace V H p`.

## The three faces of the law (all theorems of this module)

* **THE FREE FACE (§3).**  At EVERY world type `S` and EVERY negligible-world
  structure `J` — `emptyWorlds`, `countableWorlds`, `meagreWorlds`, any other —
  the CONSTANT algebraic family `U := fun _ => AlgebraicHodgeSubspace V H p`
  satisfies the return law with NO hypothesis (`worldtraceReturnLaw_constant`):
  a class outside the algebraic subspace has EMPTY support, and every
  negligible-world structure kills the empty set (`negligible_empty`, §2 — the
  countable-union law over an empty index family).  Hence the isolated
  conjunct (i), read as the existential over world systems demanded by the C-2
  text, is a THEOREM at every chart of every datum
  (`exists_worldtraceReturnLaw`) and at every chart of the canonical genuine
  family (`canonical_worldtraceReturnLaw_row`).  The world apparatus of
  conjunct (i) ALONE carries zero Hodge content.

* **THE CENTERED FACE (§4).**  What the non-negligibility must SEE for the law
  to have content: an algebraic CENTER.  If some world `s₀` carries an algebraic
  submodule (`U s₀ ≤ AlgebraicHodgeSubspace V H p`) and every non-negligibly
  supported class descends to that world, the law holds
  (`worldtraceReturnLaw_of_center`).  The owner's dimension-free profile
  mechanism `negligibleWorlds_profile_descent` (`GSTHilbertFamilyReturn.lean:
  305-322`) supplies the descent from any countable cover of the support sets
  by world profiles whose non-negligible members meet the center, so
  `worldtraceReturnLaw_of_profiles` converts (profile cover + profile
  concentration + algebraic center) into the law — the exact `hdesc` /
  `hcentral` hypothesis layout of `negligibleWorlds_unit_digits_surjective`
  (`GSTHilbertFamilyReturn.lean:277-284`), isolated at the return-law level.

* **THE SHARP FACE (§5).**  At the FULL world family `U := fun _ => ⊤` — the
  world system of BOTH landed ROW-3 instances — the law is EQUIVALENT to the
  chart-level Hodge statement:
  `WorldtraceReturnLaw V H p Unit (emptyWorlds Unit) (fun _ => ⊤) ↔
   AlgebraicHodgeSubspace V H p = ⊤`
  (`worldtraceReturnLaw_full_iff`; the general form at any world system whose
  universe of worlds is itself non-negligible:
  `worldtraceReturnLaw_full_iff_of_universe`).  Non-negligibility at the full
  family sees EVERY class, so the law holds exactly when every class is
  algebraic.  This is the precise sense in which the chart-level Hodge content
  is the irreducible input of the return law at the certified world system; the
  canonical constructor below takes it as a NAMED hypothesis and never assumes
  the target it discharges.

* **THE TOLL (§5).**  `algebraicHodgeSubspace_eq_top_of_returnLaw_capacity`: at
  ANY world system `(S, J, U)` carrying a finite basis, the return law TOGETHER
  WITH the capacity count `3 ^ n < |recurrentLabels J.negligible b U|` FORCES
  the chart-level Hodge statement — the fold-supply conjunct (iii) is NOT
  consumed.  The recurrent labels land in the residue space of the algebraic
  subspace (`units_of_recurrent_capacity`), the cardinality threshold returns
  every unit digit into the algebraic subspace, and the worldtrace arithmetic
  (`actual_source_of_unit_digit_sources`) makes the algebraic subtype
  surjective — a surjective subtype is the whole fiber.  The coupling of
  conjuncts (i)+(ii) at ONE world system is therefore exactly the chart-level
  Hodge statement at that chart: the packaging-identification demand recorded
  by Audit W1-G §2.3 is a FORCED consequence of the gate, not an artifact of a
  chosen packaging.  The light corollary `chartHodgeStatement_of_liveCapacityChart`
  extracts the chart-level Hodge statement from `LiveCapacityChart` through the
  toll alone, without passing through the certificate engine (the collapse
  `GSTLiveChartCollapse.liveCapacityChart_iff` reaches the same conclusion
  through cyclicity, consuming the fold supply).

## Non-circularity ledger

No theorem of this module consumes the GST hypothesis, any orbit law, the
successor-fold supply, or the return law's own conclusion.  The only Hodge
content consumed anywhere is `ChartHodgeStatement` / `AlgebraicHodgeSubspace =
⊤` at a chart, and it enters ONLY as the named hypothesis `hHC` of the
canonical full-family constructor `canonical_worldtraceReturnLaw_full_of_chartHodge`
— where §5 proves it EQUIVALENT to the law being constructed.  Every proof is
a composition of CI-green corpus pieces; ZERO placeholder tokens, ZERO
kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTCardinalTernaryCapacity
open GSTHilbertFamilyReturn
open GSTNativeWorldtraceSourceReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTStratificationGate
open GSTCanonicalGenuineFamily

namespace GSTArbitraryWorldReturnLaw

/-! ## §1 The isolated return-law predicate -/

/-- **THE WORLDTRACE RETURN LAW (C-2(i)), ISOLATED.**  Conjunct (i) of the
live-chart capacity configuration (`GSTUniversalGenuineClosure.lean:202-204`)
and the `returnLaw` premise of the capacity-⇒-sources engine
(`GSTCardinalTernaryGeometryReturn.lean:35-36`), packaged as one name: every
class of the chart's rational Hodge fiber whose supporting world set
`{s | x ∈ U s}` is not `J`-negligible is an algebraic-cycle class. -/
def WorldtraceReturnLaw
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V)
    (p : Nat)
    (S : Type*) (J : NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)) : Prop :=
  ∀ x : ClassicalHodgeFiber V H p,
    ¬ J.negligible {s : S | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p

/-- Every live capacity chart carries a worldtrace return law: the isolated
conjunct (i) is exactly the first component of the configuration. -/
theorem exists_returnLaw_of_liveCapacityChart
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (h : LiveCapacityChart V H p) :
    ∃ (S : Type) (J : NegligibleWorlds S)
      (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)),
      WorldtraceReturnLaw V H p S J U := by
  obtain ⟨S, J, n, b, U, hret, hcap, hT⟩ := h
  exact ⟨S, J, U, hret⟩

/-! ## §2 The empty-world law -/

/-- **EVERY NEGLIGIBLE-WORLD STRUCTURE KILLS THE EMPTY WORLD SET.**  The
countable-union law over an empty index family: the union of no negligible
sets is the empty set, and that union is negligible.  The index type is an
empty subtype of the corpus's certified countable address type `Fin 0 → ℤ`
(the `Countable` resolution path of `recurrentLabels_land`'s index
`{a : Fin n → ℤ // residue a = v}`, `GSTCardinalTernaryCapacity.lean:154-161`,
applied at `n = 0`). -/
theorem negligible_empty {S : Type*} (J : NegligibleWorlds S) :
    J.negligible (∅ : Set S) := by
  have h : J.negligible
      (⋃ _f : {a : Fin 0 → ℤ // False}, (∅ : Set S)) :=
    J.natUnion (fun _f : {a : Fin 0 → ℤ // False} => (∅ : Set S))
      (fun i => i.2.elim)
  have hunion : (⋃ _f : {a : Fin 0 → ℤ // False}, (∅ : Set S)) = (∅ : Set S) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
    exact i.2.elim
  rwa [hunion] at h

/-! ## §3 The free face: the constant algebraic family at arbitrary worlds -/

/-- **THE ARBITRARY-WORLD RETURN LAW (FREE FACE).**  At every world type and
every negligible-world structure, the constant algebraic family satisfies the
return law UNCONDITIONALLY: a class in the algebraic subspace is returned, and
a class outside it has empty support — negligible by §2.  The C-2(i)
existential is therefore a theorem at every chart, with the world apparatus
contributing no Hodge content on its own. -/
theorem worldtraceReturnLaw_constant
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (S : Type*) (J : NegligibleWorlds S) :
    WorldtraceReturnLaw V H p S J (fun _ => AlgebraicHodgeSubspace V H p) := by
  intro x hneg
  by_cases hxA : x ∈ AlgebraicHodgeSubspace V H p
  · exact hxA
  · exfalso
    apply hneg
    have hset : {s : S | x ∈ (fun _ : S => AlgebraicHodgeSubspace V H p) s}
        = (∅ : Set S) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact hxA hs
    rw [hset]
    exact negligible_empty J

/-- The free face at the countable worlds (`countableWorlds`,
`GSTHilbertFamilyReturn.lean:265-268`). -/
theorem worldtraceReturnLaw_countable
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (S : Type*) :
    WorldtraceReturnLaw V H p S (countableWorlds S)
      (fun _ => AlgebraicHodgeSubspace V H p) :=
  worldtraceReturnLaw_constant V H p S (countableWorlds S)

/-- The free face at the meagre worlds (`meagreWorlds`,
`GSTHilbertFamilyReturn.lean:270-273`). -/
theorem worldtraceReturnLaw_meagre
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (S : Type*) [TopologicalSpace S] :
    WorldtraceReturnLaw V H p S (meagreWorlds S)
      (fun _ => AlgebraicHodgeSubspace V H p) :=
  worldtraceReturnLaw_constant V H p S (meagreWorlds S)

/-- **THE C-2(i) EXISTENTIAL IS A THEOREM AT EVERY CHART.**  Read as the
standalone existential of the C-2 text — some world type, some
negligible-world structure, some per-world submodule family, every
non-negligibly returned class algebraic — the return law holds at every chart
of every datum with NO hypothesis. -/
theorem exists_worldtraceReturnLaw
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat) :
    ∃ (S : Type) (J : NegligibleWorlds S)
      (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)),
      WorldtraceReturnLaw V H p S J U :=
  ⟨Unit, emptyWorlds Unit, fun _ => AlgebraicHodgeSubspace V H p,
    worldtraceReturnLaw_constant V H p Unit (emptyWorlds Unit)⟩

/-! ## §4 The centered face: what the non-negligibility must see -/

/-- **THE CENTER CONSTRUCTOR.**  If one world `s₀` carries an algebraic
submodule and every non-negligibly supported class descends to that world, the
return law holds: the non-negligibility sees the algebraic center. -/
theorem worldtraceReturnLaw_of_center
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (S : Type*) (J : NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)) (s₀ : S)
    (hcentral : U s₀ ≤ AlgebraicHodgeSubspace V H p)
    (hdesc : ∀ x : ClassicalHodgeFiber V H p,
      ¬ J.negligible {s : S | x ∈ U s} → x ∈ U s₀) :
    WorldtraceReturnLaw V H p S J U :=
  fun x hx => hcentral (hdesc x hx)

/-- **THE PROFILE CONSTRUCTOR.**  The owner's dimension-free descent
(`negligibleWorlds_profile_descent`, `GSTHilbertFamilyReturn.lean:305-322`)
supplies the center descent from any countable cover of the support sets by
world profiles whose non-negligible members all meet the center world; an
algebraic center then closes the law.  This is the world-concentration form
of the return law: non-negligibility must see the algebraic center. -/
theorem worldtraceReturnLaw_of_profiles
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (S : Type*) (J : NegligibleWorlds S)
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)) (s₀ : S)
    {I : Type} [Countable I] (L : ClassicalHodgeFiber V H p → I → Set S)
    (hcover : ∀ x : ClassicalHodgeFiber V H p, {s : S | x ∈ U s} = ⋃ i, L x i)
    (hprofile : ∀ (x : ClassicalHodgeFiber V H p) (i : I),
      ¬ J.negligible (L x i) → s₀ ∈ L x i)
    (hcentral : U s₀ ≤ AlgebraicHodgeSubspace V H p) :
    WorldtraceReturnLaw V H p S J U :=
  worldtraceReturnLaw_of_center V H p S J U s₀ hcentral
    (negligibleWorlds_profile_descent J U s₀ L hcover hprofile)

/-! ## §5 The sharp face and the toll -/

/-- The universe of worlds is non-negligible at the coarsest structure on the
single world (twin of `lineOne_world_support_nonnegligible`,
`GSTFiniteLineCapacityChart.lean:330-343`). -/
theorem universe_nonnegligible_at_emptyWorlds_unit :
    ¬ (emptyWorlds Unit).negligible (Set.univ : Set Unit) := by
  intro hneg
  have hm : () ∈ (Set.univ : Set Unit) := Set.mem_univ ()
  change (Set.univ : Set Unit) = ∅ at hneg
  rw [hneg] at hm
  exact absurd hm (by simp)

/-- **THE GENERAL FULL-FAMILY EQUIVALENCE.**  At ANY world system whose
universe of worlds is itself non-negligible, the return law at the full world
family `U := fun _ => ⊤` is equivalent to the chart-level Hodge statement:
non-negligibility sees every class, so the law holds exactly when every class
is algebraic. -/
theorem worldtraceReturnLaw_full_iff_of_universe
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    (S : Type*) (J : NegligibleWorlds S)
    (huniv : ¬ J.negligible (Set.univ : Set S)) :
    WorldtraceReturnLaw V H p S J
        (fun _ : S => (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p))) ↔
      AlgebraicHodgeSubspace V H p = ⊤ := by
  constructor
  · intro hret
    apply Submodule.eq_top_iff'.mpr
    intro x
    apply hret x
    intro hneg
    apply huniv
    have hset : {s : S | x ∈ (fun _ : S =>
        (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p))) s} = (Set.univ : Set S) := by
      ext s
      simp only [Set.mem_setOf_eq]
      exact ⟨fun _ => Set.mem_univ s, fun _ => Submodule.mem_top⟩
    rwa [hset] at hneg
  · intro htop x _
    rw [htop]
    exact Submodule.mem_top

/-- **THE RETURN LAW AT THE FULL WORLD FAMILY IS THE CHART-LEVEL HODGE
STATEMENT.**  At `(Unit, emptyWorlds Unit, fun _ => ⊤)` — the world system of
BOTH landed ROW-3 instances — the return law holds exactly when the algebraic
Hodge subspace is the whole fiber: the arbitrary-chart form of the ROW-3
content receipts (`finite_chart_return_law`, `GSTFiniteWorldCapacityChart.
lean:285-298`; `lineOne_returnLaw`, `GSTFiniteLineCapacityChart.lean:354-363`).
The chart-level Hodge statement is therefore the irreducible input of the
return law at the certified world system. -/
theorem worldtraceReturnLaw_full_iff
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat) :
    WorldtraceReturnLaw V H p Unit (emptyWorlds Unit)
        (fun _ : Unit => (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p))) ↔
      AlgebraicHodgeSubspace V H p = ⊤ :=
  worldtraceReturnLaw_full_iff_of_universe V H p Unit (emptyWorlds Unit)
    universe_nonnegligible_at_emptyWorlds_unit

/-- **THE TOLL: THE RETURN LAW PLUS THE CAPACITY COUNT FORCES THE CHART-LEVEL
HODGE STATEMENT — AT EVERY WORLD SYSTEM.**  Take ANY world type, ANY
negligible-world structure, ANY per-world submodule family carrying a finite
basis.  If the return law holds there AND the recurrent-label population
exceeds the ternary capacity `3 ^ n`, then the algebraic Hodge subspace is the
whole fiber.  The fold-supply conjunct of `LiveCapacityChart` is NOT consumed.
Proof: `units_of_recurrent_capacity` lands every unit digit in the algebraic
subspace; `actual_source_of_unit_digit_sources` (the worldtrace arithmetic)
makes the algebraic subtype surjective; a surjective subtype is the whole
fiber.  The coupling of conjuncts (i)+(ii) at one world system is thereby
EXACTLY the chart-level Hodge statement at that chart — Audit W1-G §2.3's
packaging-identification demand is a forced consequence of the gate, not an
artifact of a chosen packaging. -/
theorem algebraicHodgeSubspace_eq_top_of_returnLaw_capacity
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    {S : Type*} (J : NegligibleWorlds S) (n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (hret : WorldtraceReturnLaw V H p S J U)
    (hcap : 3 ^ n < Nat.card (recurrentLabels J.negligible b U)) :
    AlgebraicHodgeSubspace V H p = ⊤ := by
  have hu := units_of_recurrent_capacity J.negligible J.mono J.natUnion
    b U (AlgebraicHodgeSubspace V H p) hret hcap
  have hs : Function.Surjective (AlgebraicHodgeSubspace V H p).subtype := by
    apply actual_source_of_unit_digit_sources
      (AlgebraicHodgeSubspace V H p).subtype b
    intro j
    obtain ⟨d, hd⟩ := hu j
    exact ⟨⟨b j + (3 : ℚ) • integerPacket b d, hd⟩, d, rfl⟩
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨a, ha⟩ := hs x
  have hm : x ∈ AlgebraicHodgeSubspace V H p := by
    rw [← ha]
    exact a.property
  exact hm

/-- **THE TOLL, CHART FORM.**  The coupled conjuncts (i)+(ii) at any world
system entail the chart-level Hodge statement. -/
theorem chartHodgeStatement_of_returnLaw_capacity
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat)
    {S : Type*} (J : NegligibleWorlds S) (n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (hret : WorldtraceReturnLaw V H p S J U)
    (hcap : 3 ^ n < Nat.card (recurrentLabels J.negligible b U)) :
    ChartHodgeStatement V H p :=
  (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top V H p).mpr
    (algebraicHodgeSubspace_eq_top_of_returnLaw_capacity V H p J n b U hret hcap)

/-- **THE LIGHT PATH FROM THE FULL CONFIGURATION.**  A live capacity chart
yields the chart-level Hodge statement through the toll alone — the
successor-fold supply conjunct is not consumed.  (The collapse
`GSTLiveChartCollapse.liveCapacityChart_iff` reaches the same conclusion
through the certificate engine, which does consume the fold supply.) -/
theorem chartHodgeStatement_of_liveCapacityChart
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (h : LiveCapacityChart V H p) :
    ChartHodgeStatement V H p := by
  obtain ⟨S, J, n, b, U, hret, hcap, hT⟩ := h
  exact chartHodgeStatement_of_returnLaw_capacity V H p J n b U hret hcap

/-- **CONSUMPTION RECEIPT.**  The isolated predicate feeds the green
capacity-⇒-sources engine verbatim (`GSTCardinalTernaryGeometryReturn.lean:
31-54`). -/
theorem returnLaw_feeds_sources_engine
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    {S : Type*} (J : NegligibleWorlds S) (n : Nat)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (hret : WorldtraceReturnLaw V H p S J U)
    (hcap : 3 ^ n < Nat.card (recurrentLabels J.negligible b U)) :
    ∀ x : ClassicalHodgeFiber V H p, ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = x.1 :=
  GSTCardinalTernaryGeometryReturn.originalX_sources_of_cardinal_capacity
    n J b U hret hcap

/-! ## §6 The canonical-family rows -/

/-- **THE C-2(i) ROW AT THE CANONICAL FAMILY, UNCONDITIONAL.**  At every world
and every weight of the canonical genuine family, the isolated return-law
existential holds with the constant algebraic family — no input-record field
and no chart-level Hodge hypothesis consumed. -/
theorem canonical_worldtraceReturnLaw_row (inp : ClassicalG0Inputs) :
    ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      ∃ (S : Type) (J : NegligibleWorlds S)
        (U : S → Submodule ℚ
          (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
        WorldtraceReturnLaw V (canonicalGenuineFamilyOf inp V) p S J U :=
  fun V p => exists_worldtraceReturnLaw V (canonicalGenuineFamilyOf inp V) p

/-- **THE FULL-FAMILY ROW AT THE CANONICAL FAMILY, FROM THE NAMED HYPOTHESIS.**
The chart-level Hodge statement of the canonical datum — the irreducible input
of §5, here a NAMED hypothesis and never an assumed target — constructs the
return law at the certified world system `(Unit, emptyWorlds Unit, fun _ => ⊤)`. -/
theorem canonical_worldtraceReturnLaw_full_of_chartHodge
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hHC : ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p) :
    WorldtraceReturnLaw V (canonicalGenuineFamilyOf inp V) p Unit (emptyWorlds Unit)
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) :=
  (worldtraceReturnLaw_full_iff V (canonicalGenuineFamilyOf inp V) p).mpr
    ((chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top
      V (canonicalGenuineFamilyOf inp V) p).mp hHC)

/-- **THE C-2 GATE FORCES THE CHART-LEVEL HODGE STATEMENT AT EVERY LIVE
BASIS-CARRYING CHART.**  Audit W1-G §2.3 promoted to a theorem: the live
branch of `canonical_live_chart_discharge` entails the chart-level Hodge
statement at its chart, so the gate's live-branch content is exactly the
chart-level Hodge statement plus the operator supply, and the datum
identification demand is a forced consequence rather than a packaging
artifact. -/
theorem canonical_live_chart_discharge_forces_chartHodge
    (inp : ClassicalG0Inputs)
    (hC2 : canonical_live_chart_discharge inp)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) :
    (∃ Z : codimensionCycles V.X p,
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
      ∀ x : RationalSingularCohomology
          (canonicalGenuineFamilyOf inp V).analytification (2 * p),
        x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
        ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z) ∨
    ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p := by
  rcases hC2 V p hb with hmono | hlive
  · exact Or.inl hmono
  · exact Or.inr (chartHodgeStatement_of_liveCapacityChart hlive)

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check WorldtraceReturnLaw
#check exists_returnLaw_of_liveCapacityChart
#check negligible_empty
#check worldtraceReturnLaw_constant
#check worldtraceReturnLaw_countable
#check worldtraceReturnLaw_meagre
#check exists_worldtraceReturnLaw
#check worldtraceReturnLaw_of_center
#check worldtraceReturnLaw_of_profiles
#check universe_nonnegligible_at_emptyWorlds_unit
#check worldtraceReturnLaw_full_iff_of_universe
#check worldtraceReturnLaw_full_iff
#check algebraicHodgeSubspace_eq_top_of_returnLaw_capacity
#check chartHodgeStatement_of_returnLaw_capacity
#check chartHodgeStatement_of_liveCapacityChart
#check returnLaw_feeds_sources_engine
#check canonical_worldtraceReturnLaw_row
#check canonical_worldtraceReturnLaw_full_of_chartHodge
#check canonical_live_chart_discharge_forces_chartHodge
#print axioms negligible_empty
#print axioms worldtraceReturnLaw_constant
#print axioms worldtraceReturnLaw_of_center
#print axioms worldtraceReturnLaw_of_profiles
#print axioms worldtraceReturnLaw_full_iff_of_universe
#print axioms worldtraceReturnLaw_full_iff
#print axioms algebraicHodgeSubspace_eq_top_of_returnLaw_capacity
#print axioms chartHodgeStatement_of_returnLaw_capacity
#print axioms chartHodgeStatement_of_liveCapacityChart
#print axioms returnLaw_feeds_sources_engine
#print axioms canonical_worldtraceReturnLaw_row
#print axioms canonical_worldtraceReturnLaw_full_of_chartHodge
#print axioms canonical_live_chart_discharge_forces_chartHodge

end GSTArbitraryWorldReturnLaw

end -- noncomputable section

/-!
MODULE STATUS (Wave 23, W2-E — the C-2(i) return law at arbitrary worlds;
hypothesis-free assembly of green pieces plus one new structure-level lemma).
New content: `WorldtraceReturnLaw` (the isolated C-2(i) conjunct),
`negligible_empty` (every negligible-world structure kills the empty world
set — the countable-union law over an empty index family),
`worldtraceReturnLaw_constant` / `_countable` / `_meagre` /
`exists_worldtraceReturnLaw` (the FREE face: the return-law existential holds
at every chart over every world system, no hypothesis),
`worldtraceReturnLaw_of_center` / `_of_profiles` (the CENTERED face: the
`hdesc`/`hcentral` world-concentration layout of the owner's
`negligibleWorlds_unit_digits_surjective`, isolated at the return-law level),
`worldtraceReturnLaw_full_iff_of_universe` / `worldtraceReturnLaw_full_iff`
(the SHARP face: at the full world family the law IS the chart-level Hodge
statement — the arbitrary-chart generalization of both landed ROW-3 content
receipts), `algebraicHodgeSubspace_eq_top_of_returnLaw_capacity` and its chart
form (THE TOLL: conjuncts (i)+(ii) at ANY world system force the chart-level
Hodge statement, the fold supply NOT consumed — Audit W1-G §2.3 promoted to a
theorem), `chartHodgeStatement_of_liveCapacityChart` (the light path from the
full configuration), `returnLaw_feeds_sources_engine` (the verbatim engine
consumption receipt), and the canonical rows
`canonical_worldtraceReturnLaw_row` /
`canonical_worldtraceReturnLaw_full_of_chartHodge` /
`canonical_live_chart_discharge_forces_chartHodge`.  ZERO placeholder tokens,
ZERO kernel-bridging tactics, ZERO new axioms; expected axiom set for every
`#print axioms` receipt above: `[propext, Classical.choice, Quot.sound]`.

The module does NOT discharge the capacity count or the fold supply at any new
chart, and the C-2 gate stays a named hypothesis of the universal closure;
what lands is the complete law OF the return-law conjunct — free alone,
equivalent to the chart-level Hodge statement at the certified full family,
and forcing it when coupled with the capacity count.

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTArbitraryWorldReturnLaw"` to the roots
list in lakefile.toml) — never a lane 4 entry — and regenerate the module
inventory (scripts/gst-proof/import-map.py) in the SAME commit.  The import
cone is the union of the cones of three existing spine roots
(`GSTCardinalTernaryGeometryReturn`, `GSTLiveChartCollapse`,
`GSTCanonicalGenuineFamily`); no new module enters any checked lane's closure.
-/
