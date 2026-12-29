/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import Mathlib
import GSTResidualProducerLaws
import GSTDiagonalSeedUnit
import GSTAmbientRankOneClosure
import GSTCanonicalGenuineFamily
import GSTClassicalHodgeFiberedCosmology
import GSTUniversalClosureHodgeSubsumption

/-!
# G4-4 — THE MONOGENIC STRATA: THE FREE BRANCH AT ARBITRARY CHARTS

`canonical_live_chart_residual` (`GSTAssemblyIntegration.lean:225-243`) demands,
at every chart `(V, p)` of the canonical family that carries a finite fiber
basis, the MONOGENIC disjunct (ONE genuine native cycle whose class is Hodge and
generates every rational Hodge class of the chart) OR the algebraic-top + supply
disjunct.  The producer corpus had the first disjunct ONLY at weight `0` under
the single-carrier hypothesis (`GSTResidualProducerLaws.lean:142-194`), where
the seed-side Hodge membership is free
(`rationalHodgeSubspace_eq_top_of_degree_zero`,
`GSTFinitePointHodgeData.lean:460-463`).

This module generalizes those single-carrier rows to ARBITRARY charts and mints
the STRATA LAW behind them: the rank-`1` field-module unit content of
`GSTDiagonalSeedUnit` (the seed engine: `RankOneCyclic` :309-310,
`unit_of_field_module` :317-325, `unit_of_field_module_units` :342-346) wired to
the green Mathlib rank-one idiom `finrank_eq_one_iff_of_nonzero'`
(`Mathlib/LinearAlgebra/FiniteDimensional/Basic.lean:605`, section vars :53
`[DivisionRing K] [AddCommGroup V] [Module K V]` — the pin receipt of
`GSTTwelvePointFoldWord.lean:396-399`; green `.mp` fires at
`GSTAmbientRankOneClosure.lean:115,136,159` and
`GSTUniversalClosureHodgeSubsumption.lean:157`).

## The rows

* §1 THE SEED ENGINE WIRED.  At a one-dimensional chart the boss's
  `RankOneCyclic` law fires on the seed class: `finrank = 1` + a nonzero seed
  element turns every fiber element into a scalar multiple of the seed
  (`rankOneCyclic_of_finrank_one_seed`), and the UNIT-ORBIT corollary of the
  engine covers every nonzero element by a unit multiple
  (`unit_orbit_of_finrank_one_seed` — `unit_of_field_module_units` applied
  verbatim).
* §2 THE MONOGENIC CERTIFICATE AT THE STRATA, ARBITRARY CHARTS.
  `monogenicRow_of_finrank_one_seed`: `finrank ℚ (ClassicalHodgeFiber …) = 1`
  plus ONE genuine native cycle with Hodge nonzero class ⇒ `MonogenicRow inp V p`
  — the residual's first disjunct at ANY chart, any weight, any world.  This is
  the direct generalization of the weight-`0` single-carrier rows: at weight
  `0` the membership is free, and the single-carrier read producer below
  collapses to the corpus's own `weight_zero_monogenic_of_spanning`
  (`GSTResidualProducerLaws.lean:184-194`) — here the SAME certificate is
  driven by the rank, not the carrier count.  The DEGENERATE STRATUM is free:
  a dead (`⊥`) fiber carries the zero-cycle certificate
  (`monogenicRow_of_fiber_bot`).
* §3 THE SINGLE-CARRIER ROWS AT ARBITRARY WEIGHT.  The corpus producer
  `weight_zero_monogenic_of_read_surjective` is weight-locked; its engine — the
  read surjectivity `GSTArbitraryWorldExactness.red_surjective V p ell`
  (constructed at EVERY world, EVERY weight, `GSTArbitraryWorldExactness.lean:232-234`),
  the realization `GSTIntegralCycleGroup.realize V p` (:162-164) and the
  singleton law `realize_single` (:191-195) — is weight-agnostic.
  `monogenicRow_of_single_carrier_read` runs the identical proof at ARBITRARY
  `p`, with the two memberships that were free at weight `0` named as the exact
  fiber inputs: the single carrier's point class is Hodge
  (at weight `0` free; at the canonical record's spine it is
  `canonical_pointClass_is_hodge`, `GSTCanonicalGenuineFamily.lean:331-337`),
  and the Hodge fiber lies on the point-class line.  The SPINE-FED variant
  `monogenicRow_of_single_carrier_spanning` fires with read surjectivity AND
  point-class Hodge membership CONSTRUCTED — the only named input left is the
  carrier subsingleton plus the fiber-line spanning.
  `weight_zero_spanning_collapse` + `weight_zero_single_carrier_of_strata`
  certify the p := `0` instance: the green weight-`0` spanning hypothesis
  (the `∑`-form, input-spelled) collapses to the stratum's line-form through
  `Finset.sum_subsingleton` and the definitional spelling bridge
  `canonicalGenuineFamilyOf_cycleClass` (`GSTCanonicalGenuineFamily.lean:310-313`,
  proved by `rfl`).
* §4 THE STRATA LAW AND THE RESIDUAL'S FREE BRANCH.
  `CanonicalMonogenicStrata inp`: every chart of the canonical family is dead
  (`⊥`) or one-dimensional with a genuine nonzero seed — exactly the territory
  where the residual's first disjunct can hold (a single cycle class spans at
  most one dimension; at rank ≥ `2` charts the monogenic disjunct is REFUTED by
  the corpus's own countermodel — the `(M+1)`-point world, `M ≥ 1`,
  `GSTResidualProducerLaws.lean:14-31`; audit R4 discipline: no monogenic
  claims at rank ≥ 2).  From the strata the residual assembles
  (`canonical_live_chart_residual_of_monogenic_strata`), the green rank-one
  territory `CanonicalRankOneCharts`
  (`GSTUniversalClosureHodgeSubsumption.lean:194-203`) feeds the same free
  branch (`canonical_live_chart_residual_of_rank_one_charts` — the sibling of
  `universal_GSTHypothesis_of_rank_one_charts` :211-218, whose S-`1` reduction
  is `rankOneCharts_of_hodge` :226-253), and the campaign tie-in
  `GSTHypothesis_of_per_world_finiteness_and_monogenic_strata` composes with
  `universal_of_finite_worlds_and_residual`
  (`GSTAssemblyIntegration.lean:307-316`): Betti finiteness (M2, task G4-1's
  front) plus the monogenic strata ⇒ the full `GSTHypothesis` for the canonical
  family.

## Scope ledger (no hedging, the territory named)

COVERED: rank-`1` charts with a genuine nonzero seed at arbitrary `(V, p)`;
dead (`⊥`) fibers at arbitrary `(V, p)`; single-carrier charts at arbitrary
weight under the two named fiber inputs; the spine-fed single-carrier row; the
weight-`0` single-carrier row recovered as the `p = 0` instance; the residual's
first disjunct from the strata and from the green rank-one premise; the
per-world-finiteness composition.
NOT COVERED (by REFUTATION, not by shortage): rank ≥ `2` charts — there the
monogenic disjunct is FALSE and the residual must ride the supply branch (the
`GSTResidualProducerComposition` lane); the certification converse
(MonogenicRow ⇒ fiber `⊥` ∨ finrank `= 1`) is one `.mpr` of the pinned rank-one
iff away and is NOT claimed here; concrete per-world cell instances (the
one-point world's rank-`1` row, the quadric H⁰ row) belong to the dead-rows and
live-cells lanes (G4-5, G4-9).

No `sorry`, no new `axiom`, no `native_decide`, no kernel bypass.  The
expected axiom set for every receipt is
`[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTCanonicalGenuineFamily
open GSTAssemblyIntegration
open GSTResidualProducerLaws
open GSTAmbientRankOneClosure

namespace GSTMonogenicStrata

/-! ## §1 The seed engine wired: the boss's rank-one unit law at a stratum -/

/-- **THE SEED ENGINE WIRED.** At a one-dimensional chart, the boss's
`RankOneCyclic` law (`GSTDiagonalSeedUnit.lean:309-310`) fires on the seed
class: every element of the rational Hodge fiber is a rational multiple of the
nonzero seed.  The proof is the pinned rank-one idiom
(`finrank_eq_one_iff_of_nonzero'`, `FiniteDimensional/Basic.lean:605`) read off
at the fiber subtype — zero transport, the Mathlib iff hands out exactly the
`w = k • κ` orientation the engine's law demands. -/
theorem rankOneCyclic_of_finrank_one_seed
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hne : H.cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1) :
    GSTDiagonalSeedUnit.RankOneCyclic (K := ℚ)
      (W := ClassicalHodgeFiber V H p) ⟨H.cycleClass p Z, hZ⟩ := by
  intro w
  have hseed := seed_ne_zero_of_class_ne_zero hZ hne
  obtain ⟨r, hr⟩ :=
    (finrank_eq_one_iff_of_nonzero' ⟨H.cycleClass p Z, hZ⟩ hseed).mp hrank w
  exact ⟨r, hr.symm⟩

/-- **THE UNIT-ORBIT COROLLARY AT A STRATUM.** Every NONZERO element of a
one-dimensional fiber is a UNIT multiple of the nonzero seed — the K3-square
unit content (`E · κ = W`, every nonzero element on the unit orbit of the
diagonal seed), fired by the engine's own
`unit_of_field_module_units` (`GSTDiagonalSeedUnit.lean:342-346`) at the
rank-`1` stratum. -/
theorem unit_orbit_of_finrank_one_seed
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : Nat}
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hne : H.cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1)
    {w : ClassicalHodgeFiber V H p} (hw : w ≠ 0) :
    ∃ k : ℚ, IsUnit k ∧ w = k • ⟨H.cycleClass p Z, hZ⟩ :=
  GSTDiagonalSeedUnit.unit_of_field_module_units
    (rankOneCyclic_of_finrank_one_seed Z hZ hne hrank) hw

/-! ## §2 The monogenic certificate at the strata (arbitrary charts) -/

/-- **THE STRATUM THEOREM — FINRANK `1` ⇒ THE MONOGENIC CERTIFICATE.** At an
ARBITRARY chart `(V, p)` of the canonical family — any world, any weight — a
one-dimensional rational Hodge fiber plus ONE genuine native cycle whose class
is Hodge and nonzero yields `MonogenicRow inp V p`: the residual's FIRST
disjunct, with the seed cycle itself as the generator.  This is the
weight-agnostic generalization of the corpus's weight-`0` single-carrier
producer (`GSTResidualProducerLaws.lean:142-194`): the generation is the wired
seed engine of §1, and the membership is the seed's own hypothesis. -/
theorem monogenicRow_of_finrank_one_seed (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (Z : codimensionCycles V.X p)
    (hZ : (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p))
    (hne : (canonicalGenuineFamilyOf inp V).cycleClass p Z ≠ 0)
    (hrank : Module.finrank ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) = 1) :
    MonogenicRow inp V p := by
  have hseed := seed_ne_zero_of_class_ne_zero hZ hne
  refine ⟨Z, hZ, ?_⟩
  intro x hx
  obtain ⟨r, hr⟩ :=
    (finrank_eq_one_iff_of_nonzero'
      ⟨(canonicalGenuineFamilyOf inp V).cycleClass p Z, hZ⟩ hseed).mp hrank ⟨x, hx⟩
  refine ⟨r, ?_⟩
  have hrc : r • (canonicalGenuineFamilyOf inp V).cycleClass p Z = x := by
    have hv := congrArg Subtype.val hr
    simpa using hv
  exact hrc.symm

/-- **THE DEGENERATE STRATUM IS FREE.** A dead chart — the rational Hodge
fiber is `⊥`, the corpus's dead-weight shape — carries the monogenic
certificate at ZERO cost: the zero cycle's class is `0`, membership is
`Submodule.zero_mem`, and every fiber element is `0 = 0 • 0`.  The monogenic
disjunct is the FREE branch of the residual exactly here and at the rank-`1`
strata of `monogenicRow_of_finrank_one_seed`; at rank ≥ `2` it is refuted. -/
theorem monogenicRow_of_fiber_bot (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hbot : rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p)
      = ⊥) :
    MonogenicRow inp V p := by
  refine ⟨0, ?_, ?_⟩
  · rw [LinearMap.map_zero]
    exact Submodule.zero_mem _
  · intro x hx
    rw [hbot] at hx
    have hx0 : x = 0 := (Submodule.mem_bot (R := ℚ)).mp hx
    refine ⟨0, ?_⟩
    rw [hx0, LinearMap.map_zero, zero_smul]

/-! ## §3 The single-carrier rows generalized to arbitrary weight -/

/-- **THE SINGLE-CARRIER PRODUCER AT ARBITRARY WEIGHT.** The corpus's
weight-`0` read-surjectivity producer, run at ANY `p`: at a chart with ONE
genuine codimension-`p` carrier `c`, read surjectivity
(`GSTArbitraryWorldExactness.red_surjective V p ell`, constructed at every
world and weight) yields an integral cycle `a` reading `1` at `c`, hence
`a c ≠ 0` (`ell ≥ 2`), so `Z := realize V p a` is a genuine native cycle whose
class is the nonzero multiple `(a c : ℚ) • [point c]`.  The two memberships
that are FREE at weight `0` enter as the exact named fiber inputs at arbitrary
weight: `hvc` — the carrier's point class is Hodge (free at `0`; constructed
from the record's spine by `canonical_pointClass_is_hodge`) — and `hspan` —
the Hodge fiber lies on the point-class line.  Without them the claim is false
at `p > 0` (the Hodge fiber is not forced `⊤` there); with them the weight-`0`
proof body applies verbatim. -/
theorem monogenicRow_of_single_carrier_read (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p ell : Nat) (hell : 2 ≤ ell)
    (hsingle : Subsingleton (CodimensionPoint V.X p))
    (c : CodimensionPoint V.X p)
    (hread : Function.Surjective (GSTArbitraryWorldExactness.red V p ell))
    (hvc : (canonicalGenuineFamilyOf inp V).cycleClass p (codimensionPointCycle V.X p c) ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p))
    (hspan : ∀ x : RationalSingularCohomology
        (canonicalGenuineFamilyOf inp V).analytification (2 * p),
      x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
      ∃ q : ℚ, x = q • (canonicalGenuineFamilyOf inp V).cycleClass p
        (codimensionPointCycle V.X p c)) :
    MonogenicRow inp V p := by
  classical
  haveI : Fact (1 < ell) := ⟨hell⟩
  obtain ⟨a, ha⟩ := hread (Finsupp.single c (1 : ZMod ell))
  have h1 : GSTArbitraryWorldExactness.red V p ell a c = 1 := by
    rw [ha, Finsupp.single_apply, if_pos rfl]
  rw [GSTArbitraryWorldExactness.red_apply] at h1
  have hne : a c ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at h1
    exact zero_ne_one h1
  have ha_single : a = Finsupp.single c (a c) := by
    refine Finsupp.ext fun d => ?_
    rw [Finsupp.single_apply, if_pos (Subsingleton.elim c d), Subsingleton.elim d c]
  have hreal : GSTIntegralCycleGroup.realize V p a =
      (a c : ℚ) • codimensionPointCycle V.X p c := by
    rw [ha_single, GSTIntegralCycleGroup.realize_single]
  have hcl : (canonicalGenuineFamilyOf inp V).cycleClass p
      (GSTIntegralCycleGroup.realize V p a) =
      (a c : ℚ) • (canonicalGenuineFamilyOf inp V).cycleClass p
        (codimensionPointCycle V.X p c) := by
    rw [hreal, LinearMap.map_smul]
  refine ⟨GSTIntegralCycleGroup.realize V p a, ?_, ?_⟩
  · rw [hcl]
    exact Submodule.smul_mem _ (a c : ℚ) hvc
  · intro x hx
    obtain ⟨q, hq⟩ := hspan x hx
    refine ⟨q / (a c : ℚ), ?_⟩
    rw [hq, hcl, smul_smul, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hne)]

/-- **THE SPINE-FED SINGLE-CARRIER ROW AT ARBITRARY WEIGHT.** The producer of
§3 with BOTH constructed inputs fired in: the read surjectivity is
`GSTArbitraryWorldExactness.red_surjective V p 2` (modulus `2`, constructed at
every world and weight), and the point-class Hodge membership is the record's
own spine extraction `canonical_pointClass_is_hodge`
(`GSTCanonicalGenuineFamily.lean:331-337`, the `pointClass_is_hodge` artery of
G0-D).  The ONLY named inputs left: the carrier subsingleton and the
fiber-on-the-point-class-line spanning. -/
theorem monogenicRow_of_single_carrier_spanning (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hsingle : Subsingleton (CodimensionPoint V.X p))
    (c : CodimensionPoint V.X p)
    (hspan : ∀ x : RationalSingularCohomology
        (canonicalGenuineFamilyOf inp V).analytification (2 * p),
      x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
      ∃ q : ℚ, x = q • (canonicalGenuineFamilyOf inp V).cycleClass p
        (codimensionPointCycle V.X p c)) :
    MonogenicRow inp V p :=
  monogenicRow_of_single_carrier_read inp V p 2 le_rfl hsingle c
    (GSTArbitraryWorldExactness.red_surjective V p 2)
    (canonical_pointClass_is_hodge inp V p c) hspan

/-- **THE WEIGHT-ZERO SPANNING COLLAPSE.** The corpus's weight-`0` spanning
hypothesis — every degree-`0` class is a rational combination of the unit
point-cycle classes, in the input-record's own spelling — collapses, at a
single carrier, to the stratum's line form in the canonical family's spelling:
every degree-`0` class is a rational multiple of the carrier's point class.
The collapse is `Finset.sum_subsingleton` (the corpus's own weight-`0` step,
`GSTResidualProducerLaws.lean:174-175`) plus the definitional spelling bridge
`canonicalGenuineFamilyOf_cycleClass` (:310-313, `rfl`).  The Hodge membership
premise is discarded: at weight `0` the fiber is forced `⊤`
(`rationalHodgeSubspace_eq_top_of_degree_zero`). -/
theorem weight_zero_spanning_collapse (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) [Fintype (CodimensionPoint V.X 0)]
    (hsingle : Subsingleton (CodimensionPoint V.X 0)) (c : CodimensionPoint V.X 0)
    (hspan : ∀ x : RationalSingularCohomology (inp.analytification V) 0,
      ∃ w : CodimensionPoint V.X 0 → ℚ,
        x = ∑ d : CodimensionPoint V.X 0,
          w d • inp.cycleClass V 0 (codimensionPointCycle V.X 0 d)) :
    ∀ x : RationalSingularCohomology
        (canonicalGenuineFamilyOf inp V).analytification (2 * 0),
      x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading 0) →
      ∃ q : ℚ, x = q • (canonicalGenuineFamilyOf inp V).cycleClass 0
        (codimensionPointCycle V.X 0 c) := by
  classical
  intro x _
  obtain ⟨w, hw⟩ := hspan x
  refine ⟨w c, ?_⟩
  haveI : Subsingleton (CodimensionPoint V.X 0) := hsingle
  rw [hw, Finset.sum_eq_single_of_mem c (Finset.mem_univ c)
    (fun d _ hd => absurd (Subsingleton.elim d c) hd),
    canonicalGenuineFamilyOf_cycleClass inp V 0]

/-- **THE GREEN WEIGHT-`0` SINGLE-CARRIER ROW IS THE `p = 0` INSTANCE OF THE
STRATUM PRODUCER.** From the corpus's own weight-`0` spanning hypothesis
(`GSTResidualProducerLaws.lean:187-190`, verbatim shape) at a single carrier,
the monogenic row follows through the ARBITRARY-WEIGHT engine: read
surjectivity constructed at modulus `2`, the point-class Hodge membership FREE
(`rationalHodgeSubspace_eq_top_of_degree_zero`), the spanning collapsed by
§`weight_zero_spanning_collapse`.  The green producer
`weight_zero_monogenic_of_spanning` (:184-194) lands the same row through the
weight-`0` free memberships; this row certifies the generalization: the weight-
`0` certificate is the `p = 0` stratum of the new machine. -/
theorem weight_zero_single_carrier_of_strata (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) [Fintype (CodimensionPoint V.X 0)]
    (hsingle : Subsingleton (CodimensionPoint V.X 0)) (c : CodimensionPoint V.X 0)
    (hspan : ∀ x : RationalSingularCohomology (inp.analytification V) 0,
      ∃ w : CodimensionPoint V.X 0 → ℚ,
        x = ∑ d : CodimensionPoint V.X 0,
          w d • inp.cycleClass V 0 (codimensionPointCycle V.X 0 d)) :
    MonogenicRow inp V 0 :=
  monogenicRow_of_single_carrier_read inp V 0 2 le_rfl hsingle c
    (GSTArbitraryWorldExactness.red_surjective V 0 2)
    (by
      rw [rationalHodgeSubspace_eq_top_of_degree_zero (canonicalGenuineFamilyOf inp V)]
      exact Submodule.mem_top)
    (weight_zero_spanning_collapse inp V hsingle c hspan)

/-! ## §4 The strata law and the residual's free branch -/

/-- **THE MONOGENIC STRATA LAW.** Every chart of the canonical family is
DEAD — its rational Hodge fiber is `⊥`, the free certificate of
`monogenicRow_of_fiber_bot` — or ONE-DIMENSIONAL with a genuine nonzero seed
cycle.  This is exactly the territory where the residual's first disjunct
holds: one cycle class spans at most one rational dimension, so at a live
rank ≥ `2` chart the monogenic disjunct is refuted by the corpus's own
countermodel (the `(M+1)`-point world, `M ≥ 1`,
`GSTResidualProducerLaws.lean:14-31`); every rank-`1` chart with a seed is
closed by `monogenicRow_of_finrank_one_seed`; every dead chart is closed by
`monogenicRow_of_fiber_bot`.  The basis-premise-free shape (no `hb` gate)
deliberately covers dead charts, where no finite basis exists. -/
def CanonicalMonogenicStrata (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    (rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) = ⊥) ∨
    (Module.finrank ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) = 1 ∧
      ∃ Z : codimensionCycles V.X p,
        (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
          rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
        (canonicalGenuineFamilyOf inp V).cycleClass p Z ≠ 0)

/-- **THE RESIDUAL'S FREE BRANCH FROM THE STRATA.** On the monogenic strata
the campaign-reduced residual `canonical_live_chart_residual` holds through its
FIRST disjunct at EVERY chart — dead charts by the free zero-cycle
certificate, rank-`1` charts by the seed engine — never touching the
algebraic-top face or the operator supply.  Composition with
`universal_of_finite_worlds_and_residual` (`GSTAssemblyIntegration.lean:307-316`)
is the theorem below. -/
theorem canonical_live_chart_residual_of_monogenic_strata (inp : ClassicalG0Inputs)
    (hstrata : CanonicalMonogenicStrata inp) :
    canonical_live_chart_residual inp := by
  intro V p _
  rcases hstrata V p with hbot | ⟨hrank, Z, hZ, hne⟩
  · exact Or.inl (monogenicRow_of_fiber_bot inp V p hbot)
  · exact Or.inl (monogenicRow_of_finrank_one_seed inp V p Z hZ hne hrank)

/-- **THE GREEN RANK-ONE TERRITORY FEEDS THE FREE BRANCH.** The corpus's
rank-one chart premise `CanonicalRankOneCharts`
(`GSTUniversalClosureHodgeSubsumption.lean:194-203` — a genuine nonzero seed
plus `finrank = 1` at every finitely-based chart) discharges the residual's
first disjunct at exactly the charts the residual addresses.  The sibling
composition `universal_GSTHypothesis_of_rank_one_charts` (:211-218) rides the
capacity route instead; under the canonical Hodge conjecture S-`1` the premise
reduces to `finrank ≤ 1` (`rankOneCharts_of_hodge` :226-253). -/
theorem canonical_live_chart_residual_of_rank_one_charts (inp : ClassicalG0Inputs)
    (hRO : GSTUniversalClosureHodgeSubsumption.CanonicalRankOneCharts inp) :
    canonical_live_chart_residual inp := by
  intro V p hb
  obtain ⟨Z, hZ, hne, hrank⟩ := hRO V p hb
  exact Or.inl (monogenicRow_of_finrank_one_seed inp V p Z hZ hne hrank)

/-- **THE CAMPAIGN TIE-IN: FINITENESS + STRATA ⇒ THE HYPOTHESIS.** The
remaining-frontier theorem `universal_of_finite_worlds_and_residual`
(`GSTAssemblyIntegration.lean:307-316`) with the residual supplied by the
monogenic strata: per-world Betti finiteness (the M2 / G4-1 front, here the
named classical input `hper`) plus the strata law ⇒ the full Universal GST
Hypothesis for the canonical family.  The residual's supply branch is never
entered — on the strata the free branch carries every chart. -/
theorem GSTHypothesis_of_per_world_finiteness_and_monogenic_strata
    (inp : ClassicalG0Inputs)
    (hper : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      FiniteDimensional ℚ
        (RationalSingularCohomology (inp.analytification V) (2 * p)))
    (hstrata : CanonicalMonogenicStrata inp) :
    GSTHodgeProofSpine.GSTHypothesis (canonicalGenuineFamilyOf inp) :=
  universal_of_finite_worlds_and_residual inp hper
    (canonical_live_chart_residual_of_monogenic_strata inp hstrata)

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check rankOneCyclic_of_finrank_one_seed
#check unit_orbit_of_finrank_one_seed
#check monogenicRow_of_finrank_one_seed
#check monogenicRow_of_fiber_bot
#check monogenicRow_of_single_carrier_read
#check monogenicRow_of_single_carrier_spanning
#check weight_zero_spanning_collapse
#check weight_zero_single_carrier_of_strata
#check CanonicalMonogenicStrata
#check canonical_live_chart_residual_of_monogenic_strata
#check canonical_live_chart_residual_of_rank_one_charts
#check GSTHypothesis_of_per_world_finiteness_and_monogenic_strata

#print axioms rankOneCyclic_of_finrank_one_seed
#print axioms unit_orbit_of_finrank_one_seed
#print axioms monogenicRow_of_finrank_one_seed
#print axioms monogenicRow_of_fiber_bot
#print axioms monogenicRow_of_single_carrier_read
#print axioms monogenicRow_of_single_carrier_spanning
#print axioms weight_zero_spanning_collapse
#print axioms weight_zero_single_carrier_of_strata
#print axioms canonical_live_chart_residual_of_monogenic_strata
#print axioms canonical_live_chart_residual_of_rank_one_charts
#print axioms GSTHypothesis_of_per_world_finiteness_and_monogenic_strata

end GSTMonogenicStrata

end -- noncomputable section

/-!
MODULE STATUS (G4-4 — the monogenic strata, the free branch at arbitrary
charts).  New content: the seed engine wired
(`rankOneCyclic_of_finrank_one_seed` — the boss's `RankOneCyclic` fired off the
pinned rank-one iff; `unit_orbit_of_finrank_one_seed` — the unit-orbit
corollary), the arbitrary-chart certificate rows
(`monogenicRow_of_finrank_one_seed` — finrank `1` + seed ⇒ the residual's
first disjunct at ANY chart; `monogenicRow_of_fiber_bot` — the dead-fiber free
certificate), the single-carrier generalization
(`monogenicRow_of_single_carrier_read` at arbitrary weight with the two named
fiber inputs; `monogenicRow_of_single_carrier_spanning` with read surjectivity
and the spine's point-class Hodge membership constructed;
`weight_zero_spanning_collapse` + `weight_zero_single_carrier_of_strata` — the
green weight-`0` row recovered as the `p = 0` instance), and the strata law
(`CanonicalMonogenicStrata`, the residual assembly
`canonical_live_chart_residual_of_monogenic_strata`, the rank-one-territory
bridge `canonical_live_chart_residual_of_rank_one_charts`, and the campaign
tie-in `GSTHypothesis_of_per_world_finiteness_and_monogenic_strata`).
Every proof is a mirror of a CI-green corpus body: the read-producer body is
`GSTResidualProducerLaws.lean:152-180` verbatim under `0 → p` with the two
memberships named; the rank-one extraction is
`GSTAmbientRankOneClosure.lean:112-119`; the weight-`0` collapse is
`GSTResidualProducerLaws.lean:172-175` plus the `rfl` spelling bridge
`GSTCanonicalGenuineFamily.lean:310-313`.  ZERO placeholder tokens, ZERO
kernel-bridging tactics, ZERO new axioms; expected axiom set for every
`#print axioms` receipt above: `[propext, Classical.choice, Quot.sound]`.

REGISTRATION NOTE for the push protocol: registered as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTMonogenicStrata"` after
`"GSTResidualProducerLaws"` in the roots list in lakefile.toml) with the
module inventory regenerated in the SAME commit.  Import cone: `Mathlib` +
`GSTResidualProducerLaws` + `GSTDiagonalSeedUnit` + `GSTAmbientRankOneClosure`
+ `GSTCanonicalGenuineFamily` + `GSTClassicalHodgeFiberedCosmology` +
`GSTUniversalClosureHodgeSubsumption` (all existing roots; no new corpus
module enters the cone beyond them).-/
