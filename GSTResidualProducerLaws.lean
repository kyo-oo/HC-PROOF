/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTAssemblyIntegration
import GSTArbitraryWorldExactness
import GSTIntegralCycleGroup
import GSTClassicalHodgeCodimensionZeroFundamentalCycle
import GSTFinitePointHodgeData

/-!
# R4-F-1 — PRODUCER LAWS FOR THE RESIDUAL'S MONOGENIC DISJUNCT (obligation F)

`GSTAssemblyIntegration.canonical_live_chart_residual` asks, at every chart with a
finite fiber basis, for the MONOGENIC disjunct (ONE genuine cycle whose class is
Hodge and generates every rational Hodge class) OR the algebraic-top + supply
disjunct.  This module produces the FIRST disjunct at weight `0`.

## Honest correction of the proposed shape

"Read surjectivity + point-class spanning ⇒ monogenic at every finite-point world"
is FALSE, and the corpus says so: the `(M+1)`-point world has `H⁰ ≅ ℚ^{M+1}` spanned
by its point classes (`GSTFinitePointHodgeData.zeroCycleClass_point`) and the read
is UNCONDITIONALLY surjective everywhere (`GSTArbitraryWorldExactness.red_surjective`),
yet the chart is "genuinely non-monogenic as soon as `M ≥ 1`"
(`GSTAssemblyIntegration.lean:117`): no single class generates a rank-`≥ 2` fiber.
The honest producer takes the missing third ingredient as the SINGLE-CARRIER
hypothesis (`Subsingleton (CodimensionPoint V.X 0)`: one irreducible component),
under which spanning collapses to generation by one class.  The read is consumed
genuinely: at a single carrier, surjectivity of `red` yields an integral cycle of
nonzero multiplicity (`ell ≥ 2`), so its realization's class is a NONZERO rational
multiple of the point class and generates the same line.

## Honest scope

COVERED: weight-`0` charts with ONE carrier whose point classes span `H⁰`.  Spanning
sources: the finite worlds (`GSTFinitePointCohomology.finitePointCohomologyIso` +
`zeroCycleClass_point`); a general carrier under the C-0 leaf
(`GSTComponentCohomologyZero.componentCohomologyZeroEquiv`, the `haug` of
`GSTAssemblyIntegration.weight_zero_family_row_of_augmentation`).
NOT COVERED: multi-carrier weight-`0` charts (`M ≥ 1` finite worlds — there the
residual's SECOND disjunct holds, `finite_world_residual_row`) and EVERY
positive-weight chart, where the Hodge fiber is no longer forced to `⊤`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation GSTCanonicalGenuineFamily GSTAssemblyIntegration
open GSTFinitePointHodgeData GSTClassicalHodgeCodimensionZeroFundamentalCycle

namespace GSTResidualProducerLaws

/-! ## §1 The monogenic row and its place in the residual -/

/-- **THE MONOGENIC ROW** — the first disjunct of `canonical_live_chart_residual` at `(V, p)`. -/
def MonogenicRow (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : Nat) : Prop :=
  ∃ Z : codimensionCycles V.X p,
    (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
    ∀ x : RationalSingularCohomology (canonicalGenuineFamilyOf inp V).analytification (2 * p),
      x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
      ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z

/-- Rows feed the residual: a monogenic row at every chart discharges it outright. -/
theorem canonical_live_chart_residual_of_monogenic (inp : ClassicalG0Inputs)
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), MonogenicRow inp V p) :
    canonical_live_chart_residual inp :=
  fun V p _ => Or.inl (h V p)

/-! ## §2 The free half: at weight 0 the Hodge membership is unconditional -/

/-- **THE WEIGHT-ZERO REDUCTION.** At `p = 0` the row is EXACTLY "one cycle class
generates `H⁰`": the membership conjunct is free, since the weight-`0` rational Hodge
fiber is forced to `⊤` for ANY Hodge data (`rationalHodgeSubspace_eq_top_of_degree_zero`). -/
theorem weightZero_monogenicRow_iff (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) :
    MonogenicRow inp V 0 ↔
      ∃ Z : codimensionCycles V.X 0,
        ∀ x : RationalSingularCohomology (inp.analytification V) 0,
          ∃ r : ℚ, x = r • inp.cycleClass V 0 Z := by
  have htop : rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading 0) = ⊤ :=
    rationalHodgeSubspace_eq_top_of_degree_zero (canonicalGenuineFamilyOf inp V)
  constructor
  · rintro ⟨Z, _, hgen⟩
    refine ⟨Z, fun x => hgen x ?_⟩
    rw [htop]; exact Submodule.mem_top
  · rintro ⟨Z, hgen⟩
    refine ⟨Z, ?_, fun x _ => hgen x⟩
    rw [htop]; exact Submodule.mem_top

/-! ## §3 The construction: the all-ones cycle, its realization, its read -/

/-- The codimension-`0` carrier index is finite at EVERY world (`finite_coheight_zero`). -/
instance codimensionZeroPoint_fintype (V : SmoothProjectiveComplexScheme) :
    Fintype (CodimensionPoint V.X 0) := by
  haveI : Finite (CodimensionPoint V.X 0) :=
    Set.finite_coe_iff.mp (finite_coheight_zero V)
  exact Fintype.ofFinite _

/-- **THE ALL-ONES INTEGRAL CYCLE**: multiplicity one at every carrier (basis-sum). -/
def allOnesCycle (V : SmoothProjectiveComplexScheme) (p : Nat)
    [Fintype (CodimensionPoint V.X p)] : GSTIntegralCycleGroup.IntegralCycleGroup V p :=
  ∑ c : CodimensionPoint V.X p, Finsupp.single c 1

/-- Its realization is the basis-sum of the corpus's unit point cycles. -/
theorem realize_allOnesCycle (V : SmoothProjectiveComplexScheme) (p : Nat)
    [Fintype (CodimensionPoint V.X p)] :
    GSTIntegralCycleGroup.realize V p (allOnesCycle V p) =
      ∑ c : CodimensionPoint V.X p, codimensionPointCycle V.X p c := by
  show GSTIntegralCycleGroup.realize V p (∑ c : CodimensionPoint V.X p, Finsupp.single c 1) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [GSTIntegralCycleGroup.realize_single, Int.cast_one, one_smul]

/-- Its mod-`ell` read is the all-ones read vector (coordinatewise `1`). -/
theorem red_allOnesCycle (V : SmoothProjectiveComplexScheme) (p ell : Nat)
    [Fintype (CodimensionPoint V.X p)] (d : CodimensionPoint V.X p) :
    GSTArbitraryWorldExactness.red V p ell (allOnesCycle V p) d = 1 := by
  classical
  have h : ∀ c : CodimensionPoint V.X p,
      GSTArbitraryWorldExactness.red V p ell (Finsupp.single c 1) d =
        (if c = d then (1 : ZMod ell) else 0) := by
    intro c
    rw [GSTArbitraryWorldExactness.red_single, Finsupp.single_apply, Int.cast_one]
  show GSTArbitraryWorldExactness.red V p ell (∑ c : CodimensionPoint V.X p, Finsupp.single c 1) d = 1
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun c _ => h c),
    Finset.sum_eq_single_of_mem d (Finset.mem_univ _) (fun c _ hc => by rw [if_neg hc]),
    if_pos rfl]

/-! ## §4 THE PRODUCER -/

/-- **THE WEIGHT-ZERO MONOGENIC PRODUCER.** At a weight-`0` chart with ONE codimension-`0`
carrier `c`, from READ SURJECTIVITY (`hread` — the theorem `red_surjective V 0 ell`) and
POINT-CLASS SPANNING (`hspan`: every degree-`0` class is a rational combination of the unit
point-cycle classes; sources in the header), the monogenic row holds: `hread` yields an integral
cycle `a` with `red a = single c 1`, hence `a c ≠ 0` (`ell ≥ 2`), so `Z := realize V 0 a` is a
nonzero rational multiple of the point cycle and its class generates `H⁰` (`Finset.sum_eq_single`).
Without the single-carrier hypothesis the claim is false (the `(M+1)`-point world, `M ≥ 1`). -/
theorem weight_zero_monogenic_of_read_surjective (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (ell : Nat) (hell : 2 ≤ ell)
    [Fintype (CodimensionPoint V.X 0)] (hsingle : Subsingleton (CodimensionPoint V.X 0))
    (c : CodimensionPoint V.X 0)
    (hread : Function.Surjective (GSTArbitraryWorldExactness.red V 0 ell))
    (hspan : ∀ x : RationalSingularCohomology (inp.analytification V) 0,
      ∃ w : CodimensionPoint V.X 0 → ℚ,
        x = ∑ d : CodimensionPoint V.X 0,
          w d • inp.cycleClass V 0 (codimensionPointCycle V.X 0 d)) :
    MonogenicRow inp V 0 := by
  classical
  haveI : Fact (1 < ell) := ⟨hell⟩
  -- the read engine: an integral cycle reading `1` at the single carrier
  obtain ⟨a, ha⟩ := hread (Finsupp.single c (1 : ZMod ell))
  have h1 : GSTArbitraryWorldExactness.red V 0 ell a c = 1 := by
    rw [ha, Finsupp.single_apply, if_pos rfl]
  rw [GSTArbitraryWorldExactness.red_apply] at h1
  have hne : a c ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at h1
    exact zero_ne_one h1
  -- a single-carrier integral cycle is the singleton at `c`
  have ha_single : a = Finsupp.single c (a c) := by
    refine Finsupp.ext fun d => ?_
    rw [Finsupp.single_apply, if_pos (Subsingleton.elim c d), Subsingleton.elim d c]
  have hreal : GSTIntegralCycleGroup.realize V 0 a =
      (a c : ℚ) • codimensionPointCycle V.X 0 c := by
    rw [ha_single, GSTIntegralCycleGroup.realize_single, Finsupp.single_apply, if_pos rfl]
  apply (weightZero_monogenicRow_iff inp V).mpr
  refine ⟨GSTIntegralCycleGroup.realize V 0 a, fun x => ?_⟩
  obtain ⟨w, hw⟩ := hspan x
  have hw' : x = w c • inp.cycleClass V 0 (codimensionPointCycle V.X 0 c) := by
    rw [hw, Finset.sum_eq_single_of_mem c (Finset.mem_univ c)
      (fun d _ hd => absurd (Subsingleton.elim d c) hd)]
  have hcl : inp.cycleClass V 0 (GSTIntegralCycleGroup.realize V 0 a) =
      (a c : ℚ) • inp.cycleClass V 0 (codimensionPointCycle V.X 0 c) := by
    rw [hreal, LinearMap.map_smul]
  refine ⟨w c / (a c : ℚ), ?_⟩
  rw [hw', hcl, smul_smul, div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hne)]

/-- The producer with the CONSTRUCTED surjectivity fired in (`red_surjective`,
modulus `2`): the single-carrier weight-`0` row costs exactly the spanning input. -/
theorem weight_zero_monogenic_of_spanning (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) [Fintype (CodimensionPoint V.X 0)]
    (hsingle : Subsingleton (CodimensionPoint V.X 0)) (c : CodimensionPoint V.X 0)
    (hspan : ∀ x : RationalSingularCohomology (inp.analytification V) 0,
      ∃ w : CodimensionPoint V.X 0 → ℚ,
        x = ∑ d : CodimensionPoint V.X 0,
          w d • inp.cycleClass V 0 (codimensionPointCycle V.X 0 d)) :
    MonogenicRow inp V 0 :=
  weight_zero_monogenic_of_read_surjective (inp := inp) (V := V) (ell := 2) (hell := le_rfl)
    (hsingle := hsingle) (c := c) (hread := GSTArbitraryWorldExactness.red_surjective V 0 2)
    (hspan := hspan)

end GSTResidualProducerLaws

end -- noncomputable section
