import GSTDefectAtLiveCharts
import GSTFiniteWorldCapacityChart
import GSTWeightZeroFoldSupply
import GSTFinitePointHodgeData
import GSTTwelvePointWorldCarrier
import GSTTwelvePointAnalytification
import GSTTwelvePointCohomology
import GSTTwelvePointHodgeData

/-!
# GST DEFECT LIVE-CHART WIRING — R6-B09 (δ WIRED AT THE LIVE CHARTS)

THE CENSUS: δ INSTANTIATED AT THE THREE CONCRETE LIVE CHARTS OF THE
CONSTRUCTIBLE WORLDS — the finite-line world's weight-`0` chart, the
finite-point world's weight-`0` chart, and the twelve-point world's live
rank-`12` chart — with the `chart_holes` channel–label population law
(`GSTExoticDefectOperator.chart_holes`: the site's hole count IS the
surplus budget's card) stated AT EACH CARRIER.

The substrate (`GSTDefectAtLiveCharts`, the held landing candidate) proved
the general route: from the C-2 world data (the live-chart capacity
configuration) the producer's `recurrent_label_surplus` extracts the
surplus label budget `L`, the site shape is the owner's
`standardChannelShape` at the budget width, the channel–label chart is the
cardinality bijection, and the full δ battery (nilpotence for every
navigation constant κ, the telescope `id - δ` surjective) fires at the
constructed site.  Its one landing firing was the finite-point world's
assembly chart.  THIS MODULE EXTENDS THAT LANDING TO THE CENSUS:

* **ROW LINE** (§3, `exists_defect_site_finiteLine`): the line world's
  weight-`0` chart `lineZero_liveCapacityChart M ω`
  (`GSTWeightZeroFoldSupply`: the hT0 fold supply on the component-class
  basis packaged into the full `LiveCapacityChart`, unconditional in `M`
  and `ω`) wires δ at
  the finite-line world: a surplus budget `L`, a site `s` and a
  channel–label chart `χ` with the surplus receipt, the width law, the
  population law `s.holes = L.card`, and the full battery for every κ.
* **ROW POINT** (§3, `exists_defect_site_finitePoint_explicit`): the same
  wiring at the finite-point world through the kernel-green explicit
  chart `finitePoint_world_live_capacity_chart_explicit M`
  (`GSTFiniteWorldCapacityChart`: conjunct by conjunct at the genuine
  datum `finitePointHodgeData (M+1)`, fully unconditional in `M`) — the
  census twin of the substrate's assembly-chart firing.
* **ROW TWELVE** (§1–§3): THE TWELVE-POINT WORLD'S LIVE RANK-`12` CHART.
  The twelve point classes are a `Fin (11+1)`-indexed basis of the
  weight-`0` fiber (`twelvePointBasis`, §1: the corpus's H⁰ iso
  `twelvePointCohomologyIso` with membership by the generic degree-zero
  top law `rationalHodgeSubspace_eq_top_of_degree_zero` — the verbatim
  twin of the finite-point assembly's `coreFiberEquiv`/`coreBasisRepr`/
  `corePointClassBasis`).  On that basis, at the coarsest world
  (`emptyWorlds Unit`) and the constant full-fiber world family, ALL
  `3 ^ (11+1)` ternary residue labels are recurrent
  (`constant_top_capacity_count`: the kernel-green capacity receipt), so
  the strict capacity count `3 ^ 11 < |recurrentLabels|` holds
  (`twelvePoint_capacity_count`) and the producer extracts the budget —
  δ EXISTS AT THE TWELVE-POINT CHART, with the site carrying MORE THAN
  `3 ^ 11` hole channels against the chart's `12` basis directions
  (the census row's explicit domination receipt `3 ^ 11 < s.holes`).

The census (§4, `defect_liveChart_census`) is the three-fold conjunction:
every finite-line world, every finite-point world, and the twelve-point
world each carry a δ site with surplus, width, population and battery.
Every arrow consumed is the owner's: the weight-zero fold supply (hT0)
packaged into the line chart, the three C-2 conjuncts at the finite-point
datum, the ternary capacity law at the top constant family, the producer's
budget extraction, δ's own `chart_holes`, and the defect battery.

KERNEL LEDGER: no proof placeholders, no backlogged steps, no new kernel
postulates, no native decision procedures (grep-gated below); the kernel
verdict is CI's (repo law: no local Lean toolchain in this sandbox).
DESIGNATED CI REPAIR POINTS are listed at the end of the file.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section
namespace GSTDefectLiveChartWiring

open AlgebraicGeometry
open CategoryTheory
open GSTProjectiveOverC
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTHilbertFamilyReturn
open GSTCardinalTernaryCapacity
open GSTNCohomology
open GSTNCohomologyV3
open GSTLiveChartCollapse
open GSTFinitePointHodgeData
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTTwelvePointHodgeData
open scoped BigOperators
open scoped Classical

/-! ## §1 The twelve-point chart basis — the point-class channel frame

The weight-`0` rational Hodge fiber of the twelve-point world is the entire
`H⁰ ≃ₗ (Fin 12 → ℚ)` (the corpus's H⁰ iso `twelvePointCohomologyIso`; the
fiber is full at weight zero for ANY datum by the generic degree-zero top
law).  The construction is the verbatim twin of the finite-point assembly's
`coreFiberEquiv` / `coreBasisRepr` / `corePointClassBasis` chain
(`GSTFinitePointCapacityAssembly.lean:184-318`, kernel-green), at the
twelve-point world's depth-`11` spelling `Fin (11 + 1)`.
-/

/-- **THE TWELVE-POINT FIBER EQUIV**: the twelve-channel function space at
the twelve-point world's weight-`0` chart — the corpus's H⁰ iso, with fiber
membership by the generic degree-zero top law (the twin of the assembly's
`coreFiberEquiv`). -/
noncomputable def twelvePointFiberEquiv :
    (Fin (11 + 1) → ℚ) ≃ₗ[ℚ]
      ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 where
  toFun g := ⟨twelvePointCohomologyIso.symm g, by
    show twelvePointCohomologyIso.symm g ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0)
    rw [rationalHodgeSubspace_eq_top_of_degree_zero twelvePointHodgeData]
    trivial⟩
  map_add' := by
    intro g k
    apply Subtype.ext
    exact twelvePointCohomologyIso.symm.map_add g k
  map_smul' := by
    intro q g
    apply Subtype.ext
    exact twelvePointCohomologyIso.symm.map_smul q g
  invFun x := twelvePointCohomologyIso x.1
  left_inv g := by
    apply twelvePointCohomologyIso.apply_symm_apply
  right_inv x := by
    apply Subtype.ext
    exact twelvePointCohomologyIso.symm_apply_apply x.1

/-- The application bridge of the finite-support structure map (the twin
of the assembly's private `equivFun_symm_apply`). -/
private theorem equivFun_symm_apply
    (g : Fin (11 + 1) → ℚ) (i : Fin (11 + 1)) :
    (Finsupp.equivFunOnFinite.symm g) i = g i := by
  first
  | rfl
  | simp [Finsupp.equivFunOnFinite]

/-- The coordinate linear map of the twelve-point chart: the composite of
the fiber equiv with the Finsupp structure of the finite coordinate space
(the twin of the assembly's `coreBasisRepr`). -/
noncomputable def twelvePointBasisRepr :
    ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 →ₗ[ℚ]
      (Fin (11 + 1) →₀ ℚ) where
  toFun x := Finsupp.equivFunOnFinite.symm
    (twelvePointFiberEquiv.symm x)
  map_add' := by
    intro x y
    ext i
    have hlin : twelvePointFiberEquiv.symm (x + y)
        = twelvePointFiberEquiv.symm x
          + twelvePointFiberEquiv.symm y :=
      twelvePointFiberEquiv.symm.map_add x y
    rw [hlin, equivFun_symm_apply, Pi.add_apply, Finsupp.add_apply,
      equivFun_symm_apply, equivFun_symm_apply]
  map_smul' := by
    intro q x
    ext i
    have hlin : twelvePointFiberEquiv.symm (q • x)
        = q • twelvePointFiberEquiv.symm x :=
      twelvePointFiberEquiv.symm.map_smul q x
    rw [hlin, equivFun_symm_apply, Pi.smul_apply, Finsupp.smul_apply,
      equivFun_symm_apply, RingHom.id_apply]

theorem twelvePointBasisRepr_injective :
    Function.Injective (twelvePointBasisRepr) := by
  intro x y hxy
  have h : ∀ i : Fin (11 + 1),
      (twelvePointBasisRepr x) i
        = (twelvePointBasisRepr y) i := by
    intro i
    rw [hxy]
  have hfe : twelvePointFiberEquiv.symm x
      = twelvePointFiberEquiv.symm y := funext h
  calc x = twelvePointFiberEquiv
        (twelvePointFiberEquiv.symm x) :=
        (twelvePointFiberEquiv.apply_symm_apply x).symm
    _ = twelvePointFiberEquiv
        (twelvePointFiberEquiv.symm y) := by rw [hfe]
    _ = y := twelvePointFiberEquiv.apply_symm_apply y

theorem twelvePointBasisRepr_surjective :
    Function.Surjective (twelvePointBasisRepr) := by
  intro g
  refine ⟨twelvePointFiberEquiv (g : Fin (11 + 1) → ℚ), ?_⟩
  ext i
  have hsymm : twelvePointFiberEquiv.symm
      (twelvePointFiberEquiv (g : Fin (11 + 1) → ℚ))
      = (g : Fin (11 + 1) → ℚ) :=
    twelvePointFiberEquiv.symm_apply_apply (g : Fin (11 + 1) → ℚ)
  show (Finsupp.equivFunOnFinite.symm
      (twelvePointFiberEquiv.symm
        (twelvePointFiberEquiv (g : Fin (11 + 1) → ℚ)))) i = g i
  rw [equivFun_symm_apply, hsymm]

/-- **THE TWELVE-POINT CHART BASIS** — the anonymous repr-structure
constructor (the wave-13 discipline: this vintage's `Module.Basis` takes
the single `M ≃ₗ[ℚ] (ι →₀ ℚ)` field, so the bijective coordinate map IS
the basis), at the depth-`11` spelling `Fin (11 + 1)`. -/
noncomputable def twelvePointBasis :
    Module.Basis (Fin (11 + 1)) ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0) :=
  ⟨LinearEquiv.ofBijective (twelvePointBasisRepr)
    ⟨twelvePointBasisRepr_injective,
      twelvePointBasisRepr_surjective⟩⟩

/-! ## §2 The twelve-point ternary population — the capacity receipts

At the coarsest legitimate world structure (`emptyWorlds Unit`: only `∅` is
negligible) and the constant world family on the FULL twelve-point fiber,
every ternary residue label is recurrent and the population has the exact
size `3 ^ (11 + 1)` — the kernel-green capacity rows
(`GSTFiniteWorldCapacityChart.lean:150-173`) at the twelve-point chart
basis.  The strict count `3 ^ 11 < |recurrentLabels|` is δ's birth
certificate input.
-/

/-- **THE TWELVE-POINT RECURRENT POPULATION IS THE FULL TERNARY SPACE**:
all `3 ^ (11 + 1)` residue patterns of the twelve-channel frame are
recurrent at the constant full-fiber world family. -/
theorem twelvePoint_recurrent_population :
    Nat.card (recurrentLabels (emptyWorlds Unit).negligible twelvePointBasis
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0))))
      = 3 ^ (11 + 1) :=
  GSTFiniteWorldCapacityChart.constant_top_capacity_count twelvePointBasis ⊤ rfl

/-- **THE STRICT CAPACITY COUNT AT THE TWELVE-POINT CHART** (one full
ternary digit above depth `11`): the producer's budget extraction input. -/
theorem twelvePoint_capacity_count :
    3 ^ 11 < Nat.card (recurrentLabels (emptyWorlds Unit).negligible twelvePointBasis
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0)))) :=
  GSTFiniteWorldCapacityChart.constant_top_capacity_count_lt twelvePointBasis ⊤ rfl

/-! ## §3 THE CENSUS ROWS — δ wired at the three concrete live charts

Each row: a surplus budget `L`, a site shape `s`, a channel–label chart
`χ : Fin s.holes ≃ {x // x ∈ L}`, the surplus receipt `3 ^ n < L.card`, the
width law `n + 1 < s.holes` (the site is strictly wider than the chart's
fiber rank), the **population law** `s.holes = L.card` (δ's own
`chart_holes` fired at the carrier's chart), and the full δ battery for
every navigation constant κ.
-/

/-- **ROW LINE — δ AT THE FINITE-LINE WORLD'S WEIGHT-`0` LIVE CHART.**
Through the landed hT0 chart `lineZero_liveCapacityChart M ω`
(the weight-`0` fold supply packaged into the full live capacity chart,
unconditional), δ is wired at the line world's chart: surplus, width,
population law, and the full battery for every navigation constant. -/
theorem exists_defect_site_finiteLine (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ∃ (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (s : GSTNCohomology.NShape)
      (χ : Fin s.holes ≃ {x // x ∈ L}),
      3 ^ n < L.card ∧
      n + 1 < s.holes ∧
      s.holes = L.card ∧
      (∀ κ : Fin s.holes → ℚ,
        IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
        Function.Surjective
          ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
            GSTExoticDefectOperator.defectOperator s κ)) := by
  obtain ⟨-, -, n, -, -, -, -, -, L, s, χ, hLcard, -, hwide, hbattery⟩ :=
    GSTDefectAtLiveCharts.exists_defect_site_of_live_chart
      (GSTWeightZeroFoldSupply.lineZero_liveCapacityChart M ω)
  exact ⟨n, L, s, χ, hLcard, hwide,
    GSTExoticDefectOperator.chart_holes s n L χ, hbattery⟩

/-- **ROW POINT — δ AT THE FINITE-POINT WORLD'S WEIGHT-`0` LIVE CHART**
(the census row, through the kernel-green explicit chart
`finitePoint_world_live_capacity_chart_explicit M` at the genuine datum
`finitePointHodgeData (M+1)`, fully unconditional in `M`). -/
theorem exists_defect_site_finitePoint_explicit (M : ℕ) :
    ∃ (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (s : GSTNCohomology.NShape)
      (χ : Fin s.holes ≃ {x // x ∈ L}),
      3 ^ n < L.card ∧
      n + 1 < s.holes ∧
      s.holes = L.card ∧
      (∀ κ : Fin s.holes → ℚ,
        IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
        Function.Surjective
          ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
            GSTExoticDefectOperator.defectOperator s κ)) := by
  obtain ⟨-, -, n, -, -, -, -, -, L, s, χ, hLcard, -, hwide, hbattery⟩ :=
    GSTDefectAtLiveCharts.exists_defect_site_of_live_chart
      (GSTFiniteWorldCapacityChart.finitePoint_world_live_capacity_chart_explicit M)
  exact ⟨n, L, s, χ, hLcard, hwide,
    GSTExoticDefectOperator.chart_holes s n L χ, hbattery⟩

/-- **ROW TWELVE — δ AT THE TWELVE-POINT WORLD'S LIVE RANK-`12` CHART.**
The twelve point-class channel frame (§1) carries the full ternary
population `3 ^ (11+1)` (§2); the producer extracts the budget from the
strict capacity count, and δ is BORN AT THE TWELVE-POINT CHART with the
surplus receipt, the width law, the population law, the domination receipt
`3 ^ 11 < s.holes` (the site carries more than `3 ^ 11` hole channels
against the chart's `12` basis directions), and the full battery for every
navigation constant.  No hypothesis survives. -/
theorem exists_defect_site_twelvePoint :
    ∃ (L : Finset (Fin (11 + 1) → ZMod 3)) (s : GSTNCohomology.NShape)
      (χ : Fin s.holes ≃ {x // x ∈ L}),
      3 ^ 11 < L.card ∧
      11 + 1 < s.holes ∧
      s.holes = L.card ∧
      3 ^ 11 < s.holes ∧
      (∀ κ : Fin s.holes → ℚ,
        IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
        Function.Surjective
          ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
            GSTExoticDefectOperator.defectOperator s κ)) := by
  obtain ⟨L, s, χ, hLcard, -, hwide, hbattery⟩ :=
    GSTDefectAtLiveCharts.exists_defect_site_of_world_data
      twelvePointBasis
      (fun _ : Unit => (⊤ : Submodule ℚ
        (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0)))
      twelvePoint_capacity_count
  have hpop : s.holes = L.card :=
    GSTExoticDefectOperator.chart_holes s 11 L χ
  refine ⟨L, s, χ, hLcard, hwide, hpop, ?_, hbattery⟩
  omega

/-! ## §4 THE CENSUS — the three concrete live charts, wired

The three-carrier conjunction: EVERY finite-line world, EVERY finite-point
world, and THE twelve-point world each carry a δ site with surplus budget,
width, population law, and the full battery.  The carriers are the
registry's constructible-HC rows `1`, `2` and `5`
(`GSTConstructibleHCRegistry`): the two zero-dimensional point families and
the first positive-dimensional line family — the worlds whose chart-HC
columns are landed unconditionally.
-/

/-- **THE DEFECT LIVE-CHART CENSUS.**  δ exists at the finite-line world's
weight-`0` chart (every `M`, every `ω`), at the finite-point world's
weight-`0` chart (every `M`), and at the twelve-point world's live rank-`12`
chart — each site with the surplus receipt, the width law, the
`chart_holes` population law, and the full δ battery for every navigation
constant. -/
theorem defect_liveChart_census :
    (∀ (M : ℕ) [NeZero M] (ω : singularCohomologyOf (TopCat.of unitSphereType) 2),
      ∃ (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (s : GSTNCohomology.NShape)
        (χ : Fin s.holes ≃ {x // x ∈ L}),
      3 ^ n < L.card ∧
      n + 1 < s.holes ∧
      s.holes = L.card ∧
      (∀ κ : Fin s.holes → ℚ,
        IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
        Function.Surjective
          ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
            GSTExoticDefectOperator.defectOperator s κ))) ∧
    (∀ M : ℕ,
      ∃ (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (s : GSTNCohomology.NShape)
        (χ : Fin s.holes ≃ {x // x ∈ L}),
      3 ^ n < L.card ∧
      n + 1 < s.holes ∧
      s.holes = L.card ∧
      (∀ κ : Fin s.holes → ℚ,
        IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
        Function.Surjective
          ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
            GSTExoticDefectOperator.defectOperator s κ))) ∧
    (∃ (L : Finset (Fin (11 + 1) → ZMod 3)) (s : GSTNCohomology.NShape)
      (χ : Fin s.holes ≃ {x // x ∈ L}),
      3 ^ 11 < L.card ∧
      11 + 1 < s.holes ∧
      s.holes = L.card ∧
      3 ^ 11 < s.holes ∧
      (∀ κ : Fin s.holes → ℚ,
        IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
        Function.Surjective
          ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
            GSTExoticDefectOperator.defectOperator s κ))) :=
  ⟨fun M _ ω => exists_defect_site_finiteLine M ω,
   fun M => exists_defect_site_finitePoint_explicit M,
   exists_defect_site_twelvePoint⟩

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean by repo law)

* **P1 — the twelve-point fiber's instance layer (§1)**: `twelvePointFiberEquiv`
  and `twelvePointBasisRepr` elaborate `AddCommGroup`/`Module ℚ` instances
  for `RationalSingularCohomology twelvePointAnalytification 0` and its
  submodule fiber exactly as the kernel-green twin
  `GSTFinitePointCapacityAssembly.coreFiberEquiv` does at
  `finitePointAnalytification (M+1)` (same construction shape, no local
  instance bridges needed there).  If synthesis stalls at the twelve-point
  ambient, add the local-instance bridges twin
  (`GSTWeightZeroFoldSupply.lean:188-197`:
  `local instance (priority := high) ... := inferInstanceAs
  (Module ℚ (singularCohomologyOf A.space n))`, and its `AddCommGroup`
  twin) before §1.
* **P2 — `Fin (11 + 1)` vs `Fin 12` defeq**: `twelvePointCohomologyIso` is
  typed at `Fin 12`; §1's components are typed at `Fin (11 + 1)`.  The two
  spellings meet by literal defeq (`11 + 1` whnf-reduces to `12`) at every
  application site of §1 — the same literal-defeq class the green twelve-
  point sources ride (`2 * 0 + 1 ≡ 1`, `Fin (0+1)`).  If any application
  reds, respell §1 at `Fin 12` and pass `(n := 11)` as a NAMED argument at
  `constant_top_capacity_count`/`_lt` (their `{n}` is implicit and
  assigned from the basis index type).
* **P3 — `exists_defect_site_of_world_data` implicit resolution (ROW TWELVE)**:
  the application resolves `{V} {H} {p}` from `twelvePointBasis`, `{n}` from
  the `Fin (11 + 1)` index, `{S}` from the world-family lambda's annotation,
  and `{J}` from `twelvePoint_capacity_count`.  If elaboration reds, go
  fully-`@`-explicit:
  `@GSTDefectAtLiveCharts.exists_defect_site_of_world_data
  twelvePointWorld twelvePointHodgeData 0 Unit (emptyWorlds Unit) 11
  twelvePointBasis _ twelvePoint_capacity_count`
  (the substrate's own P3, at this carrier's data).
* **P4 — `omega` at the domination receipt (ROW TWELVE)**: `3 ^ 11` is an
  opaque atom to `omega`; the closure consumes only `hLcard` and `hpop`.
  If `omega` reds, replace with
  `lt_of_lt_of_le hLcard (le_of_eq hpop.symm)`.
* **P5 — census lambda binders (§4)**: the first conjunct's lambda
  `fun M ω => …` elaborates against `∀ M [NeZero M] ω, …` with the instance
  binder auto-synthesized (the registry's own `constructible_HC_coverage`
  lambda shape, `GSTConstructibleHCRegistry.lean:418-429`).  If it reds,
  close the component through `by exact exists_defect_site_finiteLine M ω`
  (same term; the `by exact` forces the expected type through the instance
  binder).
* **UPSTREAM (not this file)**: ROW LINE rides `GSTWeightZeroFoldSupply`
  (first kernel compile on the incoming push); ROW POINT and §2 ride the
  kernel-green `GSTFiniteWorldCapacityChart`; ROW TWELVE rides the
  twelve-point lane (replayed green); ALL rows ride the substrate
  `GSTDefectAtLiveCharts` (held landing candidate — registered with this
  module) and through it `GSTExoticDefectOperator` + `GSTCardinalDefectTermination`
  (first kernel compile on the incoming push; its designated P0 at
  `GSTCardinalDefectTermination.lean:142` is already applied at `0b7a8ab`).
-/

/-! ## Receipts -/

#check @GSTDefectLiveChartWiring.twelvePointFiberEquiv
#check @GSTDefectLiveChartWiring.equivFun_symm_apply
#check @GSTDefectLiveChartWiring.twelvePointBasisRepr
#check @GSTDefectLiveChartWiring.twelvePointBasisRepr_injective
#check @GSTDefectLiveChartWiring.twelvePointBasisRepr_surjective
#check @GSTDefectLiveChartWiring.twelvePointBasis
#check @GSTDefectLiveChartWiring.twelvePoint_recurrent_population
#check @GSTDefectLiveChartWiring.twelvePoint_capacity_count
#check @GSTDefectLiveChartWiring.exists_defect_site_finiteLine
#check @GSTDefectLiveChartWiring.exists_defect_site_finitePoint_explicit
#check @GSTDefectLiveChartWiring.exists_defect_site_twelvePoint
#check @GSTDefectLiveChartWiring.defect_liveChart_census

#print axioms GSTDefectLiveChartWiring.twelvePointFiberEquiv
#print axioms GSTDefectLiveChartWiring.equivFun_symm_apply
#print axioms GSTDefectLiveChartWiring.twelvePointBasisRepr
#print axioms GSTDefectLiveChartWiring.twelvePointBasisRepr_injective
#print axioms GSTDefectLiveChartWiring.twelvePointBasisRepr_surjective
#print axioms GSTDefectLiveChartWiring.twelvePointBasis
#print axioms GSTDefectLiveChartWiring.twelvePoint_recurrent_population
#print axioms GSTDefectLiveChartWiring.twelvePoint_capacity_count
#print axioms GSTDefectLiveChartWiring.exists_defect_site_finiteLine
#print axioms GSTDefectLiveChartWiring.exists_defect_site_finitePoint_explicit
#print axioms GSTDefectLiveChartWiring.exists_defect_site_twelvePoint
#print axioms GSTDefectLiveChartWiring.defect_liveChart_census

end GSTDefectLiveChartWiring

end -- noncomputable section
