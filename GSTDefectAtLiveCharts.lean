import GSTExoticDefectOperator
import GSTUniversalGenuineClosure
import GSTCardinalWaveProducer
import GSTMultiChannelHodgeCosmology
import GSTFinitePointCapacityAssembly

/-!
# GST DEFECT AT LIVE CHARTS — G6-3 (SWARM-25, THE EXOTIC/DEFECT FRONT)

THE CHART EXISTENCE FROM THE C-2 WORLD DATA, AND δ INSTANTIATED AT A LIVE CHART.

W6-E's `GSTExoticDefectOperator` proved the full defect battery for δ =
navigate · fold · navigate on the owner's navigation-gated N-hole chart,
under TWO named inputs consumed as data: the surplus label budget `L`
(the producer's output) and the channel–label chart
`χ : Fin s.holes ≃ {x // x ∈ L}` (the named population hypothesis).
That module's header records the honest boundary verbatim: "Nothing here
asserts that any world supplies them."  THIS MODULE SUPPLIES THEM.

**The C-2 world data** is `GSTUniversalGenuineClosure.LiveCapacityChart
V H p` — the live-chart capacity configuration (the three named C-2 gates:
the arithmetic worldtrace return law, the ternary recurrent-label capacity
count `3 ^ n < Nat.card (recurrentLabels J.negligible b U)`, and the
successor-fold operator supply).  The capacity count IS the budget's
birth certificate: `GSTCardinalWaveProducer.recurrent_label_surplus`
extracts from it a finite budget `L : Finset (Fin (n+1) → ZMod 3)` with
the surplus receipt `3 ^ n < L.card` AND the recurrence receipt (every
budget label is returned non-negligibly often across the worlds).  The
channel–label chart is then the cardinality bijection at the budget's own
card (`Fintype.equivFinOfCardEq` at `Fintype.card_coe L`), and the site
shape is the owner's own `GSTMultiChannelHodgeCosmology.standardChannelShape`
at the budget width — the owner's canonical N-channel shape whose
channel map and distinctness law are the corpus's own.

**The frozen statement** (§3): from `hchart : LiveCapacityChart V H p` there
exist `n`, a surplus budget `L`, a shape `s`, and a channel–label chart
`χ : Fin s.holes ≃ {x // x ∈ L}` with the surplus receipt, the recurrence
receipt, the width law (`n + 1 < s.holes`: the site is STRICTLY WIDER than
the chart's fiber rank — the defect lives on the surplus beyond rank), and
the full δ battery for EVERY navigation constant κ:
`IsNilpotent (defectOperator s κ)` and the telescope
`Surjective (LinearMap.id - defectOperator s κ)` — every arrow consumed
from `GSTExoticDefectOperator` (§2: the wave-index bound, the
`(L.card+1)`-iterate vanishing, the explicit finite inverse, the satellite
sources, the charge vanishing — each a one-line application of W6-E's
kernel-green theorem at the constructed site).

**THE LIVE FIRING** (§4): the finite-point world's landed chart
`GSTFinitePointCapacityAssembly.finitePoint_liveCapacityChart M` (the
corpus's first non-monogenic live chart, UNCONDITIONAL in `M`) instantiates
the whole site: δ EXISTS AT THE FINITE-POINT WORLD'S LIVE CHART, with the
surplus budget extracted from that world's own recurrent-label capacity
count — no hypothesis survives.

HONEST LEDGER.  The return law and the fold supply (the other two C-2
gates) are consumed as context: they pass through the packaging untouched
(§3 restates them in the conclusion — nothing smuggled away).  The
nilpotence chain consumes ONLY the capacity count; the recurrence receipt
is the world's promise about what the budget labels MEAN (each is returned
non-negligibly often).  Nothing here claims the C-2 gates at any chart
beyond what `LiveCapacityChart` itself assumes; the budget extraction is
the producer's own theorem, the shape is the owner's own construction.

KERNEL LEDGER: no proof placeholders, no backlogged steps, no new kernel
postulates, no native decision procedures (grep-gated below); the kernel
verdict is CI's (repo law: no local Lean toolchain in this sandbox).
DESIGNATED CI REPAIR POINTS are listed at the end of the file.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section
namespace GSTDefectAtLiveCharts

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTHilbertFamilyReturn
open GSTCardinalTernaryCapacity
open GSTPersistentHilbertReturn
open GSTNCohomology
open GSTNCohomologyV3
open GSTMultiChannelHodgeCosmology
open scoped BigOperators
open scoped Classical

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}

/-! ## §1 The site: the channel–label chart at the surplus budget

The budget `L` is the producer's output (`recurrent_label_surplus`).  The
channel–label chart `χ` and the site shape `s` are constructed here from
`L` alone: the chart is the cardinality bijection at the budget's own
card, the shape is the owner's `standardChannelShape` at the budget width
(the owner's canonical N-channel shape, `GSTMultiChannelHodgeCosmology.lean:52-58`).
-/

/-- **THE CHANNEL–LABEL CHART AT THE BUDGET**: every hole channel carries
exactly one budget label — the canonical cardinality bijection
`Fintype.equivFinOfCardEq` at the budget's own card (`Fintype.card_coe`:
the coerced budget's Fintype card IS its `Finset.card`). -/
def budgetChart (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) :
    Fin L.card ≃ {x // x ∈ L} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm

/-- **THE SITE SHAPE AT THE BUDGET**: the owner's canonical N-channel
shape (`standardChannelShape`, whose channel map is the channel index and
whose distinctness is `Fin.ext`) at the budget width — the defect site has
exactly as many independent N-hole channels as the budget has surplus
labels.  An `abbrev` in the owner's own shape style
(`GSTPermanentGeometryReserve.lean:346`, `canonicalNShape`), so the site's
hole count is reducible to the budget card at every downstream defeq. -/
abbrev siteShape (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) :
    GSTNCohomology.NShape :=
  standardChannelShape L.card

/-- **THE CHANNEL–LABEL CHART AT THE SITE**: the budget chart, retyped at
the site shape's hole count (the site's hole count IS the budget's card,
by construction — §1's `site_holes` and the δ-module's own chart law
`site_chart_law` below). -/
def siteChart (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) :
    Fin (siteShape n L).holes ≃ {x // x ∈ L} :=
  budgetChart n L

/-- The site's hole count is the budget's card, by construction. -/
theorem site_holes (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) :
    (siteShape n L).holes = L.card :=
  rfl

/-- **THE SITE SATISFIES δ's OWN CHART LAW**: `GSTExoticDefectOperator.
chart_holes` — the δ module's named population hypothesis ("every N-hole
channel carries one of the producer's surplus labels") — FIRES at the
constructed chart: the site's hole count IS the label budget. -/
theorem site_chart_law (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) :
    (siteShape n L).holes = L.card :=
  GSTExoticDefectOperator.chart_holes (siteShape n L) n L (siteChart n L)

/-- The ternary capacity dominates the successor of its own depth — the
corpus's own induction (`GSTCardinalDefectTermination.lean:45-49` twin):
`3 ^ n ≥ n + 1`, with equality only at `n = 0`. -/
theorem three_pow_ge_succ (n : ℕ) : n + 1 ≤ 3 ^ n := by
  have h : n < 3 ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]
        have hpos : 0 < 3 ^ m := Nat.pow_pos (by omega)
        omega
  omega

/-- **THE WIDTH LAW — THE SITE IS STRICTLY WIDER THAN THE CHART'S RANK**:
on a surplus budget (`3 ^ n < L.card`), the site's hole count strictly
exceeds the chart's fiber rank `n + 1`.  The defect site is born on the
SURPLUS: the channel population outnumbers the chart's own basis, by the
capacity count and the ternary domination `three_pow_ge_succ`. -/
theorem site_exceeds_chart_rank {n : ℕ} {L : Finset (Fin (n + 1) → ZMod 3)}
    (hsurplus : 3 ^ n < L.card) :
    n + 1 < (siteShape n L).holes := by
  have h1 : n + 1 ≤ 3 ^ n := three_pow_ge_succ n
  have h2 : (siteShape n L).holes = L.card := site_holes n L
  omega

/-! ## §2 The full δ battery at the site (every arrow consumed)

W6-E's kernel-green theorems, applied verbatim at the constructed site
`(siteShape n L, siteChart n L)` for EVERY navigation constant κ.  Nothing
is re-proved: the wave instance, the bounded index, the nilpotence, the
telescope, the explicit finite inverse, the satellite sources and the
charge vanishing are all the δ module's own outputs at this chart. -/

/-- The wave index at the site is bounded by the budget: every state's
navigated cutoff is at most `L.card` (`defect_waveIndex_bounded`). -/
theorem site_waveIndex_bounded (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (κ : Fin (siteShape n L).holes → ℚ)
    (c : HoleCoordinates (siteShape n L)) :
    (GSTExoticDefectOperator.defectOperator_cardinalWaveDefect
      (siteShape n L) κ).waveIndex c ≤ L.card :=
  GSTExoticDefectOperator.defect_waveIndex_bounded
    (siteShape n L) κ n L (siteChart n L) c

/-- **δ IS NILPOTENT AT THE SITE**, for every navigation constant
(`defect_nilpotent` at the constructed chart). -/
theorem site_nilpotent (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (κ : Fin (siteShape n L).holes → ℚ) :
    IsNilpotent (GSTExoticDefectOperator.defectOperator (siteShape n L) κ) :=
  GSTExoticDefectOperator.defect_nilpotent
    (siteShape n L) κ n L (siteChart n L)

/-- **THE BUDGET-BROAD ITERATES VANISH**: the `(L.card + 1)`-st iterate of
δ annihilates every site state (`defect_iterates_vanish`). -/
theorem site_iterates_vanish (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (κ : Fin (siteShape n L).holes → ℚ)
    (c : HoleCoordinates (siteShape n L)) :
    (GSTExoticDefectOperator.defectOperator (siteShape n L) κ ^ (L.card + 1)) c = 0 :=
  GSTExoticDefectOperator.defect_iterates_vanish
    (siteShape n L) κ n L (siteChart n L) c

/-- **THE TELESCOPE FIRES AT THE SITE**: `id - δ` is surjective, for every
navigation constant (`defect_return_surjective`). -/
theorem site_return_surjective (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (κ : Fin (siteShape n L).holes → ℚ) :
    Function.Surjective
      ((LinearMap.id : HoleCoordinates (siteShape n L) →ₗ[ℚ]
          HoleCoordinates (siteShape n L)) -
        GSTExoticDefectOperator.defectOperator (siteShape n L) κ) :=
  GSTExoticDefectOperator.defect_return_surjective
    (siteShape n L) κ n L (siteChart n L)

/-- **THE EXPLICIT FINITE INVERSE AT THE SITE**: the truncated telescope
`∑_{j < L.card + 1} δ^j` is a right inverse of `id - δ`
(`defect_return_inverse`). -/
theorem site_return_inverse (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (κ : Fin (siteShape n L).holes → ℚ)
    (y : HoleCoordinates (siteShape n L)) :
    ((LinearMap.id : HoleCoordinates (siteShape n L) →ₗ[ℚ]
          HoleCoordinates (siteShape n L)) -
        GSTExoticDefectOperator.defectOperator (siteShape n L) κ)
      (∑ j ∈ Finset.range (L.card + 1),
        (GSTExoticDefectOperator.defectOperator (siteShape n L) κ ^ j) y) = y :=
  GSTExoticDefectOperator.defect_return_inverse
    (siteShape n L) κ n L (siteChart n L) y

/-- **THE SATELLITE READ IS SURJECTIVE AT THE SITE**
(`GSTExoticSpaceConstruction.satellite_sources`, through
`defect_satellite_sources`). -/
theorem site_satellite_sources (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (κ : Fin (siteShape n L).holes → ℚ) :
    Function.Surjective
      (GSTExoticSpaceConstruction.satelliteRead
        (GSTExoticDefectOperator.defectOperator (siteShape n L) κ)) :=
  GSTExoticDefectOperator.defect_satellite_sources
    (siteShape n L) κ n L (siteChart n L)

/-- **δ CARRIES NO CHARGE AT THE SITE**: any additive charge carried by the
site's δ vanishes identically
(`GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing`, through
`defect_charges_vanish`). -/
theorem site_charges_vanish (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (κ : Fin (siteShape n L).holes → ℚ)
    {T : Type*} [AddCommGroup T]
    (delta : HoleCoordinates (siteShape n L) →+ T)
    (hcarry : ∀ b, delta
      (GSTExoticDefectOperator.defectOperator (siteShape n L) κ b) = delta b) :
    delta = 0 :=
  GSTExoticDefectOperator.defect_charges_vanish
    (siteShape n L) κ n L (siteChart n L) delta hcarry

/-! ## §3 The chart existence from the C-2 world data -/

/-- **THE WORLD DATA SUPPLIES THE SITE** (world-data form).  From the C-2
capacity count — the ternary recurrent-label population inequality at the
chart's own world data `(S, J, b, U)` — the producer's
`recurrent_label_surplus` extracts the budget, and the site exists:
a surplus budget `L`, a shape `s`, a channel–label chart `χ` with the
surplus receipt `3 ^ n < L.card`, the recurrence receipt (every budget
label is returned non-negligibly often across the worlds), the width law
(the site is strictly wider than the chart's fiber rank), and the full δ
battery for every navigation constant.  L and χ are CONSTRUCTED from the
world data, never assumed. -/
theorem exists_defect_site_of_world_data {S : Type*} {J : NegligibleWorlds S}
    {n : ℕ} (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (hcapacity : 3 ^ n < Nat.card (recurrentLabels J.negligible b U)) :
    ∃ (L : Finset (Fin (n + 1) → ZMod 3)) (s : GSTNCohomology.NShape)
      (χ : Fin s.holes ≃ {x // x ∈ L}),
      3 ^ n < L.card ∧
      (∀ v ∈ L, ¬ J.negligible {t | v ∈ nativeResidueSpace b (U t)}) ∧
      n + 1 < s.holes ∧
      (∀ κ : Fin s.holes → ℚ,
        IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
        Function.Surjective
          ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
            GSTExoticDefectOperator.defectOperator s κ)) := by
  obtain ⟨L, hLrec, hLcard⟩ :=
    GSTCardinalWaveProducer.recurrent_label_surplus J b U hcapacity
  refine ⟨L, siteShape n L, siteChart n L, hLcard, hLrec, ?_, ?_⟩
  · exact site_exceeds_chart_rank hLcard
  · intro κ
    exact ⟨GSTExoticDefectOperator.defect_nilpotent
        (siteShape n L) κ n L (siteChart n L),
      GSTExoticDefectOperator.defect_return_surjective
        (siteShape n L) κ n L (siteChart n L)⟩

/-- **THE FROZEN STATEMENT — δ AT THE LIVE CHART.**  From the C-2 world
data (`LiveCapacityChart V H p`, the live-chart capacity configuration),
the defect site EXISTS: the three C-2 gates pass through untouched (the
return law, the capacity count, the successor-fold operator supply —
nothing is smuggled away), and on top of them sit the budget `L`, the
shape `s`, the channel–label chart `χ` with the surplus and recurrence
receipts, the width law, and the full δ battery for every navigation
constant.  THE WORLD DATA SUPPLIES L AND χ. -/
theorem exists_defect_site_of_live_chart
    (hchart : GSTUniversalGenuineClosure.LiveCapacityChart V H p) :
    ∃ (S : Type) (J : NegligibleWorlds S) (n : ℕ)
      (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
      (U : S → Submodule ℚ (ClassicalHodgeFiber V H p)),
      (∀ x : ClassicalHodgeFiber V H p,
        ¬ J.negligible {t | x ∈ U t} → x ∈ AlgebraicHodgeSubspace V H p) ∧
      3 ^ n < Nat.card (recurrentLabels J.negligible b U) ∧
      GSTPersistentHilbertReturn.successorFold n b b.coord ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2)) ∧
      ∃ (L : Finset (Fin (n + 1) → ZMod 3)) (s : GSTNCohomology.NShape)
        (χ : Fin s.holes ≃ {x // x ∈ L}),
        3 ^ n < L.card ∧
        (∀ v ∈ L, ¬ J.negligible {t | v ∈ nativeResidueSpace b (U t)}) ∧
        n + 1 < s.holes ∧
        (∀ κ : Fin s.holes → ℚ,
          IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
          Function.Surjective
            ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
              GSTExoticDefectOperator.defectOperator s κ)) := by
  obtain ⟨S, J, n, b, U, hreturn, hcapacity, hfold⟩ := hchart
  obtain ⟨L, s, χ, hLcard, hLrec, hwide, hbattery⟩ :=
    exists_defect_site_of_world_data b U hcapacity
  exact ⟨S, J, n, b, U, hreturn, hcapacity, hfold, L, s, χ,
    hLcard, hLrec, hwide, hbattery⟩

/-! ## §4 THE LIVE FIRING — δ at the finite-point world's chart

`GSTFinitePointCapacityAssembly.finitePoint_liveCapacityChart M` — the
corpus's first non-monogenic live chart (the weight-`0` chart of the
general finite-point world, UNCONDITIONAL in `M`) — instantiates the whole
site.  No hypothesis survives: the budget is extracted from THAT world's
own recurrent-label capacity count. -/

/-- **δ AT THE FINITE-POINT WORLD'S LIVE CHART, UNCONDITIONAL IN `M`**:
at the weight-`0` live chart of `finitePointWorld (M+1)` there exist a
surplus budget `L`, a site shape `s` and a channel–label chart `χ` with
the surplus receipt, such that for EVERY navigation constant δ is
nilpotent at the site and the telescope `id - δ` is surjective. -/
theorem exists_defect_site_finitePoint (M : ℕ) :
    ∃ (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (s : GSTNCohomology.NShape)
      (χ : Fin s.holes ≃ {x // x ∈ L}),
      3 ^ n < L.card ∧
      n + 1 < s.holes ∧
      (∀ κ : Fin s.holes → ℚ,
        IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
        Function.Surjective
          ((LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
            GSTExoticDefectOperator.defectOperator s κ)) := by
  obtain ⟨-, -, n, -, -, -, -, -, L, s, χ, hLcard, -, hwide, hbattery⟩ :=
    exists_defect_site_of_live_chart
      (GSTFinitePointCapacityAssembly.finitePoint_liveCapacityChart M)
  exact ⟨n, L, s, χ, hLcard, hwide, hbattery⟩

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean by repo law)

* **P1 — `budgetChart`/`siteChart`**: `Fintype.equivFinOfCardEq
  (Fintype.card_coe L)` is the one Mathlib name here with NO kernel-green
  corpus usage (Mathlib/Logic/Equiv/Fin/Basic, where it is stated
  `Fin n ≃ α` at `h : Fintype.card α = n`, i.e. NO `.symm` here; the
  `research/pin` copy is partial and carries no Logic/Equiv file).  If the
  direction at this Mathlib reds (`α ≃ Fin n` spelling), TOGGLE `.symm` on
  the application.  The all-pinned fallback body (Mathlib's own):
  `(Fin.finCongr (Fintype.card_coe L).symm).trans
    (Fintype.equivFin {x // x ∈ L}).symm`
  (`Fintype.equivFin` kernel-green at GSTPermanentGeometryReserve.lean:124 /
  GSTVandermondeKrylov.lean:137; `Fintype.card_coe` at
  GSTWeilFourfoldAuxiliaryExtraction.lean:1065 and
  GSTExoticDefectOperator.lean:190; `Fin.finCongr` is Mathlib
  Data/Fin/Basic).  Last resort: `Equiv.ofBijective` over the
  `Fintype.equivFin` enumeration with bijectivity by `Equiv.symm_apply_apply`.
* **P2 — defeq coercions at the site**: `Fin (siteShape n L).holes` vs
  `Fin L.card` (`siteShape` is an `abbrev`, so the projection unfolds at
  reducible transparency, the owner's own `canonicalNShape` style) and
  `↥L` vs `{x // x ∈ L}` (the Finset CoeSort) meet at `exact`-time default
  transparency; if any application reds, prepend `show` in the unfolded
  spelling (`Fin L.card ≃ {x // x ∈ L}`) or rewrite with `site_holes`
  (`rfl`-proved) first.
* **P3 — `exists_defect_site_of_world_data`**: the destructuring
  `GSTCardinalWaveProducer.recurrent_label_surplus J b U hcapacity`
  resolves the implicit `{V} {H} {p} {S}` from `b`/`U` and `{n}` from
  `hcapacity` — argument order matters; if elaboration reds, swap to
  `(@GSTCardinalWaveProducer.recurrent_label_surplus V H p S n J b U
  hcapacity)`.
* **P4 — the packaged fold conjunct**:
  `GSTPersistentHilbertReturn.successorFold` is FULLY QUALIFIED to dodge
  the `GSTCardinalDefectTermination.successorFold` overload (the letters'
  world fold `successorFold n b b.coord` vs the channel fold
  `successorFold k`); `b.coord` is `Module.Basis.coord` (kernel-green at
  GSTFinitePointCapacityAssembly.lean:786-788).  If the span spelling reds,
  mirror `GSTUniversalGenuineClosure.LiveCapacityChart`'s exact component
  (`GSTUniversalGenuineClosure.lean:206-209`).
* **P5 — the `classical` instance layer**: `open scoped Classical` feeds
  the `DecidableEq` demanded by any fallback in P1; the module's own proofs
  need no decidability beyond it.
-/

/-! ## Receipts -/

#check @GSTDefectAtLiveCharts.budgetChart
#check @GSTDefectAtLiveCharts.siteShape
#check @GSTDefectAtLiveCharts.siteChart
#check @GSTDefectAtLiveCharts.site_holes
#check @GSTDefectAtLiveCharts.site_chart_law
#check @GSTDefectAtLiveCharts.three_pow_ge_succ
#check @GSTDefectAtLiveCharts.site_exceeds_chart_rank
#check @GSTDefectAtLiveCharts.site_waveIndex_bounded
#check @GSTDefectAtLiveCharts.site_nilpotent
#check @GSTDefectAtLiveCharts.site_iterates_vanish
#check @GSTDefectAtLiveCharts.site_return_surjective
#check @GSTDefectAtLiveCharts.site_return_inverse
#check @GSTDefectAtLiveCharts.site_satellite_sources
#check @GSTDefectAtLiveCharts.site_charges_vanish
#check @GSTDefectAtLiveCharts.exists_defect_site_of_world_data
#check @GSTDefectAtLiveCharts.exists_defect_site_of_live_chart
#check @GSTDefectAtLiveCharts.exists_defect_site_finitePoint

#print axioms GSTDefectAtLiveCharts.budgetChart
#print axioms GSTDefectAtLiveCharts.siteShape
#print axioms GSTDefectAtLiveCharts.siteChart
#print axioms GSTDefectAtLiveCharts.site_holes
#print axioms GSTDefectAtLiveCharts.site_chart_law
#print axioms GSTDefectAtLiveCharts.three_pow_ge_succ
#print axioms GSTDefectAtLiveCharts.site_exceeds_chart_rank
#print axioms GSTDefectAtLiveCharts.site_waveIndex_bounded
#print axioms GSTDefectAtLiveCharts.site_nilpotent
#print axioms GSTDefectAtLiveCharts.site_iterates_vanish
#print axioms GSTDefectAtLiveCharts.site_return_surjective
#print axioms GSTDefectAtLiveCharts.site_return_inverse
#print axioms GSTDefectAtLiveCharts.site_satellite_sources
#print axioms GSTDefectAtLiveCharts.site_charges_vanish
#print axioms GSTDefectAtLiveCharts.exists_defect_site_of_world_data
#print axioms GSTDefectAtLiveCharts.exists_defect_site_of_live_chart
#print axioms GSTDefectAtLiveCharts.exists_defect_site_finitePoint

end GSTDefectAtLiveCharts
