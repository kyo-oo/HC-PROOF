/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTNCohomologyGradingAtCharts
import GSTC1Finiteness
import GSTConstructibleHCRegistry

/-!
# R6-D01 — C-1 BETTI FINITENESS, THE OWNER ROUTE (M2)

TODO-MASTER M2 (the C-1 Betti finiteness debt): F-1 → per-world `H^{2p}`
finiteness.  The kernel-green gate `GSTBettiFinitenessGate` reduces
hypothesis C-1 (`canonical_fiber_finiteness`,
`GSTUniversalGenuineClosure.lean:237-241`) to per-world degree-`2p`
cohomology finiteness (F-1, `fiber_finiteness_of_finite_cohomology`,
`GSTBettiFinitenessGate.lean:120-135`); the held substrate
`GSTC1Finiteness` discharges that premise at every boss-constructed
world; the wave-26 engine `GSTNCohomologyGradingAtCharts` (B03, landed
this wave) upgrades the C-1 packets to the owner's N-cohomology GRADING
and states the channel-count law: at a live chart with packet basis `b`,

```
  grading_channel_count b :
    Module.finrank ℚ (ClassicalHodgeFiber V H p) = (chartShape (d + 1)).holes
```

THE KILL (this module): the CONVERSION — the C-1 gate at every
constructed world is turned, through the graded-channel readout, into
the per-world `H^{2p}` FIBER FINITENESS and the channel census:

* §1 THE GRADED-CHANNEL FINITENESS ENGINE — the owner's channel spaces
  are finite-dimensional (`FiniteDimensional.finiteDimensional_pi` at
  the forged chart shape and at the vacuum shape), so the grading
  dichotomy (`chart_grading_dichotomy`) transports finiteness down the
  grading equivs: `fiber_finiteDimensional_of_c1` (the C-1 disjunction
  ⇒ `FiniteDimensional ℚ fiber` — the dead leg through the owner's
  zero-hole vacuum, the live leg through the chart shape, one
  `LinearEquiv.finiteDimensional` each, the gate's own §3 idiom), the
  F-1 CIRCLE `fiber_finiteDimensional_of_finite_cohomology` (finite
  cohomology ⇒ C-1 ⇒ the fiber's `H^{2p}` finiteness — the composite
  arrow of the M2 debt), and the CHANNEL CENSUS
  `fiber_channelCensus_of_c1` / `vacuum_channelCount`: the Betti rank
  IS the N-cohomology channel population — `emptyShape.holes` at the
  dead cells, `(chartShape (d + 1)).holes` at the live cells (B03's
  `grading_channel_count`).

* §2 THE LIVE-PACKET ENGINE — the honest iso route: the weight-`0`
  fibers of the finite-point and twelve-point worlds are the whole `H⁰`
  (`zeroFiber_eq_top`), which the corpus isos identify with `Fin N → ℚ`
  / `Fin 12 → ℚ`; the fiber is finite-dimensional
  (`FiniteDimensional.finiteDimensional_submodule`, the gate's §2
  step), NOT a subsingleton (the top-fiber read plus two distinct
  channel vectors), so `packet_of_finiteDimensional_nonsubsingleton`
  mints the packet (`Module.finBasisOfFinrankEq`, the gate's §2
  closing).  THIS CLOSES B03's NAMED SEAM 1 (the twelve-point
  weight-`0` packet, `GSTNCohomologyGradingAtCharts.NOTES.md` SEAMS
  1): `twelvePoint_zero_packet` + `twelvePoint_zero_chart_grading`
  hand B03's `twelvePoint_zero_grading_of_packet` its premise,
  CONSTRUCTED.

* §3 THE FIVE CARRIERS OF THE REGISTRY — the finiteness rows + the
  channel-census rows at the constructible-HC registry's five world
  carriers (`GSTConstructibleHCRegistry.lean`, rows 0-5): row 0 (every
  empty chart — vacuum census, unconditional), row 1 (every
  finite-point world, every weight), row 2 (every finite-line world —
  with the EXPLICIT channel counts `M - 1 + 1` at the live weights 0/1
  through B03's law at the corpus bases `lineZeroBasis`/`lineOneBasis`),
  row 3 (every projective world, weight 0, at EVERY datum carrying the
  honest analytification — the constructed path-joinedness converted),
  row 5 (the twelve-point world, every weight), and row 4 (the quadric
  world, every weight, under the front's own plug-in gates).

* §4 THE CANONICAL CONVERSION SHEET — the substrate's `CanonicalC1At`
  rows (the hA-alone pattern) converted: hypothesis C-1 at a world ⇒
  the canonical chart's `H^{2p}` finiteness + channel census at that
  world; the master row
  `canonical_fiber_finiteDimensional_of_per_world_finiteness` (the
  gate §5's premise ⇒ per-world canonical fiber finiteness — the M2
  companion of `canonical_fiber_finiteness_of_per_world_finiteness`).

* §5 THE FIVE-CARRIER CENSUS — the capstones: every weight of every
  carrier's honest datum has finite-dimensional `H^{2p}` fiber, and the
  finrank census in graded form.

THE RESIDUAL (named, not hidden): the explicit numeric channel count at
the weight-`0` finite-point/twelve-point charts (finrank `= N` / `= 12`)
needs the finrank transport `LinearEquiv.finrank_eq` + `Module.finrank_pi`
— unpinned at any kernel-green corpus module, SEAM; the census rows at
those charts carry the packet's `∃ d`-form, faithful to the C-1 gate
itself.  The line world's weight-`1` rows ride the corpus's own
liveness fence `ω ≠ 0` (`lineOneBasis`).  Arbitrary `V` at positive
projective weights and the ambient quadric cohomology are the gate §5 /
substrate residuals — untouched, named there.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
The GitHub Actions kernel verdict is the arbiter (repo law: no local
Lean, CI owns compilation).

DESIGNATED CI REPAIR POINTS (spelling seams only, no mathematical gap):

* P1 (§1 the pi instances): if `FiniteDimensional.finiteDimensional_pi`
  does not elaborate the implicits against
  `Fin emptyShape.holes → ℚ` / `Fin k → ℚ`, spell the instance with
  named arguments `(R := ℚ) (ι := …) (M := fun _ => ℚ)` — the gate's §3
  implicit-use precedent is `GSTBettiFinitenessGate.lean:139-157`.
* P2 (§1 the equiv orientation): `LinearEquiv.finiteDimensional e.symm`
  proves `FiniteDimensional` of `e`'s domain from the codomain — the
  gate's own spelling (`GSTBettiFinitenessGate.lean:157`, `:174-175`).
  If rc2's signature is the flipped twin, swap `.symm` and move the
  `haveI` to the other side.
* P3 (§1 `vacuum_channelCount`): the `.mpr` leg of
  `Module.finrank_zero_iff` (the gate uses `.mp` at `:131`,
  kernel-green) — the `haveI hfd` in scope covers an FD-conditioned
  spelling; the closing `rfl : (0 : ℕ) = emptyShape.holes` runs at
  default transparency (`emptyShape` is a plain def — delta reaches 0).
* P4 (§2 `NeZero.pos N`): the corpus's own `Fin`-element spelling
  (`GSTFinitePointLawLanding.lean:138`); that file's own designated
  fallback is `⟨0, @NeZero.pos N _⟩` (`:140-143`).
* P5 (§2 `nonsubsingleton_of_finIso`): the `rw [h2]`-closes-by-rfl
  step; if the auto-`rfl` does not fire, append `rfl`.  The
  `(p := 0)`-forced `rationalHodgeSubspace` spellings in the packet
  rows are the corpus's own W17/D9 fix
  (`GSTTwelvePointHodgeData.lean:356-363`).
* P6 (§5 the census lambdas): the `haveI : NeZero N := hN` instance
  threading (the substrate sheet's own idiom,
  `GSTC1Finiteness.lean:655-662`); if it stalls, `@`-spell the row
  applications (B03's census idiom,
  `GSTNCohomologyGradingAtCharts.lean:701-706`).
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTClassicalHodgeFiberedCosmology
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTEmptyChartLaw
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTComponentCohomologyZero
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTProjectiveHodgeBigrading
open GSTProjectiveAnalyticConnectedness
open GSTBettiFinitenessGate
open GSTC1Finiteness
open GSTNCohomology
open GSTNCohomologyV2
open GSTNCohomologyV3
open GSTNCohomologyGradingAtCharts
open GSTConstructibleHCRegistry

namespace GSTC1FinitenessOwnerRoute

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
  {p : Nat}

/-! ## §1 The graded-channel finiteness engine (the conversion) -/

/-- **THE VACUUM CHANNEL SPACE IS FINITE-DIMENSIONAL.**  The owner's
zero-hole world's coordinate space `HoleCoordinates emptyShape` is the
empty channel family — finite-dimensional through the pinned
`FiniteDimensional.finiteDimensional_pi` instance (the gate's §3
implicit-use precedent).  Zero channels carry zero Betti content, and
the finiteness is the vacuum's own. -/
theorem vacuum_holeCoordinates_finiteDimensional :
    FiniteDimensional ℚ (HoleCoordinates emptyShape) := by
  haveI : FiniteDimensional ℚ (Fin emptyShape.holes → ℚ) :=
    inferInstance
  exact this

/-- **THE CHART CHANNEL SPACE IS FINITE-DIMENSIONAL.**  The forged
chart shape's coordinate space — `HoleCoordinates (chartShape k)`, the
`Fin k → ℚ` of B03's `chartShape_holeCoordinates` — is
finite-dimensional: `k` hole channels carry a `k`-dimensional Betti
content. -/
theorem chartShape_holeCoordinates_finiteDimensional (k : ℕ) :
    FiniteDimensional ℚ (HoleCoordinates (chartShape k)) := by
  change FiniteDimensional ℚ (Fin (chartShape k).holes → ℚ)
  infer_instance

/-- **THE CONVERSION: THE C-1 GATE BECOMES THE CHART'S `H^{2p}`
FINITENESS.**  The packet disjunction of hypothesis C-1 — dead
(subsingleton fiber) or live (finite basis packet) — converts, through
the graded dichotomy `chart_grading_dichotomy` (B03 §5), into the
finite-dimensionality of the chart's rational `(p,p)` fiber: the dead
leg grades by the owner's zero-hole vacuum and the live leg by the
chart shape, and the pinned `LinearEquiv.finiteDimensional`
(the gate's own §3 idiom) transports the channel spaces' finiteness
down the grading equivs.  THE OWNER ROUTE: the fiber's finiteness is
read off the N-cohomology channel population, dead or live — not off a
classical submodule argument. -/
theorem fiber_finiteDimensional_of_c1
    (h : Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p))) :
    FiniteDimensional ℚ (ClassicalHodgeFiber V H p) := by
  rcases chart_grading_dichotomy h with hvac | hchart
  · obtain ⟨e⟩ := hvac
    haveI := vacuum_holeCoordinates_finiteDimensional
    exact LinearEquiv.finiteDimensional e.symm
  · obtain ⟨d, hd⟩ := hchart
    obtain ⟨e⟩ := hd
    haveI := chartShape_holeCoordinates_finiteDimensional (d + 1)
    exact LinearEquiv.finiteDimensional e.symm

/-- **THE F-1 CIRCLE.**  The master reduction composed with the
graded-channel conversion: finite-dimensional degree-`2p` rational
singular cohomology of the analytification (F-1's premise) gives, at
that world and weight, the finite-dimensionality of the chart's `H^{2p}`
fiber — the M2 arrow "F-1 → per-world `H^{2p}` finiteness" as ONE
theorem, through the C-1 gate and the owner's grading. -/
theorem fiber_finiteDimensional_of_finite_cohomology
    (hfin : FiniteDimensional ℚ
      (RationalSingularCohomology H.analytification (2 * p))) :
    FiniteDimensional ℚ (ClassicalHodgeFiber V H p) :=
  fiber_finiteDimensional_of_c1 (fiber_finiteness_of_finite_cohomology hfin)

/-- **THE VACUUM CHANNEL CENSUS.**  A dead chart's Betti rank is the
owner's vacuum hole population: zero.  The pinned `Module.finrank_zero_iff`
(the gate's own §2 engine, `GSTBettiFinitenessGate.lean:130-131`) reads
the subsingleton fiber's rank, and the vacuum shape's hole count is
definitionally zero. -/
theorem vacuum_channelCount
    (hsub : Subsingleton (ClassicalHodgeFiber V H p)) :
    Module.finrank ℚ (ClassicalHodgeFiber V H p) = emptyShape.holes := by
  haveI hfd : FiniteDimensional ℚ (ClassicalHodgeFiber V H p) :=
    fiber_finiteDimensional_of_c1 (Or.inl hsub)
  have h0 : Module.finrank ℚ (ClassicalHodgeFiber V H p) = 0 :=
    Module.finrank_zero_iff.mpr hsub
  calc Module.finrank ℚ (ClassicalHodgeFiber V H p) = 0 := h0
    _ = emptyShape.holes := rfl

/-- **THE CHANNEL CENSUS (the graded-channel readout of C-1).**  The
C-1 disjunction at a chart converts into the Betti-rank census in the
owner's channel-population language: dead ⇒ `emptyShape.holes` (the
vacuum census, §1), live ⇒ `(chartShape (d + 1)).holes` (B03's
`grading_channel_count` — the channel-count-=-finrank law).  The
packet-receipt is now a population statement: the chart's Betti
dimension IS the number of N-cohomology hole channels it carries. -/
theorem fiber_channelCensus_of_c1
    (h : Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p))) :
    Module.finrank ℚ (ClassicalHodgeFiber V H p) = emptyShape.holes ∨
      ∃ d : Nat, Module.finrank ℚ (ClassicalHodgeFiber V H p)
        = (chartShape (d + 1)).holes := by
  rcases h with hsub | hb
  · exact Or.inl (vacuum_channelCount hsub)
  · obtain ⟨d, hb'⟩ := hb
    obtain ⟨b⟩ := hb'
    exact Or.inr ⟨d, grading_channel_count b⟩

/-- **THE F-1 CIRCLE, CENSUS FORM.**  Finite degree-`2p` cohomology
converts into the channel census at the chart — the composite of the
kernel-green master reduction with the graded-channel readout. -/
theorem fiber_channelCensus_of_finite_cohomology
    (hfin : FiniteDimensional ℚ
      (RationalSingularCohomology H.analytification (2 * p))) :
    Module.finrank ℚ (ClassicalHodgeFiber V H p) = emptyShape.holes ∨
      ∃ d : Nat, Module.finrank ℚ (ClassicalHodgeFiber V H p)
        = (chartShape (d + 1)).holes :=
  fiber_channelCensus_of_c1 (fiber_finiteness_of_finite_cohomology hfin)

/-! ## §2 The live-packet engine (the honest iso route) -/

/-- **A TOP FIBER OF A NON-SUBSINGLETON AMBIENT IS NOT A SUBSINGLETON.**
If the rational Hodge fiber is the whole ambient module (`= ⊤`) and the
ambient has two distinct elements, the fiber has two distinct
elements — the membership through `Submodule.mem_top` (the corpus's
implicit-element arity, the wave-22 fix). -/
theorem nonsubsingleton_of_eq_top {M : Type*} [AddCommGroup M] [Module ℚ M]
    (P : Submodule ℚ M) (h : P = ⊤) (hnt : ¬ Subsingleton M) :
    ¬ Subsingleton ↥P := by
  intro hsub
  refine hnt ⟨fun x y => ?_⟩
  have hx : x ∈ P := by rw [h]; exact Submodule.mem_top
  have hy : y ∈ P := by rw [h]; exact Submodule.mem_top
  exact congrArg Subtype.val
    (@Subsingleton.elim ↥P hsub ⟨x, hx⟩ ⟨y, hy⟩)

/-- **AN `Fin k`-ISO AMBIENT IS NOT A SUBSINGLETON (`k > 0`).**  A
module linearly equivalent to `Fin k → ℚ` with `k > 0` carries two
distinct channel vectors (all-on and all-off), so the equivalence —
through the pinned `LinearEquiv.apply_symm_apply` (B03 §2's own
structure law) — pulls the two distinct elements back to the ambient. -/
theorem nonsubsingleton_of_finIso {M : Type*} [AddCommGroup M] [Module ℚ M]
    {k : ℕ} (hk : 0 < k) (e : M ≃ₗ[ℚ] (Fin k → ℚ)) :
    ¬ Subsingleton M := by
  intro hsub
  have i0 : Fin k := ⟨0, hk⟩
  have hall : ∀ u v : Fin k → ℚ, u = v := by
    intro u v
    have h2 : e.symm u = e.symm v :=
      @Subsingleton.elim M hsub (e.symm u) (e.symm v)
    have h3 : e (e.symm u) = e (e.symm v) := by rw [h2]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h3
    exact h3
  exact one_ne_zero (congrFun (hall (fun _ => (1 : ℚ)) (fun _ => (0 : ℚ))) i0)

/-- **A FINITE-DIMENSIONAL NON-SUBSINGLETON MODULE CARRIES A PACKET.**
The gate §2's closing one level up: the finrank cannot be zero (the
pinned `Module.finrank_zero_iff` — a zero rank forces the subsingleton
the hypothesis denies), so `Module.finBasisOfFinrankEq` mints the
`Fin (d + 1)` basis.  This is the packet engine for the live weight-`0`
charts whose fibers are the whole `H⁰`. -/
theorem packet_of_finiteDimensional_nonsubsingleton {M : Type*}
    [AddCommGroup M] [Module ℚ M]
    (hfd : FiniteDimensional ℚ M) (hnt : ¬ Subsingleton M) :
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ M) := by
  haveI := hfd
  by_cases h0 : Module.finrank ℚ M = 0
  · exact absurd (Module.finrank_zero_iff.mp h0) hnt
  · refine ⟨Module.finrank ℚ M - 1, ?_⟩
    have hm : Module.finrank ℚ M = Module.finrank ℚ M - 1 + 1 := by omega
    exact ⟨Module.finBasisOfFinrankEq ℚ M hm⟩

/-- **THE TWELVE-POINT WEIGHT-`0` PACKET (B03's named seam, CLOSED).**
The twelve-point world's weight-`0` fiber is the whole `H⁰`
(`GSTTwelvePointHodgeData.zeroFiber_eq_top`), the corpus iso
`twelvePointCohomologyIso` identifies `H⁰` with `Fin 12 → ℚ`, and the
substrate's finiteness row `twelvePoint_cohomology_finiteDimensional`
(F-1's premise at the twelve-point world, every weight) makes the fiber
finite-dimensional — a live, non-subsingleton, finite chart, so §2's
packet engine mints the C-1 packet.  B03's
`twelvePoint_zero_grading_of_packet` consumed this packet as a PREMISE
(`GSTNCohomologyGradingAtCharts.NOTES.md` SEAMS 1); here it is
CONSTRUCTED. -/
theorem twelvePoint_zero_packet :
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData 0)) := by
  haveI hfd : FiniteDimensional ℚ
      (RationalSingularCohomology GSTTwelvePointHodgeData.twelvePointHodgeData.analytification (2 * 0)) :=
    twelvePoint_cohomology_finiteDimensional 0
  haveI hfib : FiniteDimensional ℚ
      (ClassicalHodgeFiber twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData 0) :=
    FiniteDimensional.finiteDimensional_submodule
      (rationalHodgeSubspace
        (p := 0) (GSTTwelvePointHodgeData.twelvePointHodgeData.hodgeBigrading 0))
  have htop : rationalHodgeSubspace
      (p := 0) (GSTTwelvePointHodgeData.twelvePointHodgeData.hodgeBigrading 0)
      = ⊤ := by
    rw [GSTTwelvePointHodgeData.twelvePointHodgeData_bigrading_zero]
    exact GSTTwelvePointHodgeData.zeroFiber_eq_top
  have hnt : ¬ Subsingleton
      (ClassicalHodgeFiber twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData 0) :=
    nonsubsingleton_of_eq_top _ htop
      (nonsubsingleton_of_finIso (k := 12) (by omega) twelvePointCohomologyIso)
  exact packet_of_finiteDimensional_nonsubsingleton hfib hnt

/-- **THE TWELVE-POINT WEIGHT-`0` CHART IS CHART-GRADED (the seam, in
B03's own graded form).**  The constructed packet feeds B03's
`twelvePoint_zero_grading_of_packet`: the twelve-component live chart
grades by its chart shape.  The first live grading of the twelve-point
world's weight-`0` chart, with the packet CONSTRUCTED rather than
assumed. -/
theorem twelvePoint_zero_chart_grading :
    ∃ d : Nat, Nonempty (ClassicalHodgeFiber twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData 0
      ≃ₗ[ℚ] HoleCoordinates (chartShape (d + 1))) := by
  obtain ⟨d, ⟨b⟩⟩ := twelvePoint_zero_packet
  exact ⟨d, twelvePoint_zero_grading_of_packet d b⟩

/-- **THE FINITE-POINT WEIGHT-`0` PACKET.**  The finite-point twin of
the twelve-point row: the weight-`0` fiber is the whole `H⁰`
(`GSTFinitePointHodgeData.zeroFiber_eq_top`), the corpus iso
`finitePointCohomologyIso` identifies `H⁰` with `Fin N → ℚ`, the
substrate's finiteness row gives the ambient's
finite-dimensionality — the packet engine mints the live chart's C-1
packet at every `N ≥ 1`. -/
theorem finitePoint_zero_packet (N : ℕ) [NeZero N] :
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (finitePointWorld N)
        (GSTFinitePointHodgeData.finitePointHodgeData N) 0)) := by
  haveI hfd : FiniteDimensional ℚ
      (RationalSingularCohomology (GSTFinitePointHodgeData.finitePointHodgeData N).analytification (2 * 0)) :=
    finitePoint_cohomology_finiteDimensional N 0
  haveI hfib : FiniteDimensional ℚ
      (ClassicalHodgeFiber (finitePointWorld N)
        (GSTFinitePointHodgeData.finitePointHodgeData N) 0) :=
    FiniteDimensional.finiteDimensional_submodule
      (rationalHodgeSubspace
        (p := 0) ((GSTFinitePointHodgeData.finitePointHodgeData N).hodgeBigrading 0))
  have htop : rationalHodgeSubspace
      (p := 0) ((GSTFinitePointHodgeData.finitePointHodgeData N).hodgeBigrading 0)
      = ⊤ := by
    rw [GSTFinitePointHodgeData.finitePointHodgeData_bigrading_zero]
    exact GSTFinitePointHodgeData.zeroFiber_eq_top N
  have hnt : ¬ Subsingleton
      (ClassicalHodgeFiber (finitePointWorld N)
        (GSTFinitePointHodgeData.finitePointHodgeData N) 0) :=
    nonsubsingleton_of_eq_top _ htop
      (nonsubsingleton_of_finIso (k := N) (NeZero.pos N)
        (finitePointCohomologyIso N))
  exact packet_of_finiteDimensional_nonsubsingleton hfib hnt

/-- **THE FINITE-POINT WEIGHT-`0` CHART IS CHART-GRADED.**  The
constructed packet feeds B03's grading equiv: the `N`-component live
chart grades by its chart shape. -/
theorem finitePoint_zero_chart_grading (N : ℕ) [NeZero N] :
    ∃ d : Nat, Nonempty (ClassicalHodgeFiber (finitePointWorld N)
        (GSTFinitePointHodgeData.finitePointHodgeData N) 0
      ≃ₗ[ℚ] HoleCoordinates (chartShape (d + 1))) := by
  obtain ⟨d, ⟨b⟩⟩ := finitePoint_zero_packet N
  exact ⟨d, ⟨gradingEquiv b⟩⟩

/-! ## §3 The five carriers of the registry — the finiteness rows -/

/-- **ROW 0 (every empty chart, every datum, every weight).**  The
empty chart's fiber is subsingleton (`GSTEmptyChartLaw`), so the
conversion reads its `H^{2p}` finiteness through the vacuum grading. -/
theorem emptyChart_fiber_finiteDimensional
    (V' : SmoothProjectiveComplexScheme) (hV : IsEmpty (ComplexPoint V'))
    (H' : HodgeBigradedBettiData V') (q : Nat) :
    FiniteDimensional ℚ (ClassicalHodgeFiber V' H' q) :=
  fiber_finiteDimensional_of_c1 (Or.inl
    (GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart hV H' q))

/-- **ROW 0's channel census is UNCONDITIONALLY the vacuum.**  No
disjunction at the empty charts: the Betti rank is the zero-hole
population. -/
theorem emptyChart_channelCensus
    (V' : SmoothProjectiveComplexScheme) (hV : IsEmpty (ComplexPoint V'))
    (H' : HodgeBigradedBettiData V') (q : Nat) :
    Module.finrank ℚ (ClassicalHodgeFiber V' H' q) = emptyShape.holes :=
  vacuum_channelCount
    (GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart hV H' q)

/-- **ROW 1 — THE FINITE-POINT CARRIER, EVERY WEIGHT.**  The kernel-green
C-1 discharge `fiber_finiteness_at_finite_point_world`
(`GSTBettiFinitenessGate.lean:186-195`) converts, through the
graded-channel readout, into the finite-point chart's `H^{2p}`
finiteness at every weight of every `N ≥ 1`. -/
theorem finitePoint_chart_fiber_finiteDimensional (N : ℕ) [NeZero N] (q : Nat) :
    FiniteDimensional ℚ
      (ClassicalHodgeFiber (finitePointWorld N)
        (GSTFinitePointHodgeData.finitePointHodgeData N) q) :=
  fiber_finiteDimensional_of_c1 (fiber_finiteness_at_finite_point_world N q)

/-- **ROW 1's channel census.**  The finite-point chart's Betti rank is
the vacuum population at the dead weights, the chart-shape population
at the live weight. -/
theorem finitePoint_chart_channelCensus (N : ℕ) [NeZero N] (q : Nat) :
    Module.finrank ℚ
      (ClassicalHodgeFiber (finitePointWorld N)
        (GSTFinitePointHodgeData.finitePointHodgeData N) q) = emptyShape.holes ∨
    ∃ d : Nat, Module.finrank ℚ
      (ClassicalHodgeFiber (finitePointWorld N)
        (GSTFinitePointHodgeData.finitePointHodgeData N) q)
        = (chartShape (d + 1)).holes :=
  fiber_channelCensus_of_c1 (fiber_finiteness_at_finite_point_world N q)

/-- **ROW 2 — THE FINITE-LINE CARRIER'S C-1 DISJUNCTION, EVERY WEIGHT.**
Weight `0` and the live weight `1` ride the kernel-green gate §4 rows
(the corpus's explicit bases `lineZeroBasis`/`lineOneBasis`, under the
liveness fence `ω ≠ 0`), every weight `≥ 2` is dead
(`lineDeadFiber_subsingleton`). -/
theorem finiteLine_c1 (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : Nat) :
    Subsingleton (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) q) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) q)) := by
  rcases q with _ | q'
  · exact fiber_finiteness_at_finite_line_world_weight_zero M ω
  · rcases q' with _ | q''
    · exact fiber_finiteness_at_finite_line_world_weight_one M ω hω
    · exact Or.inl (lineDeadFiber_subsingleton M ω (q'' + 2) (by omega))

/-- **ROW 2 — THE FINITE-LINE CARRIER, EVERY WEIGHT (under the fence).**
The line chart's `H^{2p}` finiteness through the graded-channel readout. -/
theorem finiteLine_chart_fiber_finiteDimensional (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : Nat) :
    FiniteDimensional ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) q) :=
  fiber_finiteDimensional_of_c1 (finiteLine_c1 M ω hω q)

/-- **ROW 2's channel census.**  The line chart's Betti rank in the
owner's channel-population language, every weight. -/
theorem finiteLine_chart_channelCensus (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (q : Nat) :
    Module.finrank ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) q)
        = emptyShape.holes ∨
    ∃ d : Nat, Module.finrank ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) q)
        = (chartShape (d + 1)).holes :=
  fiber_channelCensus_of_c1 (finiteLine_c1 M ω hω q)

/-- **ROW 2, WEIGHT `0` — THE EXPLICIT CHANNEL COUNT.**  The graded
channel population of the line world's weight-`0` chart, through B03's
channel-count law at the corpus's explicit component basis: `M` hole
channels (`M - 1 + 1`). -/
theorem finiteLine_zero_channelCount (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    Module.finrank ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0)
      = (chartShape (M - 1 + 1)).holes :=
  grading_channel_count (lineZeroBasis M ω)

/-- **ROW 2, WEIGHT `1` — THE EXPLICIT CHANNEL COUNT AT THE LIVE
CHART.**  Under the liveness fence, the point-class chart's graded
channel population is `M` hole channels. -/
theorem finiteLine_one_channelCount (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    Module.finrank ℚ
      (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1)
      = (chartShape (M - 1 + 1)).holes :=
  grading_channel_count (lineOneBasis M ω hω)

/-- **ROW 5 — THE TWELVE-POINT CARRIER'S C-1 DISJUNCTION, EVERY
WEIGHT.**  Weight `0` carries the CONSTRUCTED packet (§2 — the seam
closed); every positive weight is dead
(`GSTTwelvePointHodgeData.deadFiber_subsingleton`). -/
theorem twelvePoint_c1 (q : Nat) :
    Subsingleton (ClassicalHodgeFiber twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData q) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData q)) := by
  rcases q with _ | q'
  · exact Or.inr twelvePoint_zero_packet
  · exact Or.inl
      (GSTTwelvePointHodgeData.deadFiber_subsingleton (q' + 1) (Nat.succ_pos q'))

/-- **ROW 5 — THE TWELVE-POINT CARRIER, EVERY WEIGHT.**  The
twelve-point chart's `H^{2p}` finiteness through the graded-channel
readout — the weight-`0` leg through the constructed packet, the dead
weights through the vacuum. -/
theorem twelvePoint_chart_fiber_finiteDimensional (q : Nat) :
    FiniteDimensional ℚ
      (ClassicalHodgeFiber twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData q) :=
  fiber_finiteDimensional_of_c1 (twelvePoint_c1 q)

/-- **ROW 5's channel census.**  The twelve-point chart's Betti rank in
the owner's channel-population language, every weight. -/
theorem twelvePoint_chart_channelCensus (q : Nat) :
    Module.finrank ℚ
      (ClassicalHodgeFiber twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData q) = emptyShape.holes ∨
    ∃ d : Nat, Module.finrank ℚ
      (ClassicalHodgeFiber twelvePointWorld
        GSTTwelvePointHodgeData.twelvePointHodgeData q)
        = (chartShape (d + 1)).holes :=
  fiber_channelCensus_of_c1 (twelvePoint_c1 q)

/-- **ROW 3 — THE PROJECTIVE CARRIER, WEIGHT `0`, AT EVERY DATUM
CARRYING THE HONEST ANALYTIFICATION.**  The constructed
path-joinedness of every ambient projective world — the substrate's
`projective_zerothHomotopy_finite` (the finite component set) — feeds
the gate §3 weight-`0` leg, and the disjunction holds at EVERY datum
`D` over `projectiveWorld n` whose analytification is the honest one:
the G0-A-identified world slice, datum-independent. -/
theorem projective_weightZero_c1 (n : ℕ)
    (D : HodgeBigradedBettiData (projectiveWorld n))
    (hA : D.analytification = projectiveWorldAnalytification n) :
    Subsingleton (ClassicalHodgeFiber (projectiveWorld n) D 0) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (projectiveWorld n) D 0)) := by
  refine fiber_finiteness_at_weight_zero_of_finite_components D ?_
  rw [hA]
  exact projective_zerothHomotopy_finite n

/-- **ROW 3 — THE PROJECTIVE CARRIER'S `H⁰` FINITENESS, WEIGHT `0`.**
The conversion of the row above: every honest-analytification datum at
`ℙⁿ` has finite-dimensional weight-`0` chart fiber. -/
theorem projective_chart_fiber_finiteDimensional_weight_zero (n : ℕ)
    (D : HodgeBigradedBettiData (projectiveWorld n))
    (hA : D.analytification = projectiveWorldAnalytification n) :
    FiniteDimensional ℚ (ClassicalHodgeFiber (projectiveWorld n) D 0) :=
  fiber_finiteDimensional_of_c1 (projective_weightZero_c1 n D hA)

/-- **ROW 3's channel census at weight `0`.** -/
theorem projective_chart_channelCensus_weight_zero (n : ℕ)
    (D : HodgeBigradedBettiData (projectiveWorld n))
    (hA : D.analytification = projectiveWorldAnalytification n) :
    Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n) D 0)
        = emptyShape.holes ∨
    ∃ d : Nat, Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n) D 0)
        = (chartShape (d + 1)).holes :=
  fiber_channelCensus_of_c1 (projective_weightZero_c1 n D hA)

/-- **ROW 4 — THE QUADRIC CARRIER, EVERY WEIGHT, UNDER THE FRONT'S OWN
GATES.**  The substrate's quadric sheet `quadricDatum_c1_allWeights`
(the C-1 disjunction at the assembled quadric datum, every weight —
weight `0` through the monogenic gate `hmono₀`, the middle weight
through the two-ruling span, the live weights through the hyperplane
spans, the dead weights through the stash receipt) converts through
the graded-channel readout into the quadric chart's `H^{2p}`
finiteness at every weight.  Every input is one of the quadric front's
own named plug-in gates; nothing new is assumed. -/
theorem quadricDatum_chart_fiber_finiteDimensional (m : ℕ) [NeZero m]
    (A : AnalytificationData (GSTQuadricWorld.quadricWorld m))
    (κ : ∀ q : ℕ, RationalSingularCohomology A (2 * q))
    (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0)
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ q : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X q)
    (hZne : ∀ q : ℕ, q ≤ 2 * m → q ≠ m → Z q ≠ 0)
    (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B)
    (q : Nat) :
    FiniteDimensional ℚ
      (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
        (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB
          hswap) q) :=
  fiber_finiteDimensional_of_c1
    (quadricDatum_c1_allWeights m A κ hmono₀ α β Z hZne Z_A Z_B hZAB hswap q)

/-- **ROW 4's channel census.**  The quadric chart's Betti rank in the
owner's channel-population language, every weight, under the front's
own gates. -/
theorem quadricDatum_chart_channelCensus (m : ℕ) [NeZero m]
    (A : AnalytificationData (GSTQuadricWorld.quadricWorld m))
    (κ : ∀ q : ℕ, RationalSingularCohomology A (2 * q))
    (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0)
    (α β : RationalSingularCohomology A (2 * m))
    (Z : ∀ q : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X q)
    (hZne : ∀ q : ℕ, q ≤ 2 * m → q ≠ m → Z q ≠ 0)
    (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m)
    (hZAB : LinearIndependent ℚ ![Z_A, Z_B])
    (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B)
    (q : Nat) :
    Module.finrank ℚ
      (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
        (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB
          hswap) q) = emptyShape.holes ∨
    ∃ d : Nat, Module.finrank ℚ
      (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
        (GSTQuadricHodgeData.quadricHodgeData m A κ α β Z Z_A Z_B hZne hZAB
          hswap) q) = (chartShape (d + 1)).holes :=
  fiber_channelCensus_of_c1
    (quadricDatum_c1_allWeights m A κ hmono₀ α β Z hZne Z_A Z_B hZAB hswap q)

/-! ## §4 The canonical conversion sheet (hC1 → the canonical fibers' finiteness) -/

/-- **THE CANONICAL C-1 SLICE CONVERTS.**  The substrate's
`CanonicalC1At inp V'` — the world slice of hypothesis C-1 — converts
into the canonical chart's `H^{2p}` finiteness at every weight of that
world, through the graded-channel readout. -/
theorem canonicalC1_fiber_finiteDimensional (inp : ClassicalG0Inputs)
    (V' : SmoothProjectiveComplexScheme)
    (h : CanonicalC1At inp V') :
    ∀ q : Nat, FiniteDimensional ℚ
      (ClassicalHodgeFiber V' (canonicalGenuineFamilyOf inp V') q) :=
  fun q => fiber_finiteDimensional_of_c1 (h q)

/-- **THE CANONICAL C-1 SLICE'S CHANNEL CENSUS.** -/
theorem canonicalC1_channelCensus (inp : ClassicalG0Inputs)
    (V' : SmoothProjectiveComplexScheme)
    (h : CanonicalC1At inp V') :
    ∀ q : Nat, Module.finrank ℚ
      (ClassicalHodgeFiber V' (canonicalGenuineFamilyOf inp V') q)
        = emptyShape.holes ∨
      ∃ d : Nat, Module.finrank ℚ
        (ClassicalHodgeFiber V' (canonicalGenuineFamilyOf inp V') q)
          = (chartShape (d + 1)).holes :=
  fun q => fiber_channelCensus_of_c1 (h q)

/-- **THE M2 MASTER ROW.**  The gate §5's per-world cohomology
finiteness premise — the named classical residual
`FiniteBettiNumbersOfSmoothProjectiveCarrier` — delivers not only the
C-1 packet gate but the FULL per-world `H^{2p}` FIBER FINITENESS of the
canonical family: the M2 companion of
`canonical_fiber_finiteness_of_per_world_finiteness`
(`GSTBettiFinitenessGate.lean:247-257`), through the graded-channel
readout. -/
theorem canonical_fiber_finiteDimensional_of_per_world_finiteness
    (inp : ClassicalG0Inputs)
    (hper : ∀ (V' : SmoothProjectiveComplexScheme) (q : Nat),
      FiniteDimensional ℚ
        (RationalSingularCohomology (inp.analytification V') (2 * q))) :
    ∀ (V' : SmoothProjectiveComplexScheme) (q : Nat),
      FiniteDimensional ℚ
        (ClassicalHodgeFiber V' (canonicalGenuineFamilyOf inp V') q) :=
  fun V' q => fiber_finiteDimensional_of_finite_cohomology (by
    rw [canonicalGenuineFamilyOf_analytification]
    exact hper V' q)

/-- **THE FINITE-POINT CANONICAL ROW, EVERY WEIGHT.**  The substrate's
`hA`-alone row `canonicalC1_at_finitePointWorld` converted: the
canonical chart's `H^{2p}` finiteness at every weight of every
finite-point world. -/
theorem canonical_finitePoint_fiber_finiteDimensional (N : ℕ) [NeZero N]
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld N) =
      finitePointAnalytification N) (q : Nat) :
    FiniteDimensional ℚ
      (ClassicalHodgeFiber (finitePointWorld N)
        (canonicalGenuineFamilyOf inp (finitePointWorld N)) q) :=
  canonicalC1_fiber_finiteDimensional inp (finitePointWorld N)
    (canonicalC1_at_finitePointWorld N inp hA) q

/-- **THE TWELVE-POINT CANONICAL ROW, EVERY WEIGHT.** -/
theorem canonical_twelvePoint_fiber_finiteDimensional (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (q : Nat) :
    FiniteDimensional ℚ
      (ClassicalHodgeFiber twelvePointWorld
        (canonicalGenuineFamilyOf inp twelvePointWorld) q) :=
  canonicalC1_fiber_finiteDimensional inp twelvePointWorld
    (canonicalC1_at_twelvePointWorld inp hA) q

/-- **THE FINITE-LINE CANONICAL ROW, EVERY WEIGHT.**  The corpus's
compiled-bases row (the transported bigrading's fence included)
converted. -/
theorem canonical_finiteLine_fiber_finiteDimensional (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0)
    (hA : inp.analytification (finiteLineWorld M) =
      finiteLineAnalytificationUnconditional M)
    (hbg : ∀ q : Nat, inp.hodgeBigrading (finiteLineWorld M) q =
      lineBigradingAlong M ω hA q)
    (q : Nat) :
    FiniteDimensional ℚ
      (ClassicalHodgeFiber (finiteLineWorld M)
        (canonicalGenuineFamilyOf inp (finiteLineWorld M)) q) :=
  canonicalC1_fiber_finiteDimensional inp (finiteLineWorld M)
    (canonicalC1_at_finiteLineWorld M inp ω hω hA hbg) q

/-- **THE PROJECTIVE CANONICAL ROW, WEIGHT `0`.**  The constructed
connectedness converted at the canonical family — the single-weight
substrate row, converted directly. -/
theorem canonical_projective_fiber_finiteDimensional_weight_zero (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) =
      projectiveWorldAnalytification n) :
    FiniteDimensional ℚ
      (ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0) :=
  fiber_finiteDimensional_of_c1
    (canonicalC1_at_projectiveWorld_weight_zero n inp hA)

/-! ## §5 The five-carrier census (the capstones) -/

/-- **THE FIVE-CARRIER C-1 FINITENESS CENSUS.**  The registry's five
world carriers (`GSTConstructibleHCRegistry`, rows 1-5), finiteness
rows bundled: every weight of every finite-point world (row 1), every
weight of every finite-line world under the corpus liveness fence
(row 2), every weight of the twelve-point world (row 5), weight `0` of
every projective world at every datum carrying the honest
analytification (row 3), and every weight of the quadric world under
the front's own plug-in gates (row 4) — each chart's `H^{2p}` finiteness
through the graded-channel readout.  The `NeZero` fences ride as
explicit hypotheses and `@`-spelled terms (the substrate sheet's own
idiom). -/
theorem five_carrier_c1_finiteness_census :
    (∀ N : ℕ, (hN : NeZero N) → ∀ q : Nat,
      FiniteDimensional ℚ
        (ClassicalHodgeFiber (@finitePointWorld N hN)
          (@GSTFinitePointHodgeData.finitePointHodgeData N hN) q)) ∧
    (∀ M : ℕ, (hM : NeZero M) →
      ∀ (ω : singularCohomologyOf (TopCat.of unitSphereType) 2),
      (hω : ω ≠ 0) → ∀ q : Nat,
      FiniteDimensional ℚ
        (ClassicalHodgeFiber (@finiteLineWorld M hM) (@lineDatum M hM ω) q)) ∧
    (∀ q : Nat,
      FiniteDimensional ℚ
        (ClassicalHodgeFiber twelvePointWorld
          GSTTwelvePointHodgeData.twelvePointHodgeData q)) ∧
    (∀ n : ℕ, ∀ D : HodgeBigradedBettiData (projectiveWorld n),
      D.analytification = projectiveWorldAnalytification n →
      FiniteDimensional ℚ
        (ClassicalHodgeFiber (projectiveWorld n) D 0)) ∧
    (∀ m : ℕ, (hm : NeZero m) →
      ∀ (A : AnalytificationData (GSTQuadricWorld.quadricWorld m))
      (κ : ∀ q : ℕ, RationalSingularCohomology A (2 * q)),
      (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0) →
      ∀ (α β : RationalSingularCohomology A (2 * m)),
      ∀ (Z : ∀ q : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X q),
      (hZne : ∀ q : ℕ, q ≤ 2 * m → q ≠ m → Z q ≠ 0) →
      ∀ (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m),
      (hZAB : LinearIndependent ℚ ![Z_A, Z_B]) →
      (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B) →
      ∀ q : Nat,
      FiniteDimensional ℚ
        (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
          (@GSTQuadricHodgeData.quadricHodgeData m hm A κ α β Z Z_A Z_B hZne
            hZAB hswap) q)) := by
  refine ⟨fun N hN q => by
      haveI : NeZero N := hN
      exact finitePoint_chart_fiber_finiteDimensional N q,
    fun M hM ω hω q => by
      haveI : NeZero M := hM
      exact finiteLine_chart_fiber_finiteDimensional M ω hω q,
    fun q => twelvePoint_chart_fiber_finiteDimensional q,
    fun n D hA => projective_chart_fiber_finiteDimensional_weight_zero n D hA,
    fun m hm A κ hmono₀ α β Z hZne Z_A Z_B hZAB hswap q => by
      haveI : NeZero m := hm
      exact quadricDatum_chart_fiber_finiteDimensional m A κ hmono₀ α β Z hZne
        Z_A Z_B hZAB hswap q⟩

/-- **THE FIVE-CARRIER CHANNEL CENSUS.**  The twin capstone in the
graded readout's own language: every carrier's chart Betti rank is a
channel population — the vacuum's zero holes at the dead cells, the
chart shape's hole count at the live cells. -/
theorem five_carrier_c1_channel_census :
    (∀ N : ℕ, (hN : NeZero N) → ∀ q : Nat,
      Module.finrank ℚ
        (ClassicalHodgeFiber (@finitePointWorld N hN)
          (@GSTFinitePointHodgeData.finitePointHodgeData N hN) q)
          = emptyShape.holes ∨
      ∃ d : Nat, Module.finrank ℚ
        (ClassicalHodgeFiber (@finitePointWorld N hN)
          (@GSTFinitePointHodgeData.finitePointHodgeData N hN) q)
          = (chartShape (d + 1)).holes) ∧
    (∀ M : ℕ, (hM : NeZero M) →
      ∀ (ω : singularCohomologyOf (TopCat.of unitSphereType) 2),
      (hω : ω ≠ 0) → ∀ q : Nat,
      Module.finrank ℚ
        (ClassicalHodgeFiber (@finiteLineWorld M hM) (@lineDatum M hM ω) q)
          = emptyShape.holes ∨
      ∃ d : Nat, Module.finrank ℚ
        (ClassicalHodgeFiber (@finiteLineWorld M hM) (@lineDatum M hM ω) q)
          = (chartShape (d + 1)).holes) ∧
    (∀ q : Nat,
      Module.finrank ℚ
        (ClassicalHodgeFiber twelvePointWorld
          GSTTwelvePointHodgeData.twelvePointHodgeData q)
          = emptyShape.holes ∨
      ∃ d : Nat, Module.finrank ℚ
        (ClassicalHodgeFiber twelvePointWorld
          GSTTwelvePointHodgeData.twelvePointHodgeData q)
          = (chartShape (d + 1)).holes) ∧
    (∀ n : ℕ, ∀ D : HodgeBigradedBettiData (projectiveWorld n),
      D.analytification = projectiveWorldAnalytification n →
      Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n) D 0)
          = emptyShape.holes ∨
      ∃ d : Nat, Module.finrank ℚ
        (ClassicalHodgeFiber (projectiveWorld n) D 0)
          = (chartShape (d + 1)).holes) ∧
    (∀ m : ℕ, (hm : NeZero m) →
      ∀ (A : AnalytificationData (GSTQuadricWorld.quadricWorld m))
      (κ : ∀ q : ℕ, RationalSingularCohomology A (2 * q)),
      (hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0) →
      ∀ (α β : RationalSingularCohomology A (2 * m)),
      ∀ (Z : ∀ q : ℕ, codimensionCycles (GSTQuadricWorld.quadricWorld m).X q),
      (hZne : ∀ q : ℕ, q ≤ 2 * m → q ≠ m → Z q ≠ 0) →
      ∀ (Z_A Z_B : codimensionCycles (GSTQuadricWorld.quadricWorld m).X m),
      (hZAB : LinearIndependent ℚ ![Z_A, Z_B]) →
      (hswap : GSTQuadricHodgeData.QuadricRulingSeedSwap m Z_A Z_B) →
      ∀ q : Nat,
      Module.finrank ℚ
        (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
          (@GSTQuadricHodgeData.quadricHodgeData m hm A κ α β Z Z_A Z_B hZne
            hZAB hswap) q) = emptyShape.holes ∨
      ∃ d : Nat, Module.finrank ℚ
        (ClassicalHodgeFiber (GSTQuadricWorld.quadricWorld m)
          (@GSTQuadricHodgeData.quadricHodgeData m hm A κ α β Z Z_A Z_B hZne
            hZAB hswap) q) = (chartShape (d + 1)).holes) := by
  refine ⟨fun N hN q => by
      haveI : NeZero N := hN
      exact finitePoint_chart_channelCensus N q,
    fun M hM ω hω q => by
      haveI : NeZero M := hM
      exact finiteLine_chart_channelCensus M ω hω q,
    fun q => twelvePoint_chart_channelCensus q,
    fun n D hA => projective_chart_channelCensus_weight_zero n D hA,
    fun m hm A κ hmono₀ α β Z hZne Z_A Z_B hZAB hswap q => by
      haveI : NeZero m := hm
      exact quadricDatum_chart_channelCensus m A κ hmono₀ α β Z hZne Z_A Z_B
        hZAB hswap q⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check vacuum_holeCoordinates_finiteDimensional
#check chartShape_holeCoordinates_finiteDimensional
#check fiber_finiteDimensional_of_c1
#check fiber_finiteDimensional_of_finite_cohomology
#check vacuum_channelCount
#check fiber_channelCensus_of_c1
#check fiber_channelCensus_of_finite_cohomology
#check nonsubsingleton_of_eq_top
#check nonsubsingleton_of_finIso
#check packet_of_finiteDimensional_nonsubsingleton
#check twelvePoint_zero_packet
#check twelvePoint_zero_chart_grading
#check finitePoint_zero_packet
#check finitePoint_zero_chart_grading
#check emptyChart_fiber_finiteDimensional
#check emptyChart_channelCensus
#check finitePoint_chart_fiber_finiteDimensional
#check finitePoint_chart_channelCensus
#check finiteLine_c1
#check finiteLine_chart_fiber_finiteDimensional
#check finiteLine_chart_channelCensus
#check finiteLine_zero_channelCount
#check finiteLine_one_channelCount
#check twelvePoint_c1
#check twelvePoint_chart_fiber_finiteDimensional
#check twelvePoint_chart_channelCensus
#check projective_weightZero_c1
#check projective_chart_fiber_finiteDimensional_weight_zero
#check projective_chart_channelCensus_weight_zero
#check quadricDatum_chart_fiber_finiteDimensional
#check quadricDatum_chart_channelCensus
#check canonicalC1_fiber_finiteDimensional
#check canonicalC1_channelCensus
#check canonical_fiber_finiteDimensional_of_per_world_finiteness
#check canonical_finitePoint_fiber_finiteDimensional
#check canonical_twelvePoint_fiber_finiteDimensional
#check canonical_finiteLine_fiber_finiteDimensional
#check canonical_projective_fiber_finiteDimensional_weight_zero
#check five_carrier_c1_finiteness_census
#check five_carrier_c1_channel_census

#print axioms vacuum_holeCoordinates_finiteDimensional
#print axioms chartShape_holeCoordinates_finiteDimensional
#print axioms fiber_finiteDimensional_of_c1
#print axioms fiber_finiteDimensional_of_finite_cohomology
#print axioms vacuum_channelCount
#print axioms fiber_channelCensus_of_c1
#print axioms fiber_channelCensus_of_finite_cohomology
#print axioms nonsubsingleton_of_eq_top
#print axioms nonsubsingleton_of_finIso
#print axioms packet_of_finiteDimensional_nonsubsingleton
#print axioms twelvePoint_zero_packet
#print axioms twelvePoint_zero_chart_grading
#print axioms finitePoint_zero_packet
#print axioms finitePoint_zero_chart_grading
#print axioms emptyChart_fiber_finiteDimensional
#print axioms emptyChart_channelCensus
#print axioms finitePoint_chart_fiber_finiteDimensional
#print axioms finitePoint_chart_channelCensus
#print axioms finiteLine_c1
#print axioms finiteLine_chart_fiber_finiteDimensional
#print axioms finiteLine_chart_channelCensus
#print axioms finiteLine_zero_channelCount
#print axioms finiteLine_one_channelCount
#print axioms twelvePoint_c1
#print axioms twelvePoint_chart_fiber_finiteDimensional
#print axioms twelvePoint_chart_channelCensus
#print axioms projective_weightZero_c1
#print axioms projective_chart_fiber_finiteDimensional_weight_zero
#print axioms projective_chart_channelCensus_weight_zero
#print axioms quadricDatum_chart_fiber_finiteDimensional
#print axioms quadricDatum_chart_channelCensus
#print axioms canonicalC1_fiber_finiteDimensional
#print axioms canonicalC1_channelCensus
#print axioms canonical_fiber_finiteDimensional_of_per_world_finiteness
#print axioms canonical_finitePoint_fiber_finiteDimensional
#print axioms canonical_twelvePoint_fiber_finiteDimensional
#print axioms canonical_finiteLine_fiber_finiteDimensional
#print axioms canonical_projective_fiber_finiteDimensional_weight_zero
#print axioms five_carrier_c1_finiteness_census
#print axioms five_carrier_c1_channel_census

end GSTC1FinitenessOwnerRoute

end -- noncomputable section
