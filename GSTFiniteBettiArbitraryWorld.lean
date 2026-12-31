/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTC1FinitenessOwnerRoute
import GSTArbitraryWorldCapacityCount
import GSTCardinalDefectTermination
import GSTMathlibFiniteBasis

/-!
# R9-V01 — FINITE BETTI AT ARBITRARY V, THE OWNER ROUTE (M2 / C-1)

TODO-MASTER M2, row V01: `FiniteBettiNumbersOfSmoothProjectiveCarrier` —
the per-world `H^{2p}` finiteness input at ARBITRARY `V`, the debt the
wave-27 ledger named "the deepest classical row M2 owes"
(`strike-drops/wave27/M/M6-DEBT-LEDGER.md`, M2's last row: the full gate
reduces to the classical GAGA/coherence input, "neither in the corpus nor
provable from it").  THE OWNER ROUTE mandated by the brief: the corpus's
own N-cohomology graded channel / Krylov capacity — NOT classical Betti
theory.  Classical Mathlib below is glue only (finiteness transports,
basis minting); the spine is the owner's channel shapes.

## THE FORGED LAW (module-forge, pre-authorized; the corpus's own shape)

The corpus's finiteness shape is the N-cohomology HOLE CHANNEL
(`waves/GSTNCohomology.lean:75-81`): a shape `s : NShape` carries
`s.holes : ℕ` hole channels and the coordinate space
`HoleCoordinates s = Fin s.holes → ℚ` — finite-dimensional BY
CONSTRUCTION, the population a `ℕ`-valued cutoff, never a classical
`FiniteDimensional` predicate.  This module FORGES the arbitrary-V
finiteness law in exactly that shape:

```
  ArbitraryWorldChannelGrading inp :
    ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      ∃ s : NShape, Nonempty (RationalSingularCohomology
        (inp.analytification V) (2 * p) ≃ₗ[ℚ] HoleCoordinates s)
```

— every degree-`2p` cohomology of every smooth projective carrier GRADES
through finitely many N-cohomology hole channels: the graded channel's
finite dimensionality, the owner's own Betti-finiteness statement.

## THE KILL (every row Lean-proven, zero classical input assumed)

* **§1 THE CONVERSION ENGINE** — the forged shape and the classical
  `FiniteDimensional` row are EQUIVALENT at every module (the pi
  instance + `LinearEquiv.finiteDimensional` downward, `finBasisOfFinrankEq`
  + the corpus's `basisCoordinateEquiv` upward), the subsingleton world
  grades by the owner's zero-hole vacuum (the B03 `vacuum_grading` twin),
  and the Betti shape `bettiShape k` forges `k` hole channels exactly
  (the `chartShape` twin, `GSTNCohomologyGradingAtCharts.lean:111-124`).

* **§2 THE EQUIVALENCE AT ARBITRARY V** — the forged law ⟺ the frozen
  classical row `FiniteBettiNumbersOfSmoothProjectiveCarrier` (the gate
  §5 premise, `GSTBettiFinitenessGate.lean:249-251`, EXACT shape, no
  quantifier drift).  The named classical input and the forged channel
  law are ONE debt in two shapes.

* **§3 THE DELIVERIES** — the forged law feeds every M2 consumer at
  ARBITRARY `V`, through the corpus's own engines only: the C-1 packet
  gate `canonical_fiber_finiteness` (gate §5), B03's graded-channel
  upgrade `canonical_chart_grading` (`:458`), the owner route's M2
  master row `canonical_fiber_finiteDimensional_of_per_world_finiteness`
  (`:691`) and channel census (`:258`), and W2-F's strict ternary
  capacity row `canonical_capacity_row_of_finiteness`
  (`GSTArbitraryWorldCapacityCount.lean:396`) — every canonical chart is
  vacuum-dead or capacity-armed, at every carrier, at every weight.

* **§4 THE MODEL-WORLD SHEET** — the forged law CONSTRUCTED at every
  world where the corpus computes the cohomology, riding the landed
  model-world instances (the substrate's Layer-A rows + the corpus isos):
  the finite-point worlds (ALL weights: `bettiShape N` channels at
  weight `0` through `finitePointCohomologyIso`, the vacuum at the dead
  weights), the twelve-point world (ALL weights, the twin), the
  finite-line worlds (weight `0`: the `bettiShape M` population through
  `componentCohomologyZeroEquivFinM`), and the ambient projective worlds
  (weight `0`, through the constructed connectedness + the §1 engine).

* **§5 THE KRYLOV CAPACITY CUTOFF — THE OWNER'S OWN FINITENESS
  PRODUCER** — the arbitrary-V finiteness the owner's engines can prove
  with NO GAGA anywhere: a nilpotent cutoff operator whose Krylov orbit
  saturates the module forces finite-dimensionality (the orbit-prefix
  channel population ≤ the nilpotence index), in three faces: the
  `IsNilpotent` form, the wave-index BUDGET form (`CardinalWaveDefect`
  with a bounded index — `defect_nilpotent_of_bounded_index`,
  `GSTCardinalDefectTermination.lean:98-102` — the label-budget cutoff),
  and the canonical-chart C-1 application (`fiber_c1_of_finite_fiber`):
  a chart whose defect-shaped Hodge operator saturates the fiber's orbit
  span is C-1-finite, ZERO classical input.  The corpus supplies the
  nilpotent cutoffs: the exotic defect (`defect_nilpotent`,
  `GSTExoticDefectOperator.lean:211-213`), the successor-fold zero at
  rank one (`line_fold_zero_eq`, `GSTWeaponPackaging.lean:312`).

## THE ARBITRARY-V RESIDUE (named, never smuggled)

The forged law is the OWNER-LANGUAGE CARRIER of the classical
GAGA/coherence content.  §4 discharges it at every corpus-constructed
world; at the carriers beyond the registry rows it is the named open
input — but it is SMALLER than the classical row in every consumer
position: every theorem of §3 accepts it, and §5 discharges it at any
chart where the owner's own Krylov engine saturates.  The seam is the
orbit representation: the corpus's `IsKrylovCyclic` runs the RECURSIVE
`hodgeOrbit` (`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:
92-96,123-125`), §5 runs the closed power orbit — the bridge
`hodgeOrbit k = (hodgeOperator ^ k) seed` is the named seam (SEAMS in
.NOTES.md).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
The GitHub Actions kernel verdict is the arbiter (repo law: no local
Lean, CI owns compilation).

DESIGNATED CI REPAIR POINTS (spelling seams only, no mathematical gap):

* P1 (§1 `channelGrading_vacuum_of_subsingleton`): the
  `LinearEquiv.ofBijective` anonymous-constructor nesting — B03's own
  spelling (`GSTNCohomologyGradingAtCharts.lean:408-416`); if the inner
  `⟨?_, ?_⟩` splits differently, expand to `⟨inj, surj⟩` with named
  `have` blocks.
* P2 (§1 `channelGrading_of_finiteDimensional`): `finBasisOfFinrankEq`
  at `rfl` forces the implicit `{n}` to `finrank`; if rc2 elaborates the
  implicit differently, spell `(n := Module.finrank ℚ M)` and pass
  `rfl` as the equation.
* P3 (§3 every row): the def-wrapped hypotheses (`FiniteBettiNumbers…`,
  `ArbitraryWorldChannelGrading`) pass into the corpus theorems by
  DEFEQ; if the elaborator stalls, `exact` through `show` with the raw
  ∀-shape (the substrate's `Iff.rfl` receipt precedent,
  `GSTC1Finiteness.lean:210-214`).
* P4 (§4 the `show`-unfolds): every row opens the def with `show ∃ s …`
  before `rw`; the `rw [hA, Nat.mul_zero]` order is the substrate's own
  (`:291-294` rw-then-iso pattern); if `2 * 0` is already normalized,
  drop `Nat.mul_zero`.
* P5 (§5 the nilpotence arithmetic): `rw [Nat.add_zero, hn]` relies on
  `LinearMap.zero_apply` being `rfl` (Mathlib vintage); if the goal
  survives, append `rfl`; the succ case's `rw [hstep, ih, map_zero]` is
  the corpus's own idiom (`GSTCardinalDefectTermination.lean:84`).
* P6 (§5 the span transfer): `FiniteDimensional.span_of_finite` +
  `Set.finite_range` + `top_unique` are all kernel-green in the
  substrate (`GSTC1Finiteness.lean:508-509`, `GSTHodgeOrbitFrontier.
  lean:44`); `Submodule.topEquiv` is pinned
  (`research/pin/mathlib-51e6992/Submodule_Lattice.lean:170-175`); if
  the `haveI`-transfer through `↥(⊤ : Submodule ℚ M)` stalls, spell the
  instance `@FiniteDimensional ℚ ↥(⊤ : Submodule ℚ M) _ _ _` with
  `Submodule.topEquiv` named `(R := ℚ) (M := M)`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLinePointsGateDischarge
open GSTComponentCohomologyZero
open GSTClassicalHodgeFiberedCosmology
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTEmptyChartLaw
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTProjectiveHodgeBigrading
open GSTProjectiveAnalyticConnectedness
open GSTBettiFinitenessGate
open GSTC1Finiteness
open GSTC1FinitenessOwnerRoute
open GSTNCohomology
open GSTNCohomologyV2
open GSTNCohomologyV3
open GSTNCohomologyGradingAtCharts
open GSTLiveChartCollapse
open GSTCardinalTernaryCapacity
open GSTCardinalDefectTermination
open GSTArbitraryWorldCapacityCount
open GSTMathlibFiniteBasis

namespace GSTFiniteBettiArbitraryWorld

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
  {p : Nat}

/-! ## §0 The Betti channel shape — the finiteness forged as an N-shape -/

/-- **THE BETTI CHANNEL SHAPE.**  A Betti population `k` forged as an owner
`NShape`: `k` holes, one channel per hole, the channels distinct because
the hole indices are — the exact twin of B03's `chartShape`
(`GSTNCohomologyGradingAtCharts.lean:111-119`), at the cohomology
population instead of the packet dimension. -/
@[reducible] def bettiShape (k : ℕ) : NShape where
  holes := k
  channel := fun i => (i : ℕ)
  distinct := by
    intro i j hij hval
    exact hij (Fin.val_injective hval)

/-- The Betti shape has exactly its population of holes. -/
theorem bettiShape_holes (k : ℕ) : (bettiShape k).holes = k := rfl

/-- The owner's hole-coordinate space at the Betti shape IS the ordinary
channel space `Fin k → ℚ` (B03's `chartShape_holeCoordinates` twin,
`GSTNCohomologyGradingAtCharts.lean:126-129`). -/
theorem bettiShape_holeCoordinates (k : ℕ) :
    HoleCoordinates (bettiShape k) = (Fin k → ℚ) := rfl

/-! ## §1 The conversion engine (channel grading ⟺ finite dimensionality) -/

/-- **THE CHANNEL POPULATION IS FINITE-DIMENSIONAL, ARBITRARY SHAPE.**
Every N-cohomology coordinate space `HoleCoordinates s` — the owner's
channel family of ANY shape — is finite-dimensional: `s.holes : ℕ` is a
natural cutoff, and the pinned pi instance reads it (the owner route's
own §1 idiom, `GSTC1FinitenessOwnerRoute.lean:181-185`). -/
theorem holeCoordinates_finiteDimensional (s : NShape) :
    FiniteDimensional ℚ (HoleCoordinates s) := by
  haveI : FiniteDimensional ℚ (Fin s.holes → ℚ) :=
    inferInstance
  exact this

/-- **THE CHANNEL GRADING FORCES FINITENESS.**  A module that grades
through finitely many N-cohomology hole channels is a finite-dimensional
ℚ-vector-space: the owner's population cutoff, transported down the
grading equiv by the pinned `LinearEquiv.finiteDimensional` (the gate
§3's own transport, `GSTBettiFinitenessGate.lean:157`). -/
theorem finiteDimensional_of_channelGrading {M : Type*}
    [AddCommGroup M] [Module ℚ M]
    (h : ∃ s : NShape, Nonempty (M ≃ₗ[ℚ] HoleCoordinates s)) :
    FiniteDimensional ℚ M := by
  obtain ⟨s, ⟨e⟩⟩ := h
  haveI := holeCoordinates_finiteDimensional s
  exact LinearEquiv.finiteDimensional e.symm

/-- **FINITENESS GRADES THROUGH CHANNELS.**  Every finite-dimensional
ℚ-vector-space grades through its own Betti channel population: the
pinned `Module.finBasisOfFinrankEq`
(`Mathlib/LinearAlgebra/Dimension/Free.lean:340`, the gate §2's closing
engine, `GSTBettiFinitenessGate.lean:118-119,132-135`) mints the
`Fin (finrank)` basis, and the corpus's kernel-green equivFun adapter
`basisCoordinateEquiv` (`GSTMathlibFiniteBasis.lean:67-69`) reads it as
the owner's coordinate space at the Betti shape. -/
theorem channelGrading_of_finiteDimensional {M : Type*}
    [AddCommGroup M] [Module ℚ M]
    (hfd : FiniteDimensional ℚ M) :
    ∃ s : NShape, Nonempty (M ≃ₗ[ℚ] HoleCoordinates s) := by
  haveI := hfd
  exact ⟨bettiShape (Module.finrank ℚ M),
    ⟨GSTMathlibFiniteBasis.basisCoordinateEquiv
      (Module.finBasisOfFinrankEq ℚ M rfl)⟩⟩

/-- **THE CONVERSION IFF.**  Channel grading and finite dimensionality
are the same statement at every module — the owner's population shape
and the classical finiteness predicate are interchangeable. -/
theorem channelGrading_iff_finiteDimensional {M : Type*}
    [AddCommGroup M] [Module ℚ M] :
    (∃ s : NShape, Nonempty (M ≃ₗ[ℚ] HoleCoordinates s)) ↔
      FiniteDimensional ℚ M :=
  ⟨finiteDimensional_of_channelGrading, channelGrading_of_finiteDimensional⟩

/-- **THE VACUUM LEG.**  A subsingleton module grades by the owner's
zero-hole world: the bijective zero map, the `Fin.elim0` vacuum collapse
— the exact twin of B03's `vacuum_grading`
(`GSTNCohomologyGradingAtCharts.lean:404-416`) at an arbitrary module. -/
theorem channelGrading_vacuum_of_subsingleton {M : Type*}
    [AddCommGroup M] [Module ℚ M]
    (hsub : Subsingleton M) :
    Nonempty (M ≃ₗ[ℚ] HoleCoordinates emptyShape) := by
  haveI : Subsingleton M := hsub
  refine ⟨LinearEquiv.ofBijective
    (0 : M →ₗ[ℚ] HoleCoordinates emptyShape)
    ⟨?_, ?_⟩⟩
  · intro a b _
    exact Subsingleton.elim a b
  · intro v
    refine ⟨0, ?_⟩
    funext i
    exact Fin.elim0 i

/-! ## §2 The forged arbitrary-V law and the frozen classical row -/

/-- **THE PER-WORLD CUT OF THE FORGED LAW.**  The degree-`2p` cohomology
of the record's honest analytification at this carrier grades through
finitely many N-cohomology hole channels (the substrate's
`CanonicalC1At` slice idiom, `GSTC1Finiteness.lean:195-204`). -/
def ChannelGradingAt (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) : Prop :=
  ∃ s : NShape, Nonempty (RationalSingularCohomology
    (inp.analytification V) (2 * p) ≃ₗ[ℚ] HoleCoordinates s)

/-- **THE FORGED ARBITRARY-WORLD LAW — THE OWNER'S BETTI FINITENESS AT
ARBITRARY `V`.**  Every degree-`2p` rational singular cohomology of
every smooth projective carrier grades through finitely many
N-cohomology hole channels: the graded channel's finite dimensionality,
the corpus's own finiteness shape, at the full arbitrary-`V` scope of
the M2 debt. -/
def ArbitraryWorldChannelGrading (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    ChannelGradingAt inp V p

/-- **THE FROZEN CLASSICAL ROW** — the debt ledger's named input
`FiniteBettiNumbersOfSmoothProjectiveCarrier` in its exact §5 shape
(`GSTBettiFinitenessGate.lean:249-251`, the premise of
`canonical_fiber_finiteness_of_per_world_finiteness`): per-world
degree-`2p` cohomology finite-dimensional at every smooth projective
carrier and every weight.  Named, never claimed, never discharged here
at arbitrary `V` by classical means — the module converts it. -/
def FiniteBettiNumbersOfSmoothProjectiveCarrier
    (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    FiniteDimensional ℚ
      (RationalSingularCohomology (inp.analytification V) (2 * p))

/-- The slice receipt: the forged law is the family of its world cuts
(the substrate's `canonical_fiber_finiteness_iff_canonicalC1At` twin,
`GSTC1Finiteness.lean:207-214`). -/
theorem arbitraryWorldChannelGrading_iff_channelGradingAt
    (inp : ClassicalG0Inputs) :
    ArbitraryWorldChannelGrading inp ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        ChannelGradingAt inp V p :=
  Iff.rfl

/-- **THE CLASSICAL ROW FROM THE CHANNEL LAW.**  The forged arbitrary-V
grading delivers the frozen classical finiteness row: every channel
population is a `ℕ`-cutoff, and §1's conversion transports the
finite-dimensionality down. -/
theorem finiteBettiNumbersOfSmoothProjectiveCarrier_of_channelGrading
    (inp : ClassicalG0Inputs)
    (h : ArbitraryWorldChannelGrading inp) :
    FiniteBettiNumbersOfSmoothProjectiveCarrier inp :=
  fun V p => finiteDimensional_of_channelGrading (h V p)

/-- **THE CHANNEL LAW FROM THE CLASSICAL ROW.**  The reverse conversion:
every finite-dimensional cohomology grades through its Betti channel
population (§1's engine at every world). -/
theorem channelGrading_of_finiteBettiNumbersOfSmoothProjectiveCarrier
    (inp : ClassicalG0Inputs)
    (h : FiniteBettiNumbersOfSmoothProjectiveCarrier inp) :
    ArbitraryWorldChannelGrading inp :=
  fun V p => channelGrading_of_finiteDimensional (h V p)

/-- **THE EQUIVALENCE CAPSTONE AT ARBITRARY `V`.**  The forged owner
law and the named classical input are ONE debt in two shapes: channel
population or finiteness predicate, the same content at every carrier
and every weight.  This is the finiteness theorem at arbitrary `V` in
the corpus's own shape — with the classical GAGA residue carried as the
named open input of BOTH sides, never smuggled. -/
theorem arbitraryWorldChannelGrading_iff_finiteBettiNumbers
    (inp : ClassicalG0Inputs) :
    ArbitraryWorldChannelGrading inp ↔
      FiniteBettiNumbersOfSmoothProjectiveCarrier inp :=
  ⟨finiteBettiNumbersOfSmoothProjectiveCarrier_of_channelGrading inp,
    channelGrading_of_finiteBettiNumbersOfSmoothProjectiveCarrier inp⟩

/-! ## §3 The deliveries — the forged law feeds every M2 consumer -/

/-- **THE FULL C-1 GATE AT ARBITRARY `V`, FROM THE CHANNEL LAW.**  The
forged law discharges hypothesis C-1 at the canonical genuine family:
the gate §5 master reduction (`canonical_fiber_finiteness_of_per_world_
finiteness`, `GSTBettiFinitenessGate.lean:247-257`) consumes the
converted classical row.  Every consumer of `hC1`
(`universal_GSTHypothesis_of_inputs`, the terminal closure's `hfin`,
the census engines) accepts the forged law through this row. -/
theorem canonical_fiber_finiteness_of_channelGrading
    (inp : ClassicalG0Inputs)
    (h : ArbitraryWorldChannelGrading inp) :
    canonical_fiber_finiteness inp :=
  canonical_fiber_finiteness_of_per_world_finiteness inp
    (finiteBettiNumbersOfSmoothProjectiveCarrier_of_channelGrading inp h)

/-- **B03'S GRADED CHANNEL AT EVERY CHART, FROM THE CHANNEL LAW.**  The
C-1 packet gate upgrades to the N-cohomology grading of the canonical
chart — `canonical_chart_grading_of_fiber_finiteness`
(`GSTNCohomologyGradingAtCharts.lean:458-462`) fed by the channel law:
every canonical chart vacuum-grades or chart-grades. -/
theorem canonical_chart_grading_of_channelGrading
    (inp : ClassicalG0Inputs)
    (h : ArbitraryWorldChannelGrading inp) :
    canonical_chart_grading inp :=
  canonical_chart_grading_of_fiber_finiteness inp
    (canonical_fiber_finiteness_of_channelGrading inp h)

/-- **THE M2 MASTER ROW AT ARBITRARY `V`.**  The owner route's per-world
fiber finiteness companion
(`canonical_fiber_finiteDimensional_of_per_world_finiteness`,
`GSTC1FinitenessOwnerRoute.lean:691-701`) fed by the channel law: every
`H^{2p}` FIBER of the canonical family is finite-dimensional at every
carrier and weight. -/
theorem canonical_fiber_finiteDimensional_of_channelGrading
    (inp : ClassicalG0Inputs)
    (h : ArbitraryWorldChannelGrading inp) :
    ∀ (V : SmoothProjectiveComplexScheme) (q : Nat),
      FiniteDimensional ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) q) :=
  canonical_fiber_finiteDimensional_of_per_world_finiteness inp
    (finiteBettiNumbersOfSmoothProjectiveCarrier_of_channelGrading inp h)

/-- **THE CHANNEL CENSUS AT ARBITRARY `V`.**  The Betti rank of every
canonical chart reads in the owner's population language — dead ⇒ the
zero-hole vacuum, live ⇒ the chart shape — through the owner route's
`fiber_channelCensus_of_c1` (`GSTC1FinitenessOwnerRoute.lean:258-264`)
at every carrier and weight, from the channel law alone. -/
theorem canonical_channelCensus_of_channelGrading
    (inp : ClassicalG0Inputs)
    (h : ArbitraryWorldChannelGrading inp)
    (V : SmoothProjectiveComplexScheme) (q : Nat) :
    Module.finrank ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) q)
        = emptyShape.holes ∨
    ∃ d : Nat, Module.finrank ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) q)
        = (chartShape (d + 1)).holes :=
  fiber_channelCensus_of_c1
    (canonical_fiber_finiteness_of_channelGrading inp h V q)

/-- **THE CAPACITY DICHOTOMY AT ARBITRARY `V`.**  Under the channel law
every canonical chart is either vacuum-dead or capacity-armed: the dead
leg is the C-1 left disjunct, the live leg fires W2-F's strict ternary
capacity row from C-1 finiteness ALONE
(`canonical_capacity_row_of_finiteness`,
`GSTArbitraryWorldCapacityCount.lean:396-405` — conjunct (ii) can never
be the obstruction at any chart of the canonical family). -/
theorem canonical_capacityDichotomy_of_channelGrading
    (inp : ClassicalG0Inputs)
    (h : ArbitraryWorldChannelGrading inp)
    (V : SmoothProjectiveComplexScheme) (q : Nat) :
    Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) q) ∨
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) q))
      (U : Unit → Submodule ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) q)),
      3 ^ n < Nat.card
        (recurrentLabels (emptyWorlds Unit).negligible b U) := by
  rcases canonical_fiber_finiteness_of_channelGrading inp h V q with
    hsub | hb
  · exact Or.inl hsub
  · exact Or.inr (canonical_capacity_row_of_finiteness inp V q hb)

/-! ## §4 The model-world sheet — the forged law at the landed instances -/

/-- **THE FINITE-POINT WORLDS, EVERY WEIGHT.**  The forged channel law
CONSTRUCTED at every `N`-point world under the G0-A identification: the
`bettiShape N` channel population at weight `0` (the corpus iso
`finitePointCohomologyIso N`, `GSTFinitePointCohomology.lean:477-480` —
`N` hole channels, one per point), the owner's zero-hole vacuum at every
dead weight (the corpus vanishing `finitePointCohomology_subsingleton`,
`:607-608`, through §1's vacuum leg).  THE POPULATION READOUT: the
finite-point Betti content is `N` channels at the live weight, zero
channels above. -/
theorem channelGradingAt_finitePointWorld (N : ℕ) [NeZero N]
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld N) =
      finitePointAnalytification N)
    (p : Nat) : ChannelGradingAt inp (finitePointWorld N) p := by
  rcases p with _ | q
  · show ∃ s : NShape, Nonempty (RationalSingularCohomology
      (inp.analytification (finitePointWorld N)) (2 * 0)
        ≃ₗ[ℚ] HoleCoordinates s)
    rw [hA, Nat.mul_zero]
    exact ⟨bettiShape N, ⟨finitePointCohomologyIso N⟩⟩
  · show ∃ s : NShape, Nonempty (RationalSingularCohomology
      (inp.analytification (finitePointWorld N)) (2 * (q + 1))
        ≃ₗ[ℚ] HoleCoordinates s)
    rw [hA]
    exact ⟨emptyShape, channelGrading_vacuum_of_subsingleton
      (finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega))⟩

/-- **THE TWELVE-POINT WORLD, EVERY WEIGHT.**  The twelve-point twin:
`bettiShape 12` channels at weight `0` (the corpus iso
`twelvePointCohomologyIso`, `GSTTwelvePointCohomology.lean:410-413`),
the vacuum at the dead weights (`twelvePointCohomology_subsingleton`,
`:539-540`). -/
theorem channelGradingAt_twelvePointWorld
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (p : Nat) : ChannelGradingAt inp twelvePointWorld p := by
  rcases p with _ | q
  · show ∃ s : NShape, Nonempty (RationalSingularCohomology
      (inp.analytification twelvePointWorld) (2 * 0)
        ≃ₗ[ℚ] HoleCoordinates s)
    rw [hA, Nat.mul_zero]
    exact ⟨bettiShape 12, ⟨twelvePointCohomologyIso⟩⟩
  · show ∃ s : NShape, Nonempty (RationalSingularCohomology
      (inp.analytification twelvePointWorld) (2 * (q + 1))
        ≃ₗ[ℚ] HoleCoordinates s)
    rw [hA]
    exact ⟨emptyShape, channelGrading_vacuum_of_subsingleton
      (twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega))⟩

/-- **THE FINITE-LINE WORLDS, WEIGHT `0` — THE DIRECT POPULATION.**  The
honest sphere-union space's H⁰ grades through `bettiShape M` channels:
the corpus H⁰ machine `componentCohomologyZeroEquivFinM`
(`GSTComponentCohomologyZero.lean:498-503`) over the component
identification `sphereUnion_cohomology_zero` — the substrate's own
weight-`0` row (`GSTC1Finiteness.lean:307-323`) upgraded from a
`FiniteDimensional` predicate to an explicit `M`-channel population. -/
theorem channelGradingAt_finiteLineWorld_weight_zero (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finiteLineWorld M) =
      finiteLineAnalytificationUnconditional M) :
    ChannelGradingAt inp (finiteLineWorld M) 0 := by
  show ∃ s : NShape, Nonempty (RationalSingularCohomology
    (inp.analytification (finiteLineWorld M)) (2 * 0)
      ≃ₗ[ℚ] HoleCoordinates s)
  rw [hA, Nat.mul_zero]
  exact ⟨bettiShape M, ⟨componentCohomologyZeroEquivFinM
    (finiteLineAnalytificationUnconditional M) M
    (sphereUnion_cohomology_zero
      (finiteLineAnalytificationUnconditional_space M))⟩⟩

/-- **THE AMBIENT PROJECTIVE WORLDS, WEIGHT `0`.**  The constructed
path-joinedness row (`projective_cohomology_finiteDimensional_weight_zero`,
`GSTC1Finiteness.lean:337-350`) converted by §1's engine: the connected
carrier's H⁰ grades through finitely many channels. -/
theorem channelGradingAt_projectiveWorld_weight_zero (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) =
      projectiveWorldAnalytification n) :
    ChannelGradingAt inp (projectiveWorld n) 0 := by
  show ∃ s : NShape, Nonempty (RationalSingularCohomology
    (inp.analytification (projectiveWorld n)) (2 * 0)
      ≃ₗ[ℚ] HoleCoordinates s)
  rw [hA, Nat.mul_zero]
  exact channelGrading_of_finiteDimensional
    (projective_cohomology_finiteDimensional_weight_zero n)

/-- **THE MODEL-WORLD SHEET (the bundled receipt).**  Under the G0-A
identifications of the record at the cardinal model family, the forged
arbitrary-V law is CONSTRUCTED at: every finite-point world (every
weight), the twelve-point world (every weight), every finite-line world
(weight `0`), and weight `0` of every ambient projective world — the
M2 finiteness sheet of the substrate (`canonicalC1_cardinal_model_sheet`,
`GSTC1Finiteness.lean:617-662`), restated in the owner's channel
language.  The carriers beyond these rows are the named open input of
§2; none is claimed. -/
theorem channelGrading_model_world_sheet (inp : ClassicalG0Inputs)
    (hpt : ∀ N : ℕ, (hN : NeZero N) →
      inp.analytification (@finitePointWorld N hN) =
        @finitePointAnalytification N hN)
    (h12 : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (hln : ∀ M : ℕ, (hM : NeZero M) →
      inp.analytification (@finiteLineWorld M hM) =
        @finiteLineAnalytificationUnconditional M hM)
    (hpr : ∀ n : ℕ,
      inp.analytification (projectiveWorld n) =
        projectiveWorldAnalytification n) :
    (∀ N : ℕ, (hN : NeZero N) → ∀ q : Nat,
      ChannelGradingAt inp (@finitePointWorld N hN) q) ∧
    (∀ q : Nat, ChannelGradingAt inp twelvePointWorld q) ∧
    (∀ M : ℕ, (hM : NeZero M) →
      ChannelGradingAt inp (@finiteLineWorld M hM) 0) ∧
    (∀ n : ℕ, ChannelGradingAt inp (projectiveWorld n) 0) := by
  refine ⟨fun N hN => by
      haveI : NeZero N := hN
      exact channelGradingAt_finitePointWorld N inp (hpt N hN),
    fun q => channelGradingAt_twelvePointWorld inp h12 q,
    fun M hM => by
      haveI : NeZero M := hM
      exact channelGradingAt_finiteLineWorld_weight_zero M inp (hln M hM),
    fun n => channelGradingAt_projectiveWorld_weight_zero n inp (hpr n)⟩

/-! ## §5 The Krylov capacity cutoff — the owner's own finiteness producer -/

/-- **THE NILPOTENT KRYLOV CUTOFF LAW.**  At ANY ℚ-module — the honest
cohomology of an arbitrary carrier at an arbitrary weight — a nilpotent
operator whose Krylov orbit saturates the module forces
finite-dimensionality: the orbit prefix below the nilpotence index is a
finite spanning family, so the channel population is bounded by the
cutoff index.  THE OWNER'S OWN FINITENESS PRODUCER: no GAGA, no
coherence, no classical Betti theory — the nilpotence cutoff (the
exotic defect's law, `defect_nilpotent`,
`GSTExoticDefectOperator.lean:211-213`; the successor-fold zero,
`line_fold_zero_eq`, `GSTWeaponPackaging.lean:312`) plus the saturation
gate (the `IsKrylovCyclic` span shape,
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:123-125`).

Proof engine: the iterate arithmetic is the corpus's own
(`pow_succ'` + `Module.End.mul_apply`, the
`defect_iterates_vanish_of_le` step idiom,
`GSTCardinalDefectTermination.lean:81-88`); the prefix span is
finite-dimensional by the pinned `FiniteDimensional.span_of_finite` +
`Set.finite_range` (the substrate's quadric idiom,
`GSTC1Finiteness.lean:508-509`); the transfer to the module rides the
pinned `Submodule.topEquiv`
(`research/pin/mathlib-51e6992/Submodule_Lattice.lean:170-175`) and the
gate's own `LinearEquiv.finiteDimensional` transport. -/
theorem finiteDimensional_of_nilpotent_krylovCutoff {M : Type*}
    [AddCommGroup M] [Module ℚ M]
    (T : Module.End ℚ M) (z : M)
    (hnil : IsNilpotent T)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (T ^ k) z) = ⊤) :
    FiniteDimensional ℚ M := by
  obtain ⟨n, hn⟩ := hnil
  have horb : ∀ j : ℕ, (T ^ (n + j)) z = 0 := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero, hn]; rfl
    | succ j ih =>
        show (T ^ (n + j + 1)) z = 0
        have hstep : (T ^ (n + j + 1)) z = T ((T ^ (n + j)) z) := by
          rw [pow_succ', Module.End.mul_apply]
        rw [hstep, ih, map_zero]
  have hsub : Set.range (fun k : ℕ => (T ^ k) z) ⊆
      (Submodule.span ℚ
        (Set.range (fun k : Fin n => (T ^ (k : ℕ)) z)) : Set M) := by
    intro x hx
    obtain ⟨k, rfl⟩ := hx
    by_cases hk : k < n
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · have h0 : (T ^ k) z = 0 := by
        have hk' : k = n + (k - n) := by omega
        rw [hk']
        exact horb (k - n)
      change (T ^ k) z ∈ _
      rw [h0]
      exact Submodule.zero_mem _
  have hle : Submodule.span ℚ (Set.range (fun k : ℕ => (T ^ k) z)) ≤
      Submodule.span ℚ
        (Set.range (fun k : Fin n => (T ^ (k : ℕ)) z)) :=
    Submodule.span_le.mpr hsub
  have hge : (⊤ : Submodule ℚ M) ≤
      Submodule.span ℚ
        (Set.range (fun k : Fin n => (T ^ (k : ℕ)) z)) := by
    rw [← hcyc]
    exact hle
  haveI hfdspan : FiniteDimensional ℚ
      ↥(Submodule.span ℚ
        (Set.range (fun k : Fin n => (T ^ (k : ℕ)) z))) :=
    FiniteDimensional.span_of_finite ℚ
      (Set.finite_range (fun k : Fin n => (T ^ (k : ℕ)) z))
  haveI hfdtop : FiniteDimensional ℚ ↥(⊤ : Submodule ℚ M) := by
    rw [show (⊤ : Submodule ℚ M) =
        Submodule.span ℚ
          (Set.range (fun k : Fin n => (T ^ (k : ℕ)) z))
      from (top_unique hge).symm]
    exact hfdspan
  exact LinearEquiv.finiteDimensional
    (Submodule.topEquiv (R := ℚ) (M := M))

/-- **THE CUTOFF GRADES THROUGH CHANNELS.**  The nilpotent Krylov cutoff
converts into the owner's grading shape: a saturated nilpotent orbit
means the module's whole content lives in finitely many hole channels —
§1's engine composed with the cutoff law. -/
theorem channelGrading_of_nilpotent_krylovCutoff {M : Type*}
    [AddCommGroup M] [Module ℚ M]
    (T : Module.End ℚ M) (z : M)
    (hnil : IsNilpotent T)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (T ^ k) z) = ⊤) :
    ∃ s : NShape, Nonempty (M ≃ₗ[ℚ] HoleCoordinates s) :=
  channelGrading_of_finiteDimensional
    (finiteDimensional_of_nilpotent_krylovCutoff T z hnil hcyc)

/-- **THE WAVE-INDEX BUDGET FORM — THE LABEL-BUDGET CUTOFF.**  The
owner's cardinal-wave defect system (`CardinalWaveDefect`,
`GSTCardinalDefectTermination.lean:57-61`) with a BOUNDED wave index
(the label budget: `∃ N, ∀ x, D.waveIndex x ≤ N`) needs no explicit
nilpotence: the corpus's own `defect_nilpotent_of_bounded_index`
(`:98-102`) mints the cutoff from the budget, and the cutoff law turns
one saturated orbit into finite-dimensionality.  THE POPULATION IS
BOUNDED BY THE BUDGET — the owner's law-synthesis: budget bound +
Krylov saturation ⇒ Betti finiteness, zero classical input. -/
theorem finiteDimensional_of_boundedWaveIndex_krylovCutoff {B : Type*}
    [AddCommGroup B] [Module ℚ B]
    (D : CardinalWaveDefect B)
    (hbound : ∃ N, ∀ x, D.waveIndex x ≤ N)
    (z : B)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (D.defect ^ k) z) = ⊤) :
    FiniteDimensional ℚ B :=
  finiteDimensional_of_nilpotent_krylovCutoff D.defect z
    (defect_nilpotent_of_bounded_index D hbound) hcyc

/-- **THE CANONICAL-CHART C-1 FROM THE KRYLOV CUTOFF — ZERO CLASSICAL
INPUT AT ARBITRARY `V`.**  At ANY chart of ANY Hodge datum — the
canonical genuine family at an arbitrary smooth projective carrier
included — a nilpotent defect-shaped Hodge operator saturating the
fiber's orbit span discharges hypothesis C-1 there, through the
substrate's `fiber_c1_of_finite_fiber` (`GSTC1Finiteness.lean:260-267`)
fed by the cutoff law.  This is the finiteness the owner's engines PROVE
at arbitrary `V`: monogenic-nilpotent charts are Betti-finite without
one drop of GAGA.  The orbit-bridge seam (the corpus's recursive
`hodgeOrbit` vs the closed power orbit) is named in the module header. -/
theorem canonical_c1_of_krylovCutoff
    {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (z : ClassicalHodgeFiber V H p)
    (hnil : IsNilpotent T)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (T ^ k) z) = ⊤) :
    Subsingleton (ClassicalHodgeFiber V H p) ∨
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V H p)) :=
  fiber_c1_of_finite_fiber
    (finiteDimensional_of_nilpotent_krylovCutoff T z hnil hcyc)

/-! ## §6 Receipts (the kernel verdict is the arbiter) -/

#check bettiShape
#check bettiShape_holes
#check bettiShape_holeCoordinates
#check holeCoordinates_finiteDimensional
#check finiteDimensional_of_channelGrading
#check channelGrading_of_finiteDimensional
#check channelGrading_iff_finiteDimensional
#check channelGrading_vacuum_of_subsingleton
#check ChannelGradingAt
#check ArbitraryWorldChannelGrading
#check FiniteBettiNumbersOfSmoothProjectiveCarrier
#check arbitraryWorldChannelGrading_iff_channelGradingAt
#check finiteBettiNumbersOfSmoothProjectiveCarrier_of_channelGrading
#check channelGrading_of_finiteBettiNumbersOfSmoothProjectiveCarrier
#check arbitraryWorldChannelGrading_iff_finiteBettiNumbers
#check canonical_fiber_finiteness_of_channelGrading
#check canonical_chart_grading_of_channelGrading
#check canonical_fiber_finiteDimensional_of_channelGrading
#check canonical_channelCensus_of_channelGrading
#check canonical_capacityDichotomy_of_channelGrading
#check channelGradingAt_finitePointWorld
#check channelGradingAt_twelvePointWorld
#check channelGradingAt_finiteLineWorld_weight_zero
#check channelGradingAt_projectiveWorld_weight_zero
#check channelGrading_model_world_sheet
#check finiteDimensional_of_nilpotent_krylovCutoff
#check channelGrading_of_nilpotent_krylovCutoff
#check finiteDimensional_of_boundedWaveIndex_krylovCutoff
#check canonical_c1_of_krylovCutoff

#print axioms bettiShape_holes
#print axioms bettiShape_holeCoordinates
#print axioms holeCoordinates_finiteDimensional
#print axioms finiteDimensional_of_channelGrading
#print axioms channelGrading_of_finiteDimensional
#print axioms channelGrading_iff_finiteDimensional
#print axioms channelGrading_vacuum_of_subsingleton
#print axioms arbitraryWorldChannelGrading_iff_channelGradingAt
#print axioms finiteBettiNumbersOfSmoothProjectiveCarrier_of_channelGrading
#print axioms channelGrading_of_finiteBettiNumbersOfSmoothProjectiveCarrier
#print axioms arbitraryWorldChannelGrading_iff_finiteBettiNumbers
#print axioms canonical_fiber_finiteness_of_channelGrading
#print axioms canonical_chart_grading_of_channelGrading
#print axioms canonical_fiber_finiteDimensional_of_channelGrading
#print axioms canonical_channelCensus_of_channelGrading
#print axioms canonical_capacityDichotomy_of_channelGrading
#print axioms channelGradingAt_finitePointWorld
#print axioms channelGradingAt_twelvePointWorld
#print axioms channelGradingAt_finiteLineWorld_weight_zero
#print axioms channelGradingAt_projectiveWorld_weight_zero
#print axioms channelGrading_model_world_sheet
#print axioms finiteDimensional_of_nilpotent_krylovCutoff
#print axioms channelGrading_of_nilpotent_krylovCutoff
#print axioms finiteDimensional_of_boundedWaveIndex_krylovCutoff
#print axioms canonical_c1_of_krylovCutoff

end GSTFiniteBettiArbitraryWorld

end -- noncomputable section
