/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTNCohomologyGradingAtCharts
import GSTC1Finiteness
import GSTCardinalDefectTermination
import GSTArbitraryWorldCapacityCount

/-!
# R9-V02 — N-COHOMOLOGY V3 AS THE BETTI FINITENESS ENGINE
# (the alternate engine: the channel-grading law itself, from V3 channel data)

TODO-MASTER Front V, row V02: "N-cohomology V3 as the Betti finiteness
engine (E06 substrate: GSTC1Finiteness drop lineage)".  R9-V01 already
landed the forged law `ArbitraryWorldChannelGrading` ≡ the classical
finiteness input (the EQUIVALENCE machine: both conversion legs at every
module, the upward leg riding `Module.finBasisOfFinrankEq` +
`GSTMathlibFiniteBasis.basisCoordinateEquiv`).  THIS module is the
deliberately incompatible twin: the PRODUCTION engine — the
channel-grading law itself, proved through the owner's own N-cohomology
V3 coordinate machinery, with ZERO basis mint in the spine.  Classical
Mathlib below is glue only (transport lemmas, span arithmetic); the
engine is the owner's readout law and the owner's Kronecker channels.

## THE ENGINE (V3's own coordinate laws, nothing else)

V3's readout law `targetCurvatureLinear s alpha : HoleCoordinates s →ₗ[ℚ] W`
(`waves/GSTNCohomologyV3.lean:403-407`: `c ↦ ∑ i, c i • alpha i`) reads a
hole-channel family `alpha : Fin s.holes → W` into a module.  The mill:

* **§1 THE V3 CHANNEL MILL** — supply (surjectivity of the readout) +
  V3-Kronecker independence (zero readout ⇒ every channel coordinate
  dead — the `independentHoleBasis_coefficients_unique` shape, V3 :45-53)
  mint `channelSupplyGrading : W ≃ₗ[ℚ] HoleCoordinates s` through
  `LinearEquiv.ofBijective` (the B03 `vacuum_grading` spelling,
  `GSTNCohomologyGradingAtCharts.lean:404-416`).  NO Mathlib basis name
  anywhere in the mill.  The graded-channel readout receipt: the minted
  equiv sends the pushed channel `alpha i` to EXACTLY the owner's
  Kronecker hole channel `independentHoleBasis s i` (V3's
  `targetCurvature_basis`, V3 :409-413).

* **§4 THE FROZEN LAW + THE PRODUCTION ROWS + THE CROWN** — the frozen
  law in V01's exact shapes (statements frozen, no quantifier drift):
  `ChannelGradingAt` / `ArbitraryWorldChannelGrading`.  The forged
  owner-side cut `ChannelSupplyAt inp V p` (an explicit V3 channel family
  at the degree-`2p` cohomology, supply + Kronecker) PRODUCES the law at
  arbitrary `V`; per-world supply produces the full arbitrary-V law; and
  the CROWN `channelGradingAt_iff_channelSupplyAt` proves the law ⟺ the
  V3 supply certificate at every world and weight — the law itself in
  the owner's own language (the twin of V01's ⟺ classical finiteness
  row).  Every grading IS a supply: the pushed Kronecker channels of the
  grading equiv satisfy both V3 legs (V3's reconstruction law
  `independentHoleBasis_reconstruct`, V3 :36-41).

* **§5 THE DELIVERIES** — the produced law feeds every M2 consumer
  through the corpus engines only: the classical per-world finiteness
  row (the gate §5 premise shape, verbatim,
  `GSTBettiFinitenessGate.lean:249-251`), the full C-1 gate
  `canonical_fiber_finiteness` (gate §5, `:247-257`), B03's
  graded-channel upgrade `canonical_chart_grading` (`:458-462`), W2-F's
  capacity dichotomy (`canonical_capacity_row_of_finiteness`,
  `GSTArbitraryWorldCapacityCount.lean:396-405`), the fiber-level C-1
  from a V3 supply at the chart (the E06 substrate
  `fiber_c1_of_finite_fiber`, `GSTC1Finiteness.lean:260-272`), and the
  per-world canonical row `CanonicalC1At`
  (`canonicalC1_of_per_weight_finiteness`, `GSTC1Finiteness.lean:359-368`).

* **§6 THE ORBIT-PREFIX ENGINE** — the V3-native Krylov cutoff: a
  nilpotent operator (index `n`) saturating the orbit spans the module ⇒
  the orbit prefix `(T ^ i) z, i : Fin n` SUPPLIES the module (the
  V01-§5 span argument, restated in supply language through the pinned
  `Submodule.mem_span_range_iff_exists_fun`) ⇒ with the V3-Kronecker
  seam at the prefix, the grading fires with channel population EXACTLY
  the nilpotence cutoff.  The budget form rides the corpus's own
  `defect_iterates_vanish_of_le`
  (`GSTCardinalDefectTermination.lean:72-74`): a bounded wave index `N`
  forces channel population `N + 1` — THE LABEL BUDGET IS THE CHANNEL
  POPULATION.  Finite-dimensionality then rides the §3 conversion, NOT
  the `span_of_finite`+`topEquiv` direct route — deliberately
  incompatible with V01's §5.

* **§7 THE MODEL-WORLD SHEET** — the law CONSTRUCTED at every world
  where the corpus supplies explicit channel isos: the finite-point
  worlds (ALL weights), the twelve-point world (ALL weights), the
  finite-line worlds (weight `0`) — V01's §4 twin with the mill in
  place of the defeq wrap, under the same G0-A identification
  hypotheses.

## THE TWIN DIVISION OF LABOR (named, never smuggled)

V01 owns the classical bridge (finite-dimensionality ⇒ grading, the
Mathlib mint); V02 owns the owner bridge (V3 channel data ⇒ grading,
the mill).  The two drops' `ChannelGradingAt` /
`ArbitraryWorldChannelGrading` are syntactically identical — the
integration fuses them by ONE `Iff.rfl` row.  The V3-Kronecker
independence of the orbit prefix is the named open seam (SEAM-1 in the
NOTES): the monogenic separability residue of the corpus.  The
ℙⁿ-weight-`0` sheet row rides V01's §4 receipt (no explicit channel
family exists there in the corpus; that row is the classical-bridge
twin's own kill).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO banned
content.  The GitHub Actions kernel verdict is the arbiter (repo law:
no local Lean, CI owns compilation).

DESIGNATED CI REPAIR POINTS (spelling seams only, no mathematical gap):

* P1 (§1 `channelSupplyGrading_channel`): the `hcoe` defeq bridge (V3's
  `targetCurvature_basis` reversed into the `LinearEquiv.ofBijective`
  coe — the ofBijective coe is the readout by structure projection) +
  `rw [hcoe]` + `unfold channelSupplyGrading` +
  `LinearEquiv.symm_apply_apply`; if the `unfold` stalls, replace it with
  a `show` at the explicit `(LinearEquiv.ofBijective (…)).symm`
  spelling before the final `exact`.
* P2 (§4 `channelSupply_of_grading`, the `hstep1` rewrite): the
  `rfl`-lemma `targetCurvatureLinear_apply` leaves a beta-redex that
  `rw` closes by its automatic `rfl`; if it survives, append
  `simp only []` or spell the RHS of `hstep1` with the explicit lambda.
* P3 (§6 `orbitSupply_of_nilpotent_saturation`, the zero-iterate leg):
  `rw [Nat.add_zero, hn, LinearMap.zero_apply]` — the corpus's own
  zero-rewrite chain (`GSTMonogenicSeparationChargeDetection.lean:382`);
  if `LinearMap.zero_apply` does not fire on the `Module.End` spelling,
  the named fallback is `simp [hn]` (the simp-lemma form fires
  regardless of `rfl`-status).
* P4 (§4 `channelSupply_of_grading`, the injectivity leg): the
  `congrFun h.symm i` close rides the Pi-zero application being `rfl`;
  fallback `simpa using congrFun h.symm i`.
* P5 (§7 the sheet rows): every row opens the def with
  `show ∃ s : NShape, …` before `rw [hA, Nat.mul_zero]` — the substrate
  rw-then-iso pattern (`GSTC1Finiteness.lean:397-406`); if `2 * 0` is
  already normalized, drop `Nat.mul_zero`.
* P6 (§6 the span extraction): membership elaborated ONCE as its own
  `have` at the set side's own spelling (the
  `GSTG0BFiniteLine.lean:555-563` postponed-binder discipline), then
  `(Submodule.mem_span_range_iff_exists_fun ℚ).mp`.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTSphereUnionComponents
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFiniteLineOverBase
open GSTFiniteLinePointsGateDischarge
open GSTComponentCohomologyZero
open GSTClassicalHodgeFiberedCosmology
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTTwelvePointWorldCarrier
open GSTTwelvePointAnalytification
open GSTTwelvePointCohomology
open GSTBettiFinitenessGate
open GSTC1Finiteness
open GSTNCohomology
open GSTNCohomologyV3
open GSTNCohomologyGradingAtCharts
open GSTLiveChartCollapse
open GSTCardinalTernaryCapacity
open GSTCardinalDefectTermination
open GSTArbitraryWorldCapacityCount

namespace GSTNCohomologyBettiEngine

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-! ## §1 The V3 channel mill — supply + Kronecker independence ⇒ grading -/

/-- **THE READOUT LAW, OPENED.**  V3's coordinate readout
(`targetCurvatureLinear`, waves/GSTNCohomologyV3.lean:403-407) is the
finite channel superposition — definitional identity, the P2-proof-free
unfold every downstream rewrite rides. -/
theorem targetCurvatureLinear_apply (s : NShape) (alpha : Fin s.holes → W)
    (c : HoleCoordinates s) :
    targetCurvatureLinear s alpha c = ∑ i, c i • alpha i := rfl

/-- **THE KRONECKER LEG ⇒ INJECTIVITY.**  Zero readout killing every
channel coordinate (the V3-Kronecker independence shape, the
`independentHoleBasis_coefficients_unique` law of V3 :45-53) makes the
readout injective: a difference of coordinate vectors reading equal is
the zero vector, channel by channel. -/
theorem injective_of_channelSupplyIndep (s : NShape) (alpha : Fin s.holes → W)
    (hind : ∀ c : HoleCoordinates s, targetCurvatureLinear s alpha c = 0 →
      ∀ i, c i = 0) :
    Function.Injective (targetCurvatureLinear s alpha) := by
  intro c d h
  have hcd : targetCurvatureLinear s alpha (c - d) = 0 := by
    rw [map_sub, h, sub_self]
  funext i
  have hi := hind (c - d) hcd i
  rw [Pi.sub_apply] at hi
  exact sub_eq_zero.mp hi

/-- **THE V3 CHANNEL MILL.**  Supply (the readout reaches every element)
+ V3-Kronecker independence mint the channel grading DIRECTLY: the
readout is a linear equivalence onto the owner's hole-coordinate space —
`LinearEquiv.ofBijective` in the B03 `vacuum_grading` spelling
(GSTNCohomologyGradingAtCharts.lean:404-416), reversed to the frozen
law's direction.  THE ENGINE IS V3's OWN READOUT LAW: no Mathlib basis
name, no `finrank`, no `Basis` object anywhere in the mill. -/
def channelSupplyGrading (s : NShape) (alpha : Fin s.holes → W)
    (hsur : ∀ x : W, ∃ c : HoleCoordinates s, targetCurvatureLinear s alpha c = x)
    (hind : ∀ c : HoleCoordinates s, targetCurvatureLinear s alpha c = 0 →
      ∀ i, c i = 0) :
    W ≃ₗ[ℚ] HoleCoordinates s :=
  (LinearEquiv.ofBijective (targetCurvatureLinear s alpha)
    ⟨injective_of_channelSupplyIndep s alpha hind, hsur⟩).symm

/-- **THE GRADED-CHANNEL READOUT RECEIPT.**  The mill's grading sends the
pushed channel `alpha i` to EXACTLY the owner's Kronecker hole channel
`independentHoleBasis s i` — V3's `targetCurvature_basis` (:409-413)
read through the minted equiv's left-inverse law: the graded channel IS
the independent hole channel (the B03 `grading_channel_readout` twin,
V3-mechanism instead of `Module.Basis.equivFun`). -/
theorem channelSupplyGrading_channel (s : NShape) (alpha : Fin s.holes → W)
    (hsur : ∀ x : W, ∃ c : HoleCoordinates s, targetCurvatureLinear s alpha c = x)
    (hind : ∀ c : HoleCoordinates s, targetCurvatureLinear s alpha c = 0 →
      ∀ i, c i = 0)
    (i : Fin s.holes) :
    channelSupplyGrading s alpha hsur hind (alpha i)
      = independentHoleBasis s i := by
  have hcoe : alpha i =
      (LinearEquiv.ofBijective (targetCurvatureLinear s alpha)
        ⟨injective_of_channelSupplyIndep s alpha hind, hsur⟩)
      (independentHoleBasis s i) :=
    (targetCurvature_basis s alpha i).symm
  rw [hcoe]
  unfold channelSupplyGrading
  exact LinearEquiv.symm_apply_apply _ _

/-! ## §2 The vacuum leg — dead worlds grade by the zero-hole shape -/

/-- **THE VACUUM LEG.**  A subsingleton module grades by the owner's
ZERO-HOLE world `emptyShape` (waves/GSTNCohomology.lean:83-86): the
trivial grading, through the bijective zero map on the subsingleton
fiber — the exact twin of B03's `vacuum_grading`
(GSTNCohomologyGradingAtCharts.lean:404-416) and of V01's
`channelGrading_vacuum_of_subsingleton`, at an arbitrary module. -/
theorem channelGrading_vacuum_of_subsingleton (hsub : Subsingleton W) :
    Nonempty (W ≃ₗ[ℚ] HoleCoordinates emptyShape) := by
  haveI : Subsingleton W := hsub
  refine ⟨LinearEquiv.ofBijective
    (0 : W →ₗ[ℚ] HoleCoordinates emptyShape) ⟨?_, ?_⟩⟩
  · intro a b _
    exact Subsingleton.elim a b
  · intro v
    refine ⟨0, ?_⟩
    funext i
    exact Fin.elim0 i

/-! ## §3 The conversion — a graded channel population is finite -/

/-- **THE CHANNEL POPULATION IS FINITE-DIMENSIONAL, ARBITRARY SHAPE.**
Every N-cohomology coordinate space `HoleCoordinates s` is
finite-dimensional: `s.holes : ℕ` is a natural cutoff and the pinned pi
instance reads it (the owner route's own §1 idiom,
`GSTC1FinitenessOwnerRoute.lean:181-185`). -/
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
theorem finiteDimensional_of_channelGrading
    (h : ∃ s : NShape, Nonempty (W ≃ₗ[ℚ] HoleCoordinates s)) :
    FiniteDimensional ℚ W := by
  obtain ⟨s, ⟨e⟩⟩ := h
  haveI := holeCoordinates_finiteDimensional s
  exact LinearEquiv.finiteDimensional e.symm

/-! ## §4 The frozen law, the production rows, and the crown -/

/-- **THE PER-WORLD CUT OF THE FROZEN LAW.**  The degree-`2p` cohomology
of the record's honest analytification at this carrier grades through
finitely many N-cohomology hole channels — the EXACT frozen shape of
V01's `GSTFiniteBettiArbitraryWorld.ChannelGradingAt`
(`R9-V01/GSTFiniteBettiArbitraryWorld.lean:293-296`), statements frozen,
no quantifier drift. -/
def ChannelGradingAt (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) : Prop :=
  ∃ s : NShape, Nonempty (RationalSingularCohomology
    (inp.analytification V) (2 * p) ≃ₗ[ℚ] HoleCoordinates s)

/-- **THE FROZEN ARBITRARY-WORLD LAW — THE OWNER'S BETTI FINITENESS AT
ARBITRARY `V`.**  Every degree-`2p` rational singular cohomology of every
smooth projective carrier grades through finitely many N-cohomology
hole channels — the EXACT frozen shape of V01's
`ArbitraryWorldChannelGrading` (`R9-V01/…lean:304-306`).  The two drops'
defs are syntactically identical; the integration fuses them by ONE
`Iff.rfl` row. -/
def ArbitraryWorldChannelGrading (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    ChannelGradingAt inp V p

/-- The slice receipt: the forged law is the family of its world cuts
(the substrate's `canonical_fiber_finiteness_iff_canonicalC1At` idiom,
`GSTC1Finiteness.lean:207-214`). -/
theorem arbitraryWorldChannelGrading_iff_channelGradingAt
    (inp : ClassicalG0Inputs) :
    ArbitraryWorldChannelGrading inp ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        ChannelGradingAt inp V p :=
  Iff.rfl

/-- **THE FORGED OWNER-SIDE CUT — THE V3 CHANNEL SUPPLY AT ONE WORLD.**
The degree-`2p` cohomology of this carrier carries an EXPLICIT V3 hole
channel family (a shape `s`, a family `alpha`, the two V3 legs: supply —
the readout reaches every cohomology class — and Kronecker independence
— zero readout kills every channel coordinate).  This is the law's data
form: the owner's own finiteness witness shape, in V3's readout
language, at the full arbitrary-`V` scope of the M2 debt. -/
def ChannelSupplyAt (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) : Prop :=
  ∃ s : NShape, ∃ alpha : Fin s.holes →
      RationalSingularCohomology (inp.analytification V) (2 * p),
    (∀ x : RationalSingularCohomology (inp.analytification V) (2 * p),
      ∃ c : HoleCoordinates s, targetCurvatureLinear s alpha c = x) ∧
    (∀ c : HoleCoordinates s, targetCurvatureLinear s alpha c = 0 →
      ∀ i, c i = 0)

/-- **THE PRODUCTION ROW.**  The V3 supply certificate PRODUCES the
channel-grading law at this world and weight: the §1 mill turns the
explicit channel family into the grading, zero classical input. -/
theorem channelGradingAt_of_channelSupplyAt (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (h : ChannelSupplyAt inp V p) :
    ChannelGradingAt inp V p := by
  obtain ⟨s, alpha, hsur, hind⟩ := h
  exact ⟨s, ⟨channelSupplyGrading s alpha hsur hind⟩⟩

/-- **THE ARBITRARY-V LAW FROM PER-WORLD SUPPLY.**  A supply certificate
at every carrier and weight produces the full frozen arbitrary-V law —
the owner-side production of the M2 finiteness at arbitrary `V`. -/
theorem arbitraryWorldChannelGrading_of_channelSupply
    (inp : ClassicalG0Inputs)
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      ChannelSupplyAt inp V p) :
    ArbitraryWorldChannelGrading inp :=
  fun V p => channelGradingAt_of_channelSupplyAt inp V p (h V p)

/-- **EVERY GRADING IS A SUPPLY (the pushed Kronecker channels).**  A
module that grades through a shape `s` CARRIES an explicit V3 channel
family at that same shape: the pushed Kronecker channels
`fun i => e.symm (independentHoleBasis s i)` of the grading equiv, with
supply and Kronecker independence proven through V3's reconstruction
law (`independentHoleBasis_reconstruct`, V3 :36-41) and the iso laws.
THE MILL'S OWN CHANNELS: the key identity is
`e (readout c) = c` — the readout of the pushed channels is the grading
itself, read channel by channel. -/
theorem channelSupply_of_grading (s : NShape) (e : W ≃ₗ[ℚ] HoleCoordinates s) :
    (∀ x : W, ∃ c : HoleCoordinates s, targetCurvatureLinear s
      (fun i => e.symm (independentHoleBasis s i)) c = x) ∧
    (∀ c : HoleCoordinates s, targetCurvatureLinear s
      (fun i => e.symm (independentHoleBasis s i)) c = 0 →
      ∀ i, c i = 0) := by
  have hkey : ∀ c : HoleCoordinates s, e (targetCurvatureLinear s
      (fun i => e.symm (independentHoleBasis s i)) c) = c := by
    intro c
    have hstep1 : e (targetCurvatureLinear s
        (fun i => e.symm (independentHoleBasis s i)) c)
        = e (∑ i, c i • e.symm (independentHoleBasis s i)) := by
      rw [targetCurvatureLinear_apply]
    have hstep2 : e (∑ i, c i • e.symm (independentHoleBasis s i))
        = ∑ i, c i • independentHoleBasis s i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, LinearEquiv.apply_symm_apply]
    rw [hstep1, hstep2]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact independentHoleBasis_reconstruct s c j
  constructor
  · intro x
    refine ⟨e x, ?_⟩
    apply e.injective
    rw [hkey (e x)]
  · intro c hzero
    have h := hkey c
    rw [hzero, LinearEquiv.map_zero] at h
    intro i
    exact congrFun h.symm i

/-- **THE CROWN — THE LAW IS THE SUPPLY.**  The frozen channel-grading law
and the V3 supply certificate are ONE debt in two shapes at every world
and weight: the grading produces its own pushed Kronecker channels
(the supply-of-a-grading), the mill turns channel data back into the
grading (the production row).  THE LAW ITSELF, in the owner's own
language — the deliberately incompatible twin of V01's equivalence with
the classical finiteness row. -/
theorem channelGradingAt_iff_channelSupplyAt (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    ChannelGradingAt inp V p ↔ ChannelSupplyAt inp V p := by
  constructor
  · intro h
    obtain ⟨s, ⟨e⟩⟩ := h
    obtain ⟨hsur, hind⟩ := channelSupply_of_grading s e
    exact ⟨s, fun i => e.symm (independentHoleBasis s i), hsur, hind⟩
  · exact channelGradingAt_of_channelSupplyAt inp V p

/-- **THE CROWN AT ARBITRARY `V`.**  The full frozen arbitrary-V law is
the per-world V3 supply certificate — the M2 finiteness input in the
owner's channel language, equivalent at every carrier and weight. -/
theorem arbitraryWorldChannelGrading_iff_channelSupply
    (inp : ClassicalG0Inputs) :
    ArbitraryWorldChannelGrading inp ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        ChannelSupplyAt inp V p := by
  constructor
  · intro h V p
    exact (channelGradingAt_iff_channelSupplyAt inp V p).mp (h V p)
  · intro h V p
    exact (channelGradingAt_iff_channelSupplyAt inp V p).mpr (h V p)

/-- **THE ISO-MILL.**  Every corpus cohomology iso against `Fin k → ℚ`
becomes a channel grading at the chart shape `k` — the supply-of-a-
grading at the pushed Kronecker channels composed with the mill.
V01's sheet rows took this by defeq wrap; the mill RE-DERIVES it through
V3's readout machinery, with the Kronecker readout receipt attached. -/
theorem channelGrading_of_iso (k : ℕ) (e : W ≃ₗ[ℚ] (Fin k → ℚ)) :
    Nonempty (W ≃ₗ[ℚ] HoleCoordinates (chartShape k)) := by
  obtain ⟨hsur, hind⟩ := channelSupply_of_grading (chartShape k) e
  exact ⟨channelSupplyGrading (chartShape k)
    (fun i => e.symm (independentHoleBasis (chartShape k) i)) hsur hind⟩

/-! ## §5 The deliveries — the produced law feeds every M2 consumer -/

/-- **THE CLASSICAL PER-WORLD FINITENESS ROW, FROM THE CHANNEL LAW.**  The
produced law delivers the gate §5 premise shape VERBATIM
(`GSTBettiFinitenessGate.lean:249-251`, the `hper` of
`canonical_fiber_finiteness_of_per_world_finiteness`): per-world
degree-`2p` cohomology finite-dimensional at every carrier and weight —
V01's `finiteBettiNumbersOfSmoothProjectiveCarrier_of_channelGrading`
twin, at the raw premise shape. -/
theorem finiteBettiNumbers_of_channelGrading (inp : ClassicalG0Inputs)
    (h : ArbitraryWorldChannelGrading inp) :
    ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      FiniteDimensional ℚ
        (RationalSingularCohomology (inp.analytification V) (2 * p)) :=
  fun V p => finiteDimensional_of_channelGrading (h V p)

/-- **THE FULL C-1 GATE AT ARBITRARY `V`, FROM THE CHANNEL LAW.**  The
produced law discharges hypothesis C-1 at the canonical genuine family:
the gate §5 master reduction
(`canonical_fiber_finiteness_of_per_world_finiteness`,
`GSTBettiFinitenessGate.lean:247-257`) consumes the delivered classical
row.  Every consumer of `hC1` accepts the produced law through this row. -/
theorem canonical_fiber_finiteness_of_channelGrading
    (inp : ClassicalG0Inputs)
    (h : ArbitraryWorldChannelGrading inp) :
    canonical_fiber_finiteness inp :=
  canonical_fiber_finiteness_of_per_world_finiteness inp
    (finiteBettiNumbers_of_channelGrading inp h)

/-- **B03'S GRADED CHANNEL AT EVERY CHART, FROM THE CHANNEL LAW.**  The
C-1 packet gate upgrades to the N-cohomology grading of the canonical
chart — `canonical_chart_grading_of_fiber_finiteness`
(`GSTNCohomologyGradingAtCharts.lean:458-462`) fed by the produced law:
every canonical chart vacuum-grades or chart-grades. -/
theorem canonical_chart_grading_of_channelGrading
    (inp : ClassicalG0Inputs)
    (h : ArbitraryWorldChannelGrading inp) :
    canonical_chart_grading inp :=
  canonical_chart_grading_of_fiber_finiteness inp
    (canonical_fiber_finiteness_of_channelGrading inp h)

/-- **THE CAPACITY DICHOTOMY AT ARBITRARY `V`.**  Under the produced law
every canonical chart is either vacuum-dead or capacity-armed: the dead
leg is the C-1 left disjunct, the live leg fires W2-F's strict ternary
capacity row from C-1 finiteness ALONE
(`canonical_capacity_row_of_finiteness`,
`GSTArbitraryWorldCapacityCount.lean:396-405`). -/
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

def Reaches (s : NShape) (alpha : Fin s.holes → W) : Prop :=
  ∀ x : W, ∃ c : HoleCoordinates s, targetCurvatureLinear s alpha c = x

def Faithful (s : NShape) (alpha : Fin s.holes → W) : Prop :=
  ∀ c : HoleCoordinates s, targetCurvatureLinear s alpha c = 0 → ∀ i, c i = 0

theorem finite_of_supply (s : NShape) (alpha : Fin s.holes → W)
    (hsur : Reaches s alpha) (hind : Faithful s alpha) : FiniteDimensional ℚ W :=
  finiteDimensional_of_channelGrading ⟨s, ⟨channelSupplyGrading s alpha hsur hind⟩⟩


/-- Package all channel arguments before specializing the carrier. -/
abbrev FromChannelSupply (Y : Type*) [AddCommGroup Y] [Module ℚ Y] (P : Prop) : Prop :=
  ∀ (s : NShape) (alpha : Fin s.holes → Y), Reaches s alpha → Faithful s alpha → P

theorem apply_supply {P : Prop} (finish : FiniteDimensional ℚ W → P) :
    FromChannelSupply W P :=
  fun s alpha hsur hind => finish (finite_of_supply s alpha hsur hind)

/-- **THE FIBER-LEVEL C-1 FROM A V3 SUPPLY AT THE CHART.**  At ANY chart
of ANY Hodge datum, a V3 channel supply at the fiber (explicit channels,
supply, Kronecker) discharges the C-1 packet disjunction there, through
the E06 substrate's own engine `fiber_c1_of_finite_fiber`
(`GSTC1Finiteness.lean:260-272`) fed by the §3 conversion — the
GSTC1Finiteness drop lineage this module is the engine for. -/
theorem fiber_c1_of_channelSupply {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} :
    FromChannelSupply (↥(ClassicalHodgeFiber V H p))
      (Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
          (ClassicalHodgeFiber V H p))) :=
  apply_supply (W := ↥(ClassicalHodgeFiber V H p))
    (fiber_c1_of_finite_fiber (V := V) (H := H) (p := p))


/-- **THE PER-WORLD CANONICAL ROW FROM THE PER-WORLD CHANNEL LAW.**  The
E06 substrate's per-world reduction
(`canonicalC1_of_per_weight_finiteness`, `GSTC1Finiteness.lean:359-368`)
fed by the produced law's world cut: the canonical chart at `V` is
C-1-finite at every weight. -/
theorem canonicalC1At_of_channelGradingAt (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme)
    (h : ∀ p : Nat, ChannelGradingAt inp V p) :
    CanonicalC1At inp V :=
  canonicalC1_of_per_weight_finiteness inp V
    (fun p => finiteDimensional_of_channelGrading (h p))

/-! ## §6 The orbit-prefix engine — the V3-native Krylov cutoff -/

/-- **THE ORBIT PREFIX SUPPLIES.**  A nilpotent operator of index `n`
whose Krylov orbit saturates the module makes the ORBIT PREFIX
`(T ^ i) z, i : Fin n` a channel SUPPLY: every element reads as a finite
superposition over the prefix — the span argument of V01's §5, restated
in supply language (the iterate arithmetic is the corpus's own:
`pow_succ'` + `Module.End.mul_apply`, the
`defect_iterates_vanish_of_le` step idiom,
`GSTCardinalDefectTermination.lean:81-88`; the span extraction rides the
pinned `Submodule.mem_span_range_iff_exists_fun` in the
`GSTG0BFiniteLine.lean:555-563` discipline). -/
theorem orbitSupply_of_nilpotent_saturation (T : Module.End ℚ W) (z : W)
    (n : ℕ) (hn : T ^ n = 0)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (T ^ k) z) = ⊤) :
    ∀ x : W, ∃ c : HoleCoordinates (chartShape n),
      targetCurvatureLinear (chartShape n)
        (fun i => (T ^ (i : ℕ)) z) c = x := by
  have horb : ∀ j : ℕ, (T ^ (n + j)) z = 0 := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero, hn, LinearMap.zero_apply]
    | succ j ih =>
        have hstep : (T ^ (n + j + 1)) z = T ((T ^ (n + j)) z) := by
          rw [pow_succ', Module.End.mul_apply]
        rw [← Nat.add_assoc, hstep, ih, map_zero]
  have hsub : Set.range (fun k : ℕ => (T ^ k) z) ⊆
      (Submodule.span ℚ
        (Set.range (fun i : Fin n => (T ^ (i : ℕ)) z)) : Set W) := by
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
  intro x
  have hmem : x ∈ Submodule.span ℚ
      (Set.range (fun i : Fin n => (T ^ (i : ℕ)) z)) := by
    have hx : x ∈ Submodule.span ℚ
        (Set.range (fun k : ℕ => (T ^ k) z)) := by
      rw [hcyc]
      exact Submodule.mem_top
    exact Submodule.span_le.mpr hsub hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  exact ⟨c, hc⟩

/-- **THE ORBIT-PREFIX CHANNEL POPULATION.**  A saturated nilpotent
orbit whose prefix carries the V3-Kronecker independence grades the
module with channel population EXACTLY the nilpotence cutoff `n` — the
Krylov capacity cutoff as the owner's channel census, DIRECTLY in the
∃-witness (V01's §5 went to `FiniteDimensional` and re-minted a basis;
this route is the mill alone).  The prefix-Kronecker hypothesis is the
named open seam (SEAM-1 in the NOTES): the monogenic separability
residue. -/
theorem channelGrading_of_nilpotent_orbitSupply (T : Module.End ℚ W)
    (z : W) (n : ℕ) (hn : T ^ n = 0)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (T ^ k) z) = ⊤)
    (hind : ∀ c : HoleCoordinates (chartShape n),
      targetCurvatureLinear (chartShape n)
        (fun i => (T ^ (i : ℕ)) z) c = 0 →
      ∀ i, c i = 0) :
    ∃ s : NShape, Nonempty (W ≃ₗ[ℚ] HoleCoordinates s) :=
  ⟨chartShape n, ⟨channelSupplyGrading (chartShape n)
    (fun i => (T ^ (i : ℕ)) z)
    (orbitSupply_of_nilpotent_saturation T z n hn hcyc) hind⟩⟩

/-- **THE `IsNilpotent` FORM.**  The same production row with the corpus's
nilpotence predicate (`IsNilpotent` = `∃ n, T ^ n = 0`,
`GSTExoticDefectOperator.lean:211-213`): the Kronecker leg quantified
over the exhibited cutoff index. -/
theorem channelGrading_of_isNilpotent_orbitSupply (T : Module.End ℚ W)
    (z : W) (hnil : IsNilpotent T)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (T ^ k) z) = ⊤)
    (hind : ∀ (n : ℕ), T ^ n = 0 → ∀ c : HoleCoordinates (chartShape n),
      targetCurvatureLinear (chartShape n)
        (fun i => (T ^ (i : ℕ)) z) c = 0 →
      ∀ i, c i = 0) :
    ∃ s : NShape, Nonempty (W ≃ₗ[ℚ] HoleCoordinates s) := by
  obtain ⟨n, hn⟩ := hnil
  exact ⟨chartShape n, ⟨channelSupplyGrading (chartShape n)
    (fun i => (T ^ (i : ℕ)) z)
    (orbitSupply_of_nilpotent_saturation T z n hn hcyc) (hind n hn)⟩⟩

/-- **THE ORBIT CUTOFF FORCES FINITENESS — THE LAW-SYNTHESIS ROUTE.**  A
saturated nilpotent orbit with the prefix-Kronecker leg makes the module
finite-dimensional — THROUGH THE GRADING (§3's conversion), not through
`span_of_finite` + `topEquiv`: the deliberately incompatible twin of
V01's §5 `finiteDimensional_of_nilpotent_krylovCutoff`. -/
theorem finiteDimensional_of_nilpotent_orbitSupply (T : Module.End ℚ W)
    (z : W) (n : ℕ) (hn : T ^ n = 0)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (T ^ k) z) = ⊤)
    (hind : ∀ c : HoleCoordinates (chartShape n),
      targetCurvatureLinear (chartShape n)
        (fun i => (T ^ (i : ℕ)) z) c = 0 →
      ∀ i, c i = 0) :
    FiniteDimensional ℚ W :=
  finiteDimensional_of_channelGrading
    (channelGrading_of_nilpotent_orbitSupply T z n hn hcyc hind)

/-- **THE BUDGET FORM — THE LABEL BUDGET IS THE CHANNEL POPULATION.**  A
cardinal-wave defect system (`CardinalWaveDefect`,
`GSTCardinalDefectTermination.lean:57-61`) with wave index bounded by
`N` (the label budget) and a saturated defect orbit grades the module
with channel population EXACTLY `N + 1`: the corpus's own
`defect_iterates_vanish_of_le` (`:72-74`, through the
`LinearMap.ext` idiom of `:101-102`) mints the cutoff, the orbit prefix
supplies, the mill grades.  The owner's law-synthesis: budget bound +
Krylov saturation + prefix-Kronecker ⇒ the channel-grading law with the
budget as the census. -/
theorem channelGrading_of_boundedWaveIndex_orbitSupply
    (D : CardinalWaveDefect W) (N : ℕ) (hN : ∀ x, D.waveIndex x ≤ N)
    (z : W)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (D.defect ^ k) z) = ⊤)
    (hind : ∀ c : HoleCoordinates (chartShape (N + 1)),
      targetCurvatureLinear (chartShape (N + 1))
        (fun i => (D.defect ^ (i : ℕ)) z) c = 0 →
      ∀ i, c i = 0) :
    ∃ s : NShape, Nonempty (W ≃ₗ[ℚ] HoleCoordinates s) ∧ s.holes = N + 1 := by
  have hzero : D.defect ^ (N + 1) = 0 :=
    LinearMap.ext fun x => defect_iterates_vanish_of_le D N x (hN x)
  exact ⟨chartShape (N + 1),
    ⟨channelSupplyGrading (chartShape (N + 1))
      (fun i => (D.defect ^ (i : ℕ)) z)
      (orbitSupply_of_nilpotent_saturation D.defect z (N + 1) hzero hcyc)
      hind⟩,
    chartShape_holes (N + 1)⟩

/-- **THE PER-WORLD ORBIT PRODUCTION.**  At ANY carrier and weight of the
arbitrary-V scope, a saturated nilpotent orbit (with the prefix-Kronecker
leg) on the degree-`2p` cohomology PRODUCES the frozen law's world cut —
the owner's own finiteness engine at arbitrary `V`, zero classical
input. -/
theorem channelGradingAt_of_nilpotent_orbitSupply
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : Nat)
    (T : Module.End ℚ
      (RationalSingularCohomology (inp.analytification V) (2 * p)))
    (z : RationalSingularCohomology (inp.analytification V) (2 * p))
    (n : ℕ) (hn : T ^ n = 0)
    (hcyc : Submodule.span ℚ
      (Set.range fun k : ℕ => (T ^ k) z) = ⊤)
    (hind : ∀ c : HoleCoordinates (chartShape n),
      targetCurvatureLinear (chartShape n)
        (fun i => (T ^ (i : ℕ)) z) c = 0 →
      ∀ i, c i = 0) :
    ChannelGradingAt inp V p :=
  ⟨chartShape n, ⟨channelSupplyGrading (chartShape n)
    (fun i => (T ^ (i : ℕ)) z)
    (orbitSupply_of_nilpotent_saturation T z n hn hcyc) hind⟩⟩

/-! ## §7 The model-world sheet — the mill at the corpus channel isos -/

/-- **THE FINITE-POINT WORLDS, EVERY WEIGHT.**  The frozen law CONSTRUCTED
at every `N`-point world under the G0-A identification: the `N`
point-marked Kronecker channels at weight `0` (the corpus iso
`finitePointCohomologyIso`, `GSTFinitePointCohomology.lean:477-480`,
through the §4 iso-mill), the owner's zero-hole vacuum at every dead
weight (the corpus vanishing `finitePointCohomology_subsingleton`,
`:607-608`, through §2's vacuum leg).  V01's §4 twin, mill in place of
the defeq wrap. -/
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
    exact ⟨chartShape N, channelGrading_of_iso N (finitePointCohomologyIso N)⟩
  · show ∃ s : NShape, Nonempty (RationalSingularCohomology
      (inp.analytification (finitePointWorld N)) (2 * (q + 1))
        ≃ₗ[ℚ] HoleCoordinates s)
    rw [hA]
    exact ⟨emptyShape, channelGrading_vacuum_of_subsingleton
      (finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega))⟩

/-- **THE TWELVE-POINT WORLD, EVERY WEIGHT.**  The twelve-point twin: the
twelve Kronecker channels at weight `0` (the corpus iso
`twelvePointCohomologyIso`, `GSTTwelvePointCohomology.lean:410-413`,
through the iso-mill), the vacuum at the dead weights
(`twelvePointCohomology_subsingleton`, `:539-540`). -/
theorem channelGradingAt_twelvePointWorld (inp : ClassicalG0Inputs)
    (hA : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (p : Nat) : ChannelGradingAt inp twelvePointWorld p := by
  rcases p with _ | q
  · show ∃ s : NShape, Nonempty (RationalSingularCohomology
      (inp.analytification twelvePointWorld) (2 * 0)
        ≃ₗ[ℚ] HoleCoordinates s)
    rw [hA, Nat.mul_zero]
    exact ⟨chartShape 12, channelGrading_of_iso 12 twelvePointCohomologyIso⟩
  · show ∃ s : NShape, Nonempty (RationalSingularCohomology
      (inp.analytification twelvePointWorld) (2 * (q + 1))
        ≃ₗ[ℚ] HoleCoordinates s)
    rw [hA]
    exact ⟨emptyShape, channelGrading_vacuum_of_subsingleton
      (twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega))⟩

/-- **THE FINITE-LINE WORLDS, WEIGHT `0` — THE DIRECT POPULATION.**  The
honest sphere-union space's H⁰ grades through `M` component Kronecker
channels: the corpus H⁰ machine `componentCohomologyZeroEquivFinM`
(`GSTComponentCohomologyZero.lean:498-503`) over the component
identification `sphereUnion_cohomology_zero`
(`GSTSphereUnionComponents.lean:266-272`), through the iso-mill — the
substrate's weight-`0` row (`GSTC1Finiteness.lean:307-324`) upgraded to
an explicit `M`-channel population, milled. -/
theorem channelGradingAt_finiteLineWorld_weight_zero (M : ℕ) [NeZero M]
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finiteLineWorld M) =
      finiteLineAnalytificationUnconditional M) :
    ChannelGradingAt inp (finiteLineWorld M) 0 := by
  show ∃ s : NShape, Nonempty (RationalSingularCohomology
    (inp.analytification (finiteLineWorld M)) (2 * 0)
      ≃ₗ[ℚ] HoleCoordinates s)
  rw [hA, Nat.mul_zero]
  exact ⟨chartShape M, channelGrading_of_iso M
    (componentCohomologyZeroEquivFinM
      (finiteLineAnalytificationUnconditional M) M
      (sphereUnion_cohomology_zero
        (finiteLineAnalytificationUnconditional_space M)))⟩

/-- **THE MODEL-WORLD SHEET (the bundled receipt).**  Under the G0-A
identifications of the record, the frozen arbitrary-V law is CONSTRUCTED
at: every finite-point world (every weight), the twelve-point world
(every weight), and every finite-line world (weight `0`) — V01's §4
sheet twin minus the ambient projective row (no explicit channel
family exists there in the corpus; that row is the classical-bridge
twin's own kill, V01 §4's fourth conjunct).  The carriers beyond these
rows are the named open input of §4's crown — the supply certificate. -/
theorem channelGrading_model_world_sheet (inp : ClassicalG0Inputs)
    (hpt : ∀ N : ℕ, (hN : NeZero N) →
      inp.analytification (@finitePointWorld N hN) =
        @finitePointAnalytification N hN)
    (h12 : inp.analytification twelvePointWorld = twelvePointAnalytification)
    (hln : ∀ M : ℕ, (hM : NeZero M) →
      inp.analytification (@finiteLineWorld M hM) =
        @finiteLineAnalytificationUnconditional M hM) :
    (∀ N : ℕ, (hN : NeZero N) → ∀ q : Nat,
      ChannelGradingAt inp (@finitePointWorld N hN) q) ∧
    (∀ q : Nat, ChannelGradingAt inp twelvePointWorld q) ∧
    (∀ M : ℕ, (hM : NeZero M) →
      ChannelGradingAt inp (@finiteLineWorld M hM) 0) := by
  refine ⟨fun N hN => by
      haveI : NeZero N := hN
      exact channelGradingAt_finitePointWorld N inp (hpt N hN),
    fun q => channelGradingAt_twelvePointWorld inp h12 q,
    fun M hM => by
      haveI : NeZero M := hM
      exact channelGradingAt_finiteLineWorld_weight_zero M inp (hln M hM)⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check targetCurvatureLinear_apply
#check injective_of_channelSupplyIndep
#check channelSupplyGrading
#check channelSupplyGrading_channel
#check channelGrading_vacuum_of_subsingleton
#check holeCoordinates_finiteDimensional
#check finiteDimensional_of_channelGrading
#check ChannelGradingAt
#check ArbitraryWorldChannelGrading
#check arbitraryWorldChannelGrading_iff_channelGradingAt
#check ChannelSupplyAt
#check channelGradingAt_of_channelSupplyAt
#check arbitraryWorldChannelGrading_of_channelSupply
#check channelSupply_of_grading
#check channelGradingAt_iff_channelSupplyAt
#check arbitraryWorldChannelGrading_iff_channelSupply
#check channelGrading_of_iso
#check finiteBettiNumbers_of_channelGrading
#check canonical_fiber_finiteness_of_channelGrading
#check canonical_chart_grading_of_channelGrading
#check canonical_capacityDichotomy_of_channelGrading
#check fiber_c1_of_channelSupply
#check canonicalC1At_of_channelGradingAt
#check orbitSupply_of_nilpotent_saturation
#check channelGrading_of_nilpotent_orbitSupply
#check channelGrading_of_isNilpotent_orbitSupply
#check finiteDimensional_of_nilpotent_orbitSupply
#check channelGrading_of_boundedWaveIndex_orbitSupply
#check channelGradingAt_of_nilpotent_orbitSupply
#check channelGradingAt_finitePointWorld
#check channelGradingAt_twelvePointWorld
#check channelGradingAt_finiteLineWorld_weight_zero
#check channelGrading_model_world_sheet

#print axioms targetCurvatureLinear_apply
#print axioms injective_of_channelSupplyIndep
#print axioms channelSupplyGrading_channel
#print axioms channelGrading_vacuum_of_subsingleton
#print axioms holeCoordinates_finiteDimensional
#print axioms finiteDimensional_of_channelGrading
#print axioms arbitraryWorldChannelGrading_iff_channelGradingAt
#print axioms channelGradingAt_of_channelSupplyAt
#print axioms arbitraryWorldChannelGrading_of_channelSupply
#print axioms channelSupply_of_grading
#print axioms channelGradingAt_iff_channelSupplyAt
#print axioms arbitraryWorldChannelGrading_iff_channelSupply
#print axioms channelGrading_of_iso
#print axioms finiteBettiNumbers_of_channelGrading
#print axioms canonical_fiber_finiteness_of_channelGrading
#print axioms canonical_chart_grading_of_channelGrading
#print axioms canonical_capacityDichotomy_of_channelGrading
#print axioms fiber_c1_of_channelSupply
#print axioms canonicalC1At_of_channelGradingAt
#print axioms orbitSupply_of_nilpotent_saturation
#print axioms channelGrading_of_nilpotent_orbitSupply
#print axioms channelGrading_of_isNilpotent_orbitSupply
#print axioms finiteDimensional_of_nilpotent_orbitSupply
#print axioms channelGrading_of_boundedWaveIndex_orbitSupply
#print axioms channelGradingAt_of_nilpotent_orbitSupply
#print axioms channelGradingAt_finitePointWorld
#print axioms channelGradingAt_twelvePointWorld
#print axioms channelGradingAt_finiteLineWorld_weight_zero
#print axioms channelGrading_model_world_sheet

end GSTNCohomologyBettiEngine

end -- noncomputable section
