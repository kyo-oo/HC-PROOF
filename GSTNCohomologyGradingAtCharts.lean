import waves.GSTNCohomologyV3
import GSTConstructibleHCRegistry
import GSTBettiFinitenessGate
import GSTMathlibFiniteBasis

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# B03 — THE N-COHOMOLOGY GRADING AT THE RECORD'S CHARTS
# (packet-receipt upgraded to cohomological grading)

TODO-MASTER row B03 (ROUND-5 Task 2, the geometric read space): the
N-cohomology grading at the record's charts.  The constructible-HC registry
(`GSTConstructibleHCRegistry.lean`, landed 5afdba9) closes its cells through
PACKET-RECEIPTS: the C-1 gate `canonical_fiber_finiteness`
(`GSTUniversalGenuineClosure.lean:237-241`, discharged at the model worlds by
the kernel-green `GSTBettiFinitenessGate`) says each chart's rational `(p,p)`
Hodge fiber is either a dead subsingleton or carries a bare finite basis
packet `Module.Basis (Fin (d+1)) ℚ fiber` — a packet with NO grading, no
channel structure, no cohomological decomposition.  The registry's rows
consume those packets and never construct what the packet implicitly
organizes: the bigraded decomposition of the owner's N-cohomology groups at
those charts.

This module is the upgrade.  The owner's N-cohomology
(`waves/GSTNCohomology.lean` :74-95 `NShape`, :104-105 `waveIIAmplitude`;
`waves/GSTNCohomologyV3.lean` :27 `HoleCoordinates`, :30
`independentHoleBasis`, :36/:45 the reconstruction/uniqueness rank laws)
is the ENGINE, per the owner's-maths-only doctrine:

* §1 THE CHART SHAPE — every packet dimension `d+1` FORGES an owner
  `NShape` (`chartShape`): one hole per packet channel, one tower channel
  per hole, distinctness by `Fin.val_injective`.  The owner's own V3 grading
  laws (reconstruction, coefficient uniqueness, channel count, navigation
  gates, tower readout) are instantiated AT the forged shape.
* §2 THE GRADING EQUIV — the live packet's basis becomes a ℚ-linear
  equivalence `gradingEquiv b : fiber ≃ₗ[ℚ] HoleCoordinates (chartShape (d+1))`
  through the kernel-green adapter `GSTMathlibFiniteBasis.basisCoordinateEquiv`
  (= `Module.Basis.equivFun`).  The grading law the packets only assumed is
  PROVED: the decomposition (spans), the coordinate determination
  (independence), the packet-coefficient uniqueness, the channel count
  (= `Module.finrank`, the Betti rank law), the graded channel readout
  (each basis vector IS the owner's Kronecker hole channel).
* §3 THE NAVIGATION GATE — the owner's `navigationGatedHoles` (V3 :458)
  acts on the graded coordinates: the gated chart operator, its readout,
  additivity, scalar law, all-on identity, all-off extinction.
* §4 THE VACUUM — every dead chart grades by the owner's ZERO-HOLE
  `emptyShape` (V1 :83): the trivial grading, built from a bijective zero
  map on the subsingleton fiber.
* §5 THE DICHOTOMY + THE C-1 UPGRADE — the packet disjunction becomes the
  GRADING disjunction: dead ⇒ vacuum shape, live ⇒ chart shape.  The named
  gate `canonical_chart_grading` upgrades hypothesis C-1
  (`canonical_fiber_finiteness`) at EVERY chart of the record's family:
  the packet-receipt turns into the cohomological grading, and the record's
  dead-column vanishing (`m3Frontier_closed_of_dead_record`'s premise)
  grades by the vacuum shape.
* §6 THE HC CHANNEL LAW — the registry's cell form `HCCellClosed V H p`
  (`AlgebraicHodgeSubspace V H p = ⊤`) decomposes CHANNEL BY CHANNEL through
  the grading: the cell is closed iff every packet channel of the chart is
  an algebraic Hodge class.  The registry's bare `⊤`-receipts acquire the
  per-channel reading, and the channel reading re-closes the cell through
  the grading law.
* §7 THE REGISTRY CENSUS — the grading is CONSTRUCTED at the registry's own
  rows: the empty charts (row 0, every datum, vacuum), the finite-point
  worlds (row 1, every weight, the kernel-green C-1 discharge consumed),
  the finite-line live charts (row 2, weights 0 and 1 at the corpus's
  explicit bases `lineZeroBasis`/`lineOneBasis`), the line dead weights
  (vacuum), the twelve-point dead weights (row 5, vacuum), the canonical
  record's dead charts, the canonical identification seam, the
  double-causal chart-pair tensor law, and the five-carrier census product
  (the owner's `manyCausalHoleBasis_channelCount` at the registry's five
  carriers).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.  The
GitHub Actions kernel verdict is the arbiter.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC GSTSingularCohomologyMaps
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTSphereUnionComponents
open GSTFinitePointWorldCarrier
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTNCohomology
open GSTNCohomologyV2
open GSTNCohomologyV3
open GSTConstructibleHCRegistry
open GSTBettiFinitenessGate

namespace GSTNCohomologyGradingAtCharts

/-! ## §1 THE CHART SHAPE — the packet dimension forged as an N-shape -/

/-- **THE CHART SHAPE.**  The packet dimension `k` forged as an owner
`NShape`: `k` holes, one channel per hole (the channel map reads each
hole's own tower coordinate), the channels distinct because the hole
indices are distinct.  This is the shape whose N-cohomology groups
`HoleCoordinates (chartShape k)` carry the chart's grading. -/
@[reducible] def chartShape (k : ℕ) : NShape where
  holes := k
  channel := fun i => (i : ℕ)
  distinct := by
    intro i j hij hval
    exact hij (Fin.val_injective hval)

/-- The chart shape has exactly its packet dimension of holes. -/
theorem chartShape_holes (k : ℕ) : (chartShape k).holes = k := rfl

/-- The owner's hole-coordinate space at the chart shape IS the ordinary
packet channel space. -/
theorem chartShape_holeCoordinates (k : ℕ) :
    HoleCoordinates (chartShape k) = (Fin k → ℚ) := rfl

/-- The chart's channel map is injective — the owner's rank-law
independence clause (`channel_embedding`, waves/GSTNCohomology.lean:92-95)
at the forged shape: every packet channel is its own tower coordinate. -/
theorem chartShape_channel_embedding (k : ℕ) :
    Function.Injective (chartShape k).channel :=
  channel_embedding (chartShape k)

/-- **THE CHART RANK LAW (reconstruction).**  The owner's exact Kronecker
reconstruction law (`independentHoleBasis_reconstruct`,
waves/GSTNCohomologyV3.lean:36-41) instantiated at the chart shape: every
chart coordinate vector decomposes over the chart's independent hole
channels. -/
theorem chart_independentHoleBasis_reconstruct (k : ℕ)
    (coeff : HoleCoordinates (chartShape k)) (j : Fin (chartShape k).holes) :
    (∑ i : Fin (chartShape k).holes,
      coeff i * independentHoleBasis (chartShape k) i j) = coeff j :=
  independentHoleBasis_reconstruct (chartShape k) coeff j

/-- **THE CHART RANK LAW (uniqueness).**  The owner's coefficient-uniqueness
law (`independentHoleBasis_coefficients_unique`,
waves/GSTNCohomologyV3.lean:45-53) at the chart shape: the chart's hole
channels are genuinely independent. -/
theorem chart_independentHoleBasis_coefficients_unique (k : ℕ)
    (coeff : HoleCoordinates (chartShape k))
    (hzero : ∀ j : Fin (chartShape k).holes,
      (∑ i : Fin (chartShape k).holes,
        coeff i * independentHoleBasis (chartShape k) i j) = 0) :
    ∀ i : Fin (chartShape k).holes, coeff i = 0 :=
  independentHoleBasis_coefficients_unique (chartShape k) coeff hzero

/-- **THE CHART CHANNEL COUNT.**  The graded channel population of a chart
is exactly its packet dimension (the owner's channel-count law at arity
one; `Fintype.card_fin`). -/
theorem chart_channelCount (k : ℕ) :
    Fintype.card (Fin (chartShape k).holes) = (chartShape k).holes :=
  Fintype.card_fin k

/-- **THE CHART TOWER READOUT.**  The chart's hole coordinates read the
owner's actual radix-3 tower amplitudes: the channel of hole `i` is the
tower coordinate `i` itself (`towerHoleCoefficients`,
waves/GSTNCohomologyV3.lean:65-67). -/
theorem chart_towerHoleCoefficients (R k : ℕ) :
    towerHoleCoefficients R (chartShape k)
      = fun i : Fin (chartShape k).holes => (waveIIAmplitude R (i : ℕ) : ℚ) := rfl

/-- **THE CHART NAVIGATION LAWS (the owner's V3 gates at the chart shape).**
The all-on gate preserves every graded amplitude; the all-off gate
extinguishes it; the gated basis readout is the diagonal law.  All three are
the owner's own theorems at the forged shape. -/
theorem chart_navigationGatedHoles_one (k : ℕ)
    (v : HoleCoordinates (chartShape k)) :
    navigationGatedHoles (chartShape k) (fun _ => 1) v = v :=
  navigationGatedHoles_one (chartShape k) v

theorem chart_navigationGatedHoles_zero (k : ℕ)
    (v : HoleCoordinates (chartShape k)) :
    navigationGatedHoles (chartShape k) (fun _ => 0) v = 0 :=
  navigationGatedHoles_zero (chartShape k) v

theorem chart_navigationGatedHoleBasis_reconstruct (k : ℕ)
    (κ : Fin (chartShape k).holes → ℚ)
    (v : HoleCoordinates (chartShape k)) (j : Fin (chartShape k).holes) :
    (∑ i : Fin (chartShape k).holes,
      v i * navigationGatedHoles (chartShape k) κ
        (independentHoleBasis (chartShape k) i) j) =
      κ j * v j :=
  navigationGatedHoleBasis_reconstruct (chartShape k) κ v j

/-! ## §2 THE GRADING EQUIV — the packet becomes the N-cohomology grading -/

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
  {p : Nat}

/-- **THE N-COHOMOLOGY GRADING OF A LIVE CHART.**  Every C-1 packet basis
`b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber V H p)` grades the
chart: the fiber becomes the owner's N-cohomology coordinate space
`HoleCoordinates (chartShape (d+1))` — one independent hole channel per
packet vector — through the kernel-green equivFun adapter
(`GSTMathlibFiniteBasis.basisCoordinateEquiv`, the `Module.Basis.equivFun`
bridge, GSTMathlibFiniteBasis.lean:67-69). -/
noncomputable def gradingEquiv {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    ClassicalHodgeFiber V H p ≃ₗ[ℚ] HoleCoordinates (chartShape (d + 1)) :=
  GSTMathlibFiniteBasis.basisCoordinateEquiv b

/-- **GRADING LAW 1 (decompose — spans).**  Encoding into the graded hole
channels and decoding rebuilds the fiber element: the grading is
surjective on the chart. -/
theorem grading_reconstruct {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (x : ClassicalHodgeFiber V H p) :
    (gradingEquiv b).symm (gradingEquiv b x) = x :=
  LinearEquiv.symm_apply_apply _ x

/-- **GRADING LAW 2 (determine — independence).**  Decoding the graded
hole channels and encoding rebuilds the amplitude: the grading is injective
on the chart. -/
theorem grading_coordinates {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (v : HoleCoordinates (chartShape (d + 1))) :
    gradingEquiv b ((gradingEquiv b).symm v) = v :=
  LinearEquiv.apply_symm_apply _ v

/-- **GRADING LAW 3 (the bigraded decomposition of the chart fiber).**
Every fiber element decomposes as a finite sum over the graded hole
channels, with its own graded amplitude on each channel — the
`Module.Basis.equivFun_symm_apply` structure law of the packet's
equivFun, stated in the chart's graded coordinates. -/
theorem grading_decomposition {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (x : ClassicalHodgeFiber V H p) :
    ∑ i : Fin (d + 1), (gradingEquiv b x) i • b i = x := by
  have h : (gradingEquiv b).symm (gradingEquiv b x) = x :=
    LinearEquiv.symm_apply_apply _ x
  have hsum : (gradingEquiv b).symm (gradingEquiv b x)
      = ∑ i : Fin (d + 1), (gradingEquiv b x) i • b i :=
    Module.Basis.equivFun_symm_apply b (gradingEquiv b x)
  rw [hsum] at h
  exact h

/-- **GRADING LAW 4 (packet-coefficient uniqueness).**  A packet
combination that dies in the fiber has every channel amplitude dead: the
graded coordinates of the chart are unique (the owner's
`chart_independentHoleBasis_coefficients_unique` transported through the
grading equiv). -/
theorem grading_packet_coefficients_unique {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (c : HoleCoordinates (chartShape (d + 1)))
    (hsum : ∑ i : Fin (d + 1), c i • b i = 0) :
    ∀ i : Fin (d + 1), c i = 0 := by
  intro i
  have hdec : (gradingEquiv b).symm c = 0 := by
    show b.equivFun.symm c = 0
    rw [Module.Basis.equivFun_symm_apply]
    exact hsum
  have h1 : gradingEquiv b ((gradingEquiv b).symm c) = c :=
    LinearEquiv.apply_symm_apply _ c
  rw [hdec, map_zero] at h1
  exact congrFun h1.symm i

/-- **GRADING LAW 5 (the channel count is the Betti rank).**  The number of
graded N-cohomology hole channels at a live chart is exactly the rational
Betti dimension of the fiber — the owner's rank law fused with
`Module.finrank_eq_card_basis` (the Betti finiteness engine's own
arithmetic). -/
theorem grading_channel_count {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    Module.finrank ℚ (ClassicalHodgeFiber V H p)
      = (chartShape (d + 1)).holes := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- **THE GRADED CHANNEL.**  The fiber element that the owner's Kronecker
hole channel grades: the decode of `independentHoleBasis` through the
packet. -/
noncomputable def gradedChannel {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (i : Fin (d + 1)) : ClassicalHodgeFiber V H p :=
  GSTMathlibFiniteBasis.basisDecode b
    (independentHoleBasis (chartShape (d + 1)) i)

/-- **THE GRADED CHANNEL IS THE PACKET VECTOR.**  The owner's Kronecker
hole channel decodes to exactly the `i`-th packet vector (the kernel-green
`basisDecode_kronecker` adapter law, GSTMathlibFiniteBasis.lean:59-63). -/
theorem gradedChannel_eq {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (i : Fin (d + 1)) :
    gradedChannel b i = b i := by
  have hflip : independentHoleBasis (chartShape (d + 1)) i
      = fun j => if j = i then (1 : ℚ) else 0 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [independentHoleBasis]
    · have hij : i ≠ j := fun h => hj h.symm
      simp only [independentHoleBasis]
      rw [if_neg hij, if_neg hj]
  show GSTMathlibFiniteBasis.basisDecode b
    (independentHoleBasis (chartShape (d + 1)) i) = b i
  rw [hflip]
  exact GSTMathlibFiniteBasis.basisDecode_kronecker b i

/-- **THE GRADED CHANNEL READOUT.**  The packet vector grades as exactly
the owner's Kronecker hole channel (the kernel-green
`basisCoordinates_basisDecode` adapter law,
GSTMathlibFiniteBasis.lean:53-56). -/
theorem grading_channel_readout {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (i : Fin (d + 1)) :
    gradingEquiv b (gradedChannel b i)
      = independentHoleBasis (chartShape (d + 1)) i :=
  GSTMathlibFiniteBasis.basisCoordinates_basisDecode b _

/-! ## §3 THE NAVIGATION GATE AT THE CHART -/

/-- **THE NAVIGATION-GATED CHART OPERATOR.**  The owner's
`navigationGatedHoles` gate (V3 :458-461) transported through the grading:
gate the graded amplitudes channel by channel, decode back into the
fiber.  Navigation does not create phantom channels — it scales the
chart's own graded hole channels. -/
def navigationGatedChart {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin (d + 1) → ℚ) (x : ClassicalHodgeFiber V H p) :
    ClassicalHodgeFiber V H p :=
  (gradingEquiv b).symm
    (navigationGatedHoles (chartShape (d + 1)) κ (gradingEquiv b x))

/-- **THE GATED READOUT LAW.**  The gated chart operator reads diagonally
in the graded coordinates: channel `j` is scaled by exactly `κ j`
(the owner's `navigationGatedHoleBasis_reconstruct`, V3 :478-484,
transported to the chart fiber). -/
theorem navigationGatedChart_readout {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin (d + 1) → ℚ) (x : ClassicalHodgeFiber V H p)
    (j : Fin (d + 1)) :
    gradingEquiv b (navigationGatedChart b κ x) j
      = κ j * (gradingEquiv b x) j := by
  simp [navigationGatedChart, LinearEquiv.apply_symm_apply,
    navigationGatedHoles]

/-- The gated chart operator is additive (the V3 :326-331 boundary
additivity twin). -/
theorem navigationGatedChart_add {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin (d + 1) → ℚ) (x y : ClassicalHodgeFiber V H p) :
    navigationGatedChart b κ (x + y)
      = navigationGatedChart b κ x + navigationGatedChart b κ y := by
  have h : navigationGatedHoles (chartShape (d + 1)) κ
        (gradingEquiv b (x + y))
      = navigationGatedHoles (chartShape (d + 1)) κ (gradingEquiv b x)
        + navigationGatedHoles (chartShape (d + 1)) κ (gradingEquiv b y) := by
    funext i
    simp [navigationGatedHoles, map_add, mul_add, Pi.add_apply]
  unfold navigationGatedChart
  rw [h, map_add]

/-- The gated chart operator obeys the scalar law. -/
theorem navigationGatedChart_smul {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (κ : Fin (d + 1) → ℚ) (q : ℚ) (x : ClassicalHodgeFiber V H p) :
    navigationGatedChart b κ (q • x)
      = q • navigationGatedChart b κ x := by
  have h : navigationGatedHoles (chartShape (d + 1)) κ
        (gradingEquiv b (q • x))
      = q • navigationGatedHoles (chartShape (d + 1)) κ (gradingEquiv b x) := by
    funext i
    simp only [navigationGatedHoles, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  unfold navigationGatedChart
  rw [h, map_smul]

/-- The all-on navigation constant is the identity at the chart (the
owner's `navigationGatedHoles_one`, V3 :488-492, through the grading). -/
theorem navigationGatedChart_one {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (x : ClassicalHodgeFiber V H p) :
    navigationGatedChart b (fun _ => 1) x = x := by
  simp [navigationGatedChart, navigationGatedHoles_one,
    LinearEquiv.symm_apply_apply]

/-- The all-off navigation constant extinguishes the chart's graded signal
(the owner's `navigationGatedHoles_zero`, V3 :496-500). -/
theorem navigationGatedChart_zero {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (x : ClassicalHodgeFiber V H p) :
    navigationGatedChart b (fun _ => 0) x = 0 := by
  simp [navigationGatedChart, navigationGatedHoles_zero, map_zero]

/-! ## §4 THE VACUUM — dead charts grade by the zero-hole shape -/

/-- **THE VACUUM GRADING.**  A dead chart (subsingleton fiber — the C-1
left disjunct, the registry's dead stratum) grades by the owner's
ZERO-HOLE world `emptyShape` (waves/GSTNCohomology.lean:83-86): the
trivial module grades the trivial fiber, through the bijective zero map
(the `Fin.elim0` vacuum collapse).  Every dead cell of the registry is a
vacuum-graded chart. -/
theorem vacuum_grading
    (hsub : Subsingleton (ClassicalHodgeFiber V H p)) :
    Nonempty (ClassicalHodgeFiber V H p ≃ₗ[ℚ] HoleCoordinates emptyShape) := by
  haveI : Subsingleton (ClassicalHodgeFiber V H p) := hsub
  refine ⟨LinearEquiv.ofBijective
    (0 : ClassicalHodgeFiber V H p →ₗ[ℚ] HoleCoordinates emptyShape)
    ⟨?_, ?_⟩⟩
  · intro a b _
    exact Subsingleton.elim a b
  · intro v
    refine ⟨0, ?_⟩
    funext i
    exact Fin.elim0 i

/-! ## §5 THE DICHOTOMY AND THE C-1 UPGRADE -/

/-- **THE PACKET-TO-GRADING DICHOTOMY.**  The C-1 packet disjunction
(dead subsingleton ∨ live finite basis) upgrades to the N-cohomology
grading disjunction: a dead chart grades by the vacuum shape, a live
chart grades by its chart shape.  The packet-receipt becomes the
cohomological grading. -/
theorem chart_grading_dichotomy
    (h : Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p))) :
    Nonempty (ClassicalHodgeFiber V H p ≃ₗ[ℚ] HoleCoordinates emptyShape) ∨
      ∃ d : Nat, Nonempty (ClassicalHodgeFiber V H p
        ≃ₗ[ℚ] HoleCoordinates (chartShape (d + 1))) := by
  rcases h with hsub | hb
  · exact Or.inl (vacuum_grading hsub)
  · obtain ⟨d, hb'⟩ := hb
    obtain ⟨b⟩ := hb'
    exact Or.inr ⟨d, ⟨gradingEquiv b⟩⟩

/-- **THE NAMED UPGRADE OF HYPOTHESIS C-1: THE CANONICAL CHART GRADING.**
At EVERY chart `(V, p)` of the record's family, the fiber is
vacuum-graded (dead) or chart-graded (live): exactly the grading shape
that hypothesis C-1 (`canonical_fiber_finiteness`,
GSTUniversalGenuineClosure.lean:237-241) supplies in packet form.  This is
the record-level grading gate: a Prop, named, never discharged at
arbitrary `V` by construction here — it is the graded reading of the
packet gate. -/
def canonical_chart_grading (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    Nonempty (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p
      ≃ₗ[ℚ] HoleCoordinates emptyShape) ∨
    ∃ d : Nat, Nonempty (ClassicalHodgeFiber V
      (canonicalGenuineFamilyOf inp V) p
      ≃ₗ[ℚ] HoleCoordinates (chartShape (d + 1)))

/-- **THE C-1 PACKET GATE UPGRADES TO THE N-COHOMOLOGY GRADING.**  The
registry's packet-receipt hypothesis C-1, taken as `hC1`, IS the
cohomological grading at every chart of the record's family — the graded
form the packets organize but never state. -/
theorem canonical_chart_grading_of_fiber_finiteness
    (inp : ClassicalG0Inputs)
    (hC1 : canonical_fiber_finiteness inp) :
    canonical_chart_grading inp :=
  fun V p => chart_grading_dichotomy (hC1 V p)

/-- **THE RECORD'S DEAD CHARTS ARE VACUUM-GRADED.**  The registry's
`m3Frontier_closed_of_dead_record` premise (degree-`2p` cohomology
subsingleton at the record's analytification) grades the canonical cell by
the vacuum shape — the dead column of the frontier, in graded form. -/
theorem canonical_vacuum_of_dead_record (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hsub : Subsingleton
      (RationalSingularCohomology (inp.analytification V) (2 * p))) :
    Nonempty (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p
      ≃ₗ[ℚ] HoleCoordinates emptyShape) := by
  haveI hsub' : Subsingleton (RationalSingularCohomology
      (canonicalGenuineFamilyOf inp V).analytification (2 * p)) := by
    rw [canonicalGenuineFamilyOf_analytification]
    exact hsub
  exact vacuum_grading
    (fiber_subsingleton_of_subsingleton_cohomology hsub')

/-! ## §6 THE HC CHANNEL LAW — the registry's cells decompose channel by channel -/

/-- **THE HC CHANNEL LAW.**  The registry's landed cell form
`HCCellClosed V H p` (`AlgebraicHodgeSubspace V H p = ⊤`,
GSTConstructibleHCRegistry.lean:131-133) decomposes through the grading: the
cell is closed exactly when EVERY graded packet channel of the chart is an
algebraic Hodge class.  Forward: a closed cell swallows each packet
channel.  Backward: the graded decomposition (grading law 3) re-assembles
the fiber from algebraic channels, and a submodule holding every channel
holds everything.  This is the grading law the registry's packet-receipts
organize without stating. -/
theorem hcCellClosed_iff_all_channels_algebraic {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    HCCellClosed V H p ↔
      ∀ i : Fin (d + 1), b i ∈ AlgebraicHodgeSubspace V H p := by
  constructor
  · intro hcell i
    have htop : AlgebraicHodgeSubspace V H p = ⊤ := hcell
    rw [htop]
    exact Submodule.mem_top
  · intro hch
    apply top_unique
    intro x _
    rw [← grading_decomposition b x]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hch i)

/-- The graded reading of the registry's identification seam: when the
record's datum at `V` identifies with a datum `H` carrying the packet, the
record's chart grades by the chart shape (the transport is free; the
identification is the M1 debt — the registry's own seam form). -/
theorem canonical_chartGrading_of_identification
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (H' : HodgeBigradedBettiData V) (p : Nat)
    (hid : canonicalGenuineFamilyOf inp V = H')
    (h : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V H' p))) :
    ∃ d : Nat, Nonempty (ClassicalHodgeFiber V
      (canonicalGenuineFamilyOf inp V) p
      ≃ₗ[ℚ] HoleCoordinates (chartShape (d + 1))) := by
  subst hid
  obtain ⟨d, hb⟩ := h
  obtain ⟨b⟩ := hb
  exact ⟨d, ⟨gradingEquiv b⟩⟩

/-- The identification seam's HC channel law: a closed cell at the
identified datum makes every graded channel of the record's chart
algebraic. -/
theorem canonical_channels_algebraic_of_identification
    (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (H' : HodgeBigradedBettiData V) (p : Nat) (d : Nat)
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H' p))
    (hid : canonicalGenuineFamilyOf inp V = H')
    (hcell : HCCellClosed V H' p) :
    ∀ i : Fin (d + 1),
      (hid.symm ▸ b i : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) ∈ AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p := by
  subst hid
  exact (hcCellClosed_iff_all_channels_algebraic b).mp hcell

/-! ## §7 THE REGISTRY CENSUS — the grading constructed at the landed rows -/

/-- **ROW 0 (every empty chart, every datum).**  The empty chart's fiber is
subsingleton by `GSTEmptyChartLaw`, so the whole row grades by the vacuum
shape. -/
theorem emptyChart_vacuum (V : SmoothProjectiveComplexScheme)
    (hV : IsEmpty (ComplexPoint V)) (H' : HodgeBigradedBettiData V)
    (p : Nat) :
    Nonempty (ClassicalHodgeFiber V H' p ≃ₗ[ℚ] HoleCoordinates emptyShape) :=
  vacuum_grading
    (GSTEmptyChartLaw.classicalHodgeFiber_subsingleton_of_empty_chart
      hV H' p)

/-- **ROW 1 (the finite-point worlds, every weight).**  The kernel-green
C-1 discharge at the finite-point world
(`GSTBettiFinitenessGate.fiber_finiteness_at_finite_point_world`)
upgrades to the grading dichotomy at every weight of the row. -/
theorem finitePoint_chart_grading (N : ℕ) [NeZero N] (p : Nat) :
    Nonempty (ClassicalHodgeFiber (finitePointWorld N)
      (finitePointHodgeData N) p ≃ₗ[ℚ] HoleCoordinates emptyShape) ∨
    ∃ d : Nat, Nonempty (ClassicalHodgeFiber (finitePointWorld N)
      (finitePointHodgeData N) p
      ≃ₗ[ℚ] HoleCoordinates (chartShape (d + 1))) :=
  chart_grading_dichotomy (fiber_finiteness_at_finite_point_world N p)

/-- **ROW 1 (the dead weights of the finite-point worlds).**  The positive
weights of the finite-point row are dead, so they grade by the vacuum
shape. -/
theorem finitePoint_pos_vacuum (N : ℕ) [NeZero N] (p : Nat) (hp : 0 < p) :
    Nonempty (ClassicalHodgeFiber (finitePointWorld N)
      (finitePointHodgeData N) p ≃ₗ[ℚ] HoleCoordinates emptyShape) :=
  vacuum_grading (GSTFinitePointHodgeData.deadFiber_subsingleton N p hp)

/-- **ROW 2, WEIGHT 0 — THE LIVE LINE CHART GRADED.**  The corpus's
explicit component basis `lineZeroBasis M ω`
(GSTFiniteLineChartBasis.lean:513-519) grades the weight-`0` chart: the
`M` independent component channels of the line chart are the chart's
N-cohomology holes. -/
theorem finiteLine_zero_grading (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    Nonempty (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0
      ≃ₗ[ℚ] HoleCoordinates (chartShape (M - 1 + 1))) :=
  ⟨gradingEquiv (lineZeroBasis M ω)⟩

/-- **ROW 2, WEIGHT 1 — THE FIRST LIVE POSITIVE CHART GRADED.**  Under the
liveness fence, the corpus's point-class basis `lineOneBasis M ω hω`
(GSTFiniteLineChartBasis.lean:480-487) grades the weight-`1` chart: the
`M` point-class channels are the chart's N-cohomology holes. -/
theorem finiteLine_one_grading (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hω : ω ≠ 0) :
    Nonempty (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 1
      ≃ₗ[ℚ] HoleCoordinates (chartShape (M - 1 + 1))) :=
  ⟨gradingEquiv (lineOneBasis M ω hω)⟩

/-- **ROW 2 (the dead weights of the line world).**  Every weight `≥ 2` of
the line row grades by the vacuum shape. -/
theorem finiteLine_dead_vacuum (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : Nat) (hp : 1 < p) :
    Nonempty (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) p
      ≃ₗ[ℚ] HoleCoordinates emptyShape) :=
  vacuum_grading (lineDeadFiber_subsingleton M ω p hp)

/-- **ROW 2, WEIGHT 0 — THE CELL RECEIPT AS A CHANNEL LAW.**  The
registry's closed weight-`0` cell reads channel by channel: every
component channel of the line chart is an algebraic Hodge class. -/
theorem finiteLine_zero_channels_algebraic (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ∀ i : Fin (M - 1 + 1), (lineZeroBasis M ω) i ∈
      AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 0 :=
  (hcCellClosed_iff_all_channels_algebraic (lineZeroBasis M ω)).mp
    (finiteLine_zero_hcCellClosed M ω)

/-- **ROW 2, WEIGHT 1 — THE CELL RECEIPT AS A CHANNEL LAW.**  The
registry's closed weight-`1` cell (the point-class span row) reads channel
by channel: every point-class channel of the live chart is an algebraic
Hodge class. -/
theorem finiteLine_one_channels_algebraic (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (hω : ω ≠ 0) :
    ∀ i : Fin (M - 1 + 1), (lineOneBasis M ω hω) i ∈
      AlgebraicHodgeSubspace (finiteLineWorld M) (lineDatum M ω) 1 :=
  (hcCellClosed_iff_all_channels_algebraic (lineOneBasis M ω hω)).mp
    (finiteLine_one_hcCellClosed M ω hω)

/-- **ROW 5 (the dead weights of the twelve-point world).**  Every
positive weight of the twelve-point row grades by the vacuum shape. -/
theorem twelvePoint_pos_vacuum (p : Nat) (hp : 0 < p) :
    Nonempty (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData p
      ≃ₗ[ℚ] HoleCoordinates emptyShape) :=
  vacuum_grading (GSTTwelvePointHodgeData.deadFiber_subsingleton p hp)

/-- **ROW 5, WEIGHT 0 — THE PACKET SEAM.**  The twelve-point weight-`0`
chart is live (rank `12`, the corpus's `zeroFiber_eq_top`); its grading
rides the packet premise — the C-1 basis at that chart is the named seam
(the H⁰ finiteness at the twelve-component carrier).  The grading law is
ready; the packet is the seam. -/
theorem twelvePoint_zero_grading_of_packet (d : ℕ)
    (b : Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0)) :
    Nonempty (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0
      ≃ₗ[ℚ] HoleCoordinates (chartShape (d + 1))) :=
  ⟨gradingEquiv b⟩

/-- **THE CHART-PAIR TENSOR LAW.**  Two graded charts fold causally: the
born product amplitude at the ordered pair of channels is the product of
the two charts' graded amplitudes — the owner's
`doubleCausalHoleTensor_apply` (waves/GSTNCohomologyV3.lean:178-182) at
two chart shapes, by reflexivity. -/
theorem doubleChart_tensor {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    {V' : SmoothProjectiveComplexScheme} {H' : HodgeBigradedBettiData V'}
    {p' : Nat} {e : Nat}
    (b' : Module.Basis (Fin (e + 1)) ℚ (ClassicalHodgeFiber V' H' p'))
    (x : ClassicalHodgeFiber V H p) (y : ClassicalHodgeFiber V' H' p')
    (i : Fin (d + 1)) (j : Fin (e + 1)) :
    doubleCausalHoleTensor (chartShape (d + 1)) (chartShape (e + 1))
      (gradingEquiv b x) (gradingEquiv b' y) (i, j)
      = (gradingEquiv b x) i * (gradingEquiv b' y) j := rfl

/-- **THE FIVE-CARRIER CENSUS PRODUCT.**  The registry's five carriers,
graded at once: the multiplicative channel census of the five-carrier
causal product is the product of the five carriers' hole counts — the
owner's `manyCausalHoleBasis_channelCount`
(waves/GSTNCohomologyV3.lean:235-239) at the registry census arity. -/
theorem registry_census_product (d : Fin 5 → ℕ) :
    Fintype.card (ManyCausalHoleIndex 5 (fun i => chartShape (d i + 1)))
      = ∏ i : Fin 5, (chartShape (d i + 1)).holes :=
  manyCausalHoleBasis_channelCount 5 _

/-- **THE CONSTRUCTIBLE GRADING CENSUS.**  The registry's landed rows,
graded: every empty chart (row 0), every weight of the finite-point row
(row 1, through the kernel-green C-1 discharge), the live line charts at
weights 0 and 1 with their dead weights (row 2), and the dead weights of
the twelve-point row (row 5) all carry the constructed N-cohomology
grading — vacuum at the dead cells, chart shape at the live cells.  This
is `constructible_HC_coverage`'s packet ledger in graded form; the
`NeZero` fences ride as explicit hypotheses. -/
theorem constructible_grading_census :
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
        (p : Nat), IsEmpty (ComplexPoint V) →
      Nonempty (ClassicalHodgeFiber V H p
        ≃ₗ[ℚ] HoleCoordinates emptyShape)) ∧
    (∀ (N : ℕ) (hN : NeZero N) (p : Nat),
      Nonempty (ClassicalHodgeFiber (finitePointWorld N)
        (finitePointHodgeData N) p ≃ₗ[ℚ] HoleCoordinates emptyShape) ∨
      ∃ d : Nat, Nonempty (ClassicalHodgeFiber (finitePointWorld N)
        (finitePointHodgeData N) p
        ≃ₗ[ℚ] HoleCoordinates (chartShape (d + 1)))) ∧
    (∀ (M : ℕ) (hM : NeZero M)
        (ω : singularCohomologyOf (TopCat.of unitSphereType) 2),
      Nonempty (ClassicalHodgeFiber (finiteLineWorld M) (lineDatum M ω) 0
        ≃ₗ[ℚ] HoleCoordinates (chartShape (M - 1 + 1))) ∧
      ∀ (hω : ω ≠ 0), Nonempty (ClassicalHodgeFiber (finiteLineWorld M)
        (lineDatum M ω) 1
        ≃ₗ[ℚ] HoleCoordinates (chartShape (M - 1 + 1))) ∧
      ∀ (p : Nat), 1 < p → Nonempty (ClassicalHodgeFiber (finiteLineWorld M)
        (lineDatum M ω) p ≃ₗ[ℚ] HoleCoordinates emptyShape)) ∧
    (∀ (p : Nat) (hp : 0 < p), Nonempty (ClassicalHodgeFiber twelvePointWorld
      twelvePointHodgeData p ≃ₗ[ℚ] HoleCoordinates emptyShape)) :=
  ⟨fun V H' p hV => emptyChart_vacuum V hV H' p,
    fun N hN p => @finitePoint_chart_grading N hN p,
    fun M hM ω => ⟨@finiteLine_zero_grading M hM ω,
      fun hω => ⟨@finiteLine_one_grading M hM ω hω,
        fun p hp => @finiteLine_dead_vacuum M hM ω p hp⟩⟩,
    fun p hp => twelvePoint_pos_vacuum p hp⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check chartShape
#check chartShape_holes
#check chartShape_holeCoordinates
#check chartShape_channel_embedding
#check chart_independentHoleBasis_reconstruct
#check chart_independentHoleBasis_coefficients_unique
#check chart_channelCount
#check chart_towerHoleCoefficients
#check chart_navigationGatedHoles_one
#check chart_navigationGatedHoles_zero
#check chart_navigationGatedHoleBasis_reconstruct
#check gradingEquiv
#check grading_reconstruct
#check grading_coordinates
#check grading_decomposition
#check grading_packet_coefficients_unique
#check grading_channel_count
#check gradedChannel
#check gradedChannel_eq
#check grading_channel_readout
#check navigationGatedChart
#check navigationGatedChart_readout
#check navigationGatedChart_add
#check navigationGatedChart_smul
#check navigationGatedChart_one
#check navigationGatedChart_zero
#check vacuum_grading
#check chart_grading_dichotomy
#check canonical_chart_grading
#check canonical_chart_grading_of_fiber_finiteness
#check canonical_vacuum_of_dead_record
#check hcCellClosed_iff_all_channels_algebraic
#check canonical_chartGrading_of_identification
#check canonical_channels_algebraic_of_identification
#check emptyChart_vacuum
#check finitePoint_chart_grading
#check finitePoint_pos_vacuum
#check finiteLine_zero_grading
#check finiteLine_one_grading
#check finiteLine_dead_vacuum
#check finiteLine_zero_channels_algebraic
#check finiteLine_one_channels_algebraic
#check twelvePoint_pos_vacuum
#check twelvePoint_zero_grading_of_packet
#check doubleChart_tensor
#check registry_census_product
#check constructible_grading_census

#print axioms chart_independentHoleBasis_reconstruct
#print axioms chart_independentHoleBasis_coefficients_unique
#print axioms chart_channelCount
#print axioms chart_towerHoleCoefficients
#print axioms chart_navigationGatedHoles_one
#print axioms chart_navigationGatedHoleBasis_reconstruct
#print axioms grading_reconstruct
#print axioms grading_coordinates
#print axioms grading_decomposition
#print axioms grading_packet_coefficients_unique
#print axioms grading_channel_count
#print axioms gradedChannel_eq
#print axioms grading_channel_readout
#print axioms navigationGatedChart_readout
#print axioms navigationGatedChart_add
#print axioms navigationGatedChart_smul
#print axioms navigationGatedChart_one
#print axioms navigationGatedChart_zero
#print axioms vacuum_grading
#print axioms chart_grading_dichotomy
#print axioms canonical_chart_grading_of_fiber_finiteness
#print axioms canonical_vacuum_of_dead_record
#print axioms hcCellClosed_iff_all_channels_algebraic
#print axioms canonical_chartGrading_of_identification
#print axioms canonical_channels_algebraic_of_identification
#print axioms emptyChart_vacuum
#print axioms finitePoint_chart_grading
#print axioms finitePoint_pos_vacuum
#print axioms finiteLine_zero_grading
#print axioms finiteLine_one_grading
#print axioms finiteLine_dead_vacuum
#print axioms finiteLine_zero_channels_algebraic
#print axioms finiteLine_one_channels_algebraic
#print axioms twelvePoint_pos_vacuum
#print axioms twelvePoint_zero_grading_of_packet
#print axioms doubleChart_tensor
#print axioms registry_census_product
#print axioms constructible_grading_census

end GSTNCohomologyGradingAtCharts

end -- noncomputable section
