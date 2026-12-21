/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTFinitePointCapacityAssembly
import GSTBettiFinitenessGate
import GSTTwelvePointFoldWord

/-!
# THE CHART-HC CERTIFICATION AT THE TWO POINT CHARTS

R6-D07 — the chart-HC kill (the M3 debt row) at the FINITE-POINT and
TWELVE-POINT charts: the Hodge statement at each point chart, certified by
the corpus's own closure-gates engine.

## The certification engine (§0) — the corpus's own, melted to one chart

`hodge_of_closure_gates` (`GSTUniversalClosureHodgeSubsumption.lean:266-271`)
certifies that the two chart-level closure gates C-1 + C-2 of the universal
assembly imply the canonical family's `BigradedBettiHodgeStatement` — the
composition `universal_GSTHypothesis_of_inputs` + `universal_Stage2G_of_inputs`
at the family level.  This module melts that engine to a SINGLE chart
`(V, H)`: the two gates are restated verbatim at one datum

* `chart_fiber_finiteness V H` — C-1 at one chart (the exact statement shape
  of `canonical_fiber_finiteness`, `GSTUniversalGenuineClosure.lean:237-241`,
  with the canonical datum replaced by the chart's own `H`);
* `chart_live_discharge V H` — C-2 at one chart (the exact statement shape
  of `canonical_live_chart_discharge`, `GSTUniversalGenuineClosure.lean:277-287`);

and the engine chain is the corpus's own battery + landing, per chart:

* `chart_orbitLaw_of_closure_gates` — the body of the master assembly
  `universal_GSTHypothesis_of_inputs` (`GSTUniversalGenuineClosure.lean:392-399`)
  at one chart: dead chart → the BBHS dead branch
  `exists_cyclic_certificate_of_subsingleton_fiber`; monogenic chart →
  `exists_cyclic_certificate_of_monogenic_chart`; live capacity chart → the
  fired engine `originalX_cyclic_of_cardinal_capacity`;
* `chart_everyHodgeClass_of_closure_gates` — `exactHodge_of_one_GST_fold_orbit`
  (the orbit-core conditional, the per-chart form of `everyHodgeClass_of_closure_gates`);
* `chart_bigradedBettiHodge_of_closure_gates` — the Stage-2G landing through
  `everyHodgeClassIsRationalAlgebraic_iff_stage2G` (the per-chart form of
  `hodge_of_closure_gates`);
* `chartHodge_of_closure_gates` — the per-slice landing
  (`ChartHodgeStatement`, the p-slice of the bigraded statement).

## The gate receipts (§2, §3-§4) — the point charts

* FINITE-POINT (`finitePointWorld N`, every `N ≠ 0`): C-1 is the
  kernel-green Betti-finiteness row
  `GSTBettiFinitenessGate.fiber_finiteness_at_finite_point_world`; C-2's
  weight-`0` branch is the kernel-green live-capacity row
  `GSTFinitePointCapacityAssembly.finitePoint_liveCapacityChart` (the derived
  capacity configuration at the genuine datum), and the dead weights vacuously
  carry no `Fin (d+1)` packet (a subsingleton fiber carries no such basis).
* TWELVE-POINT (`twelvePointWorld`): C-1's weight-`0` leg is the Betti
  master reduction fired through the corpus `H⁰` iso `twelvePointCohomologyIso`
  (the exact mirror of the kernel-green finite-point row,
  `GSTBettiFinitenessGate.lean:186-195`); C-2's weight-`0` branch is DERIVED
  here: the twelve-point point-class basis of the live rank-12 weight-`0`
  fiber, the eleven genuine off-diagonal point-pair letters
  (`GSTTwelvePointFoldWord.pointPairLetter`, the twelve-point twins of the
  capacity assembly's letters), the successor-fold operator supply
  (the mirror of `GSTFinitePointCapacityAssembly.coreSuccessorFold_mem_span`),
  the chart-level Hodge statement by the mass-map decomposition (the mirror
  of `coreChartHodge` — every `H⁰` vector is its own coordinate combination
  of the twelve genuine point-class channels: the per-channel algebraicity
  receipts B03's grading law reads channel by channel), and the green
  wave-12 collapse `liveCapacityChart_iff` assembles the full
  `LiveCapacityChart` from the two faces.

The engine is then fired at both charts: the single-fold orbit law, the
elementwise rational Hodge statement, the bigraded Betti-Hodge statement,
and every per-slice `ChartHodgeStatement` — all certified through the gates.

## Seams carried openly

The twelve-point lane is the CI-green ancestor of the finite-point lane; the
wave-42 port discipline keeps the two cones disjoint IN THE REPO'S
REGISTRATION (no lane entry may import `GSTTwelvePoint*`).  This research
module fuses both cones by construction; it is a drop, the registration
command is above this module's pay grade, and the drop's NOTES carry the
registration verdict options.  Zero placeholder gaps, zero
kernel-bridging tactics, zero postulate declarations; expected assumption
set for every `#print axioms` receipt:
`[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTClassicalHodgeExactClayStatement
open GSTStratificationGate
open GSTPersistentHilbertReturn
open GSTCardinalTernaryGeometryReturn
open GSTHypothesisBBHSAssembler
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTBettiFinitenessGate
open GSTFinitePointWorldCarrier
open GSTTwelvePointWorldCarrier
open GSTTwelvePointCohomology
open GSTTwelvePointHodgeData

namespace GSTChartHCPointTwelve

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}

/-! ## §0 The chart-level closure-gates engine -/

/-- **C-1 AT ONE CHART.**  The Betti-finiteness gate of the universal
closure, restated at a single datum: every weight of the chart is either
dead (a subsingleton rational Hodge fiber) or carries a finite `Fin (d+1)`
packet basis.  Verbatim the statement shape of
`canonical_fiber_finiteness` (`GSTUniversalGenuineClosure.lean:237-241`),
with the canonical datum melted to the chart's own `H`. -/
def chart_fiber_finiteness
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat,
    Subsingleton (ClassicalHodgeFiber V H p) ∨
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V H p))

/-- **C-2 AT ONE CHART.**  The live-chart discharge gate of the universal
closure, restated at a single datum: at every packet-bearing weight, the
chart is monogenic (the class of ONE genuine native cycle generates the
fiber) or carries the full cardinal capacity configuration
`LiveCapacityChart`.  Verbatim the statement shape of
`canonical_live_chart_discharge` (`GSTUniversalGenuineClosure.lean:277-287`),
with the canonical datum melted to the chart's own `H`. -/
def chart_live_discharge
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ (p : Nat)
    (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V H p))),
    (∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p) ∧
      ∀ x : RationalSingularCohomology H.analytification (2 * p),
        x ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
        ∃ r : ℚ, x = r • H.cycleClass p Z) ∨
    LiveCapacityChart V H p

/-- **THE CHART-LEVEL ASSEMBLY.**  The two chart gates imply the single-fold
orbit law at that chart — the body of the master assembly
`universal_GSTHypothesis_of_inputs` (`GSTUniversalGenuineClosure.lean:392-399`)
melted to one chart: the dead leg by the BBHS dead branch, the monogenic leg
by the empty-word seed mirror, the live leg by the fired
capacity-⇒-sources engine. -/
theorem chart_orbitLaw_of_closure_gates
    (hC1 : chart_fiber_finiteness V H)
    (hC2 : chart_live_discharge V H) :
    NativeGSTSingleFoldOrbitLaw V H := by
  intro p
  rcases hC1 p with hsub | hbasis
  · exact exists_cyclic_certificate_of_subsingleton_fiber hsub
  · rcases hC2 p hbasis with hmono | hcap
    · obtain ⟨Z, hZ, hgen⟩ := hmono
      exact exists_cyclic_certificate_of_monogenic_chart Z hZ hgen
    · obtain ⟨S, J, n, b, U, hdesc, hcap', hT⟩ := hcap
      exact originalX_cyclic_of_cardinal_capacity n J b U hdesc hcap' hT

/-- **THE CHART-LEVEL EXACT HODGE LANDING.**  The two chart gates imply the
elementwise rational Hodge statement at the chart — the per-chart form of
`everyHodgeClass_of_closure_gates`
(`GSTUniversalClosureHodgeSubsumption.lean:276-284`), through the orbit-core
conditional `exactHodge_of_one_GST_fold_orbit`. -/
theorem chart_everyHodgeClass_of_closure_gates
    (hC1 : chart_fiber_finiteness V H)
    (hC2 : chart_live_discharge V H) :
    EveryHodgeClassIsRationalAlgebraic H :=
  exactHodge_of_one_GST_fold_orbit
    (chart_orbitLaw_of_closure_gates hC1 hC2)

/-- **THE CHART-LEVEL STAGE-2G LANDING.**  The two chart gates imply the
bigraded Betti-Hodge statement at the chart — the per-chart melt of the
subsumption engine `hodge_of_closure_gates`
(`GSTUniversalClosureHodgeSubsumption.lean:266-271`): the orbit law through
the orbit-core conditional, then the Stage-2G normal-form equivalence. -/
theorem chart_bigradedBettiHodge_of_closure_gates
    (hC1 : chart_fiber_finiteness V H)
    (hC2 : chart_live_discharge V H) :
    BigradedBettiHodgeStatement V H :=
  (everyHodgeClassIsRationalAlgebraic_iff_stage2G H).mp
    (chart_everyHodgeClass_of_closure_gates hC1 hC2)

/-- **THE PER-SLICE LANDING.**  The two chart gates imply the chart-level
Hodge statement at every weight — the p-slice of the bigraded statement
(`ChartHodgeStatement` is the p-slice of `BigradedBettiHodgeStatement` by its
own definition, `GSTStratificationGate.lean:109-118`). -/
theorem chartHodge_of_closure_gates
    (hC1 : chart_fiber_finiteness V H)
    (hC2 : chart_live_discharge V H) (p : Nat) :
    ChartHodgeStatement V H p := by
  show rationalHodgeSubspace (H.hodgeBigrading p) ≤
      LinearMap.range (H.cycleClass p)
  exact (chart_bigradedBettiHodge_of_closure_gates hC1 hC2) p

/-! ## §1 The dead-weight packet refutation -/

/-- A `Fin (d+1)` packet basis has no zero vector: the repr of a basis
vector is the one-hot Finsupp, never zero.  The general-`d` twin of the
kernel-green one-vector argument `exists_ne_zero_of_fin_one_basis`
(`GSTUniversalClosureHodgeSubsumption.lean:121-130`), same body. -/
theorem basis_apply_ne_zero
    {M : Type*} [AddCommGroup M] [Module ℚ M] {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ M) (i : Fin (d + 1)) :
    b i ≠ 0 := by
  intro h0
  have h1 := b.repr_self i
  rw [h0, LinearEquiv.map_zero] at h1
  have h2 := congrArg (fun f : Fin (d + 1) →₀ ℚ => f i) h1
  simp only [Finsupp.zero_apply, Finsupp.single_eq_same] at h2
  exact zero_ne_one h2

/-- **NO PACKET AT A DEAD WEIGHT.**  A subsingleton fiber carries no
`Fin (d+1)` basis — the packet hypothesis of the C-2 gate is refuted at
every dead weight, so the gate is vacuous there (the twin observation of the
BBHS assembler's header, `GSTHypothesisBBHSAssembler.lean:51-54`). -/
theorem not_exists_basis_of_subsingleton
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    (hsub : Subsingleton M) :
    ¬ ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ M) := by
  rintro ⟨d, ⟨b⟩⟩
  haveI := hsub
  exact basis_apply_ne_zero b ⟨0, by omega⟩ (Subsingleton.elim _ _)

/-! ## §2 The gates at the finite-point chart -/

/-- **C-1 AT THE FINITE-POINT CHART.**  The kernel-green Betti-finiteness
discharge at the `N`-point world, read as the chart-level gate: one
application per weight
(`GSTBettiFinitenessGate.fiber_finiteness_at_finite_point_world`,
`GSTBettiFinitenessGate.lean:186-195`). -/
theorem finitePoint_chart_fiber_finiteness (N : ℕ) [NeZero N] :
    chart_fiber_finiteness (finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) :=
  fun p => GSTBettiFinitenessGate.fiber_finiteness_at_finite_point_world N p

/-- **C-2 AT THE FINITE-POINT CHART.**  At the live weight-`0` chart the
right disjunct is the kernel-green derived capacity configuration
(`GSTFinitePointCapacityAssembly.finitePoint_liveCapacityChart`,
`GSTFinitePointCapacityAssembly.lean:801-803`); at every dead weight the
packet hypothesis is refuted by the cohomology vanishing
(`GSTFinitePointHodgeData.deadFiber_subsingleton`,
`GSTFinitePointHodgeData.lean:426-430`). -/
theorem finitePoint_chart_live_discharge (N : ℕ) [NeZero N] :
    chart_live_discharge (finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, N = M + 1 :=
    ⟨N - 1, by have h0 : 0 < N := Nat.pos_of_neZero N; omega⟩
  subst hM
  intro p hb
  rcases p with _ | q
  · exact Or.inr (GSTFinitePointCapacityAssembly.finitePoint_liveCapacityChart M)
  · exact absurd hb (not_exists_basis_of_subsingleton
      (GSTFinitePointHodgeData.deadFiber_subsingleton (M + 1) (q + 1)
        (Nat.succ_pos q)))

/-- **THE ORBIT LAW AT THE FINITE-POINT CHART, CERTIFIED BY THE GATES.** -/
theorem finitePoint_orbitLaw_of_gates (N : ℕ) [NeZero N] :
    NativeGSTSingleFoldOrbitLaw (finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) :=
  chart_orbitLaw_of_closure_gates
    (finitePoint_chart_fiber_finiteness N)
    (finitePoint_chart_live_discharge N)

/-- **EVERY HODGE CLASS OF THE FINITE-POINT CHART IS RATIONAL ALGEBRAIC,
CERTIFIED BY THE GATES.** -/
theorem finitePoint_everyHodgeClass_of_gates (N : ℕ) [NeZero N] :
    EveryHodgeClassIsRationalAlgebraic
      (GSTFinitePointHodgeData.finitePointHodgeData N) :=
  chart_everyHodgeClass_of_closure_gates
    (finitePoint_chart_fiber_finiteness N)
    (finitePoint_chart_live_discharge N)

/-- **THE BIGRADED BETTI-HODGE STATEMENT AT THE FINITE-POINT CHART,
CERTIFIED BY THE GATES.** -/
theorem finitePoint_bigradedBettiHodge_of_gates (N : ℕ) [NeZero N] :
    BigradedBettiHodgeStatement (finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) :=
  chart_bigradedBettiHodge_of_closure_gates
    (finitePoint_chart_fiber_finiteness N)
    (finitePoint_chart_live_discharge N)

/-- **THE CHART-LEVEL HODGE STATEMENT AT EVERY WEIGHT OF THE FINITE-POINT
CHART, CERTIFIED BY THE GATES.** -/
theorem finitePoint_chartHodge_of_gates (N : ℕ) [NeZero N] (p : Nat) :
    ChartHodgeStatement (finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) p :=
  chartHodge_of_closure_gates
    (finitePoint_chart_fiber_finiteness N)
    (finitePoint_chart_live_discharge N) p

/-- **THE FINITE-POINT CHART-HC PACKAGE.**  The full certification at the
general finite-point chart: the single-fold orbit law, the elementwise
rational Hodge statement, the bigraded Betti-Hodge statement, and every
per-slice chart-level Hodge statement — all through the two gates. -/
theorem finitePoint_chartHC_package (N : ℕ) [NeZero N] :
    NativeGSTSingleFoldOrbitLaw (finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) ∧
    EveryHodgeClassIsRationalAlgebraic
      (GSTFinitePointHodgeData.finitePointHodgeData N) ∧
    BigradedBettiHodgeStatement (finitePointWorld N)
      (GSTFinitePointHodgeData.finitePointHodgeData N) ∧
    ∀ p : Nat,
      ChartHodgeStatement (finitePointWorld N)
        (GSTFinitePointHodgeData.finitePointHodgeData N) p :=
  ⟨finitePoint_orbitLaw_of_gates N,
    finitePoint_everyHodgeClass_of_gates N,
    finitePoint_bigradedBettiHodge_of_gates N,
    finitePoint_chartHodge_of_gates N⟩

/-! ## §3 The twelve-point weight-`0` fiber machinery (the capacity mirror)

The mirror of the corpus's first non-monogenic capacity assembly
(`GSTFinitePointCapacityAssembly.lean:115-318`) at the twelve-point world:
the point-class basis of the live rank-`12` weight-`0` fiber, built from the
corpus `H⁰` iso `twelvePointCohomologyIso` and the twelve-point point-class
equation `zeroCycleClass_point`.  The letters are the twelve-point lane's own
genuine point-pair correspondences (`GSTTwelvePointFoldWord.pointPairLetter`),
whose matrix-unit operators and pointwise realization are kernel-green in
that lane. -/

/-- The genuine point-class channel of the twelve-point chart: the class of
the `i`-th genuine point cycle, a member of the weight-`0` fiber by the
generic degree-`0` top law
(`GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero`,
`GSTFinitePointHodgeData.lean:460-476`). -/
noncomputable def twelvePointPointClass (i : Fin 12) :
    ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 :=
  ⟨zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
      (twelvePointPt i)), by
    show zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (twelvePointPt i)) ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0)
    rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero
      twelvePointHodgeData]
    trivial⟩

/-- **THE POINT-CLASS EQUATION AT THE TWELVE-POINT CHART.**  The `i`-th
channel reads as the `i`-th indicator vector under the corpus `H⁰` iso —
by the lane's own point-class equation
(`GSTTwelvePointHodgeData.zeroCycleClass_point`,
`GSTTwelvePointHodgeData.lean:243-247`). -/
theorem twelvePointPointClass_iso (i : Fin 12) :
    twelvePointCohomologyIso (twelvePointPointClass i).1
      = Pi.single i (1 : ℚ) := by
  show twelvePointCohomologyIso
      (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
        (twelvePointPt i))) = _
  exact zeroCycleClass_point i

/-- The weight-`0` fiber of the twelve-point chart is the coordinate space:
the corpus `H⁰` iso, with membership by the generic degree-`0` top law (the
mirror of `GSTFinitePointCapacityAssembly.coreFiberEquiv`,
`:184-209`). -/
noncomputable def twelvePointFiberEquiv :
    (Fin 12 → ℚ) ≃ₗ[ℚ]
      ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 where
  toFun g := ⟨twelvePointCohomologyIso.symm g, by
    show twelvePointCohomologyIso.symm g ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0)
    rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero
      twelvePointHodgeData]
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

/-- The application bridge of the finite-support structure map (the
capacity assembly's own private bridge, `:230-235`). -/
private theorem equivFun_symm_apply (g : Fin 12 → ℚ) (i : Fin 12) :
    (Finsupp.equivFunOnFinite.symm g) i = g i := by
  first
  | rfl
  | simp [Finsupp.equivFunOnFinite]

/-- The coordinate map of the chart: the fiber read through the `H⁰` iso
and the Finsupp structure of the finite coordinate space (the mirror of
`GSTFinitePointCapacityAssembly.coreBasisRepr`, `:240-265`). -/
noncomputable def twelvePointBasisRepr :
    ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0 →ₗ[ℚ]
      (Fin 12 →₀ ℚ) where
  toFun x := Finsupp.equivFunOnFinite.symm (twelvePointFiberEquiv.symm x)
  map_add' := by
    intro x y
    ext i
    have hlin : twelvePointFiberEquiv.symm (x + y) =
        twelvePointFiberEquiv.symm x + twelvePointFiberEquiv.symm y :=
      twelvePointFiberEquiv.symm.map_add x y
    rw [hlin, equivFun_symm_apply, Pi.add_apply, Finsupp.add_apply,
      equivFun_symm_apply, equivFun_symm_apply]
  map_smul' := by
    intro q x
    ext i
    have hlin : twelvePointFiberEquiv.symm (q • x) =
        q • twelvePointFiberEquiv.symm x :=
      twelvePointFiberEquiv.symm.map_smul q x
    rw [hlin, equivFun_symm_apply, Pi.smul_apply, Finsupp.smul_apply,
      equivFun_symm_apply, RingHom.id_apply]

theorem twelvePointBasisRepr_injective :
    Function.Injective twelvePointBasisRepr := by
  intro x y hxy
  have h : ∀ i : Fin 12,
      (twelvePointBasisRepr x) i = (twelvePointBasisRepr y) i := by
    intro i
    rw [hxy]
  have hfe : twelvePointFiberEquiv.symm x = twelvePointFiberEquiv.symm y :=
    funext h
  calc x = twelvePointFiberEquiv (twelvePointFiberEquiv.symm x) :=
        (twelvePointFiberEquiv.apply_symm_apply x).symm
    _ = twelvePointFiberEquiv (twelvePointFiberEquiv.symm y) := by rw [hfe]
    _ = y := twelvePointFiberEquiv.apply_symm_apply y

theorem twelvePointBasisRepr_surjective :
    Function.Surjective twelvePointBasisRepr := by
  intro g
  refine ⟨twelvePointFiberEquiv (g : Fin 12 → ℚ), ?_⟩
  ext i
  have hsymm : twelvePointFiberEquiv.symm
      (twelvePointFiberEquiv (g : Fin 12 → ℚ))
      = (g : Fin 12 → ℚ) :=
    twelvePointFiberEquiv.symm_apply_apply (g : Fin 12 → ℚ)
  show (Finsupp.equivFunOnFinite.symm
      (twelvePointFiberEquiv.symm
        (twelvePointFiberEquiv (g : Fin 12 → ℚ)))) i = g i
  rw [equivFun_symm_apply, hsymm]

/-- **THE TWELVE-POINT POINT-CLASS BASIS.**  The twelve genuine point-class
channels form a basis of the live rank-`12` weight-`0` fiber — the
anonymous repr-structure constructor of the wave-13 discipline (the mirror
of `GSTFinitePointCapacityAssembly.corePointClassBasis`, `:306-318`). -/
noncomputable def twelvePointPointClassBasis :
    Module.Basis (Fin 12) ℚ
      (ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0) :=
  ⟨LinearEquiv.ofBijective twelvePointBasisRepr
    ⟨twelvePointBasisRepr_injective,
      twelvePointBasisRepr_surjective⟩⟩

/-- **THE `j`-TH BASIS VECTOR IS THE `j`-TH POINT-CLASS CHANNEL** — the
mirror of `corePointClassBasis_apply` (`:324-357`). -/
theorem twelvePointPointClassBasis_apply (j : Fin 12) :
    twelvePointPointClassBasis j = twelvePointPointClass j := by
  have h1 : twelvePointPointClassBasis.repr (twelvePointPointClass j)
      = Finsupp.single j (1 : ℚ) := by
    have hE : twelvePointFiberEquiv.symm (twelvePointPointClass j)
        = Pi.single j (1 : ℚ) :=
      twelvePointPointClass_iso j
    show Finsupp.equivFunOnFinite.symm
        (twelvePointFiberEquiv.symm (twelvePointPointClass j)) = _
    rw [hE]
    ext k
    rw [equivFun_symm_apply, Pi.single_apply, Finsupp.single_apply]
    by_cases hk : k = j
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hbs : twelvePointPointClassBasis.repr.symm (Finsupp.single j (1 : ℚ))
      = twelvePointPointClassBasis j := by
    first
    | rfl
    | exact Module.Basis.repr_symm_apply twelvePointPointClassBasis j
  have hps : twelvePointPointClassBasis.repr.symm (Finsupp.single j (1 : ℚ))
      = twelvePointPointClass j := by
    rw [← h1]
    exact twelvePointPointClassBasis.repr.symm_apply_apply
      (twelvePointPointClass j)
  exact hbs.symm.trans hps

/-- **THE BASIS-READ EQUATION.**  The `j`-th channel of the basis reads as
the `j`-th indicator vector under the corpus `H⁰` iso (the mirror of
`corePointClassBasis_iso`, `:361-371`). -/
theorem twelvePointPointClassBasis_iso (j : Fin 12) :
    twelvePointCohomologyIso (twelvePointPointClassBasis j).1
      = Pi.single j (1 : ℚ) := by
  rw [twelvePointPointClassBasis_apply j]
  exact twelvePointPointClass_iso j

/-- The point-class equation as a rewrite: the implicit-index form of the
lane's `zeroCycleClass_point`, so `rw` assigns the channel index from the
goal (the mechanism of the kernel-green supply row's own
`rw [hterm, zeroCycleClass_point (M+1)]` step,
`GSTFinitePointCapacityAssembly.lean:512`). -/
private theorem iso_pointClass_bridge {i : Fin 12} :
    twelvePointCohomologyIso (zeroCycleClass
      (codimensionPointCycle twelvePointWorld.X 0 (twelvePointPt i)))
      = Pi.single i (1 : ℚ) :=
  zeroCycleClass_point i

/-- **HODGE COMPATIBILITY IS FREE AT THE TWELVE-POINT WEIGHT-`0` CHART** —
the generic degree-`0` top law forces the fiber to be everything, so every
genuine letter is Hodge-compatible (the mirror of
`corePointPairLetter_hodgeCompatible`, `:396-409`). -/
theorem pointPairLetter_hodgeCompatible (r c : Fin 12) :
    (GSTTwelvePointFoldWord.pointPairLetter r c).HodgeCompatible := by
  intro alpha
  rw [GSTFinitePointHodgeData.rationalHodgeSubspace_eq_top_of_degree_zero
    twelvePointHodgeData]
  trivial

/-- The letter's operator value: the cohomological matrix unit read
through the operator of the letter (definitional — the mirror of
`corePointPairLetter_hodgeOp_val`, `:413-423`). -/
theorem pointPairLetter_hodgeOp_val (r c : Fin 12)
    (x : ClassicalHodgeFiber twelvePointWorld twelvePointHodgeData 0) :
    ((GSTTwelvePointFoldWord.pointPairLetter r c).hodgeOperator
        (pointPairLetter_hodgeCompatible r c) x).1
      = GSTTwelvePointFoldWord.matrixUnitOp r c x.1 := rfl

/-- **(iii) THE SUCCESSOR-FOLD OPERATOR SUPPLY AT THE TWELVE-POINT CHART.**
The nilpotent successor fold on the point-class basis is the finite sum of
the eleven genuine off-diagonal point-pair letters' Hodge operators — the
twelve-point mirror of the corpus's first supply-membership theorem at rank
`≥ 2` (`GSTFinitePointCapacityAssembly.coreSuccessorFold_eq_letterSum`,
`:431-541`), through the lane's own matrix-unit point-class law
(`GSTTwelvePointFoldWord.matrixUnitOp_pointClass`, `:709-742`). -/
theorem twelvePointSuccessorFold_eq_letterSum :
    successorFold 11 twelvePointPointClassBasis
        twelvePointPointClassBasis.coord
      = ∑ i : Fin 11, ((GSTTwelvePointFoldWord.pointPairLetter
          ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).hodgeOperator
        (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
          ⟨i.val, by omega⟩)) := by
  refine Module.Basis.ext twelvePointPointClassBasis (fun j => ?_)
  have hdual : ∀ i k : Fin 12,
      twelvePointPointClassBasis.coord i (twelvePointPointClassBasis k)
        = if i = k then 1 else 0 := by
    intro i k
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  have hfold := successorFold_generator 11 twelvePointPointClassBasis
    twelvePointPointClassBasis.coord hdual j
  rw [hfold, LinearMap.sum_apply]
  have hbj : (twelvePointPointClassBasis j).1
      = zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
          (twelvePointPt j)) := by
    rw [twelvePointPointClassBasis_apply j]
    -- WAVE 29 (run-323 :560:32, unsolved goals): the basis-vector pin leaves
    -- the channel read `↑(twelvePointPointClass j)`; the channel's own first
    -- field IS the class by delta+iota (`twelvePointPointClass`, :343-352),
    -- so the residual equation closes at default transparency — where rw's
    -- trailing reducible-rfl could not (the run-323 leftover goal, verbatim
    -- `↑(twelvePointPointClass j) = zeroCycleClass (codimensionPointCycle
    -- twelvePointWorld.X 0 (twelvePointPt j))`).
    rfl
  have hval : ∀ i : Fin 11,
      (((GSTTwelvePointFoldWord.pointPairLetter
          ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).hodgeOperator
        (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
          ⟨i.val, by omega⟩)
        (twelvePointPointClassBasis j))).1
      = if i.val = j.val then
          zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
            (twelvePointPt ⟨i.val + 1, by omega⟩))
        else 0 := by
    intro i
    rw [pointPairLetter_hodgeOp_val, hbj]
    apply twelvePointCohomologyIso.injective
    by_cases hiv : i.val = j.val
    · rw [if_pos hiv]
      rw [show twelvePointCohomologyIso
          (GSTTwelvePointFoldWord.matrixUnitOp ⟨i.val + 1, by omega⟩
            ⟨i.val, by omega⟩
            (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
              (twelvePointPt j))))
          = if (⟨i.val, by omega⟩ : Fin 12) = j then
              Pi.single ⟨i.val + 1, by omega⟩ (1 : ℚ) else 0 from
        GSTTwelvePointFoldWord.matrixUnitOp_pointClass
          ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ j]
      have hfi : (⟨i.val, by omega⟩ : Fin 12) = j := by
        apply Fin.ext
        omega
      rw [if_pos hfi]
      exact (zeroCycleClass_point ⟨i.val + 1, by omega⟩).symm
    · rw [if_neg hiv]
      rw [show twelvePointCohomologyIso
          (GSTTwelvePointFoldWord.matrixUnitOp ⟨i.val + 1, by omega⟩
            ⟨i.val, by omega⟩
            (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
              (twelvePointPt j))))
          = if (⟨i.val, by omega⟩ : Fin 12) = j then
              Pi.single ⟨i.val + 1, by omega⟩ (1 : ℚ) else 0 from
        GSTTwelvePointFoldWord.matrixUnitOp_pointClass
          ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ j]
      have hfi : (⟨i.val, by omega⟩ : Fin 12) ≠ j := by
        intro hcon
        apply hiv
        have hvalconv := congrArg Fin.val hcon
        simpa using hvalconv
      rw [if_neg hfi]
      exact twelvePointCohomologyIso.map_zero.symm
  by_cases hj : j.val + 1 < 11 + 1
  · rw [dif_pos hj]
    apply twelvePointFiberEquiv.symm.injective
    have hLread : twelvePointFiberEquiv.symm
        (twelvePointPointClassBasis ⟨j.val + 1, hj⟩)
        = Pi.single ⟨j.val + 1, hj⟩ (1 : ℚ) := by
      show twelvePointCohomologyIso
          (twelvePointPointClassBasis ⟨j.val + 1, hj⟩).1 = _
      exact twelvePointPointClassBasis_iso ⟨j.val + 1, hj⟩
    have hRread : twelvePointFiberEquiv.symm
        (∑ i : Fin 11, ((GSTTwelvePointFoldWord.pointPairLetter
            ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).hodgeOperator
          (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
            ⟨i.val, by omega⟩)
          (twelvePointPointClassBasis j)))
        = Pi.single ⟨j.val + 1, hj⟩ (1 : ℚ) := by
      rw [map_sum]
      show ∑ i : Fin 11, twelvePointCohomologyIso
          (((GSTTwelvePointFoldWord.pointPairLetter
            ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).hodgeOperator
          (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
            ⟨i.val, by omega⟩)
          (twelvePointPointClassBasis j))).1 = _
      rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin 11)]
      · have hterm := hval ⟨j.val, by omega⟩
        rw [if_pos rfl] at hterm
        rw [hterm, iso_pointClass_bridge]
      · intro i _ hne
        have hne' : i.val ≠ j.val := by
          intro hcon
          apply hne
          apply Fin.ext
          omega
        have hz := hval i
        rw [if_neg hne'] at hz
        rw [hz]
        exact twelvePointCohomologyIso.map_zero
      · intro hcon
        exact absurd (Finset.mem_univ _) hcon
    rw [hLread, hRread]
  · rw [dif_neg hj]
    apply twelvePointFiberEquiv.symm.injective
    rw [twelvePointFiberEquiv.symm.map_zero, map_sum]
    rw [Finset.sum_eq_zero]
    intro i _
    have hiv : i.val ≠ j.val := by omega
    have hz := hval i
    rw [if_neg hiv] at hz
    show twelvePointCohomologyIso
        (((GSTTwelvePointFoldWord.pointPairLetter
          ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩).hodgeOperator
        (pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
          ⟨i.val, by omega⟩)
        (twelvePointPointClassBasis j))).1 = _
    rw [hz]
    exact twelvePointCohomologyIso.map_zero

/-- **THE SUPPLY-MEMBERSHIP ROW.**  The successor fold lies in the span of
the Hodge-compatible realized letters' operators — the finite sum of the
eleven genuine off-diagonal letters (the mirror of
`coreSuccessorFold_mem_span`, `:546-565`). -/
theorem twelvePointSuccessorFold_mem_span :
    successorFold 11 twelvePointPointClassBasis
        twelvePointPointClassBasis.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence twelvePointWorld
            twelvePointHodgeData 0 // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  rw [twelvePointSuccessorFold_eq_letterSum]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    (Set.mem_range_self (⟨GSTTwelvePointFoldWord.pointPairLetter
        ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩,
      pointPairLetter_hodgeCompatible ⟨i.val + 1, by omega⟩
        ⟨i.val, by omega⟩⟩ :
      {r : RealizedFiniteClosedCorrespondence twelvePointWorld
          twelvePointHodgeData 0 // r.HodgeCompatible}))

/-- **THE CHART-LEVEL HODGE STATEMENT AT THE TWELVE-POINT WEIGHT-`0` CHART.**
Every rational Hodge class of the live rank-`12` chart is the class of a
genuine codimension-`0` cycle: the mass-map decomposition — every `H⁰`
vector is its own coordinate combination of the twelve genuine point-class
channels, each channel itself the class of one genuine point cycle (the
per-channel algebraicity receipts, channel by channel — the mirror of
`coreChartHodge`, `:566-608`). -/
theorem twelvePointChartHodge_zero :
    ChartHodgeStatement twelvePointWorld twelvePointHodgeData 0 := by
  intro x hx
  refine LinearMap.mem_range.mpr ⟨∑ i,
      twelvePointCohomologyIso x i •
      codimensionPointCycle twelvePointWorld.X 0 (twelvePointPt i), ?_⟩
  show twelvePointHodgeData.cycleClass 0 (∑ i,
      twelvePointCohomologyIso x i •
      codimensionPointCycle twelvePointWorld.X 0 (twelvePointPt i)) = x
  -- WAVE 29 (run-323 :701:44, the twelve-point instance-spelling seam —
  -- R05's Family C): the transport `twelvePointHodgeData_cycleClass_zero`
  -- deposits `zeroCycleClass` into a coe whose functor args still spell the
  -- datum field `RationalSingularCohomology twelvePointHodgeData.analytification
  -- (2 * 0)` while `zeroCycleClass` lives at `twelvePointAnalytification 0` —
  -- the run-323 full error prints both instance spellings and the bare
  -- `map_sum` pattern is kabstract-dead at instances transparency.  The green
  -- twin's hoist cure (GSTTwelvePointLawLanding.lean:179-188, the WAVE-19
  -- idiom; the same-class fix as GSTG0BTwelvePoint.lean:385-395): hoist the
  -- sum law as a ground have at the goal's own spelling — the `rw [hsum]` is
  -- purely syntactic, and the have's own `rw [map_sum]` faces the consistent
  -- datum-functor (the clean case, twin `rw [hcl0, map_sum]`,
  -- GSTFinitePointCapacityAssembly.lean:587), the per-point closing rfl
  -- crossing the projection at default transparency.
  have hsum : ∀ g : Fin 12 → codimensionCycles twelvePointWorld.X 0,
      twelvePointHodgeData.cycleClass 0 (∑ i, g i)
        = ∑ i, zeroCycleClass (g i) := by
    intro g
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  rw [hsum]
  apply twelvePointCohomologyIso.injective
  rw [map_sum]
  have hfin : ∑ i : Fin 12,
      (twelvePointCohomologyIso x) i • Pi.single i (1 : ℚ)
      = twelvePointCohomologyIso x := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  calc ∑ i, twelvePointCohomologyIso
          (zeroCycleClass (twelvePointCohomologyIso x i •
            codimensionPointCycle twelvePointWorld.X 0
              (twelvePointPt i)))
      = ∑ i, twelvePointCohomologyIso x i •
          twelvePointCohomologyIso
            (zeroCycleClass (codimensionPointCycle twelvePointWorld.X 0
              (twelvePointPt i))) :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]
    _ = ∑ i, twelvePointCohomologyIso x i •
          Pi.single i (1 : ℚ) :=
          Finset.sum_congr rfl fun i _ => by rw [zeroCycleClass_point]
    _ = twelvePointCohomologyIso x := hfin

/-- **THE DERIVED LIVE CAPACITY CONFIGURATION AT THE TWELVE-POINT CHART.**
The full C-2 capacity configuration, derived from the two faces (the
successor-fold operator supply plus the chart-level Hodge statement) by the
green wave-12 collapse `liveCapacityChart_iff`
(`GSTLiveChartCollapse.lean:147-215`) — the mirror of
`coreLiveCapacityChart`, `:615-625`. -/
theorem twelvePointLiveCapacityChart :
    LiveCapacityChart twelvePointWorld twelvePointHodgeData 0 :=
  (liveCapacityChart_iff twelvePointWorld twelvePointHodgeData 0).mpr
    ⟨11, twelvePointPointClassBasis, twelvePointSuccessorFold_mem_span,
      twelvePointChartHodge_zero⟩

/-! ## §4 The gates at the twelve-point chart -/

/-- **C-1 AT THE TWELVE-POINT CHART.**  The weight-`0` leg is the Betti
master reduction fired through the corpus `H⁰` iso
(`GSTBettiFinitenessGate.fiber_finiteness_of_finite_cohomology` — the exact
mirror of the kernel-green finite-point row,
`GSTBettiFinitenessGate.lean:186-195`); the dead weights are the lane's own
cohomology vanishing (`GSTTwelvePointHodgeData.deadFiber_subsingleton`,
`GSTTwelvePointHodgeData.lean:411-416`). -/
theorem twelvePoint_chart_fiber_finiteness :
    chart_fiber_finiteness twelvePointWorld twelvePointHodgeData := by
  intro p
  rcases p with _ | q
  · refine GSTBettiFinitenessGate.fiber_finiteness_of_finite_cohomology
      (p := 0) ?_
    rw [twelvePointHodgeData_analytification_eq]
    exact LinearEquiv.finiteDimensional twelvePointCohomologyIso.symm
  · exact Or.inl (deadFiber_subsingleton (q + 1) (Nat.succ_pos q))

/-- **C-2 AT THE TWELVE-POINT CHART.**  At the live weight-`0` chart the
right disjunct is the derived capacity configuration of §3; at every dead
weight the packet hypothesis is refuted by the lane's cohomology vanishing. -/
theorem twelvePoint_chart_live_discharge :
    chart_live_discharge twelvePointWorld twelvePointHodgeData := by
  intro p hb
  rcases p with _ | q
  · exact Or.inr twelvePointLiveCapacityChart
  · exact absurd hb (not_exists_basis_of_subsingleton
      (deadFiber_subsingleton (q + 1) (Nat.succ_pos q)))

/-- **THE ORBIT LAW AT THE TWELVE-POINT CHART, CERTIFIED BY THE GATES.**
The closure-gates route to the twelve-point world's law — the capacity
engine at the live weight-`0` chart, the dead branch above. -/
theorem twelvePoint_orbitLaw_of_gates :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld twelvePointHodgeData :=
  chart_orbitLaw_of_closure_gates
    twelvePoint_chart_fiber_finiteness twelvePoint_chart_live_discharge

/-- **EVERY HODGE CLASS OF THE TWELVE-POINT CHART IS RATIONAL ALGEBRAIC,
CERTIFIED BY THE GATES.** -/
theorem twelvePoint_everyHodgeClass_of_gates :
    EveryHodgeClassIsRationalAlgebraic twelvePointHodgeData :=
  chart_everyHodgeClass_of_closure_gates
    twelvePoint_chart_fiber_finiteness twelvePoint_chart_live_discharge

/-- **THE BIGRADED BETTI-HODGE STATEMENT AT THE TWELVE-POINT CHART,
CERTIFIED BY THE GATES.** -/
theorem twelvePoint_bigradedBettiHodge_of_gates :
    BigradedBettiHodgeStatement twelvePointWorld twelvePointHodgeData :=
  chart_bigradedBettiHodge_of_closure_gates
    twelvePoint_chart_fiber_finiteness twelvePoint_chart_live_discharge

/-- **THE CHART-LEVEL HODGE STATEMENT AT EVERY WEIGHT OF THE TWELVE-POINT
CHART, CERTIFIED BY THE GATES.** -/
theorem twelvePoint_chartHodge_of_gates (p : Nat) :
    ChartHodgeStatement twelvePointWorld twelvePointHodgeData p :=
  chartHodge_of_closure_gates
    twelvePoint_chart_fiber_finiteness twelvePoint_chart_live_discharge p

/-- **THE TWELVE-POINT CHART-HC PACKAGE.**  The full certification at the
twelve-point chart: the single-fold orbit law (the closure-gates route, the
capacity engine at the live channel), the elementwise rational Hodge
statement, the bigraded Betti-Hodge statement, and every per-slice
chart-level Hodge statement — all through the two gates. -/
theorem twelvePoint_chartHC_package :
    NativeGSTSingleFoldOrbitLaw twelvePointWorld twelvePointHodgeData ∧
    EveryHodgeClassIsRationalAlgebraic twelvePointHodgeData ∧
    BigradedBettiHodgeStatement twelvePointWorld twelvePointHodgeData ∧
    (∀ p : Nat, ChartHodgeStatement twelvePointWorld twelvePointHodgeData p) :=
  ⟨twelvePoint_orbitLaw_of_gates, twelvePoint_everyHodgeClass_of_gates,
    twelvePoint_bigradedBettiHodge_of_gates, twelvePoint_chartHodge_of_gates⟩

/-! ## Receipts -/

#check chart_fiber_finiteness
#check chart_live_discharge
#check chart_orbitLaw_of_closure_gates
#check chart_everyHodgeClass_of_closure_gates
#check chart_bigradedBettiHodge_of_closure_gates
#check chartHodge_of_closure_gates
#check basis_apply_ne_zero
#check not_exists_basis_of_subsingleton
#check finitePoint_chart_fiber_finiteness
#check finitePoint_chart_live_discharge
#check finitePoint_orbitLaw_of_gates
#check finitePoint_everyHodgeClass_of_gates
#check finitePoint_bigradedBettiHodge_of_gates
#check finitePoint_chartHodge_of_gates
#check finitePoint_chartHC_package
#check twelvePointPointClass
#check twelvePointPointClass_iso
#check twelvePointFiberEquiv
#check twelvePointBasisRepr
#check twelvePointPointClassBasis
#check twelvePointPointClassBasis_apply
#check twelvePointPointClassBasis_iso
#check pointPairLetter_hodgeCompatible
#check pointPairLetter_hodgeOp_val
#check twelvePointSuccessorFold_eq_letterSum
#check twelvePointSuccessorFold_mem_span
#check twelvePointChartHodge_zero
#check twelvePointLiveCapacityChart
#check twelvePoint_chart_fiber_finiteness
#check twelvePoint_chart_live_discharge
#check twelvePoint_orbitLaw_of_gates
#check twelvePoint_everyHodgeClass_of_gates
#check twelvePoint_bigradedBettiHodge_of_gates
#check twelvePoint_chartHodge_of_gates
#check twelvePoint_chartHC_package

#print axioms chart_orbitLaw_of_closure_gates
#print axioms chart_everyHodgeClass_of_closure_gates
#print axioms chart_bigradedBettiHodge_of_closure_gates
#print axioms chartHodge_of_closure_gates
#print axioms basis_apply_ne_zero
#print axioms not_exists_basis_of_subsingleton
#print axioms finitePoint_chart_fiber_finiteness
#print axioms finitePoint_chart_live_discharge
#print axioms finitePoint_orbitLaw_of_gates
#print axioms finitePoint_everyHodgeClass_of_gates
#print axioms finitePoint_bigradedBettiHodge_of_gates
#print axioms finitePoint_chartHodge_of_gates
#print axioms finitePoint_chartHC_package
#print axioms twelvePointPointClass_iso
#print axioms twelvePointBasisRepr_injective
#print axioms twelvePointBasisRepr_surjective
#print axioms twelvePointPointClassBasis_apply
#print axioms twelvePointPointClassBasis_iso
#print axioms pointPairLetter_hodgeCompatible
#print axioms pointPairLetter_hodgeOp_val
#print axioms twelvePointSuccessorFold_eq_letterSum
#print axioms twelvePointSuccessorFold_mem_span
#print axioms twelvePointChartHodge_zero
#print axioms twelvePointLiveCapacityChart
#print axioms twelvePoint_chart_fiber_finiteness
#print axioms twelvePoint_chart_live_discharge
#print axioms twelvePoint_orbitLaw_of_gates
#print axioms twelvePoint_everyHodgeClass_of_gates
#print axioms twelvePoint_bigradedBettiHodge_of_gates
#print axioms twelvePoint_chartHodge_of_gates
#print axioms twelvePoint_chartHC_package

end GSTChartHCPointTwelve

end -- noncomputable section

/-!
MODULE STATUS (R6-D07 — the chart-HC certification at the two point charts).
The M3 debt row's point-chart fragment, killed through the corpus's own
closure-gates engine: the two gates restated at one chart, the master
assembly's own battery melted per chart, the orbit-core conditional and the
Stage-2G normal-form equivalence as the landing, and the gates discharged
at BOTH point charts — the finite-point chart by the kernel-green
Betti-finiteness and live-capacity rows, the twelve-point chart by the
Betti master reduction through the corpus `H⁰` iso plus the DERIVED
capacity configuration (the twelve-point point-class basis, the eleven
genuine off-diagonal letters' successor-fold supply, the mass-map
chart-level Hodge statement, the wave-12 collapse).  ZERO placeholder
tokens, ZERO kernel-bridging tactics, ZERO postulate declarations;
expected assumption set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.

REGISTRATION SEAM (carried openly): this module fuses the finite-point lane
cone (`GSTFinitePointCapacityAssembly` + `GSTBettiFinitenessGate`, both
BUILT-green at f10a30f) with the CI-replayed twelve-point lane
(`GSTTwelvePointFoldWord` + its cone, replayed green [9141-9144/9191]) —
the import-map gate (`scripts/gst-proof/import-map.py:165-171`) forbids
`GSTTwelvePoint*` in LANE-ENTRY cones only; a new spine root is not itself
gated (the survey note at `GSTUniversalGenuineClosure.lean:58-72`).  The
registration command is the orchestrator's hand; the fallback (restate the
twelve-point rows against a twelve-point-lane-local engine, splitting this
drop into two lane-safe drops) is one refactor away — every §3 body is
mirror-self-contained.

(This doc block is anchored on the two post-namespace `#check` receipts
below — a trailing unattached module docstring is not valid Lean 4 syntax.)
-/
#check @GSTChartHCPointTwelve.finitePoint_chartHC_package
#check @GSTChartHCPointTwelve.twelvePoint_chartHC_package
