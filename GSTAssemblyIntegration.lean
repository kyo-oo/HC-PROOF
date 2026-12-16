/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTUniversalGenuineClosure
import GSTFiniteWorldCapacityChart
import GSTChartExactnessFiniteWorld
import GSTBettiFinitenessGate
import GSTWeightZeroGateDischarge

/-!
# X-8 — THE ASSEMBLY INTEGRATION RECORD (the campaign's integration capstone)

The Round-2 source-construction campaign reduced, piece by piece, the frontier
of the universal GST hypothesis at the canonical genuine family
(`GSTHodgeProofSpine.GSTHypothesis (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)`).
This module is the integration record: it connects the campaign's constructed
pieces to the existing master assembly
`GSTUniversalGenuineClosure.universal_GSTHypothesis_of_inputs` and states
EXACTLY what still stands between the branch and that theorem.

## The rows delivered

* §1 `finite_world_chart_status` — at the finite-point world's weight-`0` chart,
  the live branch of the master assembly's chart-status trichotomy
  (`canonical_chart_status`: dead ∨ monogenic ∨ live) is DISCHARGED:
  `LiveCapacityChart (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0` holds,
  conjunct by conjunct
  (`GSTFiniteWorldCapacityChart.finite_world_live_capacity_chart`), and the
  Krylov-cyclic correspondence certificate exists at that chart
  (`GSTFiniteWorldCapacityChart.finite_world_cyclic_certificate`).
* §2 `finite_world_GST_family_row` — the canonical family's single-chart row at
  the finite world: the exact row the master assembly produces at
  `(V, p) := (finitePointWorld (M+1), 0)` on its live branch, assembled from the
  campaign's datum-level chart certificate (this is the corpus row
  `GSTFinitePointCapacityAssembly.canonical_finitePoint_capacity_cyclic`,
  restated at the integration point); `finite_world_orbit_law_row` adds the
  full single-fold orbit law of the canonical family at that world.
* §3 `weight_zero_family_row_of_augmentation` — the weight-`0` single-chart row
  at an ARBITRARY connected carrier, from the campaign's C-0 discharge
  (`GSTWeightZeroGateDischarge.canonical_weight_zero_chart_of_augmentation`).
* §4 THE REMAINING-FRONTIER THEOREM `universal_of_finite_worlds_and_residual`:
  the master assembly's two hypothesis slots packaged with the campaign's
  REDUCED forms —
  hC1 ← per-world Betti finiteness
  (`GSTBettiFinitenessGate.canonical_fiber_finiteness_of_per_world_finiteness`);
  hC2 ← the residual `canonical_live_chart_residual` (at each chart with a
  finite fiber basis: monogenic, or chart-level algebraic-top together with the
  successor-fold operator supply — the reduced shape of
  `canonical_live_chart_discharge` fixed by
  `GSTFiniteWorldCapacityChart.liveCapacityChart_of_algebraic_top_and_supply`
  and `GSTLiveChartCollapse.liveCapacityChart_iff`).  The companion
  `universal_of_per_world_finiteness_hodge_and_supply` displays the same
  frontier as three separated per-world inputs, and
  `finite_world_residual_row` proves the residual HOLDS at the finite-point
  world's weight-`0` chart (the reduced frontier is real, not vacuous).
* §5 THE FRONTIER LEDGER — the exact remaining inputs, each with the module
  that reduced it.

## What stands between the branch and `universal_GSTHypothesis_of_inputs`

Exactly TWO inputs, both displayed in §4:

1. per-world Betti finiteness — `∀ V p, FiniteDimensional ℚ
   (RationalSingularCohomology (inp.analytification V) (2 * p))` (classical);
2. the per-world live-chart residual — at each chart with a finite fiber
   basis: monogenic, or chart-level algebraic-top plus the successor-fold
   operator supply (the Hodge content and the supply).

Standing outside the assembly's hypothesis slots: the four G0 fields of the
input record `inp : ClassicalG0Inputs` (the honest analytification, the Hodge
bigrading, the cycle-class map, the spine laws), and — for the §3 weight-`0`
row — the augmentation leaf.

Every claim below is a one-application composition of kernel-checked corpus
pieces with the campaign's reduction theorems; no new math.  ZERO placeholder
tokens, ZERO kernel-bridging tactics, ZERO new axioms; the expected axiom set
for every `#print axioms` receipt is `[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTHodgeSingleHypothesisConditional
open GSTStratificationGate
open GSTPersistentHilbertReturn
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryGeometryReturn
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointHodgeData
open GSTCanonicalGenuineFamily
open GSTFinitePointCapacityAssembly
open GSTFiniteWorldCapacityChart
open GSTBettiFinitenessGate
open GSTComponentCohomologyZero
open GSTWeightZeroGateDischarge
open GSTChartExactnessFiniteWorld

namespace GSTAssemblyIntegration

/-! ## §1 The finite-world chart status: the live branch discharged -/

/-- **THE LIVE BRANCH OF THE CHART-STATUS TRICHOTOMY, DISCHARGED AT THE
FINITE-POINT WORLD.**  At the weight-`0` chart of the `(M+1)`-point world
(`finitePointWorld (M+1)`; rank `M+1`, a genuinely non-monogenic chart as soon
as `M ≥ 1`), the third branch of the master assembly's chart-status trichotomy
(`GSTUniversalGenuineClosure.canonical_chart_status`: dead ∨ monogenic ∨ live)
is DISCHARGED: the full cardinal capacity configuration
`LiveCapacityChart (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0` holds,
conjunct by conjunct (`GSTFiniteWorldCapacityChart.finite_world_live_capacity_chart`
— the return law `finite_chart_return_law`, the exact capacity count
`finite_chart_capacity_count`, the fold supply `finite_chart_fold_supply`), and
hence the Krylov-cyclic correspondence certificate exists at that chart
(`GSTFiniteWorldCapacityChart.finite_world_cyclic_certificate`, one application
of the green capacity-⇒-sources engine).  One application each; no new math.
At the honest datum the same chart is unconditional
(`GSTFiniteWorldCapacityChart.finitePoint_world_live_capacity_chart_explicit`). -/
theorem finite_world_chart_status (M : ℕ)
    (hbig : ∀ p : Nat, HodgeBigrading
      (RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p)) (2 * p))
    (hcl : ∀ p : Nat, codimensionCycles (finitePointWorld (M+1)).X p →ₗ[ℚ]
      RationalSingularCohomology (finitePointAnalytification (M+1)) (2 * p))
    (hcl0 : hcl 0 = zeroCycleClass (M+1)) :
    LiveCapacityChart (finitePointWorld (M+1)) (fatDatum M hbig hcl) 0 ∧
      ∃ C : RealizedCorrespondenceKrylovCertificate (finitePointWorld (M+1))
        (fatDatum M hbig hcl) 0, C.IsKrylovCyclic :=
  ⟨finite_world_live_capacity_chart M hbig hcl hcl0,
    finite_world_cyclic_certificate M hbig hcl hcl0⟩

/-! ## §2 The canonical family's rows at the finite world -/

/-- **THE CANONICAL FAMILY'S SINGLE-CHART ROW AT THE FINITE WORLD.**  The exact
row the master assembly `universal_GSTHypothesis_of_inputs` produces at
`(V, p) := (finitePointWorld (M+1), 0)` on its live branch: a Krylov-cyclic
correspondence certificate for the CANONICAL family datum
`canonicalGenuineFamilyOf inp (finitePointWorld (M+1))` at weight `0`.  The
assembly is the master assembly's own live-branch extraction
(`obtain ⟨S, J, n, b, U, ..⟩`, then the fired engine): the campaign's
datum-level chart `GSTFiniteWorldCapacityChart.finite_world_live_capacity_chart_of_datum`
supplies the full capacity configuration at the canonical datum (under the
corpus's two input-identification premises — the canonical fields are the
input record's fields by `rfl`), and the green capacity-⇒-sources engine
converts it into the certificate.  The statement is verbatim the corpus row
`GSTFinitePointCapacityAssembly.canonical_finitePoint_capacity_cyclic`. -/
theorem finite_world_GST_family_row (M : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (M+1))
        = finitePointAnalytification (M+1))
    (hgenuine : inp.cycleClass (finitePointWorld (M+1)) 0
        = zeroCycleClassAlong M hA) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) 0,
      C.IsKrylovCyclic := by
  obtain ⟨S, J, n, b, U, hdesc, hcap, hT⟩ :=
    finite_world_live_capacity_chart_of_datum M
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) hA hgenuine
  exact originalX_cyclic_of_cardinal_capacity n J b U hdesc hcap hT

/-- **THE CANONICAL FAMILY'S ORBIT LAW AT THE FINITE WORLD (all weights).**  The
single-fold orbit law `NativeGSTSingleFoldOrbitLaw` of the canonical genuine
family at the whole finite-point world — weight `0` by the fired capacity
engine, the positive weights by the honest vanishing — the corpus row
`GSTFinitePointCapacityAssembly.canonical_finitePoint_orbitLaw`, restated at the
integration point.  This is the single-world instance of
`GSTHypothesis (canonicalGenuineFamilyOf inp)` at `finitePointWorld (M+1)`:
the family law of the master assembly's conclusion, proved at one world. -/
theorem finite_world_orbit_law_row (M : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (M+1))
        = finitePointAnalytification (M+1))
    (hgenuine : inp.cycleClass (finitePointWorld (M+1)) 0
        = zeroCycleClassAlong M hA) :
    NativeGSTSingleFoldOrbitLaw (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) :=
  canonical_finitePoint_orbitLaw M inp hA hgenuine

/-! ## §3 The weight-zero row at a general connected carrier -/

/-- **THE WEIGHT-ZERO SINGLE-CHART ROW AT AN ARBITRARY CONNECTED CARRIER.**  The
C-0 discharge of the campaign (`GSTWeightZeroGateDischarge`): given the
augmentation leaf — the weight-`0` row of the G0-C cycle-class construction —
at every scheme, the weight-`0` chart of the canonical family at every
connected nonempty carrier carries a Krylov-cyclic certificate.  One
application of the campaign's discharge theorem (itself the Green consumer
`canonical_weight_zero_free` fired with the discharged C-0 gate); the
augmentation leaf itself remains the named classical input, and §5 of that
module proves it is independent of the G0-D spine laws. -/
theorem weight_zero_family_row_of_augmentation (inp : ClassicalG0Inputs)
    (haug : ∀ V : SmoothProjectiveComplexScheme,
      componentCohomologyZeroEquiv (inp.analytification V)
        ((canonicalGenuineFamilyOf inp V).cycleClass 0
          (codimensionZeroFundamentalCycle V)) = fun _ => 1)
    (V : SmoothProjectiveComplexScheme)
    (hconn : Subsingleton (ZerothHomotopy ↥(inp.analytification V).space))
    (hne : Nonempty ↥(inp.analytification V).space) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) 0,
      C.IsKrylovCyclic :=
  canonical_weight_zero_chart_of_augmentation inp haug V hconn hne

/-! ## §4 THE REMAINING-FRONTIER THEOREM -/

/-- **THE CAMPAIGN-REDUCED RESIDUAL OF THE C-2 GATE.**  What actually remains
of the live-chart discharge `canonical_live_chart_discharge inp` after the
campaign's reductions: at every chart of the canonical family that carries a
finite fiber basis, EITHER the chart is monogenic (the class of ONE genuine
algebraic cycle generates the fiber), OR the chart-level Hodge statement holds
in its algebraic-top form (`AlgebraicHodgeSubspace V H p = ⊤`, equivalent to
`ChartHodgeStatement V H p` by `chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top`)
AND the successor-fold operator supply holds at some finite basis of the chart.
By `GSTFiniteWorldCapacityChart.liveCapacityChart_of_algebraic_top_and_supply`
the second disjunct assembles into the full `LiveCapacityChart` existential;
by `GSTLiveChartCollapse.liveCapacityChart_iff` nothing weaker suffices.  The
world/label/capacity apparatus of the original C-2 statement is entirely gone:
its exact content is the chart-level Hodge statement plus the supply. -/
def canonical_live_chart_residual (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
    (∃ Z : codimensionCycles V.X p,
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
      ∀ x : RationalSingularCohomology (canonicalGenuineFamilyOf inp V).analytification (2 * p),
        x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
        ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z) ∨
    (AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p = ⊤ ∧
      ∃ (n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
        successorFold n b b.coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
                // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2)))

/-- **THE RESIDUAL IS REAL: IT HOLDS AT THE FINITE-POINT WORLD.**  At the
weight-`0` chart of the canonical family's finite-point world (under the
corpus's two input-identification premises), the residual's second disjunct is
PROVED: the algebraic Hodge subspace is the whole fiber (the chart-level Hodge
statement, through the collapse theorem's forward face) and the successor-fold
supply holds at the point-class basis.  The reduced frontier of §4 is therefore
not vacuous — the campaign's constructed world satisfies it. -/
theorem finite_world_residual_row (M : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (M+1))
        = finitePointAnalytification (M+1))
    (hgenuine : inp.cycleClass (finitePointWorld (M+1)) 0
        = zeroCycleClassAlong M hA) :
    AlgebraicHodgeSubspace (finitePointWorld (M+1))
        (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) 0 = ⊤ ∧
      ∃ (n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber (finitePointWorld (M+1))
          (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) 0)),
        successorFold n b b.coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence (finitePointWorld (M+1))
                (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) 0
                // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2)) := by
  obtain ⟨n, b, hT, hHC⟩ :=
    (liveCapacityChart_iff (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) 0).mp
      (finite_world_live_capacity_chart_of_datum M
        (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) hA hgenuine)
  exact ⟨(chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top (finitePointWorld (M+1))
      (canonicalGenuineFamilyOf inp (finitePointWorld (M+1))) 0).mp hHC, n, b, hT⟩

/-- **THE RESIDUAL IMPLIES THE C-2 GATE.**  The algebraic-top disjunct of the
residual assembles into the full `LiveCapacityChart` existential at each chart
by `GSTFiniteWorldCapacityChart.liveCapacityChart_of_algebraic_top_and_supply`
(one application per chart); the monogenic disjunct passes through unchanged. -/
theorem canonical_live_chart_discharge_of_residual (inp : ClassicalG0Inputs)
    (hres : canonical_live_chart_residual inp) :
    canonical_live_chart_discharge inp := by
  intro V p hb
  rcases hres V p hb with hmono | ⟨hA, n, b, hT⟩
  · exact Or.inl hmono
  · exact Or.inr
      (liveCapacityChart_of_algebraic_top_and_supply V (canonicalGenuineFamilyOf inp V) p
        n b hA hT)

/-- **THE REMAINING-FRONTIER THEOREM.**  The master assembly
`universal_GSTHypothesis_of_inputs` with its two hypothesis slots filled by the
campaign's REDUCED forms:

* `hC1` ← per-world Betti finiteness, through
  `GSTBettiFinitenessGate.canonical_fiber_finiteness_of_per_world_finiteness`
  (the C-1 master reduction);
* `hC2` ← the campaign-reduced live-chart residual
  `canonical_live_chart_residual`, through
  `canonical_live_chart_discharge_of_residual` above (the C-2 collapse
  `liveCapacityChart_iff` plus the explicit-conjunct assembly
  `liveCapacityChart_of_algebraic_top_and_supply`).

Hence the universal GST hypothesis for the canonical genuine family follows
from EXACTLY the two displayed per-world inputs: Betti finiteness (classical)
and the live-chart residual (chart-level Hodge content plus the operator
supply).  The proof is a one-application composition of the corpus assembly
with the campaign's reduction theorems; no new math. -/
theorem universal_of_finite_worlds_and_residual (inp : ClassicalG0Inputs)
    (hper : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      FiniteDimensional ℚ
        (RationalSingularCohomology (inp.analytification V) (2 * p)))
    (hres : canonical_live_chart_residual inp) :
    GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) :=
  universal_GSTHypothesis_of_inputs inp
    (canonical_fiber_finiteness_of_per_world_finiteness inp hper)
    (canonical_live_chart_discharge_of_residual inp hres)

/-- **THE THREE SEPARATED PER-WORLD INPUTS.**  The same frontier with the
residual's two faces displayed as independent per-world hypotheses: (a) Betti
finiteness, (b) at each live chart: monogenic or chart-level algebraic-top,
(c) at each live chart: the successor-fold operator supply at some finite
basis.  Their conjunction repackages into the residual (the monogenic branch
passes through; the algebraic-top branch consumes the supply), so the family
law follows. -/
theorem universal_of_per_world_finiteness_hodge_and_supply (inp : ClassicalG0Inputs)
    (hper : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      FiniteDimensional ℚ
        (RationalSingularCohomology (inp.analytification V) (2 * p)))
    (hhodge : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
      (∃ Z : codimensionCycles V.X p,
        (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
          rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
        ∀ x : RationalSingularCohomology
            (canonicalGenuineFamilyOf inp V).analytification (2 * p),
          x ∈ rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) →
          ∃ r : ℚ, x = r • (canonicalGenuineFamilyOf inp V).cycleClass p Z) ∨
      AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p = ⊤)
    (hsupply : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
      ∃ (n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
        successorFold n b b.coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence V (canonicalGenuineFamilyOf inp V) p
                // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2))) :
    GSTHodgeProofSpine.GSTHypothesis
      (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp) := by
  have hres : canonical_live_chart_residual inp := by
    intro V p hb
    rcases hhodge V p hb with hmono | htop
    · exact Or.inl hmono
    · exact Or.inr ⟨htop, hsupply V p hb⟩
  exact universal_of_finite_worlds_and_residual inp hper hres

/-! ## §5 THE FRONTIER LEDGER

The exact list of what remains between the branch and
`universal_GSTHypothesis_of_inputs` (equivalently, by §4, between the branch and
`GSTHypothesis (canonicalGenuineFamilyOf inp)`), each item with the module that
reduced it.

(a) PER-WORLD BETTI FINITENESS (classical): `∀ V p, FiniteDimensional ℚ
    (RationalSingularCohomology (inp.analytification V) (2 * p))` — the named
    classical input `FiniteBettiNumbersOfSmoothProjectiveCarrier` (GAGA plus a
    finite cell decomposition of the analytic space, or comparison with
    algebraic de Rham cohomology).  REDUCED BY `GSTBettiFinitenessGate`:
    `canonical_fiber_finiteness_of_per_world_finiteness` derives the C-1 gate
    `canonical_fiber_finiteness inp` from it through the master reduction
    `fiber_finiteness_of_finite_cohomology`; the per-world discharges the corpus
    supports are constructed there (the finite-point world at every weight, the
    finite-line world at weights 0 and 1, weight 0 at finite-component worlds).
    This is hypothesis slot 1 of `universal_of_finite_worlds_and_residual`.

(b) CHART-LEVEL ALGEBRAIC-TOP AT EACH WORLD (the Hodge content): at every live
    chart, `AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p = ⊤` —
    equivalently the chart-level Hodge statement `ChartHodgeStatement`
    (`chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top`), the `p`-slice of
    the rational Hodge conjecture.  REDUCED BY `GSTLiveChartCollapse`
    (`liveCapacityChart_iff`: the world/label/capacity apparatus of the C-2
    gate holds EXACTLY when this plus (c) hold — necessity is a theorem there,
    via the capacity-⇒-sources engine and the certificate orbit trap) and by
    `GSTFiniteWorldCapacityChart` (`liveCapacityChart_of_algebraic_top_and_supply`:
    (b) + (c) assemble into the full `LiveCapacityChart` existential).
    DISCHARGED at the finite-point world's weight-`0` chart
    (`GSTFiniteWorldCapacityChart.finite_world_algebraic_top`, and
    `finite_world_residual_row` above at the canonical datum).

(c) THE FOLD SUPPLY: at a finite basis `b` of each live chart,
    `successorFold n b b.coord` lies in the span of the Hodge-compatible
    realized letters' operators.  DISCHARGED at the finite-point world's
    weight-`0` chart by `GSTFiniteWorldCapacityChart.finite_chart_fold_supply`
    (through `coreSuccessorFold_eq_letterSum`: the nilpotent successor fold on
    the point-class basis is the finite sum of the `M` genuine off-diagonal
    point-pair letters' Hodge operators).  This is the second conjunct of
    hypothesis slot 2 of `universal_of_finite_worlds_and_residual`.

(d) THE X-5 RE-POINTING (the integral-lattice producer shape — the
    source-existence architecture): every additive read from the RATIONAL cycle
    group into an `ell`-torsion group vanishes identically
    (`GSTChartExactnessFiniteWorld.rational_source_read_vanishes`; exactness
    there would force `ell = 1`,
    `rational_cycle_group_exactness_forces_trivial_modulus`), so the producer's
    source lattice must be INTEGRAL, with a realization homomorphism into the
    rational cycle group.  CONSTRUCTED at the finite world by
    `GSTChartExactnessFiniteWorld.finite_world_cycle_birth` — the producer fired
    with the exactness a THEOREM (`finite_world_hexact`), not a hypothesis —
    with the canonical-family row `canonical_finiteWorld_cycle_birth`.  All
    producer modules must be read through this re-pointing.

(e) THE SINGLE-LETTER + `hsingle` FRONTIER (the K3 lane): the operator-supply
    demand reduces to ONE non-scalar letter plus the free ring-closure laws
    (`GSTOneLetterFieldGeneration.one_letter_generates_field`: one letter, a
    primitive element, and sector stability force the generated algebra to
    match the whole field on the sector), with the composite-to-single leaf
    `hsingle` (every element of the realized operator algebra is
    single-realized) and the strong field letter
    (`GSTFieldLetterStrong.SKFieldLetterStrong`) as the named inputs; the K3
    instantiation of the letter/seed remains the classical leaf.

Companion row (weight 0, outside the assembly's hypothesis slots): the C-0
gate — the monogenic generator at weight 0 — is discharged from the
augmentation equation by `GSTWeightZeroGateDischarge`
(`canonical_weight_zero_chart_of_augmentation`, consumed in §3 above); the
augmentation leaf itself (the weight-`0` row of the G0-C cycle-class
construction at an arbitrary smooth projective carrier) remains the named
classical input, and §5 of that module proves it is independent of the G0-D
spine laws.
-/

/-! ## Receipts (one-application compositions; no placeholder gap anywhere) -/

#check finite_world_chart_status
#check finite_world_GST_family_row
#check finite_world_orbit_law_row
#check weight_zero_family_row_of_augmentation
#check canonical_live_chart_residual
#check finite_world_residual_row
#check canonical_live_chart_discharge_of_residual
#check universal_of_finite_worlds_and_residual
#check universal_of_per_world_finiteness_hodge_and_supply
-- the campaign anchors consumed (integration ties)
#check GSTFiniteWorldCapacityChart.finite_world_live_capacity_chart
#check GSTFiniteWorldCapacityChart.finite_world_cyclic_certificate
#check GSTFiniteWorldCapacityChart.finite_world_live_capacity_chart_of_datum
#check GSTFiniteWorldCapacityChart.liveCapacityChart_of_algebraic_top_and_supply
#check GSTBettiFinitenessGate.canonical_fiber_finiteness_of_per_world_finiteness
#check GSTFinitePointCapacityAssembly.canonical_finitePoint_capacity_cyclic
#check GSTChartExactnessFiniteWorld.canonical_finiteWorld_cycle_birth
#check GSTWeightZeroGateDischarge.canonical_weight_zero_chart_of_augmentation
#print axioms finite_world_chart_status
#print axioms finite_world_GST_family_row
#print axioms finite_world_orbit_law_row
#print axioms weight_zero_family_row_of_augmentation
#print axioms canonical_live_chart_residual
#print axioms finite_world_residual_row
#print axioms canonical_live_chart_discharge_of_residual
#print axioms universal_of_finite_worlds_and_residual
#print axioms universal_of_per_world_finiteness_hodge_and_supply

end GSTAssemblyIntegration

end -- noncomputable section

/-!
MODULE STATUS (Round 2, task 4-h / X-8 — the assembly integration record).

DELIVERED: the campaign's constructed pieces wired into the master assembly
`GSTUniversalGenuineClosure.universal_GSTHypothesis_of_inputs`:

1. `finite_world_chart_status` — the live branch of the chart-status trichotomy
   discharged at the finite-point world's weight-`0` chart, with the
   Krylov-cyclic certificate.
2. `finite_world_GST_family_row` / `finite_world_orbit_law_row` — the canonical
   family's single-chart row and full orbit law at the finite world (the corpus
   row `canonical_finitePoint_capacity_cyclic` restated through the campaign's
   datum-level chart certificate).
3. `weight_zero_family_row_of_augmentation` — the weight-`0` single-chart row
   at an arbitrary connected carrier (the C-0 discharge).
4. `universal_of_finite_worlds_and_residual` — THE REMAINING-FRONTIER THEOREM:
   the master assembly packaged with the campaign's reduced inputs (per-world
   Betti finiteness; the live-chart residual = monogenic ∨ chart-level
   algebraic-top ∧ fold supply), with the three-input display
   `universal_of_per_world_finiteness_hodge_and_supply` and the reality row
   `finite_world_residual_row`.
5. The frontier ledger (§5): (a) Betti finiteness, (b) chart-level
   algebraic-top, (c) the fold supply, (d) the X-5 integral-lattice
   re-pointing, (e) the single-letter + `hsingle` K3 frontier.

HONEST RESIDUAL: the two displayed per-world inputs of §4 are exactly what
stands between the branch and `universal_GSTHypothesis_of_inputs`; neither is
proved here at arbitrary worlds (the per-world discharges of the corpus are at
the fixed model worlds).  ZERO placeholder tokens, ZERO kernel-bridging
tactics, ZERO new axioms; expected axiom set for every receipt above:
`[propext, Classical.choice, Quot.sound]`.

REGISTRATION NOTE for the push protocol: register as a NEW ROOT of
`GSTSourceConstructionLib` (the campaign lane); the import cone is the union of
the cones of five already-registered roots (GSTUniversalGenuineClosure is a
spine root; the four campaign modules are registered campaign roots), so no
checked lane's closure changes.
-/
