/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTAssemblyIntegration
import GSTConstructedCancellers
import GSTExoticSpaceConstruction
import GSTDFoldSupportExistence

-- CI profiling (temporary): name the declaration that consumes the build budget
set_option profiler true


/-!
# F-1 — THE RESIDUAL PRODUCER COMPOSITION (round 3, obligation F)

The round-2 assembly record (`GSTAssemblyIntegration`) reduced the universal GST
hypothesis to TWO per-world inputs and proved the residual's second disjunct at
the finite-point world's weight-`0` chart (`finite_world_residual_row`).  This
module composes the ROUND-3 PRODUCERS — the constructed involution cancellers
(`GSTConstructedCancellers`), the D-fold support existence
(`GSTDFoldSupportExistence`), and the exotic corrected-read construction
(`GSTExoticSpaceConstruction`) — into that residual's shape at the worlds they
cover, WITHOUT ever assuming chart-level algebraic-top.

## The world of the composition

Every row below lives at the EVEN finite world `finitePointWorld (2*m+1+1)`
(the `2*m+2`-point world — the canceller layer needs an even point lattice: the
quadric ruling involution pairs the `2*m+2` coordinates).  Its integral
zero-cycle lattice is `Fin (2*m+2) → ℤ` — `finitePointIntegralCycles (2*m+1)`
by the definitional bridge `finite_world_point_lattice_eq` below.

## The rows delivered

* §1 THE RESIDUAL'S CHART-LEVEL SHAPE, NAMED — `chart_residual_disjunct`
  (the body of `canonical_live_chart_residual` at ONE chart, verbatim:
  monogenic, or chart-level algebraic-top together with the fold supply)
  and `residual_of_chart_disjunct` (the definitional assembly bridge: the
  disjunct at every chart with a finite fiber basis IS the residual).
* §1 THE PRODUCER-TO-RESIDUAL BRIDGE — `finite_world_producer_package` (with
  `finite_world_producer_package_holds`): the world carries all three round-3
  producer instances, one application of each module's theorem(s):
  (i) `finite_world_involution_canceller` — the constructed action on the
  world's integral cycle lattice is an involution, preserves the total
  multiplicity read, and is non-identity;
  (ii) `finiteWorldProgram` + `finite_world_dfold_support` — a genuine D-fold
  program at the world (source letters = the world's genuine point cycles,
  class map = the genuine degree map `zeroCycleClass`), whose runs carry the
  UNIFORM finite support (`dfold_support_stability`);
  (iii) `finite_world_exotic_satellite` — for every defect operator on the
  world's `H⁰` satisfying the nilpotence precondition, the corrected read is
  surjective and charge-free (the CONDITIONAL form: the corpus certifies
  nilpotence only for the trivial defect, `finite_world_trivial_defect`).
* §2 THE RESIDUAL ADVANCE — `residual_discharged_with_producers`: the
  two-track record at the world's weight-`0` chart — the residual's local
  face HOLDS there (the chart-level disjunct, by the green row
  `GSTAssemblyIntegration.finite_world_residual_row`, together with the
  basis premise the chart itself supplies, `finite_world_chart_basis`) AND
  the producer package of §1 is instantiated.  The two tracks are recorded
  side by side; neither feeds the other.
* §3 THE HONEST FRONTIER ROW — `producer_residual_gap`: the three named
  inputs the producers still lack for the ARBITRARY-`V` residual —
  (a) chart-level algebraic-top at general charts (the Hodge content),
  (b) the successor-fold supply at general charts, (c) a NONTRIVIAL nilpotent
  defect at the geometric worlds — packaged as an implication: given (a) and
  (b) the residual holds at every chart; given (c) the exotic producer's
  nontrivial source-completeness fires at every chart.

## The honesty ledger (what holds at which worlds, and the named gaps)

HOLDS (unconditional, proved here or green in the corpus):
- the residual's second disjunct at the point world's weight-`0` chart (the
  round-2 green row, reused here at `M := 2*m+1`);
- the constructed canceller action at the coordinate lattice of every even
  world (`m` arbitrary) — the corpus does NOT identify this lattice with a
  geometric cycle group beyond the point world's own
  (`finite_world_point_lattice_eq`);
- the D-fold uniform finite support for the constructed program at the world
  (and for EVERY program, by the round-3 module's generality);
- the exotic corrected read's surjectivity and charge vanishing FOR EVERY
  nilpotent defect (conditional on nilpotence — see gap (c)).

NAMED GAPS (not provided at general charts by ANY round-3 producer):
(a) chart-level algebraic-top at general charts — the Hodge content, the
    `p`-slice of the rational Hodge conjecture (discharged at the point
    world's weight-`0` chart only, `finite_world_algebraic_top`);
(b) the successor-fold operator supply at general charts (discharged at the
    point world's weight-`0` chart only, `finite_chart_fold_supply`);
(c) a NONTRIVIAL nilpotent defect operator at the geometric worlds — today
    the corpus certifies nilpotence only for the zero defect, and only at the
    point world's `H⁰` (`finite_world_trivial_defect`); the D-fold program
    instantiation at a geometric world also still needs genuine source
    letters there (the X-5 integral-lattice re-pointing of the round-2
    ledger, `GSTChartExactnessFiniteWorld.finite_world_cycle_birth`).

Every claim below is a one-application composition of kernel-checked corpus
pieces with the round-3 producer theorems; no new math.  ZERO placeholder
tokens, ZERO kernel-bridging tactics, ZERO new axioms; the expected axiom set
for every `#print axioms` receipt is `[propext, Classical.choice, Quot.sound]`
(the rfl bridge lemma may print the empty set).
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators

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
open GSTNativeCodimensionCyclePresentation
open GSTCanonicalGenuineFamily
open GSTFinitePointCapacityAssembly
open GSTFiniteWorldCapacityChart
open GSTBettiFinitenessGate
open GSTComponentCohomologyZero
open GSTWeightZeroGateDischarge
open GSTChartExactnessFiniteWorld
open GSTAssemblyIntegration
open GSTConstructedCancellers
open GSTExoticSpaceConstruction

namespace GSTResidualProducerComposition

/-! ## §1 The producer-to-residual bridge -/

/-- **THE RESIDUAL'S CHART-LEVEL SHAPE.**  The body of the campaign residual
`GSTAssemblyIntegration.canonical_live_chart_residual` at ONE chart
`(V, p)`, verbatim: the monogenic alternative (the class of ONE genuine
algebraic cycle generates the fiber), or chart-level algebraic-top together
with the successor-fold operator supply — the second disjunct being the
shape into which the round-3 producers are composed below.  Stated here so
the composition can be recorded AT a chart: the residual itself is the
`∀`-form over all charts and cannot be instantiated at a single chart as a
term. -/
def chart_residual_disjunct (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) : Prop :=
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
            {r : RealizedFiniteClosedCorrespondence V
                (canonicalGenuineFamilyOf inp V) p // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2)))

/-- **THE ASSEMBLY BRIDGE.**  The disjunct at every chart with a finite fiber
basis IS the residual — a definitional composition (`chart_residual_disjunct`
is the body of `canonical_live_chart_residual`, verbatim).  This is the
precise producer-side bridge: any mechanism that delivers the chart-level
disjunct at every live chart delivers the full residual. -/
theorem residual_of_chart_disjunct (inp : ClassicalG0Inputs)
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
      chart_residual_disjunct inp V p) :
    canonical_live_chart_residual inp := by
  intro V p hb
  exact h V p hb

/-- **THE WORLD'S CYCLE LATTICE, AT THE CANCELLER'S SPELLING.**  The integral
zero-cycle lattice of the `2·m+2`-point finite world
(`GSTChartExactnessFiniteWorld.finitePointIntegralCycles (2*m+1)` — the free
abelian group on the world's `(2*m+1)+1` points) is definitionally the
canceller layer `Fin (2*m+2) → ℤ` of
`GSTConstructedCancellers.sigmaAction`: the two point counts are the same
natural number.  This is the bridge on which the constructed involution
action of (i) below is an action on the WORLD's lattice. -/
theorem finite_world_point_lattice_eq (m : ℕ) :
    finitePointIntegralCycles (2*m+1) = (Fin (2*m+2) → ℤ) :=
  rfl

/-- **(i) THE CONSTRUCTED INVOLUTION-CANCELLER ACTION AT THE WORLD.**  On the
world's integral zero-cycle lattice (`finite_world_point_lattice_eq`), the
constructed action of `GSTConstructedCancellers` is (a) an involution
(`sigma_invol`: every multiplicity vector forms a canceller pair with its
image), (b) read-preserving for the total-multiplicity read
(`sigma_sum_preserved`: the permutation sum is the same read), and (c)
nontrivial (`sigma_ne_id`: the ruling involution is not the identity
homomorphism).  One application of each round-3 module theorem. -/
theorem finite_world_involution_canceller (m : ℕ) :
    (∀ v : Fin (2*m+2) → ℤ, sigmaAction m (sigmaAction m v) = v) ∧
    (∀ v : Fin (2*m+2) → ℤ, ∑ i, sigmaAction m v i = ∑ i, v i) ∧
    sigmaAction m ≠ AddMonoidHom.id _ :=
  ⟨sigma_invol m, sigma_sum_preserved m, sigma_ne_id m⟩

/-- **(ii) THE D-FOLD PROGRAM AT THE FINITE WORLD.**  A genuine D-fold program
on the `2·m+2`-point world, in the sense of `GSTPersistentDFold.Program`: the
address index is the world's own points, the native module is the world's
codimension-`0` rational cycle group, the Betti module is the world's `H⁰`,
the class map is the genuine degree map `zeroCycleClass` (the honest
weight-`0` class map of `GSTFinitePointHodgeData`), and the source letters are
the `2·m+2` genuine point cycles of the world — the same letters whose
integral combinations are the world's realized cycles
(`GSTChartExactnessFiniteWorld.realizeIntegralCycle`).  The fold operators are
the trivial (zero) choice: the delivered content is the genuine source letters
and the uniform finite support law they carry
(`finite_world_dfold_support` below), not curvature memory. -/
noncomputable def finiteWorldProgram (m : ℕ) :
    GSTPersistentDFold.Program (Fin (2*m+1+1)) Unit
      (codimensionCycles (finitePointWorld (2*m+1+1)).X 0)
      (RationalSingularCohomology (finitePointAnalytification (2*m+1+1)) 0)
      (zeroCycleClass (2*m+1+1)) where
  nativeFold := fun _ => 0
  bettiFold := fun _ => 0
  source := fun _ i =>
    codimensionPointCycle (finitePointWorld (2*m+1+1)).X 0
      (finitePointPt (2*m+1+1) i)
  naturality := by
    intro d z
    simp

/-- **(ii) THE UNIFORM FINITE SUPPORT AT THE WORLD.**  Every scheduled run of
the world's D-fold program, at every depth and every fold choice, carries one
single finite address set supporting the run's source packet, with the birth
realizing that packet as the finite source-letter sum over the set — the
round-3 support-existence theorem `dfold_support_stability` applied at the
world's program (the uniform strengthening of `dfold_support_existence`: the
same `S` serves every depth and every fold choice simultaneously). -/
theorem finite_world_dfold_support (m : ℕ)
    (schedule : ℕ → Unit)
    (x : GSTPersistentDFold.Program.State (Fin (2*m+1+1))
      (codimensionCycles (finitePointWorld (2*m+1+1)).X 0)) :
    ∃ S : Finset (Fin (2*m+1+1)), ∀ (N : ℕ) (d : Unit),
      ((finiteWorldProgram m).nativeRun schedule x N).1.support ⊆ S ∧
        (finiteWorldProgram m).birth d
            ((finiteWorldProgram m).nativeRun schedule x N).1 =
          ∑ i ∈ S, ((finiteWorldProgram m).nativeRun schedule x N).1 i •
            (finiteWorldProgram m).source d i :=
  (finiteWorldProgram m).dfold_support_stability schedule x

/-- **THE WORLD'S WEIGHT-`0` CHARGE, ON THE RATIONAL FIBER.**  The zero map:
the `2·m+2`-point world has no `H¹`, hence no integral torsion for a
Bockstein to land in — the same zero-dimensional justification as
`GSTChartExactnessFiniteWorld.finiteWorldBockstein` (which carries the same
law on the mod-`ell` read layer). -/
noncomputable def finiteWorldFiberCharge (m : ℕ) :
    RationalSingularCohomology (finitePointAnalytification (2*m+1+1)) 0 →+
      RationalSingularCohomology (finitePointAnalytification (2*m+1+1)) 0 :=
  0

/-- **(iii) THE EXOTIC CORRECTED-READ CONSTRUCTION AT THE WORLD (the
conditional form — nilpotence is the named precondition).**  For every defect
operator `E` on the world's `H⁰` that IS nilpotent, the corrected read
`(id - E)` is surjective — the owner's nilpotent telescope
(`GSTExoticSpaceConstruction.satellite_sources`; the source-completeness is
PROVEN, not assumed) — and the corrected read is charge-free for the world's
weight-`0` Bockstein charge (`satellite_charge_vanishes` with the zero-charge
carry law, which holds definitionally for the zero charge).  The corpus
certifies nilpotence today only for the trivial defect
(`finite_world_trivial_defect` below); a NONTRIVIAL nilpotent defect at any
world is named gap (c) of §3. -/
theorem finite_world_exotic_satellite (m : ℕ)
    (E : Module.End ℚ
      (RationalSingularCohomology (finitePointAnalytification (2*m+1+1)) 0))
    (hn : IsNilpotent E) :
    Function.Surjective (satelliteRead E) ∧
      ∀ b : RationalSingularCohomology (finitePointAnalytification (2*m+1+1)) 0,
        finiteWorldFiberCharge m (satelliteRead E b) = 0 :=
  ⟨satellite_sources E hn,
    fun b => satellite_charge_vanishes E (finiteWorldFiberCharge m)
      (fun _ => rfl) b⟩

/-- **THE TRIVIAL DEFECT RECEIPT (non-vacuity of the conditional).**  The
nilpotence precondition of (iii) is satisfiable at the world: the zero defect
is nilpotent (`0 ^ 1 = 0`), and its corrected read is the identity — a
surjective source map.  This is the ONLY nilpotent defect the corpus
certifies at the point world today; that fact is the honest content of gap
(c) of §3. -/
theorem finite_world_trivial_defect (m : ℕ) :
    ∃ E : Module.End ℚ
        (RationalSingularCohomology (finitePointAnalytification (2*m+1+1)) 0),
      IsNilpotent E ∧ E = 0 ∧ Function.Surjective (satelliteRead E) :=
  ⟨0, ⟨1, pow_one 0⟩, rfl, fun a => ⟨a, by
    simp [satelliteRead, LinearMap.sub_apply, LinearMap.id_apply]⟩⟩

/-- **THE COMPOSED PRODUCER PACKAGE AT THE FINITE WORLD.**  The `2·m+2`-point
world carries all three round-3 producer instances:
(i) the constructed involution-canceller action on its integral cycle
    lattice (`finite_world_involution_canceller`);
(ii) the D-fold source machinery with the uniform finite support
    (`finiteWorldProgram`, `finite_world_dfold_support` — for every schedule
    and every state);
(iii) the exotic corrected-read construction on its `H⁰`, conditional on the
    nilpotence precondition (`finite_world_exotic_satellite` — the honest
    conditional form; the precondition is satisfiable at the world, see
    `finite_world_trivial_defect`).
Each conjunct is one application of a round-3 module's theorem(s); the
package is the conjunction. -/
def finite_world_producer_package (m : ℕ) : Prop :=
  finite_world_involution_canceller m ∧
    (∀ (schedule : ℕ → Unit)
        (x : GSTPersistentDFold.Program.State (Fin (2*m+1+1))
          (codimensionCycles (finitePointWorld (2*m+1+1)).X 0)),
      finite_world_dfold_support m schedule x) ∧
    (∀ (E : Module.End ℚ
          (RationalSingularCohomology (finitePointAnalytification (2*m+1+1)) 0))
        (hn : IsNilpotent E),
      finite_world_exotic_satellite m E hn)

/-- **THE PACKAGE HOLDS AT THE WORLD.**  Each conjunct discharged by one
application of its §1 component — the world does carry the full round-3
producer package. -/
theorem finite_world_producer_package_holds (m : ℕ) :
    finite_world_producer_package m :=
  ⟨finite_world_involution_canceller m,
    fun schedule x => finite_world_dfold_support m schedule x,
    fun E hn => finite_world_exotic_satellite m E hn⟩

/-! ## §2 The residual advance -/

/-- **THE CHART SUPPLIES ITS OWN BASIS.**  The weight-`0` chart of the
canonical family at the `2·m+2`-point world carries a finite fiber basis —
extracted from the datum-level live capacity chart
(`GSTFiniteWorldCapacityChart.finite_world_live_capacity_chart_of_datum`,
under the same two input-identification premises as the green residual row).
The residual's basis premise `hb` at this chart is therefore not an extra
input. -/
theorem finite_world_chart_basis (m : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (2*m+1+1))
        = finitePointAnalytification (2*m+1+1))
    (hgenuine : inp.cycleClass (finitePointWorld (2*m+1+1)) 0
        = zeroCycleClassAlong (2*m+1) hA) :
    ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber (finitePointWorld (2*m+1+1))
        (canonicalGenuineFamilyOf inp (finitePointWorld (2*m+1+1))) 0)) := by
  obtain ⟨_, _, n, b, _, _, _, _⟩ :=
    finite_world_live_capacity_chart_of_datum (2*m+1)
      (canonicalGenuineFamilyOf inp (finitePointWorld (2*m+1+1))) hA hgenuine
  exact ⟨n, ⟨b⟩⟩

/-- **THE RESIDUAL ADVANCE: THE TWO-TRACK RECORD AT THE WORLD.**  WHERE the
producers give chart-level algebraic-top — the finite world, where the
capacity-chart module has already PROVEN it — the residual's local face holds
at the weight-`0` chart of the canonical family: the chart-level disjunct's
second disjunct (the round-2 green row
`GSTAssemblyIntegration.finite_world_residual_row`) together with the basis
premise the chart itself supplies (`finite_world_chart_basis`) — AND the
three round-3 producer mechanisms of §1 are all instantiated at the same
world.  The two tracks are recorded side by side and neither is used to prove
the other: the residual's local face at this world is the capacity-chart
module's theorem; the producer package is the independent source-side
machinery (cancellers, D-fold support, exotic corrected reads), each cited in
§1 by one application of its round-3 theorem. -/
theorem residual_discharged_with_producers (m : ℕ) (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld (2*m+1+1))
        = finitePointAnalytification (2*m+1+1))
    (hgenuine : inp.cycleClass (finitePointWorld (2*m+1+1)) 0
        = zeroCycleClassAlong (2*m+1) hA) :
    (chart_residual_disjunct inp (finitePointWorld (2*m+1+1)) 0 ∧
      ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber (finitePointWorld (2*m+1+1))
          (canonicalGenuineFamilyOf inp (finitePointWorld (2*m+1+1))) 0))) ∧
      finite_world_producer_package m :=
  ⟨⟨Or.inr (finite_world_residual_row (2*m+1) inp hA hgenuine),
      finite_world_chart_basis m inp hA hgenuine⟩,
    finite_world_producer_package_holds m⟩

/-! ## §3 The honest frontier row -/

/-- **THE PRODUCER RESIDUAL GAP — the three named inputs.**  What the round-3
producers still lack for the ARBITRARY-`V` residual, packaged honestly as a
three-input implication:

(a) the Hodge content — chart-level algebraic-top at every live chart of the
    canonical family (the `p`-slice of the rational Hodge conjecture);
(b) the fold supply — the successor-fold operator in the span of the
    Hodge-compatible realized letters' operators, at some finite basis of
    every live chart;
(c) the nilpotence precondition — a NONTRIVIAL nilpotent defect operator on
    every live chart's fiber (today the corpus certifies nilpotence only for
    the zero defect, and only at the point world's `H⁰`).

Given (a) and (b), the residual `canonical_live_chart_residual` holds at
EVERY chart — through its second disjunct, exactly as at the finite world.
Given (c), the exotic producer's nontrivial source-completeness (a nonzero
nilpotent defect with surjective corrected read) fires at EVERY chart.  None
of (a), (b), (c) is provided at general charts by any round-3 module: (a) is
the named classical Hodge input of the round-2 ledger, (b) is proven only at
the point world's weight-`0` chart
(`GSTFiniteWorldCapacityChart.finite_chart_fold_supply`), and (c) is proven
at no world at all for a nontrivial defect — that is the honest frontier. -/
theorem producer_residual_gap (inp : ClassicalG0Inputs)
    (hHodge : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
      AlgebraicHodgeSubspace V (canonicalGenuineFamilyOf inp V) p = ⊤)
    (hSupply : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
      ∃ (n : Nat) (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
        successorFold n b b.coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence V
                (canonicalGenuineFamilyOf inp V) p // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2)))
    (hNilpotent : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
      (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
      ∃ (E : Module.End ℚ
          (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
        IsNilpotent E ∧ E ≠ 0) :
    canonical_live_chart_residual inp ∧
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
        (hb : ∃ d : Nat, Nonempty (Module.Basis (Fin (d + 1)) ℚ
          (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))),
        ∃ (E : Module.End ℚ
            (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
          IsNilpotent E ∧ E ≠ 0 ∧ Function.Surjective (satelliteRead E) := by
  refine ⟨?_, ?_⟩
  · intro V p hb
    exact Or.inr ⟨hHodge V p hb, hSupply V p hb⟩
  · intro V p hb
    obtain ⟨E, hnE, hne⟩ := hNilpotent V p hb
    exact ⟨E, hnE, hne, satellite_sources E hnE⟩

/-! ## Receipts (one-application compositions; no placeholder gap anywhere) -/

#check chart_residual_disjunct
#check residual_of_chart_disjunct
#check finite_world_point_lattice_eq
#check finite_world_involution_canceller
#check finiteWorldProgram
#check finite_world_dfold_support
#check finiteWorldFiberCharge
#check finite_world_exotic_satellite
#check finite_world_trivial_defect
#check finite_world_producer_package
#check finite_world_producer_package_holds
#check finite_world_chart_basis
#check residual_discharged_with_producers
#check producer_residual_gap
-- the round-3 producer anchors consumed (integration ties)
#check GSTConstructedCancellers.sigma_invol
#check GSTConstructedCancellers.sigma_sum_preserved
#check GSTConstructedCancellers.sigma_ne_id
#check GSTExoticSpaceConstruction.satellite_sources
#check GSTExoticSpaceConstruction.satellite_charge_vanishes
#check GSTPersistentDFold.Program.dfold_support_stability
-- the round-2 assembly anchors consumed (integration ties)
#check GSTAssemblyIntegration.finite_world_residual_row
#check GSTFiniteWorldCapacityChart.finite_world_live_capacity_chart_of_datum

#print axioms chart_residual_disjunct
#print axioms residual_of_chart_disjunct
#print axioms finite_world_point_lattice_eq
#print axioms finite_world_involution_canceller
#print axioms finiteWorldProgram
#print axioms finite_world_dfold_support
#print axioms finiteWorldFiberCharge
#print axioms finite_world_exotic_satellite
#print axioms finite_world_trivial_defect
#print axioms finite_world_producer_package
#print axioms finite_world_producer_package_holds
#print axioms finite_world_chart_basis
#print axioms residual_discharged_with_producers
#print axioms producer_residual_gap

end GSTResidualProducerComposition

end -- noncomputable section

/-!
MODULE STATUS (Round 3, task F-1 — the residual producer composition).

DELIVERED:
0. `chart_residual_disjunct` + `residual_of_chart_disjunct` — the residual's
   chart-level shape named (the verbatim body of
   `canonical_live_chart_residual` at one chart) and the definitional
   assembly bridge (disjunct at every chart ⇒ the residual).  The residual
   itself is a `∀`-Prop and so cannot be instantiated at a single chart as a
   term — the named disjunct is the honest local face.
1. `finite_world_producer_package` (+ `finite_world_producer_package_holds`) —
   the three round-3 producers composed at the `2·m+2`-point finite world:
   (i) the constructed involution canceller on the world's integral cycle
   lattice (one application each of `sigma_invol`, `sigma_sum_preserved`,
   `sigma_ne_id`, tied to the world by the rfl bridge
   `finite_world_point_lattice_eq`); (ii) the D-fold program
   `finiteWorldProgram` (genuine point-cycle source letters, genuine degree
   class map, zero fold operators — honestly documented) with the UNIFORM
   finite support (`dfold_support_stability`); (iii) the exotic corrected
   read, CONDITIONAL on nilpotence (`satellite_sources` +
   `satellite_charge_vanishes` at the world's zero charge), with the trivial
   defect as the non-vacuity receipt (`finite_world_trivial_defect`).
2. `residual_discharged_with_producers` — the two-track record at the
   world's weight-`0` chart: the residual's LOCAL FACE holds (the
   chart-level disjunct by the round-2 green row `finite_world_residual_row`
   at `M := 2*m+1`, plus the basis premise the chart itself supplies via
   `finite_world_chart_basis`) AND the producer package is instantiated.
   Neither track feeds the other.
3. `producer_residual_gap` — the honest frontier row: the three named inputs
   (a) chart-level algebraic-top at general charts, (b) the fold supply at
   general charts, (c) a nontrivial nilpotent defect at the geometric
   worlds, packaged as an implication ((a)+(b) ⇒ the arbitrary-`V` residual
   through the second disjunct; (c) ⇒ nontrivial exotic source-completeness
   at every chart).

HONEST RESIDUAL: NONE of the three named inputs is provided at general
charts; the producers' composition does not touch the residual's Hodge
content at any world beyond the finite one.  The exotic conjunct is stated
in the conditional form (the corpus certifies nilpotence only for the zero
defect at the point world's `H⁰`).  ZERO placeholder tokens, ZERO
kernel-bridging tactics, ZERO new axioms; expected axiom set for every
receipt above: `[propext, Classical.choice, Quot.sound]` (the rfl bridge
lemma may print the empty set).

REGISTRATION NOTE for the push protocol: register as a NEW ROOT of
`GSTSourceConstructionLib` (the campaign lane); the import cone is the union
of the cones of `GSTAssemblyIntegration` (the round-2 integration capstone
root), `GSTConstructedCancellers`, `GSTExoticSpaceConstruction`, and
`GSTDFoldSupportExistence` (the three round-3 producer roots), so no checked
lane's closure changes.
-/
