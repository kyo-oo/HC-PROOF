import Mathlib
import GSTStratificationGate
import GSTModelWorldClosure
import GSTFinitePointCapacityAssembly
import GSTFiniteLineChartBasis
import GSTFiniteLineCapacityChart
import GSTFiniteLineHonestHodgeData
import GSTWeightZeroFoldSupply
import GSTTwelvePointHodgeData
import GSTTwelvePointLawLanding
import GSTAmbientProjectiveChartLaw
import GSTAmbientWeightZeroAugmentation
import GSTProjectiveAnalyticConnectedness
import GSTProjectivePointsGate
import GSTG0CArbitraryWorld
import GSTWeightZeroGateDischarge

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# G2-9 — THE STRATIFICATION GATE AT THE MODEL WORLDS

The campaign's stratification theorem in gate form
(`GSTStratificationGate`, wave 6-d) says: the law is FREE on the dead and
monogenic strata, and its residual content at the live charts is exactly
the chart-level Hodge statement `ChartHodgeStatement V H p`
(`GSTStratificationGate.lean:115-118`: every rational `(p,p)` class of the
chart is the class of an actual native codimension-`p` cycle).  This module
runs that gate over the model worlds — the terrain where every G0 field is
CONSTRUCTED (the `modelWorldFamily` of `GSTModelWorldClosure`, supported on
the finite-point, finite-line, twelve-point, ℙⁿ and quadric worlds, with the
stash off-world arm) — and discharges the statement chart by chart at the
stratum each chart is actually IN.

## What the gate demands, world by world (the constructed readings)

| World / datum | Weight | Stratum (constructed) | Discharge |
|---|---|---|---|
| `finitePointWorld (M+1)`, `finitePointHodgeData (M+1)` | `0` | LIVE (rank `M+1` point-class basis; non-monogenic at `M ≥ 1` by audit R4 discipline, no claim made) | the capacity engine's chart row `finitePoint_chartHodge` (landed); the SEED side manufactured by the gate's own `exists_seed_of_chartHodgeStatement` |
| | `≥ 1` | DEAD (`modelPoint_deadFiber` — the honest cohomology vanishing) | `chartHodgeStatement_of_dead_stratum` (free) |
| `finiteLineWorld M`, the honest line datum | `0` | LIVE (rank `M` component basis) | the W6-B weight-0 certificate `lineZero_cyclic_certificate` through the per-chart orbit trap (NEW row `lineDatum_chartHodge_zero`); seed via the gate constructor |
| | `1` | LIVE (rank `M` point-class basis) | the landed `lineOne_chartHodgeStatement` (unconditional); seed via the gate constructor |
| | `≥ 2` | DEAD (`lineDeadFiber_subsingleton`) | free |
| `twelvePointWorld`, `twelvePointHodgeData` | `0` | LIVE (the twelve-cell fiber; the 26-letter fold-word certificate) | the fold-word certificate through the per-chart orbit trap (NEW row `twelvePoint_chartHodge_zero`) |
| | `≥ 1` | DEAD (`GSTTwelvePointHodgeData.deadFiber_subsingleton`) | free |
| `projectiveWorld n`, `ambientProjectiveChartDatum n κ` (EVERY `κ`) | `0` | MONOGENIC — NEW: the fundamental component cycle generates `H⁰` (`mono_zero_of_pathJoined` + `ambientFundamentalClass_ne_zero`) | `chartHodgeStatement_of_monogenic_stratum` (free) |
| | `1 ≤ p ≤ n` | MONOGENIC (`ambientProjectiveChart_monogenic` — the subspace-cycle seed, κ-free, live and degenerate classes alike) | free |
| | `p > n` | DEAD (`ambientProjectiveChart_deadWeight` — the stash `⊥` fiber) | free |
| `quadricWorld m`, plug-in `Q` | all | **R-QUADRIC** — under the residue `hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q` every weight takes the third disjunct through the per-chart orbit trap | conditional row `quadricWorld_chartHodge_of_orbitLaw` |
| off-worlds, `offWorldDatum V` | `≥ 1` | DEAD (`offWorldDatum_positiveWeight_dead` — the stash `⊥` fiber) | free |
| | `0` | **NO STRATUM** — the zero class map erasure is OUTSIDE the gate's stratification universe: dead, monogenic and live-seed-supply are ALL refuted (`offWorldDatum_weightZero_outsideStrata`), and `ChartHodgeStatement` itself is REFUTED at every nonempty world | the W5-B correction stamp, stratification reading |

## The engines (§0)

* `chartHodgeStatement_of_cyclic_certificate` — the per-chart orbit trap:
  one Krylov-cyclic realized-correspondence certificate already forces
  `ChartHodgeStatement` at that chart (the certificate's trapped orbit +
  the gate's `chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top`).  The
  per-chart slice of the gate's converse
  (`chartHodgeStatement_of_GSTHypothesis`); the engine behind
  `GSTLiveChartCollapse.liveCapacityChart_iff`'s forward face.
* `chartHodgeStatement_of_orbitLaw` — the same at the whole-datum law.
* `castDatum_stratumProp` — the corpus's dependent `Eq.rec` transport
  (`GSTModelWorldClosure.castDatum_orbitLaw`'s shape) lifted to any
  chart-level property, so the stratum rows at the raw constructed datums
  install verbatim into the `modelWorldFamily` arms.
* `lineDatum_eq_honest` — the two spellings of the honest line datum are
  ONE datum (`rfl`).

## The findings

1. **ℙⁿ IS FULLY CLASSIFIED, κ-FREE** (`ambientProjectiveChart_stratum_classification`):
   every chart of every ambient projective world, for every class family
   `κ` (the all-zero family included), is monogenic (at or below the
   cutoff) or dead (above it).  Chart-HC at ℙⁿ has ZERO residual content —
   the gate's free rows close every weight (`ambientProjectiveChart_chartHodge`).
   The weight-`0` row is new mathematics assembled here from the wave-10
   connectedness reduction + the augmentation nonvanishing.
2. **THE OFF-WORLD WEIGHT-`0` CHART IS IN NO STRATUM.**  At every nonempty
   off-world the dead stratum, the monogenic stratum AND the
   live-seed-supply stratum are each REFUTED — all three refutations are
   the gate's OWN free rows (`chartHodgeStatement_of_dead_stratum`,
   `_of_monogenic_stratum`, `_of_seed_and_supply`) composed with the
   one-line zero-map refutation engine.  The landed `hoff0` residue is not
   merely un-instantiable (W5-B): its chart-HC content is FALSE, and no
   stratum of the trichotomy can ever hold there without first re-landing
   the weight-`0` class map (repair order R2).
3. **THE LIVE MODEL CHARTS CARRY THEIR SEEDS CONSTRUCTED.**  At the
   finite-point weight-`0` chart, the line weight-`0` chart and the line
   weight-`1` chart, the gate's `exists_seed_of_chartHodgeStatement`
   manufactures the assembler's seed side (a basis vector that is the
   class of one genuine native cycle) from the discharged chart-HC alone.
   What is NOT constructed there is the operator-span supply
   (`LiveSeedSupplyStratum`'s `span = ⊤`): by the orbit-trap firewall that
   span is HC-grade at a live chart (equivalent in strength to source
   population, W5 farm receipt A1 §205) — the stratification boundary names
   it, never claims it.

## The family assembly (§5)

Under exactly the two residues of the landed closure (R-QUADRIC `hQ`,
R-OFF(0) `hoff0`):

* `modelWorld_trichotomy_of_residues` — at EVERY world and weight of the
  model-world family: dead, monogenic, or chart-HC — with the first two
  disjuncts taken from the CONSTRUCTED stratum rows (the point/line
  vanishing weights, the ℙⁿ monogenic classification, the stash fibers)
  and the third from the constructed live-chart discharges;
* `modelWorld_allChartHodge_of_residues` — chart-HC at every chart, one
  composition of the landed `modelWorld_GSTHypothesis` with the gate's
  orbit-trap converse;
* `modelWorld_trichotomy_iff_allChartHodge` — the gate's collapse
  (`trichotomy_chartHodge_iff_all_chartHodge`) at the model family: the
  trichotomy carries exactly the chart-HC content;
* `modelWorld_bigradedBettiHodge_of_residues` — the Stage-2G bigraded
  Betti-Hodge statement at every world, through the gate's
  `chartHodgeFamily_iff_bigradedBetti` (the stratification route to the
  mandated landing, independent of `stage2G_of_GST`).

## Honesty ledger

* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.
* Every row is a composition of kernel-checked corpus pieces: the gate's
  own theorems, the landed model-world chain, the W6-B weight-0
  certificate, the wave-10 connectedness reduction, the augmentation
  nonvanishing, the twelve-point law, the ambient chart law's constructed
  rows.  The new bodies are the weight-`0` ambient monogenic row, the
  dead-stratum `⊥`-fiber extraction (the landed `offWorldDatum_positiveWeight_dead`
  idiom), the generic `Eq.rec` transport, and the family case trees — each
  a verbatim twin of a pinned corpus idiom.
* Expected axiom set of every receipt: `[propext, Classical.choice,
  Quot.sound]`.

## Designated CI repair points

* (P1) `simp only [modelWorldFamily, dif_pos h, dif_neg hₖ, …]` — the
  landed `dite`-reduction idiom (`GSTModelWorldClosure.lean:497-499`
  verbatim).  If the def does not unfold: precede with
  `unfold modelWorldFamily` and keep the `dif_pos`/`dif_neg` rewrites.
* (P2) `castDatum_stratumProp` — the two-binder-motive `Eq.rec` (the
  `castDatum_orbitLaw` twin, `GSTModelWorldClosure.lean:250-261`).  If the
  named-argument motive stalls: spell
  `@Eq.rec _ _ (fun x h' => P x (Eq.rec (motive := fun y _ => HodgeBigradedBettiData y) D h')) hS _ h.symm`.
* (P3) `lineDatum_eq_honest` (`rfl`) — structure eta + proof-irrelevance
  of the two `omega` proofs in the match arms.  If `rfl` is refused at
  reducible transparency somewhere downstream, consume via
  `rw [lineDatum_eq_honest M ω]` / the `←` twin, never by unfolding.
* (P4) `ambientProjectiveChart_monogenic_zero`'s nonvanishing bridge — the
  datum's weight-`0` class map is the genuine augmentation by `rfl`
  (`ambientProjectiveChart_cycleClass_zero`); if the defeq unification of
  `ambientFundamentalClass n` stalls, insert
  `rw [ambientProjectiveChart_cycleClass_zero n κ]` at the `hκ0` construction.
* (P5) `Submodule.mem_top` / `Submodule.mem_bot ℚ` arity — the element is
  IMPLICIT at the pin (`research/pin/mathlib-51e6992/Submodule_Lattice.lean:143`);
  never pass it explicitly.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped Classical
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTHodgeSingleHypothesisConditional
open GSTStratificationGate
open GSTModelWorldClosure
open GSTFinitePointWorldCarrier
open GSTFiniteLineOverBase
open GSTTwelvePointWorldCarrier
open GSTProjectiveHodgeBigrading
open GSTQuadricWorld
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTFiniteLineChartBasis
open GSTFiniteLineCapacityChart
open GSTFiniteLineHonestHodgeData
open GSTWeightZeroFoldSupply
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding
open GSTAmbientProjectiveChartLaw
open GSTAmbientWeightZeroAugmentation
open GSTProjectiveAnalyticConnectedness
open GSTProjectivePointsGate
open GSTG0CArbitraryWorld
open GSTWeightZeroGateDischarge

open GSTFiniteLinePointsGateDischarge
namespace GSTStratificationModelWorlds

/-! ## §0 The engines -/

/-- **THE PER-CHART ORBIT TRAP.**  One Krylov-cyclic realized-correspondence
certificate at a chart already discharges the chart-level Hodge statement
there: the certificate's orbit is trapped in the algebraic Hodge subspace
(`algebraicHodgeSubspace_eq_top` under cyclicity), and the gate's
`chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top` converts that to
cycle representatives.  This is the per-chart slice of the gate's converse
`chartHodgeStatement_of_GSTHypothesis` and the engine behind the forward
face of `GSTLiveChartCollapse.liveCapacityChart_iff`. -/
theorem chartHodgeStatement_of_cyclic_certificate
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    {p : ℕ}
    (hcert : ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.IsKrylovCyclic) :
    ChartHodgeStatement V H p := by
  obtain ⟨C, hCyc⟩ := hcert
  exact (chartHodgeStatement_iff_algebraicHodgeSubspace_eq_top V H p).mpr
    (C.algebraicHodgeSubspace_eq_top hCyc)

/-- **THE WHOLE-DATUM ORBIT TRAP.**  A landed single-fold orbit law at a
datum forces the chart-level Hodge statement at EVERY weight of that
datum — the stratification gate's orbit-trap converse, per chart. -/
theorem chartHodgeStatement_of_orbitLaw
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (hlaw : NativeGSTSingleFoldOrbitLaw V H) (p : ℕ) :
    ChartHodgeStatement V H p :=
  chartHodgeStatement_of_cyclic_certificate (hlaw p)

/-- **THE GENERIC DATUM TRANSPORT.**  Any chart-level property of a
`HodgeBigradedBettiData` transports along a world equality through the
landed cast engine — the two-binder-motive `Eq.rec` of
`GSTModelWorldClosure.castDatum_orbitLaw`, lifted from the orbit law to an
arbitrary `V`- and datum-indexed `Prop` (the strata, the chart statement,
the supply strata alike). -/
theorem castDatum_stratumProp
    {A B : SmoothProjectiveComplexScheme}
    (D : HodgeBigradedBettiData B) (h : A = B)
    (P : ∀ (V : SmoothProjectiveComplexScheme), HodgeBigradedBettiData V → Prop)
    (hS : P B D) :
    P A (castDatum h D) :=
  Eq.rec (motive := fun x (h' : B = x) => P x
      (Eq.rec (motive := fun y (_ : B = y) => HodgeBigradedBettiData y) D h'))
    hS h.symm

/-- **THE TWO SPELLINGS OF THE HONEST LINE DATUM ARE ONE DATUM.**  The
reducible inlined instance `lineDatum M ω` is the honest datum at the
unconditional analytification, definitionally (structure eta +
proof-irrelevant `omega` fields). -/
theorem lineDatum_eq_honest (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    lineDatum M ω =
      finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω :=
  rfl

/-! ## §1 The dead strata at the model worlds (the free discharges)

Every vanishing chart of the model worlds is DEAD — a subsingleton rational
Hodge fiber — and the gate's free row
`chartHodgeStatement_of_dead_stratum` discharges the chart statement there
with zero Hodge content. -/

/-- **THE FINITE-POINT WORLD'S POSITIVE WEIGHTS ARE DEAD.**  The honest
cohomology vanishing (`finitePointCohomology_subsingleton` through the
landed `modelPoint_deadFiber`): whatever the bigrading field is, the fiber
is a submodule of a zero group. -/
theorem finitePoint_deadStratum (M : ℕ) (p : ℕ) (hp : 0 < p) :
    DeadStratum (finitePointWorld (M + 1)) (finitePointHodgeData (M + 1)) p :=
  modelPoint_deadFiber M p hp

/-- The chart statement at the finite-point world's dead weights is FREE. -/
theorem finitePoint_chartHodge_dead (M : ℕ) (p : ℕ) (hp : 0 < p) :
    ChartHodgeStatement (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) p :=
  chartHodgeStatement_of_dead_stratum (finitePoint_deadStratum M p hp)

/-- **THE FINITE-LINE WORLD'S WEIGHTS `≥ 2` ARE DEAD** (the curve
vanishing at the honest datum). -/
theorem lineDatum_deadStratum (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : ℕ) (hp : 1 < p) :
    DeadStratum (finiteLineWorld M) (lineDatum M ω) p :=
  lineDeadFiber_subsingleton M ω p hp

/-- The chart statement at the line world's dead weights is FREE. -/
theorem lineDatum_chartHodge_dead (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : ℕ) (hp : 1 < p) :
    ChartHodgeStatement (finiteLineWorld M) (lineDatum M ω) p :=
  chartHodgeStatement_of_dead_stratum (lineDatum_deadStratum M ω p hp)

/-- **THE TWELVE-POINT WORLD'S POSITIVE WEIGHTS ARE DEAD** (the discrete
world's honest vanishing). -/
theorem twelvePoint_deadStratum (p : ℕ) (hp : 0 < p) :
    DeadStratum twelvePointWorld twelvePointHodgeData p :=
  GSTTwelvePointHodgeData.deadFiber_subsingleton p hp

/-- The chart statement at the twelve-point world's dead weights is FREE. -/
theorem twelvePoint_chartHodge_dead (p : ℕ) (hp : 0 < p) :
    ChartHodgeStatement twelvePointWorld twelvePointHodgeData p :=
  chartHodgeStatement_of_dead_stratum (twelvePoint_deadStratum p hp)

/-- **THE AMBIENT PROJECTIVE WEIGHTS ABOVE THE CUTOFF ARE DEAD.**  The
designed `(p,p)`-slot above the cutoff is the stash `⊥` fiber
(`ambientProjectiveChart_deadWeight` — no vanishing of `H^{2p}` is used);
the subsingleton extraction is the landed `offWorldDatum_positiveWeight_dead`
idiom. -/
theorem ambientProjectiveChart_deadStratum_over (n : ℕ)
    (κ : AmbientProjectiveClassFamily n) (q : ℕ) (h : n < q + 1) :
    DeadStratum (projectiveWorld n) (ambientProjectiveChartDatum n κ) (q + 1) := by
  have hbot := ambientProjectiveChart_deadWeight n κ q h
  refine ⟨fun a b => Subtype.ext ?_⟩
  have ha : a.1 = 0 := by
    apply (Submodule.mem_bot ℚ).mp
    show a.1 ∈ (⊥ : Submodule ℚ
      (RationalSingularCohomology
        (ambientProjectiveChartDatum n κ).analytification (2 * (q + 1))))
    rw [← hbot]
    exact a.2
  have hb : b.1 = 0 := by
    apply (Submodule.mem_bot ℚ).mp
    show b.1 ∈ (⊥ : Submodule ℚ
      (RationalSingularCohomology
        (ambientProjectiveChartDatum n κ).analytification (2 * (q + 1))))
    rw [← hbot]
    exact b.2
  rw [ha, hb]

/-- The chart statement at the ambient world's dead weights is FREE. -/
theorem ambientProjectiveChart_chartHodge_over (n : ℕ)
    (κ : AmbientProjectiveClassFamily n) (q : ℕ) (h : n < q + 1) :
    ChartHodgeStatement (projectiveWorld n) (ambientProjectiveChartDatum n κ)
      (q + 1) :=
  chartHodgeStatement_of_dead_stratum
    (ambientProjectiveChart_deadStratum_over n κ q h)

/-- **THE OFF-WORLD POSITIVE WEIGHTS ARE DEAD** (the landed stash row). -/
theorem offWorldDatum_deadStratum (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (hp : 0 < p) :
    DeadStratum V (offWorldDatum V) p :=
  offWorldDatum_positiveWeight_dead V p hp

/-- The chart statement at every off-world's positive weights is FREE. -/
theorem offWorldDatum_chartHodge_positiveWeight (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (hp : 0 < p) :
    ChartHodgeStatement V (offWorldDatum V) p :=
  chartHodgeStatement_of_dead_stratum (offWorldDatum_deadStratum V p hp)

/-! ## §2 The monogenic strata at ℙⁿ — the full κ-free classification

The ambient projective layer is the one model terrain where the gate's
trichotomy collapses to its FREE half: every chart of every ambient world,
for every class family `κ`, is monogenic (at or below the cutoff — the
designed fiber is the span of ONE class, the subspace seed's) or dead
(above it).  Chart-HC at ℙⁿ carries zero residual content. -/

/-- **THE WEIGHT-`0` AMBIENT CHART IS MONOGENIC (NEW).**  The fundamental
component cycle's class — the genuine augmentation reading of
`ambientCycleClassZero` — is NONZERO (`ambientFundamentalClass_ne_zero`,
no hypothesis) and generates `H⁰` of the path-joined ambient carrier
(`mono_zero_of_pathJoined` over `ambientJoinPath`, the wave-10 reduction);
the designed weight-`0` fiber is all of `H⁰`
(`ambientProjectiveChart_fiber_zero`), so the single genuine cycle class
IS the monogenic generator the gate's free row consumes. -/
theorem ambientProjectiveChart_monogenic_zero (n : ℕ)
    (κ : AmbientProjectiveClassFamily n) :
    MonogenicStratum (projectiveWorld n) (ambientProjectiveChartDatum n κ) 0 := by
  refine ⟨codimensionZeroFundamentalCycle (projectiveWorld n), ?_, fun x => ?_⟩
  · rw [ambientProjectiveChart_fiber_zero n κ]
    exact Submodule.mem_top
  · have hκ0 : ambientCycleClassZero n
          (codimensionZeroFundamentalCycle (projectiveWorld n)) ≠ 0 :=
      ambientFundamentalClass_ne_zero n
    obtain ⟨r, hr⟩ :=
      mono_zero_of_pathJoined n
        (ambientCycleClassZero n (codimensionZeroFundamentalCycle (projectiveWorld n)))
        hκ0 (ambientJoinPath n) x.1
    exact ⟨r, Subtype.ext hr⟩

/-- The chart statement at the ambient world's weight-`0` chart is FREE
(the monogenic row through the gate). -/
theorem ambientProjectiveChart_chartHodge_zero (n : ℕ)
    (κ : AmbientProjectiveClassFamily n) :
    ChartHodgeStatement (projectiveWorld n) (ambientProjectiveChartDatum n κ) 0 :=
  chartHodgeStatement_of_monogenic_stratum
    (ambientProjectiveChart_monogenic_zero n κ)

/-- **EVERY LIVE AMBIENT CHART BELOW THE CUTOFF IS MONOGENIC (κ-free).**
The designed weight-`q+1` fiber is the span of the class
`κ (q+1)`; the subspace seed cycle's designed class IS that class
(`ambientProjectiveChart_seed_class`), and the landed monogenic row
(`ambientProjectiveChart_monogenic`) says every fiber element is a rational
multiple of the fiber seed — a genuine cycle class by
`ambientProjectiveChart_seed_hodge`.  The row holds at the zero class
too: a `⊥`-spanned fiber is monogenic on the same seed. -/
theorem ambientProjectiveChart_monogenic_pos (n : ℕ)
    (κ : AmbientProjectiveClassFamily n) (q : ℕ) (h : q + 1 ≤ n) :
    MonogenicStratum (projectiveWorld n) (ambientProjectiveChartDatum n κ) (q + 1) := by
  refine ⟨GSTAmbientSubspaceSource.ambientSubspaceCycle n (q + 1) h,
    ambientProjectiveChart_seed_hodge n κ q h, ?_⟩
  intro x
  obtain ⟨r, hr⟩ := ambientProjectiveChart_monogenic n κ q h x
  exact ⟨r, hr⟩

/-- The chart statement at every ambient weight below the cutoff is FREE. -/
theorem ambientProjectiveChart_chartHodge_pos (n : ℕ)
    (κ : AmbientProjectiveClassFamily n) (q : ℕ) (h : q + 1 ≤ n) :
    ChartHodgeStatement (projectiveWorld n) (ambientProjectiveChartDatum n κ)
      (q + 1) :=
  chartHodgeStatement_of_monogenic_stratum
    (ambientProjectiveChart_monogenic_pos n κ q h)

/-- **ℙⁿ IS FULLY CLASSIFIED, κ-FREE.**  At every weight of every ambient
projective world, for every class family: monogenic at or below the
cutoff, dead above it.  No third stratum survives at ℙⁿ — the gate's live
branch is EMPTY there. -/
theorem ambientProjectiveChart_stratum_classification (n : ℕ)
    (κ : AmbientProjectiveClassFamily n) (p : ℕ) :
    MonogenicStratum (projectiveWorld n) (ambientProjectiveChartDatum n κ) p ∨
      DeadStratum (projectiveWorld n) (ambientProjectiveChartDatum n κ) p := by
  rcases p with _ | q
  · exact Or.inl (ambientProjectiveChart_monogenic_zero n κ)
  · by_cases hle : q + 1 ≤ n
    · exact Or.inl (ambientProjectiveChart_monogenic_pos n κ q hle)
    · exact Or.inr (ambientProjectiveChart_deadStratum_over n κ q (by omega))

/-- **CHART-HC AT EVERY AMBIENT WEIGHT, κ-FREE.**  The free half of the
gate closes every chart of every ℙⁿ: the monogenic rows below the cutoff,
the stash-dead rows above.  The residual content of the law at ℙⁿ is
EMPTY. -/
theorem ambientProjectiveChart_chartHodge (n : ℕ)
    (κ : AmbientProjectiveClassFamily n) (p : ℕ) :
    ChartHodgeStatement (projectiveWorld n) (ambientProjectiveChartDatum n κ) p := by
  rcases ambientProjectiveChart_stratum_classification n κ p with hmono | hdead
  · exact chartHodgeStatement_of_monogenic_stratum hmono
  · exact chartHodgeStatement_of_dead_stratum hdead

/-! ## §3 The live strata — the constructed live charts discharged

The three genuinely live model charts (the point world's weight `0`, the
line world's weights `0` and `1`, the twelve-point world's weight `0`) are
discharged through the per-chart orbit trap at their CONSTRUCTED
certificates — the capacity engine, the span construction, the fold word —
never through an identification premise.  At the three finitely-based live
charts (the point world's weight `0`, the line world's weights `0` and
`1`) the seed side (the assembler's
first-basis-vector-is-a-cycle-class premise, the HC-grade input by the
one-frontier lemma `liveSeedSupplyStratum_iff`) is manufactured by the
gate's own `exists_seed_of_chartHodgeStatement` from the discharged chart
statement alone; the twelve-point world's weight-`0` chart rides its
un-landed twelve-cell basis (the certificate's orbit spans the twelve
cells — a basis receipt the corpus does not yet export; the route is named
in the strike notes).  The operator-span supply is NOT claimed anywhere:
by the orbit-trap firewall it is HC-grade at a live chart, and the
stratification boundary names it as the residual input. -/

/-- **CHART-HC AT THE LINE WORLD'S WEIGHT-`0` CHART (NEW ROW).**  The
W6-B weight-0 certificate — the disconnected-carrier mechanism's model
instance, `lineZero_cyclic_certificate` (the fired capacity engine over the
per-component letters) — carries the chart statement through the per-chart
orbit trap.  Unconditional, at the honest datum. -/
theorem lineDatum_chartHodge_zero (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ChartHodgeStatement (finiteLineWorld M) (lineDatum M ω) 0 :=
  chartHodgeStatement_of_cyclic_certificate (lineZero_cyclic_certificate M ω)

/-- **CHART-HC AT THE TWELVE-POINT WORLD'S WEIGHT-`0` CHART (NEW ROW).**
The 26-letter fold-word certificate (`twelvePoint_law`'s weight-`0` row,
cyclic by twelve-cell spanning) carries the chart statement through the
per-chart orbit trap. -/
theorem twelvePoint_chartHodge_zero :
    ChartHodgeStatement twelvePointWorld twelvePointHodgeData 0 :=
  chartHodgeStatement_of_cyclic_certificate (twelvePoint_law 0)

/-- **THE SEED SIDE AT THE FINITE-POINT LIVE CHART.**  The point-class
basis's first vector is the class of one genuine native codimension-`0`
cycle: the gate's `exists_seed_of_chartHodgeStatement` (the assembler's
live branch) applied to the landed chart statement
`finitePoint_chartHodge` (the fired capacity engine's row).  By
`liveSeedSupplyStratum_iff` this is the HC-grade input at the live chart —
constructed, not assumed. -/
theorem finitePoint_seed_of_chartHodge (M : ℕ) :
    ∃ (Z : codimensionCycles (finitePointWorld (M + 1)).X 0)
      (hZ : (finitePointHodgeData (M + 1)).cycleClass 0 Z ∈
        rationalHodgeSubspace ((finitePointHodgeData (M + 1)).hodgeBigrading 0)),
      finitePointPointClassBasis M 0 =
        ⟨(finitePointHodgeData (M + 1)).cycleClass 0 Z, hZ⟩ :=
  exists_seed_of_chartHodgeStatement M (finitePointPointClassBasis M)
    (finitePoint_chartHodge M)

/-- **THE SEED SIDE AT THE LINE WORLD'S WEIGHT-`0` CHART.**  Same
constructor, same reading, at the component basis. -/
theorem lineZero_seed_of_chartHodge (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    ∃ (Z : codimensionCycles (finiteLineWorld M).X 0)
      (hZ : (lineDatum M ω).cycleClass 0 Z ∈
        rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 0)),
      lineZeroBasis M ω 0 = ⟨(lineDatum M ω).cycleClass 0 Z, hZ⟩ :=
  exists_seed_of_chartHodgeStatement (M - 1) (lineZeroBasis M ω)
    (lineDatum_chartHodge_zero M ω)

/-- **THE SEED SIDE AT THE LINE WORLD'S WEIGHT-`1` CHART.**  Same
constructor at the point-class basis, over the landed unconditional chart
statement `lineOne_chartHodgeStatement` (the span construction: the fiber
is the span of the honest source classes, each literally a genuine
point-cycle class). -/
theorem lineOne_seed_of_chartHodge (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) (hω : ω ≠ 0) :
    ∃ (Z : codimensionCycles (finiteLineWorld M).X 1)
      (hZ : (lineDatum M ω).cycleClass 1 Z ∈
        rationalHodgeSubspace ((lineDatum M ω).hodgeBigrading 1)),
      lineOneBasis M ω hω 0 = ⟨(lineDatum M ω).cycleClass 1 Z, hZ⟩ :=
  exists_seed_of_chartHodgeStatement (M - 1) (lineOneBasis M ω hω)
    (lineOne_chartHodgeStatement M ω)

/-- **THE R-QUADRIC RESIDUE'S CHART-HC READING.**  Under the one named
residue of the landed closure — the orbit law at the plug-in quadric datum
— the chart statement holds at EVERY weight of the quadric world through
the per-chart orbit trap.  The stratification reading of R-QUADRIC: what
the residue buys, on the stratification side, is precisely chart-HC at
every quadric chart. -/
theorem quadricWorld_chartHodge_of_orbitLaw (m : ℕ) [NeZero m]
    (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q) :
    ∀ p : ℕ, ChartHodgeStatement (quadricWorld m) Q p :=
  chartHodgeStatement_of_orbitLaw hQ

/-! ## §4 The refutation — the off-world weight-`0` chart is in NO stratum

The off-world arm's weight-`0` rows are the sharpest finding of the
stratification pass.  The off-world datum erases the weight-`0` class map
(`cycleClass := fun _ => 0`).  At every nonempty off-world:

* `ChartHodgeStatement` is REFUTED — the nonzero fundamental component
  class (`arbitraryFundamentalClass_ne_zero`) is a FREE member of the
  weight-`0` fiber (`mem_weight_zero_fiber`), and a zero map has no nonzero
  class in its range;
* hence ALL THREE strata are refuted — the gate's own free rows
  (`chartHodgeStatement_of_dead_stratum`, `_of_monogenic_stratum`,
  `_of_seed_and_supply`) would each produce the refuted statement.

The trichotomy itself therefore FAILS at every nonempty off-world weight
`0`: the zero-class-map erasure sits OUTSIDE the gate's stratification
universe.  No supply, seed, basis or capacity mechanism can ever repair
the third disjunct there without first re-landing the weight-`0` class map
(repair order R2) — the stratification-gate form of the W5-B correction
stamp. -/

/-- **THE ZERO-CLASS-MAP REFUTATION ENGINE, CHART FORM.**  ANY datum whose
weight-`0` cycle-class map vanishes on every codimension-`0` cycle, on any
carrier carrying a nonzero degree-`0` class, carries NO chart-level Hodge
statement at weight `0`: the free fiber membership puts the nonzero class
in the zero map's range.  The `hoff0_refuted` witness chain
(`GSTCorpusCorrections.lean:154-166`), one quantifier shorter — the chart
statement demands the cycle representative directly, no certificate
needed. -/
theorem not_chartHodgeStatement_of_zero_weightZero_classMap
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h0 : ∀ Z : codimensionCycles V.X 0, H.cycleClass 0 Z = 0)
    (a : RationalSingularCohomology H.analytification 0) (hane : a ≠ 0) :
    ¬ ChartHodgeStatement V H 0 := by
  intro hHC
  change rationalHodgeSubspace (H.hodgeBigrading 0) ≤
    LinearMap.range (H.cycleClass 0) at hHC
  obtain ⟨Z, hZ⟩ :=
    LinearMap.mem_range.mp (hHC (mem_weight_zero_fiber V H a))
  exact hane (hZ.symm.trans (h0 Z))

/-- **THE OFF-WORLD WEIGHT-`0` CHART STATEMENT IS REFUTED** at every
nonempty off-world: the datum's weight-`0` class map is the zero map (its
own zero-cycle-class erasure), and the honest analytification carries the
nonzero fundamental component class. -/
theorem offWorldDatum_not_chartHodge_zero (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ ChartHodgeStatement V (offWorldDatum V) 0 :=
  not_chartHodgeStatement_of_zero_weightZero_classMap (H := offWorldDatum V)
    (fun _ => rfl)
    (arbitraryFundamentalClass V (g0A_analytification_unconditional V))
    (arbitraryFundamentalClass_ne_zero V (g0A_analytification_unconditional V) hne)

/-- **THE DEAD STRATUM IS REFUTED AT THE OFF-WORLD WEIGHT-`0` CHART.**  The
gate's own free row would discharge the chart statement — which is
refuted. -/
theorem offWorldDatum_not_deadStratum_zero (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ DeadStratum V (offWorldDatum V) 0 := by
  intro hdead
  exact offWorldDatum_not_chartHodge_zero V hne
    (chartHodgeStatement_of_dead_stratum hdead)

/-- **THE MONOGENIC STRATUM IS REFUTED AT THE OFF-WORLD WEIGHT-`0` CHART.** -/
theorem offWorldDatum_not_monogenicStratum_zero (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ MonogenicStratum V (offWorldDatum V) 0 := by
  intro hmono
  exact offWorldDatum_not_chartHodge_zero V hne
    (chartHodgeStatement_of_monogenic_stratum hmono)

/-- **THE LIVE SEED-AND-SUPPLY STRATUM IS REFUTED AT THE OFF-WORLD
WEIGHT-`0` CHART.**  Even a FULL endomorphism span together with a seeded
basis would discharge the chart statement — which is refuted. -/
theorem offWorldDatum_not_liveSeedSupplyStratum_zero (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ LiveSeedSupplyStratum V (offWorldDatum V) 0 := by
  rintro ⟨d, b, Z, hZ, hseed, ι, R, hR, hfull⟩
  exact offWorldDatum_not_chartHodge_zero V hne
    (chartHodgeStatement_of_seed_and_supply d b Z hZ hseed R hR hfull)

/-- **THE OFF-WORLD WEIGHT-`0` CHART IS IN NO STRATUM OF THE GATE.**  Dead,
monogenic, live-seed-supply: all three refuted at once.  The off-world
arm's weight-`0` rows sit outside the stratification universe until the
weight-`0` class map is re-landed (repair order R2). -/
theorem offWorldDatum_weightZero_outsideStrata (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ DeadStratum V (offWorldDatum V) 0 ∧
      ¬ MonogenicStratum V (offWorldDatum V) 0 ∧
      ¬ LiveSeedSupplyStratum V (offWorldDatum V) 0 :=
  ⟨offWorldDatum_not_deadStratum_zero V hne,
    offWorldDatum_not_monogenicStratum_zero V hne,
    offWorldDatum_not_liveSeedSupplyStratum_zero V hne⟩

/-- **THE LANDED FAMILY'S OFF-WORLD WEIGHT-`0` CHART STATEMENT IS
REFUTED.**  At every nonempty off-world the model-world family's value IS
the off-world datum (the landed `dif_neg` cascade), so the family's
weight-`0` chart statement fails there — the stratification reading of the
landed `modelWorld_offWorldWeightZero_row_refuted`
(`GSTCorpusCorrections.lean:198-215`), one quantifier shorter. -/
theorem modelWorld_offWorldWeightZero_not_chartHodge (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n)
    (h₅ : V ≠ quadricWorld m)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ ChartHodgeStatement V (modelWorldFamily M ω n κ m Q V) 0 := by
  have hval : modelWorldFamily M ω n κ m Q V = offWorldDatum V := by
    simp only [modelWorldFamily, dif_neg h₁, dif_neg h₂, dif_neg h₃,
      dif_neg h₄, dif_neg h₅]
  rw [hval]
  exact offWorldDatum_not_chartHodge_zero V hne

/-! ## §5 The gate at the model-world family — the assembly

Under exactly the two residues of the landed closure
(`GSTModelWorldClosure.modelWorld_GSTHypothesis`): R-QUADRIC (`hQ`) and
R-OFF(0) (`hoff0`).  The trichotomy's first two disjuncts ride the
CONSTRUCTED stratum rows of §1–§2; the third rides the constructed
live-chart discharges of §3 and the residues. -/

/-- **CHART-HC AT EVERY CHART OF THE MODEL-WORLD FAMILY, FROM THE LANDED
LAW.**  One composition: the landed `modelWorld_GSTHypothesis` (the four
unconditional world laws + the two residues) fed to the gate's orbit-trap
converse `chartHodgeStatement_of_GSTHypothesis`. -/
theorem modelWorld_allChartHodge_of_residues (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m Q V) 0,
        C.IsKrylovCyclic) :
    ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      ChartHodgeStatement V (modelWorldFamily M ω n κ m Q V) p :=
  chartHodgeStatement_of_GSTHypothesis (modelWorldFamily M ω n κ m Q)
    (modelWorld_GSTHypothesis M ω n κ m Q hQ hoff0)

/-- **THE LAW-6 TRICHOTOMY AT THE MODEL-WORLD FAMILY, STRATUM BY STRATUM.**
At every world and every weight: the DEAD stratum (the point/line/twelve
vanishing weights, the ambient stash weights, the off-world positive
weights), the MONOGENIC stratum (the full κ-free ℙⁿ classification), or
the chart statement (the constructed live charts — the point capacity row,
the line weight-`0` and weight-`1` rows — and the two residues' readings:
the quadric through `hQ`, the off-world weight-`0` through `hoff0`).  The
`hoff0` slot is the SAME residue the landed closure carries — refuted at
every nonempty off-world by §4, so the third disjunct at the off-world
weight-`0` charts is exactly as satisfiable as the landed `hoff0` was. -/
theorem modelWorld_trichotomy_of_residues (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m Q V) 0,
        C.IsKrylovCyclic) :
    ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      DeadStratum V (modelWorldFamily M ω n κ m Q V) p ∨
        MonogenicStratum V (modelWorldFamily M ω n κ m Q V) p ∨
        ChartHodgeStatement V (modelWorldFamily M ω n κ m Q V) p := by
  intro V p
  by_cases h₁ : V = finitePointWorld (M + 1)
  · have hval : modelWorldFamily M ω n κ m Q V =
        castDatum h₁ (finitePointHodgeData (M + 1)) := by
      simp only [modelWorldFamily, dif_pos h₁]
    rw [hval]
    rcases p with _ | q
    · exact Or.inr (Or.inr (castDatum_stratumProp _ h₁
        (fun W D => ChartHodgeStatement W D 0) (finitePoint_chartHodge M)))
    · exact Or.inl (castDatum_stratumProp _ h₁
        (fun W D => DeadStratum W D (q + 1))
        (modelPoint_deadFiber M (q + 1) (Nat.succ_pos q)))
  by_cases h₂ : V = finiteLineWorld M
  · have hval : modelWorldFamily M ω n κ m Q V =
        castDatum h₂ (finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω) := by
      simp only [modelWorldFamily, dif_neg h₁, dif_pos h₂]
    rw [hval]
    rcases p with _ | _ | q
    · exact Or.inr (Or.inr (castDatum_stratumProp _ h₂
        (fun W D => ChartHodgeStatement W D 0) (by
          rw [← lineDatum_eq_honest M ω]
          exact chartHodgeStatement_of_cyclic_certificate
            (lineZero_cyclic_certificate M ω))))
    · exact Or.inr (Or.inr (castDatum_stratumProp _ h₂
        (fun W D => ChartHodgeStatement W D 1) (by
          rw [← lineDatum_eq_honest M ω]
          exact lineOne_chartHodgeStatement M ω)))
    · exact Or.inl (castDatum_stratumProp _ h₂
        (fun W D => DeadStratum W D (q + 2)) (by
          rw [← lineDatum_eq_honest M ω]
          exact lineDeadFiber_subsingleton M ω (q + 2) (by omega)))
  by_cases h₃ : V = twelvePointWorld
  · have hval : modelWorldFamily M ω n κ m Q V = castDatum h₃ twelvePointHodgeData := by
      simp only [modelWorldFamily, dif_neg h₁, dif_neg h₂, dif_pos h₃]
    rw [hval]
    rcases p with _ | q
    · exact Or.inr (Or.inr (castDatum_stratumProp _ h₃
        (fun W D => ChartHodgeStatement W D 0)
        (chartHodgeStatement_of_cyclic_certificate (twelvePoint_law 0))))
    · exact Or.inl (castDatum_stratumProp _ h₃
        (fun W D => DeadStratum W D (q + 1))
        (GSTTwelvePointHodgeData.deadFiber_subsingleton (q + 1) (Nat.succ_pos q)))
  by_cases h₄ : V = projectiveWorld n
  · have hval : modelWorldFamily M ω n κ m Q V =
        castDatum h₄ (ambientProjectiveChartDatum n κ) := by
      simp only [modelWorldFamily, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_pos h₄]
    rw [hval]
    rcases ambientProjectiveChart_stratum_classification n κ p with hmono | hdead
    · exact Or.inr (Or.inl (castDatum_stratumProp _ h₄
        (fun W D => MonogenicStratum W D p) hmono))
    · exact Or.inl (castDatum_stratumProp _ h₄
        (fun W D => DeadStratum W D p) hdead)
  by_cases h₅ : V = quadricWorld m
  · have hval : modelWorldFamily M ω n κ m Q V = castDatum h₅ Q := by
      simp only [modelWorldFamily, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄,
        dif_pos h₅]
    rw [hval]
    exact Or.inr (Or.inr (castDatum_stratumProp _ h₅
      (fun W D => ChartHodgeStatement W D p)
      (chartHodgeStatement_of_cyclic_certificate (hQ p))))
  · rcases p with _ | q
    · exact Or.inr (Or.inr
        (chartHodgeStatement_of_cyclic_certificate (hoff0 V h₁ h₂ h₃ h₄ h₅)))
    · have hval : modelWorldFamily M ω n κ m Q V = offWorldDatum V := by
        simp only [modelWorldFamily, dif_neg h₁, dif_neg h₂, dif_neg h₃,
          dif_neg h₄, dif_neg h₅]
      rw [hval]
      exact Or.inl (offWorldDatum_positiveWeight_dead V (q + 1) (Nat.succ_pos q))

/-- **THE GATE'S COLLAPSE AT THE MODEL-WORLD FAMILY.**  The Law-6
trichotomy at the family is EQUIVALENT to the chart statement at every
chart — the gate's `trichotomy_chartHodge_iff_all_chartHodge` applied
verbatim.  Since the free strata discharge their own disjuncts, the
equivalence's content is exactly the live charts and the residues. -/
theorem modelWorld_trichotomy_iff_allChartHodge (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m)) :
    (∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      DeadStratum V (modelWorldFamily M ω n κ m Q V) p ∨
        MonogenicStratum V (modelWorldFamily M ω n κ m Q V) p ∨
        ChartHodgeStatement V (modelWorldFamily M ω n κ m Q V) p) ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
        ChartHodgeStatement V (modelWorldFamily M ω n κ m Q V) p :=
  trichotomy_chartHodge_iff_all_chartHodge (modelWorldFamily M ω n κ m Q)

/-- **THE STAGE-2G LANDING THROUGH THE GATE.**  Under the two residues the
model-world family satisfies the bigraded Betti-Hodge statement at every
world — the stratification route: residues → all-chart-HC (§5, through the
landed law and the gate's converse) → `BigradedBettiHodgeStatement`
through the gate's `chartHodgeFamily_iff_bigradedBetti`.  The same landing
`modelWorld_stage2G` reaches through `stage2G_of_GST`; this row reaches it
through the chart-by-chart reading. -/
theorem modelWorld_bigradedBettiHodge_of_residues (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m Q V) 0,
        C.IsKrylovCyclic) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V (modelWorldFamily M ω n κ m Q V) :=
  (chartHodgeFamily_iff_bigradedBetti (modelWorldFamily M ω n κ m Q)).mp
    (modelWorld_allChartHodge_of_residues M ω n κ m Q hQ hoff0)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTStratificationModelWorlds.chartHodgeStatement_of_cyclic_certificate
#check @GSTStratificationModelWorlds.chartHodgeStatement_of_orbitLaw
#check @GSTStratificationModelWorlds.castDatum_stratumProp
#check @GSTStratificationModelWorlds.lineDatum_eq_honest
#check @GSTStratificationModelWorlds.finitePoint_deadStratum
#check @GSTStratificationModelWorlds.finitePoint_chartHodge_dead
#check @GSTStratificationModelWorlds.lineDatum_deadStratum
#check @GSTStratificationModelWorlds.lineDatum_chartHodge_dead
#check @GSTStratificationModelWorlds.twelvePoint_deadStratum
#check @GSTStratificationModelWorlds.twelvePoint_chartHodge_dead
#check @GSTStratificationModelWorlds.ambientProjectiveChart_deadStratum_over
#check @GSTStratificationModelWorlds.ambientProjectiveChart_chartHodge_over
#check @GSTStratificationModelWorlds.offWorldDatum_deadStratum
#check @GSTStratificationModelWorlds.offWorldDatum_chartHodge_positiveWeight
#check @GSTStratificationModelWorlds.ambientProjectiveChart_monogenic_zero
#check @GSTStratificationModelWorlds.ambientProjectiveChart_chartHodge_zero
#check @GSTStratificationModelWorlds.ambientProjectiveChart_monogenic_pos
#check @GSTStratificationModelWorlds.ambientProjectiveChart_chartHodge_pos
#check @GSTStratificationModelWorlds.ambientProjectiveChart_stratum_classification
#check @GSTStratificationModelWorlds.ambientProjectiveChart_chartHodge
#check @GSTStratificationModelWorlds.lineDatum_chartHodge_zero
#check @GSTStratificationModelWorlds.twelvePoint_chartHodge_zero
#check @GSTStratificationModelWorlds.finitePoint_seed_of_chartHodge
#check @GSTStratificationModelWorlds.lineZero_seed_of_chartHodge
#check @GSTStratificationModelWorlds.lineOne_seed_of_chartHodge
#check @GSTStratificationModelWorlds.quadricWorld_chartHodge_of_orbitLaw
#check @GSTStratificationModelWorlds.not_chartHodgeStatement_of_zero_weightZero_classMap
#check @GSTStratificationModelWorlds.offWorldDatum_not_chartHodge_zero
#check @GSTStratificationModelWorlds.offWorldDatum_not_deadStratum_zero
#check @GSTStratificationModelWorlds.offWorldDatum_not_monogenicStratum_zero
#check @GSTStratificationModelWorlds.offWorldDatum_not_liveSeedSupplyStratum_zero
#check @GSTStratificationModelWorlds.offWorldDatum_weightZero_outsideStrata
#check @GSTStratificationModelWorlds.modelWorld_offWorldWeightZero_not_chartHodge
#check @GSTStratificationModelWorlds.modelWorld_allChartHodge_of_residues
#check @GSTStratificationModelWorlds.modelWorld_trichotomy_of_residues
#check @GSTStratificationModelWorlds.modelWorld_trichotomy_iff_allChartHodge
#check @GSTStratificationModelWorlds.modelWorld_bigradedBettiHodge_of_residues

#print axioms chartHodgeStatement_of_cyclic_certificate
#print axioms chartHodgeStatement_of_orbitLaw
#print axioms castDatum_stratumProp
#print axioms lineDatum_eq_honest
#print axioms finitePoint_deadStratum
#print axioms finitePoint_chartHodge_dead
#print axioms lineDatum_deadStratum
#print axioms lineDatum_chartHodge_dead
#print axioms twelvePoint_deadStratum
#print axioms twelvePoint_chartHodge_dead
#print axioms ambientProjectiveChart_deadStratum_over
#print axioms ambientProjectiveChart_chartHodge_over
#print axioms offWorldDatum_deadStratum
#print axioms offWorldDatum_chartHodge_positiveWeight
#print axioms ambientProjectiveChart_monogenic_zero
#print axioms ambientProjectiveChart_chartHodge_zero
#print axioms ambientProjectiveChart_monogenic_pos
#print axioms ambientProjectiveChart_chartHodge_pos
#print axioms ambientProjectiveChart_stratum_classification
#print axioms ambientProjectiveChart_chartHodge
#print axioms lineDatum_chartHodge_zero
#print axioms twelvePoint_chartHodge_zero
#print axioms finitePoint_seed_of_chartHodge
#print axioms lineZero_seed_of_chartHodge
#print axioms lineOne_seed_of_chartHodge
#print axioms quadricWorld_chartHodge_of_orbitLaw
#print axioms not_chartHodgeStatement_of_zero_weightZero_classMap
#print axioms offWorldDatum_not_chartHodge_zero
#print axioms offWorldDatum_not_deadStratum_zero
#print axioms offWorldDatum_not_monogenicStratum_zero
#print axioms offWorldDatum_not_liveSeedSupplyStratum_zero
#print axioms offWorldDatum_weightZero_outsideStrata
#print axioms modelWorld_offWorldWeightZero_not_chartHodge
#print axioms modelWorld_allChartHodge_of_residues
#print axioms modelWorld_trichotomy_of_residues
#print axioms modelWorld_trichotomy_iff_allChartHodge
#print axioms modelWorld_bigradedBettiHodge_of_residues

end GSTStratificationModelWorlds

end -- noncomputable section

/-
MODULE STATUS (G2-9 — the stratification gate at the model worlds).

Delivered: the per-chart orbit trap (the gate's converse sliced per chart),
the generic Eq.rec datum transport, the DEAD discharges at every model
vanishing weight, the MONOGENIC discharges at ℙⁿ (weight-0 NEW from the
wave-10 connectedness reduction + the augmentation nonvanishing; positive
weights from the landed designed-chart rows; the full κ-free
classification `ambientProjectiveChart_stratum_classification`), the LIVE
discharges at the point/line/twelve weight-0 charts (the constructed
certificates through the trap; the line weight-1 row cited from the landed
span construction), the SEED sides manufactured at the three live charts by
the gate's own constructor, the R-QUADRIC chart-HC reading, the REFUTATION
battery at the off-world weight-0 chart (no stratum + no chart statement
at every nonempty off-world), and the family assembly under exactly the
landed closure's two residues: the stratum-by-stratum Law-6 trichotomy,
the all-chart-HC row, the gate's collapse iff, and the Stage-2G landing
through the chart-by-chart route.  ZERO placeholder tokens, ZERO
kernel-bridging tactics, ZERO new axioms; the expected receipt of every
`#print axioms` above is `[propext, Classical.choice, Quot.sound]`.
-/
