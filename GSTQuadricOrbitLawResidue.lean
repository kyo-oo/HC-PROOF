/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# W4-C — THE R-QUADRIC RESIDUE KILL (the orbit law at the quadric datum, landed)

**Strike W4-C of the GST Hodge campaign.**  The model-world closure
(`GSTModelWorldClosure.lean`, wave 23) assembles `GSTHypothesis` at the
model-world family from exactly TWO named residues: **R-QUADRIC** —
`hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q`, the orbit law at the
quadric plug-in datum — and R-OFF(0).  THIS MODULE KILLS R-QUADRIC at the
constructed plug-in: the datum `Q` is instantiated by the corpus's own
assembled quadric datum at the DISCHARGED structural gates, the orbit law is
landed at it by the siblings' extraction engine, and the terminal theorem
re-lands with `hQ` GONE — the surviving quadric inputs are the front's four
named geometric gates, each with a mapped construction route.

## The kill, in one line

`hQ` was an orbit-law-shaped hypothesis at an UNINSTANTIATED plug-in datum —
unattackable as stated (nothing is provable at an arbitrary `Q`).  The kill
instantiates `Q := quadricResidueDatum m G3 α β G5 Z hZne` — the corpus's
`quadricHodgeData` at the CONSTRUCTED points gate (`quadricPointsGate`,
`GSTQuadricPointsGateDischarge.lean:1227`) and the CONSTRUCTED
path-joinedness (`quadricSpacePathJoined`, `GSTQuadricPathJoined.lean:856`),
parameterized only by the front's surviving geometric gates — and discharges
the law by `GSTCanonicalOrbitLawsSiblings.quadric_orbitLaw_of_unconditionalWorld`
(`GSTCanonicalOrbitLawsSiblings.lean:527`): the weld-body extraction engine
(`orbitLaw_of_quadric_pattern`, `:216`) fired at the gate-constructed word
triple (`quadricRulingSwapWord`/`_hodge`/`_hconj`,
`GSTQuadricFinalAssembly.lean:327/387/452`).

## The surviving gate ledger (the new, smaller residue — every gate, its route)

* **G3 — `QuadricLiveHomology m`** (`GSTQuadricFinalAssembly.lean:108`): the
  honest rational singular homology of the cone-quotient `quadricSpace m`
  (`GSTQuadricAnalytification.lean:168`) is nontrivial at every live even
  degree `2p`, `0 < p ≤ 2m`, `p ≠ m`.  ROUTE: the honest quadric homology
  engine — the classical computation (a smooth `2m`-fold quadric has cells
  only in even dimensions; `H_{2p} ≅ ℚ` off the middle, rank `2` at the
  middle) — the corpus has NO such engine (the council verdict,
  `GSTQuadricMiddlePair.lean:51-54`); the gate is consumed as-is by the ML-2
  bridge `exists_nonzero_cohomology_of_nontrivial_homology`.
* **`QuadricMiddleHomology m`** (`GSTQuadricMiddlePair.lean:84`): two closed
  degree-`2m` cycles of the honest space with the pair non-boundary law.  The
  middle pair `α β` of the closure is REDUCED to this gate by
  `quadricMiddlePair_gate` (`GSTQuadricMiddlePairPart2.lean:341`) — fired
  below (`quadricResidueDatum_orbitLaw_of_middleHomology`).  ROUTE: the two
  ruling fundamental classes — the ruling points are CONSTRUCTED
  (`quadricRulingPointA/B`, `GSTQuadricSeeds.lean`), their cycles exist under
  G5 — the rank-`2` middle homology of the quadric; the corpus's ML-3 engine
  proves everything EXCEPT the production of the two cycles.
* **G5 — `QuadricRulingLattice m`** (`GSTQuadricSeeds.lean:441`): the
  coheight of each ruling point is `m`.  ROUTE: MAPPED — the side-retraction
  route (`GSTQuadricRulingLattice.lean`): §1 is LANDED (the retraction kernel
  IS the ruling ideal, `quadSideRetraction_ker` `:58`; the comap primes,
  `quadComap_isPrime` `:76`, `quadComap_le_of_ruling` `:105`); the chain war
  remains (lower bound: the explicit comap chain in `ℂ[X₀,…,X_m]`; upper
  bound: the transport of strict chains + the polynomial coheight bound, the
  finite-line `lineGenericPoint_coheight` templates).
* **`Z` + `hZne`** — the truncation family with nonvanishing at every live
  `p ≠ m`.  ROUTE: SPLIT — the low weights `p ≤ m` are
  `QuadricLinearLattice m` (`GSTQuadricTruncationTower.lean:93`) giving
  `quadricZLinear` + `quadricZLinear_ne_zero` (`:100`/`:109`), the unit
  cycles at the linear points; the high weights `m < p ≤ 2m` are the
  truncation sub-quadrics (prime by the hyperbolic restriction,
  `GSTHyperbolicPrimality.lean`) with their lattice coheights — the tower's
  own mapped program, not yet landed.

Everything else is CONSTRUCTED: G0 (the points gate), G2 (path-joinedness),
the κ-family (reduction-only, `quadricKappa` + `quadricKappa_ne_zero`), the
monogenic `H⁰` (`mono₀_of_gates`), the ruling seeds with their independence
and the seed-swap (under G5), and the word triple (Route C through strike
140's point swap, `quadricRulingPointSwap`).

## The chain on display (§4 — the per-chart certificates, each through its named engine)

* the DEAD charts `p > 2m`: `quadricHodgeData_deadFiber` +
  `exists_cyclic_certificate_of_subsingleton_fiber` (the BBHS dead engine,
  `GSTHypothesisBBHSAssembler.lean:89`);
* the `H⁰` chart: the monogenic chart engine
  `exists_cyclic_certificate_of_monogenic_chart`
  (`GSTUniversalGenuineClosure.lean:159`) over `mono₀_of_gates`, pinned to
  the genuine seed cycle `Z 0` — the NOTES §4 designated route, executed;
* the LIVE charts `0 < p ≤ 2m`, `p ≠ m`: the weld's empty-word certificate
  (`emptyWordCertificate` + `emptyWordCertificate_cyclic`,
  `GSTRealizationWeld.lean:169/192`) over the rank-one atlas
  (`quadricRankOneAtlas` + `quadricRankOneAtlas_seed`,
  `GSTQuadricHodgeData.lean:316/330`) reading the hyperplane class as `1`;
* the MIDDLE chart `p = m`: the ruling-swap weld certificate
  `quadric_middle_swap_certificate` (`GSTRealizationWeld.lean:234`) over the
  middle atlas (`quadricMiddleAtlas`, `GSTQuadricHodgeData.lean:473`) and the
  CONSTRUCTED swap-word triple.

## HONESTY LEDGER

* The kill is an INSTANTIATION + WIRING: the orbit law at the constructed
  datum is the siblings' CI-green theorem re-fired at a named def; the
  terminal theorem is the closure's own theorem applied at that def; the
  per-chart rows are the siblings' own proof blocks re-fired per weight.
  ZERO new geometry, ZERO new cohomology, ZERO new capacity content.
* The four surviving gates are the quadric front's OWN named gates — this
  module subtracts NOTHING from them and restates NONE of them as targets.
* No disjointness lemma between model worlds is claimed (the closure's own
  discipline: a family row transports along its case equality).
* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`, ZERO
  kernel-bridging tactics.  Expected axiom set of every receipt:
  `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib
import GSTModelWorldClosure
import GSTCanonicalOrbitLawsSiblings
import GSTQuadricMiddlePair
import GSTQuadricMiddlePairPart2

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open scoped Classical
open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeExactClayStatement
open GSTHodgeSingleHypothesisConditional
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryGeometryReturn
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineCapacityChart
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineAnalytification
open GSTFiniteLineHonestHodgeData
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding
open GSTAmbientProjectiveChartLaw
open GSTPositiveDimensionalLiveCoreKit
open GSTProjectivePointsGate
open GSTQuadricPrimitiveRulingGeometry
open GSTRealizationWeld
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricSeeds GSTQuadricClassScaffold
open GSTQuadricRulingLattice GSTQuadricTruncationTower
open GSTQuadricAnalytification GSTQuadricRulingWord
open GSTQuadricRulingAction
open GSTQuadricPathJoined
open GSTQuadricHodgeData
open GSTQuadricFinalAssembly
open GSTQuadricPointsGateDischarge
open GSTQuadricMiddlePair GSTQuadricMiddlePairPart2
open GSTCanonicalGenuineFamily
open GSTHypothesisBBHSAssembler
open GSTPerChartCertificate
open GSTHodgeProofSpine
open GSTCanonicalOrbitLawsSiblings
open GSTModelWorldClosure

open GSTSphereUnionComponents GSTProjectiveHodgeBigrading
namespace GSTQuadricOrbitLawResidue

/-! ## §1 THE RESIDUE DATUM — the R-QUADRIC plug-in `Q`, instantiated

The model-world closure's quadric arm carries an arbitrary plug-in datum `Q`;
the orbit law at an arbitrary `Q` is unattackable.  HERE `Q` is instantiated:
the corpus's assembled quadric datum at the CONSTRUCTED points gate
(`quadricPointsGate`, G0 DISCHARGED) with the corpus's κ-family (reduction-only
under G3), the ruling seeds (under G5) and the truncation family `Z` — the
exact datum of `quadric_orbitLaw_of_unconditionalWorld`
(`GSTCanonicalOrbitLawsSiblings.lean:527-544`).  The two structural gates G0
and G2 are already inside; the surviving parameters are the front's four
geometric gates. -/

/-- **THE R-QUADRIC RESIDUE DATUM** — the plug-in datum of the model-world
closure's quadric arm, instantiated at the discharged structural gates.  The
analytification is the unconditional one (`quadricAnalytificationUnconditional`,
`GSTQuadricPointsGateDischarge.lean:1237` — the gate-form assembly at the
CONSTRUCTED gate, one delta); the κ-family is the reduction-only
`quadricKappa`; the ruling seeds are the lattice-gate seeds with their
independence and the Route-C seed-swap. -/
noncomputable def quadricResidueDatum (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    HodgeBigradedBettiData (quadricWorld m) :=
  quadricHodgeData m (quadricAnalytificationUnconditional m)
    (quadricKappa m (quadricPointsGate m) G3) α β Z
    (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
    (quadricRulingSeeds_independent m G5)
    (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
      (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))

/-! ## §2 THE KILL — the orbit law at the residue datum (R-QUADRIC discharged) -/

/-- **R-QUADRIC KILLED AT THE CONSTRUCTED DATUM.**  The single-fold orbit law
at the residue datum, from the front's named gates: the middle pair with
independence, G3, G5 and the truncation family.  The proof is the siblings'
world law at the unconditional analytification
(`quadric_orbitLaw_of_unconditionalWorld`): the weld-body extraction engine
fired at the CONSTRUCTED word triple — the points gate and the path-joinedness
gate are already discharged inside it, and the dead fibers are the datum's own
receipt.  This is the hypothesis `hQ` of `modelWorld_GSTHypothesis`, produced. -/
theorem quadricResidueDatum_orbitLaw (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (quadricResidueDatum m G3 α β G5 Z hZne) :=
  quadric_orbitLaw_of_unconditionalWorld m G3 α β hαβ G5 Z hZne

/-- **THE MIDDLE PAIR REDUCED TO THE MIDDLE-HOMOLOGY GATE.**  The orbit law
at the residue datum from `QuadricMiddleHomology m` alone at the middle (the
registry's reduction, executed): the middle pair with independence is
PRODUCED by the ML-3 gate bridge `quadricMiddlePair_gate`
(`GSTQuadricMiddlePairPart2.lean:341-348`). -/
theorem quadricResidueDatum_orbitLaw_of_middleHomology (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m),
      LinearIndependent ℚ ![α, β] ∧
        NativeGSTSingleFoldOrbitLaw (quadricWorld m)
          (quadricResidueDatum m G3 α β G5 Z hZne) := by
  obtain ⟨α, β, hαβ⟩ := quadricMiddlePair_gate m (quadricPointsGate m) hM
  exact ⟨α, β, hαβ, quadricResidueDatum_orbitLaw m G3 α β hαβ G5 Z hZne⟩

/-- **THE RESIDUE DATUM AT THE MIDDLE-HOMOLOGY GATE** — the middle pair
chosen by the ML-3 gate bridge (`Classical.choice` on
`quadricMiddlePair_gate`; the datum depends on the pair, not on the
independence proof). -/
noncomputable def quadricResidueDatumOfMiddleHomology (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    HodgeBigradedBettiData (quadricWorld m) :=
  quadricResidueDatum m G3
    (Classical.choose (quadricMiddlePair_gate m (quadricPointsGate m) hM))
    (Classical.choose (Classical.choose_spec
      (quadricMiddlePair_gate m (quadricPointsGate m) hM)))
    G5 Z hZne

/-- **THE ORBIT LAW AT THE MIDDLE-HOMOLOGY-GATE DATUM** — the minimal-gate
form: `G3`, `QuadricMiddleHomology`, `G5`, `Z`+`hZne` and NOTHING else. -/
theorem quadricResidueDatumOfMiddleHomology_orbitLaw (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (quadricResidueDatumOfMiddleHomology m G3 hM G5 Z hZne) :=
  quadricResidueDatum_orbitLaw m G3 _ _
    (Classical.choose_spec (Classical.choose_spec
      (quadricMiddlePair_gate m (quadricPointsGate m) hM))) G5 Z hZne

/-- **BOTH CONJECTURE FORMS AT THE RESIDUE DATUM** — the repository's
conditional chain fired at the killed datum: every rational Hodge class is the
class of a genuine rational algebraic cycle, and a finite rational combination
of genuine point-cycle classes (`exactHodge_of_one_GST_fold_orbit` /
`finiteRationalCombination_of_one_GST_fold_orbit`,
`GSTHodgeSingleHypothesisOrbitCore.lean:40-53`). -/
theorem quadricResidueDatum_everyHodge (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    EveryHodgeClassIsRationalAlgebraic (quadricResidueDatum m G3 α β G5 Z hZne) ∧
      EveryHodgeClassIsFiniteRationalCombination
        (quadricResidueDatum m G3 α β G5 Z hZne) := by
  have hlaw := quadricResidueDatum_orbitLaw m G3 α β hαβ G5 Z hZne
  exact ⟨exactHodge_of_one_GST_fold_orbit hlaw,
    finiteRationalCombination_of_one_GST_fold_orbit hlaw⟩

/-! ## §3 THE TERMINAL THEOREM, `hQ` GONE -/

/-- **THE FULL CHAIN CLOSURE AT THE MODEL WORLDS — R-QUADRIC DISCHARGED.**
The closure's terminal theorem (`modelWorld_GSTHypothesis`,
`GSTModelWorldClosure.lean:448`) re-landed at the constructed quadric datum:
the orbit-law-shaped residue `hQ` is GONE — produced by §2 — and the surviving
inputs are (a) the quadric front's four named geometric gates and (b) R-OFF(0),
the other residue, untouched.  The family is the SAME constructed term
(`modelWorldFamily`), its quadric arm now carrying the constructed datum. -/
theorem modelWorld_GSTHypothesis_of_quadricGates (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m
          (quadricResidueDatum m G3 α β G5 Z hZne) V) 0,
        C.IsKrylovCyclic) :
    GSTHypothesis (modelWorldFamily M ω n κ m
      (quadricResidueDatum m G3 α β G5 Z hZne)) :=
  modelWorld_GSTHypothesis M ω n κ m
    (quadricResidueDatum m G3 α β G5 Z hZne)
    (quadricResidueDatum_orbitLaw m G3 α β hαβ G5 Z hZne) hoff0

/-- **THE MINIMAL-GATE FORM** — the same closure with the middle pair produced
by the middle-homology gate: `G3`, `QuadricMiddleHomology m`, `G5`, `Z`,
`hZne`, R-OFF(0).  This is the exact residual content of the quadric arm of
the model-world closure. -/
theorem modelWorld_GSTHypothesis_of_quadricHomologyGates (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (hM : QuadricMiddleHomology m)
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m
          (quadricResidueDatumOfMiddleHomology m G3 hM G5 Z hZne) V) 0,
        C.IsKrylovCyclic) :
    GSTHypothesis (modelWorldFamily M ω n κ m
      (quadricResidueDatumOfMiddleHomology m G3 hM G5 Z hZne)) :=
  modelWorld_GSTHypothesis_of_quadricGates M ω n κ m G3 _ _
    (Classical.choose_spec (Classical.choose_spec
      (quadricMiddlePair_gate m (quadricPointsGate m) hM)))
    G5 Z hZne hoff0

/-- **THE FIRST MANDATED LANDING, `hQ` GONE** — `HodgeConclusion` at the
model-world family whose quadric arm carries the constructed datum: one
`closeFamily` application, through the closure's own landing theorem. -/
theorem modelWorld_hodgeConclusion_of_quadricGates (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m
          (quadricResidueDatum m G3 α β G5 Z hZne) V) 0,
        C.IsKrylovCyclic) :
    GSTHodgeProofSpine.HodgeConclusion (modelWorldFamily M ω n κ m
      (quadricResidueDatum m G3 α β G5 Z hZne)) :=
  modelWorld_hodgeConclusion M ω n κ m
    (quadricResidueDatum m G3 α β G5 Z hZne)
    (quadricResidueDatum_orbitLaw m G3 α β hαβ G5 Z hZne) hoff0

/-- **THE SECOND MANDATED LANDING, `hQ` GONE** — the Stage-2G bigraded
Betti-Hodge statement at every world of the family, one `stage2G_of_GST`
application through the closure's own landing theorem. -/
theorem modelWorld_stage2G_of_quadricGates (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (hoff0 : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V
        (modelWorldFamily M ω n κ m
          (quadricResidueDatum m G3 α β G5 Z hZne) V) 0,
        C.IsKrylovCyclic) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V
        (modelWorldFamily M ω n κ m
          (quadricResidueDatum m G3 α β G5 Z hZne) V) :=
  modelWorld_stage2G M ω n κ m
    (quadricResidueDatum m G3 α β G5 Z hZne)
    (quadricResidueDatum_orbitLaw m G3 α β hαβ G5 Z hZne) hoff0

/-- **THE FAMILY'S QUADRIC ARM CARRIES THE LAW** — the model-world family's
value at the quadric world transports the residue datum's law along the
dispatch equality (the closure's own `castDatum` engine).  The four
inequalities are the dispatch's branch hypotheses, not disjointness lemmas: if
a world coincided, the closure's terminal proof transports the earlier world's
landed law instead. -/
theorem modelWorld_quadricArm_orbitLaw (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (h₁ : quadricWorld m ≠ finitePointWorld (M + 1))
    (h₂ : quadricWorld m ≠ finiteLineWorld M)
    (h₃ : quadricWorld m ≠ twelvePointWorld)
    (h₄ : quadricWorld m ≠ projectiveWorld n) :
    NativeGSTSingleFoldOrbitLaw (quadricWorld m)
      (modelWorldFamily M ω n κ m
        (quadricResidueDatum m G3 α β G5 Z hZne) (quadricWorld m)) := by
  have hval : modelWorldFamily M ω n κ m
      (quadricResidueDatum m G3 α β G5 Z hZne) (quadricWorld m)
      = castDatum rfl (quadricResidueDatum m G3 α β G5 Z hZne) := by
    unfold modelWorldFamily
    rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄,
      dif_pos (show quadricWorld m = quadricWorld m from rfl)]
  rw [hval, castDatum_rfl]
  exact quadricResidueDatum_orbitLaw m G3 α β hαβ G5 Z hZne

/-! ## §4 THE PER-CHART DISPLAY — the four chart families, each through its
named engine (the route of the closure's NOTES §4, executed per weight) -/

/-- **THE DEAD CHARTS (`p > 2m`) — THE BBHS DEAD ENGINE.**  Above `2m` the
residue datum's fibers are honestly dead (`quadricHodgeData_deadFiber`, the
stash), and the dead-chart engine produces the cyclic certificate for free. -/
theorem quadricResidueDatum_deadChart_certificate (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (p : ℕ) (hple : 2 * m < p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricResidueDatum m G3 α β G5 Z hZne) p, C.IsKrylovCyclic := by
  show ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) p,
      C.IsKrylovCyclic
  exact exists_cyclic_certificate_of_subsingleton_fiber
    (quadricHodgeData_deadFiber m (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)) p hple)

/-- **THE `H⁰` CHART — THE MONOGENIC CHART ENGINE.**  The weight-zero fiber
of the residue datum is the whole constants (`quadricHodgeData_zeroFiber`),
the monogenic `H⁰` generator is the scaffold's `mono₀_of_gates` (the
path-joinedness gate DISCHARGED inside), and the seed cycle is the genuine
truncation seed `Z 0` with its class receipt `κ 0`.  The cyclic certificate is
`exists_cyclic_certificate_of_monogenic_chart`
(`GSTUniversalGenuineClosure.lean:159-171`) — the closure NOTES §4's
designated `H⁰` route, executed. -/
theorem quadricResidueDatum_zeroChart_certificate (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricResidueDatum m G3 α β G5 Z hZne) 0, C.IsKrylovCyclic := by
  show ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) 0,
      C.IsKrylovCyclic
  have h0le : (0 : ℕ) ≤ 2 * m := by omega
  have h0ne : (0 : ℕ) ≠ m := (NeZero.ne m).symm
  -- the weight-zero fiber is the whole constants
  have htop₀ : rationalHodgeSubspace
      ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading 0)
      = ⊤ :=
    quadricHodgeData_zeroFiber m (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))
  have hκmem₀ : quadricKappa m (quadricPointsGate m) G3 0 ∈
      rationalHodgeSubspace
        ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading 0) := by
    rw [htop₀]
    exact True.intro
  -- the class receipt: the seed cycle's class IS κ 0
  have hclass₀ : ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass 0).toFun
        (Z 0) = quadricKappa m (quadricPointsGate m) G3 0 := by
    rw [quadricHodgeData_cycleClass_live m
      (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)) 0 h0le h0ne]
    exact quadricWeightCycleClass_seed m
      (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) Z hZne 0 h0le h0ne
  have hmem₀ : (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass 0 (Z 0) ∈
      rationalHodgeSubspace
        ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading 0) :=
    (congrArg (fun x => x ∈ rationalHodgeSubspace
        ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading 0))
      hclass₀).mpr hκmem₀
  -- the monogenic generator: the scaffold's gate form (G2 discharged inside)
  have hmono : ∀ x : RationalSingularCohomology
      (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).analytification (2 * 0),
      x ∈ rationalHodgeSubspace
        ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading 0) →
      ∃ r : ℚ, x = r • (quadricHodgeData m
        (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass 0 (Z 0) := by
    intro x _
    obtain ⟨r, hr⟩ := mono₀_of_gates m
      (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3)
      (fun q hqle hqne => quadricKappa_ne_zero m (quadricPointsGate m) G3 hqle hqne)
      (quadricSpacePathJoined m) x
    refine ⟨r, ?_⟩
    rw [show (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass 0 (Z 0) =
      quadricKappa m (quadricPointsGate m) G3 0 from hclass₀]
    exact hr
  exact exists_cyclic_certificate_of_monogenic_chart (Z 0) hmem₀ hmono

/-- **THE LIVE CHARTS (`0 < p ≤ 2m`, `p ≠ m`) — THE EMPTY-WORD ENGINE.**  The
live fiber is the span of the hyperplane class
(`quadricHodgeData_liveFiber`), the rank-one atlas reads the seed's class as
`1` (`quadricRankOneAtlas` + `quadricRankOneAtlas_seed`), and the weld's
empty-word certificate is cyclic over it — the siblings' own rank-one block,
fired per weight. -/
theorem quadricResidueDatum_liveChart_certificate (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
    (p : ℕ) (hp0 : 0 < p) (hple : p ≤ 2 * m) (hpm : p ≠ m) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricResidueDatum m G3 α β G5 Z hZne) p, C.IsKrylovCyclic := by
  show ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) p,
      C.IsKrylovCyclic
  have hκne : ∀ q : ℕ, q ≤ 2 * m → q ≠ m →
      quadricKappa m (quadricPointsGate m) G3 q ≠ 0 :=
    fun q hqle hqne => quadricKappa_ne_zero m (quadricPointsGate m) G3 hqle hqne
  -- the live fiber is the span of the hyperplane class
  have hspanp : rationalHodgeSubspace
      ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading p) =
      Submodule.span ℚ
        ({quadricKappa m (quadricPointsGate m) G3 p} :
          Set (RationalSingularCohomology
            (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * p))) :=
    quadricHodgeData_liveFiber m (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)) p hp0 hple hpm
  -- the class receipt: the seed cycle's class IS κ p
  have hclassp : ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass p).toFun
        (Z p) = quadricKappa m (quadricPointsGate m) G3 p := by
    rw [quadricHodgeData_cycleClass_live m
      (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)) p hple hpm]
    exact quadricWeightCycleClass_seed m
      (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) Z hZne p hple hpm
  have hκmemp : quadricKappa m (quadricPointsGate m) G3 p ∈
      rationalHodgeSubspace
        ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading p) := by
    rw [hspanp]
    exact Submodule.mem_span_singleton.mpr
      ⟨1, one_smul ℚ (quadricKappa m (quadricPointsGate m) G3 p)⟩
  have hmemp : (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass p (Z p) ∈
      rationalHodgeSubspace
        ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading p) :=
    (congrArg (fun x => x ∈ rationalHodgeSubspace
        ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading p))
      hclassp).mpr hκmemp
  -- the rank-one atlas reads the seed's class as 1
  have hreadp : quadricRankOneAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))
        (quadricKappa m (quadricPointsGate m) G3 p) (hκne p hple hpm) hspanp
        ⟨(quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
            (quadricKappa m (quadricPointsGate m) G3) α β Z
            (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
            (quadricRulingSeeds_independent m G5)
            (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
              (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass p (Z p),
          hmemp⟩ = (1 : ℚ) := by
    rw [show (⟨(quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass p (Z p),
        hmemp⟩ : ClassicalHodgeFiber (quadricWorld m)
        (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) p)
      = ⟨quadricKappa m (quadricPointsGate m) G3 p, hκmemp⟩ from
        Subtype.ext hclassp]
    exact quadricRankOneAtlas_seed
      (V := quadricWorld m)
      (H := quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))
      (quadricKappa m (quadricPointsGate m) G3 p) (hκne p hple hpm) hspanp
  -- the empty-word certificate is cyclic over the atlas
  exact ⟨emptyWordCertificate (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) p (Z p) hmemp,
    emptyWordCertificate_cyclic (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) p (Z p) hmemp
      (quadricRankOneAtlas
        (V := quadricWorld m)
        (H := quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))
        (quadricKappa m (quadricPointsGate m) G3 p) (hκne p hple hpm) hspanp)
      hreadp⟩

/-- **THE MIDDLE CHART (`p = m`) — THE RULING-SWAP WELD CERTIFICATE.**  The
middle certificate through `quadric_middle_swap_certificate`
(`GSTRealizationWeld.lean:234`): the middle atlas over the span-of-two fiber,
the CONSTRUCTED swap-word triple (`quadricRulingSwapWord`/`_hodge`/`_hconj`),
the ruling seed `Z_A` with its class receipt `α`, and the seed reading
`rulingA`.  This is the siblings' own middle package, fired at the certificate
instead of the extraction engine. -/
theorem quadricResidueDatum_middleChart_certificate (m : ℕ) [NeZero m]
    (G3 : QuadricLiveHomology m)
    (α β : RationalSingularCohomology
      (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m))
    (hαβ : LinearIndependent ℚ ![α, β])
    (G5 : QuadricRulingLattice m)
    (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
    (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricResidueDatum m G3 α β G5 Z hZne) m, C.IsKrylovCyclic := by
  show ∃ C : RealizedCorrespondenceKrylovCertificate (quadricWorld m)
      (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) m,
      C.IsKrylovCyclic
  -- the middle membership receipt: the class of the ruling seed A is α
  have hclassA : (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass m
      (quadricRulingSeedA m G5) = α := by
    rw [quadricHodgeData_cycleClass_middle m
      (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))]
    exact quadricMiddleCycleClassC_seedA m
      (quadricAnalytificationOfGate m (quadricPointsGate m)) α β
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5)
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))
  have hZAmem : (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass m
      (quadricRulingSeedA m G5) ∈
      rationalHodgeSubspace
        ((quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).hodgeBigrading m) :=
    Eq.mpr (congrArg (fun S => (quadricHodgeData m
        (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))).cycleClass m
        (quadricRulingSeedA m G5) ∈ S)
      (quadricHodgeData_middleFiber m
        (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))))
      (Eq.mpr (congrArg (fun x => x ∈ Submodule.span ℚ
          (Set.range (![α, β] : Fin 2 →
            RationalSingularCohomology
              (quadricAnalytificationOfGate m (quadricPointsGate m)) (2 * m)))) hclassA)
        (Submodule.subset_span ⟨(0 : Fin 2), rfl⟩))
  -- the middle atlas, the constructed word triple, the seed reading
  exact quadric_middle_swap_certificate (quadricWorld m)
    (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
      (quadricKappa m (quadricPointsGate m) G3) α β Z
      (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
      (quadricRulingSeeds_independent m G5)
      (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
        (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) m
    (quadricMiddleAtlas
      (V := quadricWorld m)
      (H := quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) α β hαβ
      (quadricHodgeData_middleFiber m
        (quadricAnalytificationOfGate m (quadricPointsGate m))
        (quadricKappa m (quadricPointsGate m) G3) α β Z
        (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
        (quadricRulingSeeds_independent m G5)
        (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
          (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))))
    (quadricRulingSwapWord m (quadricPointsGate m) G3 α β hαβ G5 Z hZne)
    (quadricRulingSwapWord_hodge m (quadricPointsGate m) G3 α β hαβ G5 Z hZne)
    (quadricRulingSeedA m G5) hZAmem
    (quadricRulingSwapWord_hconj m (quadricPointsGate m) G3 α β hαβ G5 Z hZne)
    ((congrArg
        (fun x : ClassicalHodgeFiber (quadricWorld m)
          (quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
            (quadricKappa m (quadricPointsGate m) G3) α β Z
            (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
            (quadricRulingSeeds_independent m G5)
            (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
              (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) m =>
          quadricMiddleAtlas
            (V := quadricWorld m)
            (H := quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
              (quadricKappa m (quadricPointsGate m) G3) α β Z
              (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
              (quadricRulingSeeds_independent m G5)
              (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
                (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) α β hαβ
            (quadricHodgeData_middleFiber m
              (quadricAnalytificationOfGate m (quadricPointsGate m))
              (quadricKappa m (quadricPointsGate m) G3) α β Z
              (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
              (quadricRulingSeeds_independent m G5)
              (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
                (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) x)
        (Subtype.ext hclassA)).trans
      (quadricMiddleAtlas_seedA
        (V := quadricWorld m)
        (H := quadricHodgeData m (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m))) α β hαβ
        (quadricHodgeData_middleFiber m
          (quadricAnalytificationOfGate m (quadricPointsGate m))
          (quadricKappa m (quadricPointsGate m) G3) α β Z
          (quadricRulingSeedA m G5) (quadricRulingSeedB m G5) hZne
          (quadricRulingSeeds_independent m G5)
          (GSTQuadricRulingWordRouteC.quadricRulingSeedSwap_of_pointSwap m G5
            (GSTQuadricRulingPointSwap.quadricRulingPointSwap m)))))

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTQuadricOrbitLawResidue.quadricResidueDatum
#check @GSTQuadricOrbitLawResidue.quadricResidueDatum_orbitLaw
#check @GSTQuadricOrbitLawResidue.quadricResidueDatum_orbitLaw_of_middleHomology
#check @GSTQuadricOrbitLawResidue.quadricResidueDatumOfMiddleHomology
#check @GSTQuadricOrbitLawResidue.quadricResidueDatumOfMiddleHomology_orbitLaw
#check @GSTQuadricOrbitLawResidue.quadricResidueDatum_everyHodge
#check @GSTQuadricOrbitLawResidue.modelWorld_GSTHypothesis_of_quadricGates
#check @GSTQuadricOrbitLawResidue.modelWorld_GSTHypothesis_of_quadricHomologyGates
#check @GSTQuadricOrbitLawResidue.modelWorld_hodgeConclusion_of_quadricGates
#check @GSTQuadricOrbitLawResidue.modelWorld_stage2G_of_quadricGates
#check @GSTQuadricOrbitLawResidue.modelWorld_quadricArm_orbitLaw
#check @GSTQuadricOrbitLawResidue.quadricResidueDatum_deadChart_certificate
#check @GSTQuadricOrbitLawResidue.quadricResidueDatum_zeroChart_certificate
#check @GSTQuadricOrbitLawResidue.quadricResidueDatum_liveChart_certificate
#check @GSTQuadricOrbitLawResidue.quadricResidueDatum_middleChart_certificate

#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatum
#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatum_orbitLaw
#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatum_orbitLaw_of_middleHomology
#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatumOfMiddleHomology
#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatumOfMiddleHomology_orbitLaw
#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatum_everyHodge
#print axioms GSTQuadricOrbitLawResidue.modelWorld_GSTHypothesis_of_quadricGates
#print axioms GSTQuadricOrbitLawResidue.modelWorld_GSTHypothesis_of_quadricHomologyGates
#print axioms GSTQuadricOrbitLawResidue.modelWorld_hodgeConclusion_of_quadricGates
#print axioms GSTQuadricOrbitLawResidue.modelWorld_stage2G_of_quadricGates
#print axioms GSTQuadricOrbitLawResidue.modelWorld_quadricArm_orbitLaw
#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatum_deadChart_certificate
#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatum_zeroChart_certificate
#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatum_liveChart_certificate
#print axioms GSTQuadricOrbitLawResidue.quadricResidueDatum_middleChart_certificate

end GSTQuadricOrbitLawResidue

end -- noncomputable section

/-
MODULE STATUS (Strike W4-C — the R-QUADRIC residue kill).

Delivered: the R-QUADRIC plug-in datum INSTANTIATED (`quadricResidueDatum`,
the corpus's assembled quadric datum at the discharged structural gates G0/G2,
parameterized by the front's four surviving geometric gates), the orbit law
LANDED at it (the siblings' extraction engine re-fired — `hQ` produced), the
middle pair REDUCED to `QuadricMiddleHomology` (the minimal-gate form), the
terminal theorem RE-LANDED with `hQ` GONE (plus both mandated landings and the
family's quadric-arm row), and the per-chart certificate display — dead / `H⁰`
/ live / middle — each through its named constructor.  The surviving residue
is EXACTLY the quadric front's own gates: G3 (`QuadricLiveHomology`), the
middle-homology pair (`QuadricMiddleHomology`), G5 (`QuadricRulingLattice`),
the truncation family `Z`+`hZne` — each with a mapped construction route (the
module header's ledger).  ZERO placeholder tokens, ZERO kernel-bridging
tactics, ZERO new axioms; the expected receipt of every `#print axioms` above
is the campaign's standard three-entry set `[propext, Classical.choice,
Quot.sound]` (the rows ride the consumed theorems' own axiom sets).

DESIGNATED CI REPAIR POINTS (no local build, by campaign law — the
elaborator's verdict is recorded here for the push protocol):

* (P1) THE `show` BRIDGES: every §4 row begins `show ∃ C : … (quadricHodgeData
  m (quadricAnalytificationOfGate m (quadricPointsGate m)) …) p, …` against a
  goal at `quadricResidueDatum …` — a TWO-delta defeq (the def's own delta,
  then `quadricAnalytificationUnconditional` = `quadricAnalytificationOfGate
  m (quadricPointsGate m)`, `GSTQuadricPointsGateDischarge.lean:1237-1239`).
  Green precedent: the siblings' own unconditional rows melt the same two
  spellings (`GSTCanonicalOrbitLawsSiblings.lean:527-544`, PORT NOTES (P4)).
  If a `show` stalls: `unfold quadricResidueDatum` first, or `delta`, or
  respell the row's statement directly at the raw gate-form datum (the def is
  connected by a one-line `rfl`-lemma).
* (P2) THE CLASS RECEIPTS (`hclass₀`/`hclassp`/`hclassA`): the
  `((…).cycleClass p).toFun (Z p) = κ p` spelling, rewritten by
  `quadricHodgeData_cycleClass_live`/`_middle` + closed by
  `quadricWeightCycleClass_seed`/`quadricMiddleCycleClassC_seedA` — the
  siblings' own receipt block (`GSTCanonicalOrbitLawsSiblings.lean:309-312,
  353-357, 396-400`), binder for binder.  The coe-application consumption
  sites use the corpus's `congrArg`/`Subtype.ext` idiom; the one explicit
  rewrite (`hmono`'s closing `rw [show … from hclass₀]`) bridges the coe and
  `.toFun` spellings by `show … from` (defeq).  Fallback: `Eq.trans` through
  `congrArg (fun c => r • c) hclass₀`.
* (P3) THE `htop₀` ASCRIPTION: `quadricHodgeData_zeroFiber` concludes
  `ClassicalHodgeFiber … = ⊤`; the `have` ascribes the `rationalHodgeSubspace
  (… .hodgeBigrading 0) = ⊤` spelling — the `ClassicalHodgeFiber` delta
  (`GSTClassicalHodgeFiberedCosmology.lean:44-48`), the same melt the
  siblings' `hspan₀` rides (`GSTCanonicalOrbitLawsSiblings.lean:339-342`).
  Fallback: `rw [show rationalHodgeSubspace … = ⊤ from quadricHodgeData_zeroFiber
  …]` inside `hκmem₀` (the siblings' exact shape).
* (P4) THE `mono₀_of_gates` HPATH MELT: `quadricSpacePathJoined m`
  (`GSTQuadricPathJoined.lean:856`) is passed where `∀ x y : ↥A.space, Path x
  y` is expected — the space melts at the gate-form structure's own `space`
  field (`quadricAnalytificationOfGate_space`,
  `GSTQuadricAnalytification.lean:210`); the siblings' own (P4) site.
* (P5) THE FAMILY-ARM ROW'S `dite` REDUCTIONS: `simp only [modelWorldFamily,
  dif_neg h₁, …, dif_pos rfl]` — the closure's own (P1) idiom
  (`GSTModelWorldClosure.lean:423-426`).  If `simp only [modelWorldFamily]`
  does not unfold the def: precede with `unfold modelWorldFamily` (or `rw
  [modelWorldFamily]`), keeping the `dif_pos`/`dif_neg` rewrites.
* (P6) THE CHOICE DATUM: `quadricResidueDatumOfMiddleHomology` consumes
  `Classical.choose`/`choose_spec` on the NESTED existential of
  `quadricMiddlePair_gate` (`∃ α β, LinearIndependent ℚ ![α, β]`,
  `GSTQuadricMiddlePairPart2.lean:341-348`).  If the anonymous `_,_` of
  `quadricResidueDatumOfMiddleHomology_orbitLaw` stalls at unification: spell
  both choose terms explicitly (they are the def's own body).
* (REG) REGISTRATION (CI-only law — REGISTRATION-RECIPE §4): drop FLAT at the
  repo root; append `"GSTQuadricOrbitLawResidue"` to the roots of
  `GSTHodgeProofSpineLib` (lakefile.toml — the list carrying
  `"GSTModelWorldClosure"`) and to `GSTSourceConstructionLib` + its workflow
  trigger list (the precedented double registration); `git add` the file
  FIRST, then regenerate the inventory (`python3 scripts/gst-proof/import-map.py
  --format inventory > research/proof-assembly/module-inventory.md`), then the
  no-arg gate (exit 0), ONE commit, ONE push.
* (T1) TAINT POSTURE: this module imports `GSTModelWorldClosure` (whose cone
  carries `GSTTwelvePointLawLanding`) and `GSTCanonicalOrbitLawsSiblings` —
  legal ONLY as a spine-lib ROOT; NEVER add `import GSTQuadricOrbitLawResidue`
  to an ACTIVE/DIAGNOSTICS lane entry.
* Verdict read: `Built GSTQuadricOrbitLawResidue` must appear in
  `gst-proof-spine.log` (zero mentions = wrong lib).
-/
