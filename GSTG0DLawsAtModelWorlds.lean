import Mathlib
import GSTRecordAtModelWorldsAssembly
import GSTClassicalHodgeGeometricSpineKernelReduction
import GSTClassicalHodgeNativeOperatorCohomologyRealization
import GSTClassicalHodgeGradedNativeCohomologyRealization
import GSTClassicalHodgePrimitivePushforwardNaturality
import GSTClassicalHodgeProjectivePointTransport
import GSTFinitePointCohomology
import GSTTwelvePointCohomology
import GSTFiniteLineHonestHodgeData

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# R6-C06 — G0-D LAWS 2 AND 3 AT THE MODEL WORLDS:
# THE KERNEL-STABILITY MANUFACTURE AT THE CONSTRUCTED DATUMS

**Strike R6-C06 of the wave-26 M1 swarm** (TODO-MASTER, M1 row, task C06:
"G0-D laws 2/3 at the model worlds (the kernel-stability manufacture at the
honest datums)").  The W3-C anchor `GSTG0DArbitraryWorld` (landed 5afdba9)
froze laws 2/3 as EXACT GATES at arbitrary `V` — `ArbitraryGysinData`
(`CycleClassPushforwardNaturality`) and `ArbitraryLefschetzData`
(`GradedLefschetzRealization`) — and built the OPERATOR-FREE ROUTES:
each gate is MANUFACTURED from the kernel stability of its native operator
(`ArbitraryGysinData.ofKernelStable` via `ambientOperator`,
`ArbitraryLefschetzData.ofKernelStable` via `gradedAmbientOperator`) and each
gate IMPLIES that stability.  The C05 record `toClassicalG0InputsAtModelWorlds`
consumes the three world spines through `ModelWorldsRecordGates` — laws 2/3
frozen as exact gates inside each spine record, C06's designated plug point.
This module MANUFACTURES those three gates:

* §0 the engine, at ANY `(V, H)`: the Gysin square manufactured from kernel
  stability (`gysinGateOfKernelStable`, the W3-C
  `ArbitraryGysinData.ofKernelStable` twin at a single datum), the
  spine-level converse rows (every spine forces the kernel families — the
  exact obstruction ledger), the full spine from the kernel-level ledger
  (`worldSpineOfKernelLedger`, through the corpus's own
  `KernelReducedGeometricCycleClassSpine.toGeometricCycleClassSpine`), and
  the four FREE-ROW blades (kernel stability is FREE wherever the target
  cohomology group is a subsingleton or the weight's cycle-class map is the
  zero map — for law 2; wherever the TARGET weight's cycle-class map is the
  zero map — for law 3);

* §1 the finite-point world: law 2's kernel row FREE at every positive
  weight (the constructed vanishing `finitePointCohomology_subsingleton`),
  law 3's kernel row FREE at EVERY weight (the target weight is positive),
  laws 1/5 FREE at every weight (fiber-top at weight zero — the corpus's
  own `zeroFiber_eq_top` — and the subsingleton collapse above), and the
  single named weight-zero pushforward seam;

* §2 the finite-line world: the dead weights of the constructed datum carry
  the ZERO cycle-class map (the datum's own match arm), so law 2's kernel row
  is FREE at every weight `≥ 2`, law 3's at every weight `≥ 1`, and law 1 at
  every dead weight; the three live-weight kernel rows (pushforward at
  weights zero and one, the graded successor at weight zero) ride as the
  named seams, and law 5's dead arms are derived from the FL-VANISH seam
  (its exact frozen shape at the record's own analytification);

* §3 the twelve-point world: the §1 twins (the constructed vanishing
  `twelvePointCohomology_subsingleton`, the corpus's own `zeroFiber_eq_top`);

* §4 THE CONSUMPTION OF C05's RECORD: `modelWorldsRecordGatesOfKernelLedgers`
  (the three world spines manufactured from the kernel ledgers — the
  record's spine field becomes a TERM at all three worlds), the field
  receipts, `toClassicalG0InputsAtModelWorlds_of_kernelLedgers` (the full
  `ClassicalG0Inputs` at the manufactured battery), the per-world spine
  receipts (`record_spine_point/line/twelve` — the record's spine field AT
  each world IS the gate's spine, through the dispatch melt), and the
  converses (`modelWorlds_gates_*_kernelStable_*` — C05's gates battery
  forces the kernel rows at the constructed datums: the exact obstruction
  ledger read at the record).

## HONESTY LEDGER

* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.
* Every manufactured square/pair is the corpus's own operator
  (`ambientOperator` / `gradedAmbientOperator`) — no independently selected
  cohomology action anywhere, no surjectivity statement, no algebraicity
  statement, no field says any Hodge class is algebraic.
* The named seams are carried OPENLY in their exact `KernelStable` /
  `GradedKernelStable` / spine-law shapes, never assumed away: the two
  weight-zero pushforward rows (point, twelve), the two live-weight
  pushforward rows and the weight-zero graded successor row (line), the
  line laws 1/5, and the FL-VANISH seam.  Every free row is a theorem of
  the corpus's own constructed vanishings and fiber rows.
* Expected axiom set of every receipt: `[propext, Classical.choice,
  Quot.sound]`.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgePrimitivePushforwardNaturality
open GSTClassicalHodgePrincipalCutSuccessorOperator
open GSTFinitePointWorldCarrier
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTFiniteLineOverBase
open GSTFiniteLineHonestHodgeData
open GSTFiniteLinePointsGateDischarge
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTCanonicalGenuineFamily
open GSTCanonicalOrbitLaws
open GSTHodgeProofSpine
open GSTModelWorldClosure
open GSTG0DArbitraryWorld
open GSTG0GateDischargeGAGA
open GSTG0IdentificationSeam
open GSTG0BFinitePoint
open GSTG0BFiniteLine
open GSTG0BTwelvePoint
open GSTUniversalGenuineClosure
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeNativeOperatorCohomologyRealization
open GSTClassicalHodgeGradedNativeCohomologyRealization
open GSTClassicalHodgeGeometricSpineKernelReduction
open GSTRecordAtModelWorldsAssembly
open GSTFinitePointCohomology
open GSTTwelvePointCohomology
open GSTClassicalHodgeCrossWeightNativePropagation

namespace GSTG0DLawsAtModelWorlds

/-! ## §0 The manufacture engine at one datum (any `V`, any `H`) -/

/-- **THE GYSIN GATE, MANUFACTURED FROM KERNEL STABILITY (G0-D law 2 at one
datum).**  The canonical ambient operator of the kernel-stable native
pushforward satisfies the exact Gysin square — the W3-C
`ArbitraryGysinData.ofKernelStable` twin (`GSTG0DArbitraryWorld.lean:422-428`)
restated at a single `(V, H)`, so the world sections below fire it at the
constructed datums. -/
noncomputable def gysinGateOfKernelStable {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} (p : Nat) (f : V.X ⟶ V.X)
    (hK : KernelStable (H := H) (smoothProjectiveNativePushforward V f p)) :
    GeometricPushforwardNaturality V H p f where
  cohomologyPushforward :=
    ambientOperator (smoothProjectiveNativePushforward V f p) hK
  naturality := fun Z =>
    (cycleClass_ambientOperator (smoothProjectiveNativePushforward V f p) hK Z).symm

/-- **THE MANUFACTURED SQUARE'S OPERATOR IS THE AMBIENT OPERATOR**
(definitional) — the W3-C `arbitrary_pushforward_naturality_operator` twin. -/
theorem gysinGateOfKernelStable_operator {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} (p : Nat) (f : V.X ⟶ V.X)
    (hK : KernelStable (H := H) (smoothProjectiveNativePushforward V f p)) :
    (gysinGateOfKernelStable p f hK).cohomologyPushforward =
      ambientOperator (smoothProjectiveNativePushforward V f p) hK :=
  rfl

/-- **EVERY SPINE FORCES LAW 2'S KERNEL ROW (the exact obstruction ledger,
source side).**  Any functoriality square at `(V, H, p, f)` — in particular
any spine field of any record — forces kernel stability of the native
pushforward (`GeometricPushforwardNaturality.kernelStable`,
`GSTClassicalHodgePrimitivePushforwardNaturality.lean:64-70`). -/
theorem spine_pushforward_kernelStable {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} (S : GeometricCycleClassSpine V H)
    (p : Nat) (f : V.X ⟶ V.X) :
    KernelStable (H := H) (smoothProjectiveNativePushforward V f p) :=
  (S.pushforward_naturality p f).kernelStable

/-- **EVERY SPINE FORCES LAW 3'S KERNEL ROW (the exact obstruction ledger,
successor side).**  Any graded pair whose native side is the geometry-built
principal-cut successor — in particular any spine field of any record —
forces graded kernel stability of the successor
(`principalCut_kernelStable_of_pair`,
`GSTClassicalHodgeGeometricSpineKernelReduction.lean:186-195`). -/
theorem spine_principalCut_kernelStable {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} (S : GeometricCycleClassSpine V H) (p : Nat) :
    GradedKernelStable (H := H) (successorNativeOperator V p) :=
  principalCut_kernelStable_of_pair (H := H) p (S.principalCutPair p)
    (S.principalCutPair_native p)

/-- **THE FULL SPINE FROM THE KERNEL-LEVEL LEDGER.**  Law 1, the two
kernel-stability families, and law 5 at the manufactured cup give the whole
`GeometricCycleClassSpine` — one application of the corpus's own reduced-spine
constructor (`KernelReducedGeometricCycleClassSpine.toGeometricCycleClassSpine`,
`GSTClassicalHodgeGeometricSpineKernelReduction.lean:273-307`): the squares
and the graded pairs are THEOREMS of the descent machinery, never stored. -/
noncomputable def worldSpineOfKernelLedger {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V}
    (t1 : ∀ (p : Nat) (Z : codimensionCycles V.X p),
      H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (k2 : ∀ (p : Nat) (f : V.X ⟶ V.X),
      KernelStable (H := H) (smoothProjectiveNativePushforward V f p))
    (k3 : ∀ (p : Nat),
      GradedKernelStable (H := H) (successorNativeOperator V p))
    (t5 : ∀ (p : Nat) (alpha : RationalSingularCohomology H.analytification (2 * p)),
      alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
        gradedAmbientOperator (successorNativeOperator V p) (k3 p) alpha ∈
          rationalHodgeSubspace (H.hodgeBigrading (p + 1))) :
    GeometricCycleClassSpine V H :=
  KernelReducedGeometricCycleClassSpine.toGeometricCycleClassSpine
    (V := V) (H := H) ⟨t1, k2, ⟨k3, t5⟩⟩

/-- Receipt: the manufactured spine's law-2 square carries the ambient
operator of the ledger's kernel row (definitional). -/
theorem worldSpine_pushforward_naturality_operator
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (t1 : ∀ (p : Nat) (Z : codimensionCycles V.X p),
      H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (k2 : ∀ (p : Nat) (f : V.X ⟶ V.X),
      KernelStable (H := H) (smoothProjectiveNativePushforward V f p))
    (k3 : ∀ (p : Nat),
      GradedKernelStable (H := H) (successorNativeOperator V p))
    (t5 : ∀ (p : Nat) (alpha : RationalSingularCohomology H.analytification (2 * p)),
      alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
        gradedAmbientOperator (successorNativeOperator V p) (k3 p) alpha ∈
          rationalHodgeSubspace (H.hodgeBigrading (p + 1)))
    (p : Nat) (f : V.X ⟶ V.X) :
    ((worldSpineOfKernelLedger t1 k2 k3 t5).pushforward_naturality p f).cohomologyPushforward =
      ambientOperator (smoothProjectiveNativePushforward V f p) (k2 p f) :=
  rfl

/-- Receipt: the manufactured spine's graded pair IS the corpus's
`principalCutPairOfKernelStable` at the ledger's graded row (definitional). -/
theorem worldSpine_principalCutPair
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (t1 : ∀ (p : Nat) (Z : codimensionCycles V.X p),
      H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (k2 : ∀ (p : Nat) (f : V.X ⟶ V.X),
      KernelStable (H := H) (smoothProjectiveNativePushforward V f p))
    (k3 : ∀ (p : Nat),
      GradedKernelStable (H := H) (successorNativeOperator V p))
    (t5 : ∀ (p : Nat) (alpha : RationalSingularCohomology H.analytification (2 * p)),
      alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
        gradedAmbientOperator (successorNativeOperator V p) (k3 p) alpha ∈
          rationalHodgeSubspace (H.hodgeBigrading (p + 1)))
    (p : Nat) :
    (worldSpineOfKernelLedger t1 k2 k3 t5).principalCutPair p =
      principalCutPairOfKernelStable (H := H) p (k3 p) :=
  rfl

/-! ### The four free-row blades -/

/-- **LAW 2'S KERNEL ROW IS FREE AT A SUBSINGLETON TARGET.**  Wherever the
degree-`2p` rational singular cohomology of the datum's analytification is a
subsingleton, every class is zero and kernel stability costs nothing. -/
theorem kernelStable_of_subsingleton_target {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (A : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p)
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * p))) :
    KernelStable (H := H) A := by
  haveI := hsub
  intro Z _
  exact Subsingleton.elim _ 0

/-- **LAW 3'S KERNEL ROW IS FREE AT A SUBSINGLETON TARGET.**  Same blade,
graded: the target weight `q`'s cohomology is a subsingleton. -/
theorem gradedKernelStable_of_subsingleton_target {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p q : Nat}
    (A : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X q)
    (hsub : Subsingleton (RationalSingularCohomology H.analytification (2 * q))) :
    GradedKernelStable (H := H) A := by
  haveI := hsub
  intro Z _
  exact Subsingleton.elim _ 0

/-- **LAW 2'S KERNEL ROW IS FREE AT A ZERO CYCLE-CLASS MAP.**  Wherever the
datum's weight-`p` cycle-class map is the zero map, both sides of the kernel
condition are zero by construction. -/
theorem kernelStable_of_cycleClass_zero {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (A : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p)
    (hcl : H.cycleClass p = 0) :
    KernelStable (H := H) A := by
  intro Z _
  rw [hcl]
  rfl

/-- **LAW 3'S KERNEL ROW IS FREE AT A ZERO TARGET CYCLE-CLASS MAP.**  Same
blade, graded: the datum's weight-`(p+1)` cycle-class map is the zero map. -/
theorem gradedKernelStable_of_target_cycleClass_zero {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (A : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X (p + 1))
    (hcl : H.cycleClass (p + 1) = 0) :
    GradedKernelStable (H := H) A := by
  intro Z _
  rw [hcl]
  rfl

/-! ## §1 The finite-point world: every positive weight free, one seam -/

/-- **LAW 2'S KERNEL ROW AT THE FINITE-POINT WORLD, EVERY POSITIVE WEIGHT,
FREE.**  The constructed vanishing
(`finitePointCohomology_subsingleton`, `GSTFinitePointCohomology.lean:607`)
kills the obstruction at every `p ≥ 1`: the target group is a subsingleton,
every class is zero. -/
theorem point_pushforward_kernelStable_pos (M : ℕ) [NeZero M]
    (p : Nat) (hp : 0 < p)
    (f : (finitePointWorld (M + 1)).X ⟶ (finitePointWorld (M + 1)).X) :
    KernelStable (H := finitePointHodgeData (M + 1))
      (smoothProjectiveNativePushforward (finitePointWorld (M + 1)) f p) := by
  haveI hsub : Subsingleton (RationalSingularCohomology
      (finitePointHodgeData (M + 1)).analytification (2 * p)) :=
    finitePointCohomology_subsingleton (M + 1) (2 * p) (by omega)
  exact kernelStable_of_subsingleton_target _ hsub

/-- **LAW 3'S KERNEL ROW AT THE FINITE-POINT WORLD, EVERY WEIGHT, FREE.**
The target weight is `p + 1`, always positive — the constructed vanishing
collapses the whole graded obstruction at the point world. -/
theorem point_graded_kernelStable (M : ℕ) [NeZero M] (p : Nat) :
    GradedKernelStable (H := finitePointHodgeData (M + 1))
      (successorNativeOperator (finitePointWorld (M + 1)) p) := by
  haveI hsub : Subsingleton (RationalSingularCohomology
      (finitePointHodgeData (M + 1)).analytification (2 * (p + 1))) :=
    finitePointCohomology_subsingleton (M + 1) (2 * (p + 1)) (by omega)
  exact gradedKernelStable_of_subsingleton_target _ hsub

/-- **LAW 2'S KERNEL FAMILY AT THE FINITE-POINT WORLD**, from the one named
weight-zero seam (the weight-zero transport of the degree map) plus the free
positive rows. -/
noncomputable def point_pushforward_kernelStable (M : ℕ) [NeZero M]
    (pk0 : ∀ f : (finitePointWorld (M + 1)).X ⟶ (finitePointWorld (M + 1)).X,
      KernelStable (H := finitePointHodgeData (M + 1))
        (smoothProjectiveNativePushforward (finitePointWorld (M + 1)) f 0))
    (p : Nat) (f : (finitePointWorld (M + 1)).X ⟶ (finitePointWorld (M + 1)).X) :
    KernelStable (H := finitePointHodgeData (M + 1))
      (smoothProjectiveNativePushforward (finitePointWorld (M + 1)) f p) := by
  rcases p with _ | q
  · exact pk0 f
  · exact point_pushforward_kernelStable_pos M (q + 1) (by omega) f

/-- **LAW 1 AT THE FINITE-POINT WORLD, EVERY WEIGHT, FREE.**  Weight zero:
the rational Hodge fiber is the entire `H⁰` (the corpus's own
`zeroFiber_eq_top`, `GSTFinitePointHodgeData.lean:371-378` — the live
rank-`M+1` fiber of the zero-dimensional world).  Positive weights: the
target group is a subsingleton, the class is zero, and zero lies in every
submodule. -/
theorem point_law_one (M : ℕ) [NeZero M] (p : Nat)
    (Z : codimensionCycles (finitePointWorld (M + 1)).X p) :
    (finitePointHodgeData (M + 1)).cycleClass p Z ∈
      rationalHodgeSubspace ((finitePointHodgeData (M + 1)).hodgeBigrading p) := by
  rcases p with _ | q
  · have htop : rationalHodgeSubspace
        ((finitePointHodgeData (M + 1)).hodgeBigrading 0) = ⊤ := by
      rw [finitePointHodgeData_bigrading_zero (N := M + 1)]
      exact GSTFinitePointHodgeData.zeroFiber_eq_top (N := M + 1)
    rw [htop]
    trivial
  · haveI hsub : Subsingleton (RationalSingularCohomology
        (finitePointHodgeData (M + 1)).analytification (2 * (q + 1))) :=
      finitePointCohomology_subsingleton (M + 1) (2 * (q + 1)) (by omega)
    rw [Subsingleton.elim ((finitePointHodgeData (M + 1)).cycleClass (q + 1) Z) 0]
    exact Submodule.zero_mem _

/-- **LAW 5 AT THE FINITE-POINT WORLD, EVERY WEIGHT, FREE.**  The manufactured
cup lands in weight `p + 1` — always positive, always a subsingleton target
group, so the transported class is zero and zero lies in every submodule. -/
theorem point_law_five (M : ℕ) [NeZero M] (p : Nat)
    (alpha : RationalSingularCohomology
      (finitePointHodgeData (M + 1)).analytification (2 * p))
    (halpha : alpha ∈
      rationalHodgeSubspace ((finitePointHodgeData (M + 1)).hodgeBigrading p)) :
    gradedAmbientOperator (successorNativeOperator (finitePointWorld (M + 1)) p)
        (point_graded_kernelStable M p) alpha ∈
      rationalHodgeSubspace ((finitePointHodgeData (M + 1)).hodgeBigrading (p + 1)) := by
  haveI hsub : Subsingleton (RationalSingularCohomology
      (finitePointHodgeData (M + 1)).analytification (2 * (p + 1))) :=
    finitePointCohomology_subsingleton (M + 1) (2 * (p + 1)) (by omega)
  rw [Subsingleton.elim
      (gradedAmbientOperator (successorNativeOperator (finitePointWorld (M + 1)) p)
        (point_graded_kernelStable M p) alpha) 0]
  exact Submodule.zero_mem _

/-- **THE FINITE-POINT WORLD'S SPINE, MANUFACTURED FROM THE KERNEL LEDGER.**
The one named seam (the weight-zero pushforward kernel row) plus the free
rows give the full spine — C05's `ModelWorldsRecordGates.pointSpine` demand,
discharged by the operator-free routes. -/
noncomputable def pointSpineOfKernelLedger (M : ℕ) [NeZero M]
    (pk0 : ∀ f : (finitePointWorld (M + 1)).X ⟶ (finitePointWorld (M + 1)).X,
      KernelStable (H := finitePointHodgeData (M + 1))
        (smoothProjectiveNativePushforward (finitePointWorld (M + 1)) f 0)) :
    GeometricCycleClassSpine (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) :=
  worldSpineOfKernelLedger (point_law_one M) (point_pushforward_kernelStable M pk0)
    (point_graded_kernelStable M) (point_law_five M)

/-- **LAW 2'S GATE EXISTS AT THE FINITE-POINT WORLD, EVERY WEIGHT, UNDER THE
ONE SEAM.**  The corpus's own exact descent law
(`geometricPushforwardNaturality_nonempty_iff_kernelStable`,
`GSTClassicalHodgeGeometricSpineKernelReduction.lean:152-168`) turns the
kernel family into the existence of the functoriality square — the gate
C05's record demands at the point world. -/
theorem point_g0D_lawTwo_nonempty (M : ℕ) [NeZero M]
    (pk0 : ∀ f : (finitePointWorld (M + 1)).X ⟶ (finitePointWorld (M + 1)).X,
      KernelStable (H := finitePointHodgeData (M + 1))
        (smoothProjectiveNativePushforward (finitePointWorld (M + 1)) f 0))
    (p : Nat) (f : (finitePointWorld (M + 1)).X ⟶ (finitePointWorld (M + 1)).X) :
    Nonempty (GeometricPushforwardNaturality (finitePointWorld (M + 1))
      (finitePointHodgeData (M + 1)) p f) :=
  (geometricPushforwardNaturality_nonempty_iff_kernelStable
    (H := finitePointHodgeData (M + 1)) p f).mpr
      (point_pushforward_kernelStable M pk0 p f)

/-- **LAW 3'S GATE EXISTS AT THE FINITE-POINT WORLD, EVERY WEIGHT, FREE.**
The graded kernel row is free at every weight, so the corpus's own
`principalCutPair_nonempty_iff_kernelStable`
(`GSTClassicalHodgeGeometricSpineKernelReduction.lean:216-225`) gives the
graded pair with the native side — no seam at all at the point world. -/
theorem point_g0D_lawThree_nonempty (M : ℕ) [NeZero M] (p : Nat) :
    ∃ T : GradedCycleClassOperatorPair (finitePointWorld (M + 1))
        (finitePointHodgeData (M + 1)) p (p + 1),
      T.cycleOperator = successorNativeOperator (finitePointWorld (M + 1)) p :=
  (principalCutPair_nonempty_iff_kernelStable
    (H := finitePointHodgeData (M + 1)) p).mpr (point_graded_kernelStable M p)

/-! ## §2 The finite-line world: the dead weights free, three live seams -/

/-- **THE DEAD WEIGHTS OF THE CONSTRUCTED LINE DATUM CARRY THE ZERO
CYCLE-CLASS MAP.**  The datum's own match arm
(`GSTFiniteLineHonestHodgeData.lean:213-217`, the `| (p + 2) => 0` slot) —
the rcases-`rfl` twin of the kernel-green
`finiteLineHodgeDataHonest_hstash` (`:357-367`). -/
theorem line_cycleClass_dead (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : Nat) (hp : 2 ≤ p) :
    (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).cycleClass p = 0 := by
  rcases p with _ | _ | q
  · exact absurd hp (by omega)
  · exact absurd hp (by omega)
  · rfl

/-- **LAW 2'S KERNEL ROW AT THE LINE WORLD, EVERY DEAD WEIGHT, FREE** — the
zero-map blade. -/
theorem line_pushforward_kernelStable_dead (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : Nat) (hp : 2 ≤ p)
    (f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X) :
    KernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (smoothProjectiveNativePushforward (finiteLineWorld M) f p) :=
  kernelStable_of_cycleClass_zero _
    (line_cycleClass_dead M ω p hp)

/-- **LAW 3'S KERNEL ROW AT THE LINE WORLD, EVERY WEIGHT `≥ 1`, FREE.**  The
target weight `p + 1` is dead, its cycle-class map is zero. -/
theorem line_graded_kernelStable_pos (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : Nat) (hp : 1 ≤ p) :
    GradedKernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (successorNativeOperator (finiteLineWorld M) p) :=
  gradedKernelStable_of_target_cycleClass_zero _
    (line_cycleClass_dead M ω (p + 1) (by omega))

/-- **LAW 2'S KERNEL FAMILY AT THE LINE WORLD**, from the two named
live-weight seams (weights zero and one) plus the free dead rows. -/
noncomputable def line_pushforward_kernelStable (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (lk0 : ∀ f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X,
      KernelStable (H := finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        (smoothProjectiveNativePushforward (finiteLineWorld M) f 0))
    (lk1 : ∀ f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X,
      KernelStable (H := finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        (smoothProjectiveNativePushforward (finiteLineWorld M) f 1))
    (p : Nat) (f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X) :
    KernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (smoothProjectiveNativePushforward (finiteLineWorld M) f p) := by
  rcases p with _ | _ | q
  · exact lk0 f
  · exact lk1 f
  · exact line_pushforward_kernelStable_dead M ω (q + 2) (by omega) f

/-- **LAW 3'S KERNEL FAMILY AT THE LINE WORLD**, from the one named
weight-zero seam plus the free rows above it. -/
noncomputable def line_graded_kernelStable (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (lg0 : GradedKernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (successorNativeOperator (finiteLineWorld M) 0))
    (p : Nat) :
    GradedKernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (successorNativeOperator (finiteLineWorld M) p) := by
  rcases p with _ | q
  · exact lg0
  · exact line_graded_kernelStable_pos M ω (q + 1) (by omega)

/-- **LAW 1 AT THE LINE WORLD, EVERY DEAD WEIGHT, FREE.**  The class is the
zero map's value; zero lies in every submodule. -/
theorem line_law_one_dead (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (p : Nat) (hp : 2 ≤ p)
    (Z : codimensionCycles (finiteLineWorld M).X p) :
    (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).cycleClass p Z ∈
      rationalHodgeSubspace ((finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading p) := by
  have hzero : (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω).cycleClass p Z = 0 := by
    rw [line_cycleClass_dead M ω p hp]
    rfl
  rw [hzero]
  exact Submodule.zero_mem _

/-- **LAW 5 AT THE LINE WORLD, FROM THE FL-VANISH SEAM AND THE WEIGHT-ZERO
SEAM.**  Every dead arm (`p ≥ 1`: the cup lands in the dead weight `p + 1 ≥
2`, whose target group the FL-VANISH seam — its exact frozen shape at the
record's own analytification — declares a subsingleton) is killed by
collapse; the single live arm `p = 0` rides as the named seam.  The
FL-VANISH seam is consumed, never restated as a target. -/
theorem line_law_five_of_gates (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (lg0 : GradedKernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (successorNativeOperator (finiteLineWorld M) 0))
    (hvan : ∀ p : Nat, 2 ≤ p →
      Subsingleton (RationalSingularCohomology
        (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω).analytification (2 * p)))
    (h₀ : ∀ alpha : RationalSingularCohomology
        (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω).analytification 0,
      alpha ∈ rationalHodgeSubspace ((finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading 0) →
        gradedAmbientOperator (successorNativeOperator (finiteLineWorld M) 0)
          (line_graded_kernelStable M ω lg0 0) alpha ∈
          rationalHodgeSubspace ((finiteLineHodgeDataHonest M
            (finiteLineAnalytificationUnconditional M)
            (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading 1)) :
    ∀ (p : Nat) (alpha : RationalSingularCohomology
        (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω).analytification (2 * p)),
      alpha ∈ rationalHodgeSubspace ((finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading p) →
        gradedAmbientOperator (successorNativeOperator (finiteLineWorld M) p)
          (line_graded_kernelStable M ω lg0 p) alpha ∈
          rationalHodgeSubspace ((finiteLineHodgeDataHonest M
            (finiteLineAnalytificationUnconditional M)
            (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading (p + 1)) := by
  intro p alpha halpha
  rcases p with _ | q
  · exact h₀ alpha halpha
  · haveI hsub := hvan (q + 2) (by omega)
    rw [Subsingleton.elim
        (gradedAmbientOperator (successorNativeOperator (finiteLineWorld M) (q + 1))
          (line_graded_kernelStable M ω lg0 (q + 1)) alpha) 0]
    exact Submodule.zero_mem _

/-- **THE LINE WORLD'S SPINE, MANUFACTURED FROM THE KERNEL LEDGER.**  The
three named live-weight seams (pushforward kernel rows at weights zero and
one, the graded successor row at weight zero) plus the line laws 1/5 give
the full spine — C05's `ModelWorldsRecordGates.lineSpine` demand, discharged
by the operator-free routes. -/
noncomputable def lineSpineOfKernelLedger (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (lk0 : ∀ f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X,
      KernelStable (H := finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        (smoothProjectiveNativePushforward (finiteLineWorld M) f 0))
    (lk1 : ∀ f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X,
      KernelStable (H := finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        (smoothProjectiveNativePushforward (finiteLineWorld M) f 1))
    (lg0 : GradedKernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (successorNativeOperator (finiteLineWorld M) 0))
    (lt1 : ∀ (p : Nat) (Z : codimensionCycles (finiteLineWorld M).X p),
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω).cycleClass p Z ∈
        rationalHodgeSubspace ((finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading p))
    (lt5 : ∀ (p : Nat) (alpha : RationalSingularCohomology
        (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω).analytification (2 * p)),
      alpha ∈ rationalHodgeSubspace ((finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading p) →
        gradedAmbientOperator (successorNativeOperator (finiteLineWorld M) p)
          (line_graded_kernelStable M ω lg0 p) alpha ∈
          rationalHodgeSubspace ((finiteLineHodgeDataHonest M
            (finiteLineAnalytificationUnconditional M)
            (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading (p + 1))) :
    GeometricCycleClassSpine (finiteLineWorld M)
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω) :=
  worldSpineOfKernelLedger lt1 (line_pushforward_kernelStable M ω lk0 lk1)
    (line_graded_kernelStable M ω lg0) lt5

/-- **LAW 2'S GATE EXISTS AT THE LINE WORLD, EVERY WEIGHT, UNDER THE TWO
LIVE SEAMS.**  The corpus's own exact descent law at the constructed line
datum. -/
theorem line_g0D_lawTwo_nonempty (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (lk0 : ∀ f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X,
      KernelStable (H := finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        (smoothProjectiveNativePushforward (finiteLineWorld M) f 0))
    (lk1 : ∀ f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X,
      KernelStable (H := finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω)
        (smoothProjectiveNativePushforward (finiteLineWorld M) f 1))
    (p : Nat) (f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X) :
    Nonempty (GeometricPushforwardNaturality (finiteLineWorld M)
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω) p f) :=
  (geometricPushforwardNaturality_nonempty_iff_kernelStable
    (H := finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω) p f).mpr
      (line_pushforward_kernelStable M ω lk0 lk1 p f)

/-- **LAW 3'S GATE EXISTS AT THE LINE WORLD, EVERY WEIGHT, UNDER THE ONE
LIVE SEAM.**  The graded pair with the native side exists from the kernel
family — the corpus's own graded descent law at the constructed line
datum. -/
theorem line_g0D_lawThree_nonempty (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (lg0 : GradedKernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (successorNativeOperator (finiteLineWorld M) 0))
    (p : Nat) :
    ∃ T : GradedCycleClassOperatorPair (finiteLineWorld M)
        (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω) p (p + 1),
      T.cycleOperator = successorNativeOperator (finiteLineWorld M) p :=
  (principalCutPair_nonempty_iff_kernelStable
    (H := finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω) p).mpr
      (line_graded_kernelStable M ω lg0 p)

/-! ## §3 The twelve-point world: the §1 twins -/

/-- **LAW 2'S KERNEL ROW AT THE TWELVE-POINT WORLD, EVERY POSITIVE WEIGHT,
FREE** — the constructed vanishing
(`twelvePointCohomology_subsingleton`, `GSTTwelvePointCohomology.lean:539`). -/
theorem twelve_pushforward_kernelStable_pos (p : Nat) (hp : 0 < p)
    (f : twelvePointWorld.X ⟶ twelvePointWorld.X) :
    KernelStable (H := twelvePointHodgeData)
      (smoothProjectiveNativePushforward twelvePointWorld f p) := by
  haveI hsub : Subsingleton (RationalSingularCohomology
      twelvePointHodgeData.analytification (2 * p)) :=
    twelvePointCohomology_subsingleton (2 * p) (by omega)
  exact kernelStable_of_subsingleton_target _ hsub

/-- **LAW 3'S KERNEL ROW AT THE TWELVE-POINT WORLD, EVERY WEIGHT, FREE.** -/
theorem twelve_graded_kernelStable (p : Nat) :
    GradedKernelStable (H := twelvePointHodgeData)
      (successorNativeOperator twelvePointWorld p) := by
  haveI hsub : Subsingleton (RationalSingularCohomology
      twelvePointHodgeData.analytification (2 * (p + 1))) :=
    twelvePointCohomology_subsingleton (2 * (p + 1)) (by omega)
  exact gradedKernelStable_of_subsingleton_target _ hsub

/-- **LAW 2'S KERNEL FAMILY AT THE TWELVE-POINT WORLD**, from the one named
weight-zero seam plus the free positive rows. -/
noncomputable def twelve_pushforward_kernelStable
    (tk0 : ∀ f : twelvePointWorld.X ⟶ twelvePointWorld.X,
      KernelStable (H := twelvePointHodgeData)
        (smoothProjectiveNativePushforward twelvePointWorld f 0))
    (p : Nat) (f : twelvePointWorld.X ⟶ twelvePointWorld.X) :
    KernelStable (H := twelvePointHodgeData)
      (smoothProjectiveNativePushforward twelvePointWorld f p) := by
  rcases p with _ | q
  · exact tk0 f
  · exact twelve_pushforward_kernelStable_pos (q + 1) (by omega) f

/-- **LAW 1 AT THE TWELVE-POINT WORLD, EVERY WEIGHT, FREE.**  Weight zero:
the corpus's own live fiber row (`zeroFiber_eq_top`,
`GSTTwelvePointHodgeData.lean:353-363`); positive weights: the subsingleton
collapse. -/
theorem twelve_law_one (p : Nat)
    (Z : codimensionCycles twelvePointWorld.X p) :
    twelvePointHodgeData.cycleClass p Z ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading p) := by
  rcases p with _ | q
  · have htop : rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading 0) = ⊤ := by
      rw [twelvePointHodgeData_bigrading_zero]
      exact GSTTwelvePointHodgeData.zeroFiber_eq_top
    rw [htop]
    trivial
  · haveI hsub : Subsingleton (RationalSingularCohomology
        twelvePointHodgeData.analytification (2 * (q + 1))) :=
      twelvePointCohomology_subsingleton (2 * (q + 1)) (by omega)
    rw [Subsingleton.elim (twelvePointHodgeData.cycleClass (q + 1) Z) 0]
    exact Submodule.zero_mem _

/-- **LAW 5 AT THE TWELVE-POINT WORLD, EVERY WEIGHT, FREE.** -/
theorem twelve_law_five (p : Nat)
    (alpha : RationalSingularCohomology twelvePointHodgeData.analytification (2 * p))
    (halpha : alpha ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading p)) :
    gradedAmbientOperator (successorNativeOperator twelvePointWorld p)
        (twelve_graded_kernelStable p) alpha ∈
      rationalHodgeSubspace (twelvePointHodgeData.hodgeBigrading (p + 1)) := by
  haveI hsub : Subsingleton (RationalSingularCohomology
      twelvePointHodgeData.analytification (2 * (p + 1))) :=
    twelvePointCohomology_subsingleton (2 * (p + 1)) (by omega)
  rw [Subsingleton.elim
      (gradedAmbientOperator (successorNativeOperator twelvePointWorld p)
        (twelve_graded_kernelStable p) alpha) 0]
  exact Submodule.zero_mem _

/-- **THE TWELVE-POINT WORLD'S SPINE, MANUFACTURED FROM THE KERNEL LEDGER** —
C05's `ModelWorldsRecordGates.twelveSpine` demand, discharged by the
operator-free routes under the one named weight-zero seam. -/
noncomputable def twelveSpineOfKernelLedger
    (tk0 : ∀ f : twelvePointWorld.X ⟶ twelvePointWorld.X,
      KernelStable (H := twelvePointHodgeData)
        (smoothProjectiveNativePushforward twelvePointWorld f 0)) :
    GeometricCycleClassSpine twelvePointWorld twelvePointHodgeData :=
  worldSpineOfKernelLedger twelve_law_one (twelve_pushforward_kernelStable tk0)
    twelve_graded_kernelStable twelve_law_five

/-- **LAW 2'S GATE EXISTS AT THE TWELVE-POINT WORLD, EVERY WEIGHT, UNDER THE
ONE SEAM.** -/
theorem twelve_g0D_lawTwo_nonempty
    (tk0 : ∀ f : twelvePointWorld.X ⟶ twelvePointWorld.X,
      KernelStable (H := twelvePointHodgeData)
        (smoothProjectiveNativePushforward twelvePointWorld f 0))
    (p : Nat) (f : twelvePointWorld.X ⟶ twelvePointWorld.X) :
    Nonempty (GeometricPushforwardNaturality twelvePointWorld
      twelvePointHodgeData p f) :=
  (geometricPushforwardNaturality_nonempty_iff_kernelStable
    (H := twelvePointHodgeData) p f).mpr
      (twelve_pushforward_kernelStable tk0 p f)

/-- **LAW 3'S GATE EXISTS AT THE TWELVE-POINT WORLD, EVERY WEIGHT, FREE.** -/
theorem twelve_g0D_lawThree_nonempty (p : Nat) :
    ∃ T : GradedCycleClassOperatorPair twelvePointWorld twelvePointHodgeData p (p + 1),
      T.cycleOperator = successorNativeOperator twelvePointWorld p :=
  (principalCutPair_nonempty_iff_kernelStable
    (H := twelvePointHodgeData) p).mpr (twelve_graded_kernelStable p)

/-! ## §4 THE CONSUMPTION OF C05's RECORD — the gates battery, the spine
receipts, the obstruction ledger at the record -/

variable (M : ℕ) [NeZero M]
variable (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
variable (D : ArbitraryBCInputs)
variable (T1 : ArbitraryAlgebraicIsHodge D) (G : ArbitraryGysinData D)
variable (L : ArbitraryLefschetzData D) (T5 : ArbitraryLefschetzHodge D L)
variable (pk0 : ∀ f : (finitePointWorld (M + 1)).X ⟶ (finitePointWorld (M + 1)).X,
    KernelStable (H := finitePointHodgeData (M + 1))
      (smoothProjectiveNativePushforward (finitePointWorld (M + 1)) f 0))
variable (tk0 : ∀ f : twelvePointWorld.X ⟶ twelvePointWorld.X,
    KernelStable (H := twelvePointHodgeData)
      (smoothProjectiveNativePushforward twelvePointWorld f 0))
variable (lk0 : ∀ f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X,
    KernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (smoothProjectiveNativePushforward (finiteLineWorld M) f 0))
variable (lk1 : ∀ f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X,
    KernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (smoothProjectiveNativePushforward (finiteLineWorld M) f 1))
variable (lg0 : GradedKernelStable (H := finiteLineHodgeDataHonest M
      (finiteLineAnalytificationUnconditional M)
      (finiteLineAnalytificationUnconditional_space M) ω)
    (successorNativeOperator (finiteLineWorld M) 0))
variable (lt1 : ∀ (p : Nat) (Z : codimensionCycles (finiteLineWorld M).X p),
    (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).cycleClass p Z ∈
      rationalHodgeSubspace ((finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading p))
variable (lt5 : ∀ (p : Nat) (alpha : RationalSingularCohomology
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).analytification (2 * p)),
    alpha ∈ rationalHodgeSubspace ((finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading p) →
      gradedAmbientOperator (successorNativeOperator (finiteLineWorld M) p)
        (line_graded_kernelStable M ω lg0 p) alpha ∈
      rationalHodgeSubspace ((finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω).hodgeBigrading (p + 1)))

/-- **C05's GATE BATTERY, MANUFACTURED FROM THE KERNEL LEDGERS.**  The three
world spines of `ModelWorldsRecordGates` — laws 2/3 frozen as exact gates
inside each spine record — are MANUFACTURED from the kernel-stability rows
at the constructed datums via the operator-free routes: the point and
twelve worlds each under their one weight-zero seam (all other rows free),
the line world under its three live-weight seams and its laws 1/5.  Given
these rows, `toClassicalG0InputsAtModelWorlds` needs NO gate at the three
worlds — the spine field is a term. -/
noncomputable def modelWorldsRecordGatesOfKernelLedgers :
    ModelWorldsRecordGates M ω where
  pointSpine := pointSpineOfKernelLedger M pk0
  lineSpine := lineSpineOfKernelLedger M ω lk0 lk1 lg0 lt1 lt5
  twelveSpine := twelveSpineOfKernelLedger tk0

/-- Receipt: the manufactured battery's point spine IS
`pointSpineOfKernelLedger M pk0` (definitional, the `where` projection). -/
theorem modelWorldsRecordGatesOfKernelLedgers_pointSpine :
    (modelWorldsRecordGatesOfKernelLedgers M ω pk0 tk0 lk0 lk1 lg0 lt1 lt5).pointSpine
      = pointSpineOfKernelLedger M pk0 :=
  rfl

/-- Receipt: the manufactured battery's line spine IS
`lineSpineOfKernelLedger M ω lk0 lk1 lg0 lt1 lt5` (definitional). -/
theorem modelWorldsRecordGatesOfKernelLedgers_lineSpine :
    (modelWorldsRecordGatesOfKernelLedgers M ω pk0 tk0 lk0 lk1 lg0 lt1 lt5).lineSpine
      = lineSpineOfKernelLedger M ω lk0 lk1 lg0 lt1 lt5 :=
  rfl

/-- Receipt: the manufactured battery's twelve spine IS
`twelveSpineOfKernelLedger tk0` (definitional). -/
theorem modelWorldsRecordGatesOfKernelLedgers_twelveSpine :
    (modelWorldsRecordGatesOfKernelLedgers M ω pk0 tk0 lk0 lk1 lg0 lt1 lt5).twelveSpine
      = twelveSpineOfKernelLedger tk0 :=
  rfl

/-- **THE C05 RECORD AT THE MANUFACTURED BATTERY** — the full
`ClassicalG0Inputs` whose spine field at the three worlds is the
manufactured spine and off them the landed W3-C assembly: laws 2/3 at the
three model worlds discharged through the kernel-stability manufacture. -/
noncomputable def toClassicalG0InputsAtModelWorlds_of_kernelLedgers :
    ClassicalG0Inputs :=
  toClassicalG0InputsAtModelWorlds M ω D T1 G L T5
    (modelWorldsRecordGatesOfKernelLedgers M ω pk0 tk0 lk0 lk1 lg0 lt1 lt5)

/-- The family-equality melt at the point world (the C05 private-lemma
twin, restated so the spine receipt below can name the cast equation). -/
private theorem family_eq_point :
    castDatum rfl (finitePointHodgeData (M + 1))
      = modelWorldsG0Family M ω D (finitePointWorld (M + 1)) := by
  simp only [modelWorldsG0Family,
    dif_pos (rfl : finitePointWorld (M + 1) = finitePointWorld (M + 1))]

/-- The family-equality melt at the line world (the C05 private-lemma twin,
under the first disjointness seam). -/
private theorem family_eq_line (h₁ : finiteLineWorld M ≠ finitePointWorld (M + 1)) :
    castDatum rfl (finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      = modelWorldsG0Family M ω D (finiteLineWorld M) := by
  simp only [modelWorldsG0Family, dif_neg h₁,
    dif_pos (rfl : finiteLineWorld M = finiteLineWorld M)]

/-- The family-equality melt at the twelve-point world (the C05
private-lemma twin, under the first two disjointness seams). -/
private theorem family_eq_twelve (h₁ : twelvePointWorld ≠ finitePointWorld (M + 1))
    (h₂ : twelvePointWorld ≠ finiteLineWorld M) :
    castDatum rfl twelvePointHodgeData
      = modelWorldsG0Family M ω D twelvePointWorld := by
  simp only [modelWorldsG0Family, dif_neg h₁, dif_neg h₂,
    dif_pos (rfl : twelvePointWorld = twelvePointWorld)]

/-- **THE RECORD'S SPINE FIELD AT THE FINITE-POINT WORLD IS THE GATE'S
SPINE** — C05's record consumed by name: the dispatch's first arm carries
the battery's point spine along the two identity casts.  At the
manufactured battery this says the record's G0-D row at the point world IS
`pointSpineOfKernelLedger M pk0`. -/
theorem record_spine_point (gates : ModelWorldsRecordGates M ω) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).spine
        (finitePointWorld (M + 1))
      = castSpineEq (family_eq_point M ω D) (castSpine rfl gates.pointSpine) := by
  rw [toClassicalG0InputsAtModelWorlds_spine M ω D T1 G L T5 gates
    (finitePointWorld (M + 1))]
  simp only [modelWorldsG0Spine,
    dif_pos (rfl : finitePointWorld (M + 1) = finitePointWorld (M + 1))]

/-- **THE RECORD'S SPINE FIELD AT THE FINITE-LINE WORLD IS THE GATE'S
SPINE** — under the first disjointness seam input (the second arm of the
dispatch). -/
theorem record_spine_line (gates : ModelWorldsRecordGates M ω)
    (h₁ : finiteLineWorld M ≠ finitePointWorld (M + 1)) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).spine
        (finiteLineWorld M)
      = castSpineEq (family_eq_line M ω D h₁) (castSpine rfl gates.lineSpine) := by
  rw [toClassicalG0InputsAtModelWorlds_spine M ω D T1 G L T5 gates
    (finiteLineWorld M)]
  simp only [modelWorldsG0Spine, dif_neg h₁,
    dif_pos (rfl : finiteLineWorld M = finiteLineWorld M)]

/-- **THE RECORD'S SPINE FIELD AT THE TWELVE-POINT WORLD IS THE GATE'S
SPINE** — under the first two disjointness seam inputs (the third arm of
the dispatch). -/
theorem record_spine_twelve (gates : ModelWorldsRecordGates M ω)
    (h₁ : twelvePointWorld ≠ finitePointWorld (M + 1))
    (h₂ : twelvePointWorld ≠ finiteLineWorld M) :
    (toClassicalG0InputsAtModelWorlds M ω D T1 G L T5 gates).spine
        twelvePointWorld
      = castSpineEq (family_eq_twelve M ω D h₁ h₂) (castSpine rfl gates.twelveSpine) := by
  rw [toClassicalG0InputsAtModelWorlds_spine M ω D T1 G L T5 gates
    twelvePointWorld]
  simp only [modelWorldsG0Spine, dif_neg h₁, dif_neg h₂,
    dif_pos (rfl : twelvePointWorld = twelvePointWorld)]

/-- **THE POINT-WORLD SPINE RECEIPT AT THE MANUFACTURED BATTERY** — the
record's spine field at the point world IS the manufactured spine
(`pointSpineOfKernelLedger M pk0`), the two casts being the identity cast
of the first dispatch arm. -/
theorem record_spine_point_of_kernelLedgers :
    (toClassicalG0InputsAtModelWorlds_of_kernelLedgers M ω D T1 G L T5
        pk0 tk0 lk0 lk1 lg0 lt1 lt5).spine (finitePointWorld (M + 1))
      = castSpineEq (family_eq_point M ω D)
          (castSpine rfl (pointSpineOfKernelLedger M pk0)) :=
  record_spine_point M ω D T1 G L T5
    (modelWorldsRecordGatesOfKernelLedgers M ω pk0 tk0 lk0 lk1 lg0 lt1 lt5)

/-- **THE LINE-WORLD SPINE RECEIPT AT THE MANUFACTURED BATTERY** — under the
first disjointness seam input. -/
theorem record_spine_line_of_kernelLedgers
    (h₁ : finiteLineWorld M ≠ finitePointWorld (M + 1)) :
    (toClassicalG0InputsAtModelWorlds_of_kernelLedgers M ω D T1 G L T5
        pk0 tk0 lk0 lk1 lg0 lt1 lt5).spine (finiteLineWorld M)
      = castSpineEq (family_eq_line M ω D h₁)
          (castSpine rfl (lineSpineOfKernelLedger M ω lk0 lk1 lg0 lt1 lt5)) :=
  record_spine_line M ω D T1 G L T5
    (modelWorldsRecordGatesOfKernelLedgers M ω pk0 tk0 lk0 lk1 lg0 lt1 lt5) h₁

/-- **THE TWELVE-WORLD SPINE RECEIPT AT THE MANUFACTURED BATTERY** — under
the first two disjointness seam inputs. -/
theorem record_spine_twelve_of_kernelLedgers
    (h₁ : twelvePointWorld ≠ finitePointWorld (M + 1))
    (h₂ : twelvePointWorld ≠ finiteLineWorld M) :
    (toClassicalG0InputsAtModelWorlds_of_kernelLedgers M ω D T1 G L T5
        pk0 tk0 lk0 lk1 lg0 lt1 lt5).spine twelvePointWorld
      = castSpineEq (family_eq_twelve M ω D h₁ h₂)
          (castSpine rfl (twelveSpineOfKernelLedger tk0)) :=
  record_spine_twelve M ω D T1 G L T5
    (modelWorldsRecordGatesOfKernelLedgers M ω pk0 tk0 lk0 lk1 lg0 lt1 lt5) h₁ h₂

/-! ### The obstruction ledger at the record (the converse rows) -/

/-- **C05's GATE BATTERY FORCES LAW 2'S KERNEL ROWS AT THE POINT WORLD.**
Every spine field the record dispatches at the point world forces kernel
stability of the native pushforward — the exact obstruction, read at the
record. -/
theorem modelWorlds_gates_pushforwardKernelStable_point
    (gates : ModelWorldsRecordGates M ω) (p : Nat)
    (f : (finitePointWorld (M + 1)).X ⟶ (finitePointWorld (M + 1)).X) :
    KernelStable (H := finitePointHodgeData (M + 1))
      (smoothProjectiveNativePushforward (finitePointWorld (M + 1)) f p) :=
  spine_pushforward_kernelStable gates.pointSpine p f

/-- **C05's GATE BATTERY FORCES LAW 3'S KERNEL ROWS AT THE POINT WORLD.** -/
theorem modelWorlds_gates_principalCutKernelStable_point
    (gates : ModelWorldsRecordGates M ω) (p : Nat) :
    GradedKernelStable (H := finitePointHodgeData (M + 1))
      (successorNativeOperator (finitePointWorld (M + 1)) p) :=
  spine_principalCut_kernelStable gates.pointSpine p

/-- **C05's GATE BATTERY FORCES LAW 2'S KERNEL ROWS AT THE LINE WORLD.** -/
theorem modelWorlds_gates_pushforwardKernelStable_line
    (gates : ModelWorldsRecordGates M ω) (p : Nat)
    (f : (finiteLineWorld M).X ⟶ (finiteLineWorld M).X) :
    KernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (smoothProjectiveNativePushforward (finiteLineWorld M) f p) :=
  spine_pushforward_kernelStable gates.lineSpine p f

/-- **C05's GATE BATTERY FORCES LAW 3'S KERNEL ROWS AT THE LINE WORLD.** -/
theorem modelWorlds_gates_principalCutKernelStable_line
    (gates : ModelWorldsRecordGates M ω) (p : Nat) :
    GradedKernelStable (H := finiteLineHodgeDataHonest M
        (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω)
      (successorNativeOperator (finiteLineWorld M) p) :=
  spine_principalCut_kernelStable gates.lineSpine p

/-- **C05's GATE BATTERY FORCES LAW 2'S KERNEL ROWS AT THE TWELVE WORLD.** -/
theorem modelWorlds_gates_pushforwardKernelStable_twelve
    (gates : ModelWorldsRecordGates M ω) (p : Nat)
    (f : twelvePointWorld.X ⟶ twelvePointWorld.X) :
    KernelStable (H := twelvePointHodgeData)
      (smoothProjectiveNativePushforward twelvePointWorld f p) :=
  spine_pushforward_kernelStable gates.twelveSpine p f

/-- **C05's GATE BATTERY FORCES LAW 3'S KERNEL ROWS AT THE TWELVE WORLD.** -/
theorem modelWorlds_gates_principalCutKernelStable_twelve
    (gates : ModelWorldsRecordGates M ω) (p : Nat) :
    GradedKernelStable (H := twelvePointHodgeData)
      (successorNativeOperator twelvePointWorld p) :=
  spine_principalCut_kernelStable gates.twelveSpine p

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTG0DLawsAtModelWorlds.gysinGateOfKernelStable
#check @GSTG0DLawsAtModelWorlds.gysinGateOfKernelStable_operator
#check @GSTG0DLawsAtModelWorlds.spine_pushforward_kernelStable
#check @GSTG0DLawsAtModelWorlds.spine_principalCut_kernelStable
#check @GSTG0DLawsAtModelWorlds.worldSpineOfKernelLedger
#check @GSTG0DLawsAtModelWorlds.worldSpine_pushforward_naturality_operator
#check @GSTG0DLawsAtModelWorlds.worldSpine_principalCutPair
#check @GSTG0DLawsAtModelWorlds.kernelStable_of_subsingleton_target
#check @GSTG0DLawsAtModelWorlds.gradedKernelStable_of_subsingleton_target
#check @GSTG0DLawsAtModelWorlds.kernelStable_of_cycleClass_zero
#check @GSTG0DLawsAtModelWorlds.gradedKernelStable_of_target_cycleClass_zero
#check @GSTG0DLawsAtModelWorlds.point_pushforward_kernelStable_pos
#check @GSTG0DLawsAtModelWorlds.point_graded_kernelStable
#check @GSTG0DLawsAtModelWorlds.point_pushforward_kernelStable
#check @GSTG0DLawsAtModelWorlds.point_law_one
#check @GSTG0DLawsAtModelWorlds.point_law_five
#check @GSTG0DLawsAtModelWorlds.pointSpineOfKernelLedger
#check @GSTG0DLawsAtModelWorlds.point_g0D_lawTwo_nonempty
#check @GSTG0DLawsAtModelWorlds.point_g0D_lawThree_nonempty
#check @GSTG0DLawsAtModelWorlds.line_cycleClass_dead
#check @GSTG0DLawsAtModelWorlds.line_pushforward_kernelStable_dead
#check @GSTG0DLawsAtModelWorlds.line_graded_kernelStable_pos
#check @GSTG0DLawsAtModelWorlds.line_pushforward_kernelStable
#check @GSTG0DLawsAtModelWorlds.line_graded_kernelStable
#check @GSTG0DLawsAtModelWorlds.line_law_one_dead
#check @GSTG0DLawsAtModelWorlds.line_law_five_of_gates
#check @GSTG0DLawsAtModelWorlds.lineSpineOfKernelLedger
#check @GSTG0DLawsAtModelWorlds.line_g0D_lawTwo_nonempty
#check @GSTG0DLawsAtModelWorlds.line_g0D_lawThree_nonempty
#check @GSTG0DLawsAtModelWorlds.twelve_pushforward_kernelStable_pos
#check @GSTG0DLawsAtModelWorlds.twelve_graded_kernelStable
#check @GSTG0DLawsAtModelWorlds.twelve_pushforward_kernelStable
#check @GSTG0DLawsAtModelWorlds.twelve_law_one
#check @GSTG0DLawsAtModelWorlds.twelve_law_five
#check @GSTG0DLawsAtModelWorlds.twelveSpineOfKernelLedger
#check @GSTG0DLawsAtModelWorlds.twelve_g0D_lawTwo_nonempty
#check @GSTG0DLawsAtModelWorlds.twelve_g0D_lawThree_nonempty
#check @GSTG0DLawsAtModelWorlds.modelWorldsRecordGatesOfKernelLedgers
#check @GSTG0DLawsAtModelWorlds.modelWorldsRecordGatesOfKernelLedgers_pointSpine
#check @GSTG0DLawsAtModelWorlds.modelWorldsRecordGatesOfKernelLedgers_lineSpine
#check @GSTG0DLawsAtModelWorlds.modelWorldsRecordGatesOfKernelLedgers_twelveSpine
#check @GSTG0DLawsAtModelWorlds.toClassicalG0InputsAtModelWorlds_of_kernelLedgers
#check @GSTG0DLawsAtModelWorlds.record_spine_point
#check @GSTG0DLawsAtModelWorlds.record_spine_line
#check @GSTG0DLawsAtModelWorlds.record_spine_twelve
#check @GSTG0DLawsAtModelWorlds.record_spine_point_of_kernelLedgers
#check @GSTG0DLawsAtModelWorlds.record_spine_line_of_kernelLedgers
#check @GSTG0DLawsAtModelWorlds.record_spine_twelve_of_kernelLedgers
#check @GSTG0DLawsAtModelWorlds.modelWorlds_gates_pushforwardKernelStable_point
#check @GSTG0DLawsAtModelWorlds.modelWorlds_gates_principalCutKernelStable_point
#check @GSTG0DLawsAtModelWorlds.modelWorlds_gates_pushforwardKernelStable_line
#check @GSTG0DLawsAtModelWorlds.modelWorlds_gates_principalCutKernelStable_line
#check @GSTG0DLawsAtModelWorlds.modelWorlds_gates_pushforwardKernelStable_twelve
#check @GSTG0DLawsAtModelWorlds.modelWorlds_gates_principalCutKernelStable_twelve
-- the consumed corpus anchors, side by side:
#check @GSTClassicalHodgeGeometricSpineKernelReduction.KernelReducedGeometricCycleClassSpine.toGeometricCycleClassSpine
#check @GSTClassicalHodgeGeometricSpineKernelReduction.principalCutPair_nonempty_iff_kernelStable
#check @GSTClassicalHodgeGeometricSpineKernelReduction.geometricPushforwardNaturality_nonempty_iff_kernelStable
#check @GSTRecordAtModelWorldsAssembly.toClassicalG0InputsAtModelWorlds

#print axioms gysinGateOfKernelStable
#print axioms gysinGateOfKernelStable_operator
#print axioms spine_pushforward_kernelStable
#print axioms spine_principalCut_kernelStable
#print axioms worldSpineOfKernelLedger
#print axioms worldSpine_pushforward_naturality_operator
#print axioms worldSpine_principalCutPair
#print axioms kernelStable_of_subsingleton_target
#print axioms gradedKernelStable_of_subsingleton_target
#print axioms kernelStable_of_cycleClass_zero
#print axioms gradedKernelStable_of_target_cycleClass_zero
#print axioms point_pushforward_kernelStable_pos
#print axioms point_graded_kernelStable
#print axioms point_pushforward_kernelStable
#print axioms point_law_one
#print axioms point_law_five
#print axioms pointSpineOfKernelLedger
#print axioms point_g0D_lawTwo_nonempty
#print axioms point_g0D_lawThree_nonempty
#print axioms line_cycleClass_dead
#print axioms line_pushforward_kernelStable_dead
#print axioms line_graded_kernelStable_pos
#print axioms line_pushforward_kernelStable
#print axioms line_graded_kernelStable
#print axioms line_law_one_dead
#print axioms line_law_five_of_gates
#print axioms lineSpineOfKernelLedger
#print axioms line_g0D_lawTwo_nonempty
#print axioms line_g0D_lawThree_nonempty
#print axioms twelve_pushforward_kernelStable_pos
#print axioms twelve_graded_kernelStable
#print axioms twelve_pushforward_kernelStable
#print axioms twelve_law_one
#print axioms twelve_law_five
#print axioms twelveSpineOfKernelLedger
#print axioms twelve_g0D_lawTwo_nonempty
#print axioms twelve_g0D_lawThree_nonempty
#print axioms modelWorldsRecordGatesOfKernelLedgers
#print axioms modelWorldsRecordGatesOfKernelLedgers_pointSpine
#print axioms modelWorldsRecordGatesOfKernelLedgers_lineSpine
#print axioms modelWorldsRecordGatesOfKernelLedgers_twelveSpine
#print axioms toClassicalG0InputsAtModelWorlds_of_kernelLedgers
#print axioms record_spine_point
#print axioms record_spine_line
#print axioms record_spine_twelve
#print axioms record_spine_point_of_kernelLedgers
#print axioms record_spine_line_of_kernelLedgers
#print axioms record_spine_twelve_of_kernelLedgers
#print axioms modelWorlds_gates_pushforwardKernelStable_point
#print axioms modelWorlds_gates_principalCutKernelStable_point
#print axioms modelWorlds_gates_pushforwardKernelStable_line
#print axioms modelWorlds_gates_principalCutKernelStable_line
#print axioms modelWorlds_gates_pushforwardKernelStable_twelve
#print axioms modelWorlds_gates_principalCutKernelStable_twelve

end GSTG0DLawsAtModelWorlds

end -- noncomputable section

/-
MODULE STATUS (R6-C06 — G0-D laws 2 and 3 at the model worlds: the
kernel-stability manufacture at the constructed datums, consumed by C05's
record).

CONSTRUCTED (zero placeholder tokens, zero kernel-bridging tactics, zero new
axioms; expected axiom set for every receipt above:
`[propext, Classical.choice, Quot.sound]`):

* §0 the manufacture engine: `gysinGateOfKernelStable` (law 2's square from
  kernel stability, the W3-C `ArbitraryGysinData.ofKernelStable` twin), the
  spine-level converse rows, `worldSpineOfKernelLedger` (through the corpus's
  own `KernelReducedGeometricCycleClassSpine.toGeometricCycleClassSpine`),
  and the four free-row blades (subsingleton target / zero cycle-class map,
  for both laws);
* §1 the point world: kernel rows free at every positive weight (law 2) and
  every weight (law 3), laws 1/5 free at every weight, the spine under the
  ONE weight-zero seam, and both gates' existence rows;
* §2 the line world: the dead weights free (the zero-map blade at the
  datum's own `| (p + 2) => 0` arm), law 5's dead arms derived from the
  FL-VANISH seam, the spine under the three live-weight seams + laws 1/5,
  and both gates' existence rows;
* §3 the twelve world: the §1 twins;
* §4 THE CONSUMPTION: `modelWorldsRecordGatesOfKernelLedgers` (C05's
  battery manufactured, with the three field receipts), the record
  `toClassicalG0InputsAtModelWorlds_of_kernelLedgers`, the three per-world
  spine receipts at any battery and at the manufactured one, and the six
  converse rows (C05's battery forces the kernel families at the constructed
  datums — the exact obstruction ledger read at the record).

OPEN (named, graded, with routes — the NOTES ledger): the four kernel seams
carried in their exact shapes (point/twelve weight-zero pushforward, line
pushforward at weights zero and one, line graded successor at weight zero);
the line laws 1/5 at the live weights (the C05-designated plug points); the
FL-VANISH seam at the line world; the disjointness seam inputs of the
line/twelve receipts.

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT of
`GSTHodgeProofSpineLib` (append `"GSTG0DLawsAtModelWorlds"` after
`"GSTRecordAtModelWorldsAssembly"` in the lakefile roots) and regenerate the
inventory (scripts/gst-proof/import-map.py) AFTER the lakefile edit.  Import
cone: Mathlib + `GSTRecordAtModelWorldsAssembly` (C05, which carries the
whole model-world cone: `GSTG0DArbitraryWorld`, the three C02/C03/C04
substrate drops, `GSTG0IdentificationSeam`, `GSTModelWorldClosure`, the
per-world carrier/HodgeData modules) + the kernel-reduction module (already
in W3-C's cone).  Verdict read: `Built GSTG0DLawsAtModelWorlds` must appear
in `gst-proof-spine.log`.
-/
