import Mathlib
import GSTG0CArbitraryWorld
import GSTG0DArbitraryWorld
import GSTG0DLawsAtModelWorlds
import GSTCanonicalGenuineFamily
import GSTUniversalGenuineClosure
import GSTClassicalHodgeGeometricSpineKernelReduction
import GSTClassicalHodgeNativeOperatorCohomologyRealization
import GSTClassicalHodgeGradedNativeCohomologyRealization
import GSTClassicalHodgePrimitivePushforwardNaturality
import GSTClassicalHodgePrincipalCutSuccessorOperator
import GSTClassicalHodgeProjectivePointTransport
import GSTClassicalHodgeGeometricCycleClassSpine
import GSTClassicalHodgeCrossWeightNativePropagation
import GSTProjectivePointsGate
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTProjectiveOverC
import GSTNativeCodimensionCyclePresentation

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# R9-V13 — G0-D LAWS 2 AND 3 AT ARBITRARY V:
# THE PER-V KERNEL-STABILITY ROWS AT THE HONEST GATE DATUMS

**Strike R9-V13 of the wave-29 one-round swarm** (TODO-MASTER, Front V row
V13: "per-V kernel-stability rows (G0-D laws 2/3 at arbitrary V; the 00f0dd9
crest as twin)").  Two anchors govern this module, both landed:

* **THE CREST TWIN** `GSTG0DLawsAtModelWorlds` (00f0dd9, kernel-green):
  at the three model worlds the G0-D laws-2/3 gates are MANUFACTURED from the
  kernel stability of the native operators — the manufacture engine
  (`gysinGateOfKernelStable`, `worldSpineOfKernelLedger`, the four free-row
  blades, the spine-level converse rows) lives at ANY `(V, H)` and the record
  consumption `modelWorldsRecordGatesOfKernelLedgers` plugs the manufactured
  spines into C05's record.  This module fires that SAME engine at EVERY
  smooth projective complex scheme — the per-V rows the model-world sections
  instantiate at three points only.

* **THE W3-C ANCHOR** `GSTG0DArbitraryWorld` (landed): laws 2/3 at arbitrary
  `V` are frozen as EXACT GATES (`ArbitraryGysinData` /
  `ArbitraryLefschetzData`), each manufactured from kernel stability of its
  native operator over the A-indexed substrate `ArbitraryBCInputs` and each
  implying that stability.  This module specializes the same operator-free
  routes to the HONEST analytification datum — the per-V slice where
  R9-V10's gate term lives.

**THE V10 FEED.**  R9-V10 minted `arbitraryFundamentalClassData_of_supply`
(the drop `GSTFundamentalClassWeightOne.lean`): a FULL
`ArbitraryFundamentalClassData` — the frozen G0-C gate
(`GSTG0CArbitraryWorld.lean:396-414`) — with every weight-`≥ 1` slot BORN at
the components through the D-fold channel minting law.  That gate term
FEEDS THE RECORD SIDE here: every row of this module is stated at the gate
structure `D : ArbitraryFundamentalClassData`, and the record consumption
`toClassicalG0InputsOfKernelLedgers` (§4) is the G0-C record builder
`classicalG0InputsOfFundamentalClassData` (`GSTG0CArbitraryWorld.lean:460-473`)
with ITS spine slot — G0-D, the last field of `ClassicalG0Inputs` —
manufactured from this module's per-V kernel ledger.  Substituting V10's
minted term for `D` lands the born fundamental classes at the record's
cycle-class field (§4's `record_cycleClass` receipt is definitional), and
the M1 record — G0-B/C/D in one term — closes with laws 2/3 discharged
through kernel stability at every `V`.

The sections:

* §0 the per-V honest datum `perVDatum` (reducible, the
  `arbitraryDatum`/`ambientGenuineDatum` cure idiom), its definitional melt
  receipts, and its identification with `canonicalGenuineHodgeDataOf` at the
  gate's three functions — the record's own assembled datum;

* §1 THE FOUR PER-V GATES: law 1's type gate `PerVAlgebraicIsHodge`, law 2's
  kernel row `PerVPushforwardKernelStable` (the obstruction), law 3's kernel
  row `PerVPrincipalCutKernelStable` (the obstruction), law 5's sector gate
  `PerVLefschetzHodge` at the manufactured graded ambient operator — plus the
  two purity rows that isolate exactly where the fiber-top freeness lives
  (the W3-C §3 twins at the honest datum);

* §2 THE FOUR PER-V FREE-ROW BLADES: kernel stability is FREE wherever the
  target cohomology group is a subsingleton or the weight's born class map
  is the zero map (law 2; and for law 3 the target weight's) — the crest
  twin's blades `kernelStable_of_subsingleton_target` /
  `kernelStable_of_cycleClass_zero` / `gradedKernelStable_of_subsingleton_target`
  / `gradedKernelStable_of_target_cycleClass_zero` fired at the honest
  datum, so every per-V vanishing input kills a row outright;

* §3 THE PER-V MANUFACTURED GATES: the Gysin square
  `perV_gysinGateOfKernelStable` (the twin's `gysinGateOfKernelStable` at
  the honest datum) with its operator receipt, the graded pair
  `perV_lefschetzPairOfKernelStable` (the corpus's own
  `principalCutPairOfKernelStable`) with its native-side receipt, the two
  converse rows (every manufactured gate forces the obstruction — the exact
  equivalence ledger), and the two EXISTENCE ROWS `perV_g0D_lawTwo_nonempty`
  / `perV_g0D_lawThree_nonempty` (the crest twin's `point/line/twelve_
  g0D_lawTwo/lawThree_nonempty` shape, now at EVERY `V`, through the
  corpus's own descent equivalences);

* §4 THE SPINE FAMILY AND THE RECORD: `perVSpineOfKernelLedgers`' family
  (the crest twin's `worldSpineOfKernelLedger` at every `V`, with the two
  definitional operator receipts), the RECORD
  `toClassicalG0InputsOfKernelLedgers` (the V10-fed G0-C record builder
  with the manufactured spine family), the four definitional field receipts
  (analytification, bigrading, cycle class — THE V10 FEED RECEIPT — and
  spine), the gate-free obstruction rows at ANY record
  (`inputs_spine_pushforward_kernelStable` /
  `inputs_spine_principalCut_kernelStable`), the record-read converses, and
  THE CLOSURE PAYOFF: `universal_GSTHypothesis_of_perVKernelLedgers` /
  `universal_Stage2G_of_perVKernelLedgers` — the record plus the two named
  closure gates C-1/C-2 imply the owner's Universal GST Hypothesis for the
  canonical family of that record (one application of
  `universal_GSTHypothesis_of_inputs`);

* §5 THE HONEST-SLICE BRIDGE to the W3-C A-indexed ledger: the seam
  `HonestSliceSeam` (a substrate `ArbitraryBCInputs` agrees with the gate
  term `D` and the bigrading at the honest analytification), the datum
  equality `arbitraryDatum_eq_perVDatum` under the seam, and the two
  two-directional transfer rows per law — the per-V families ARE the honest
  slice of the W3-C kernel families, so W3-C's
  `theArbitrarySpineOfKernelStable` and the per-V ledger consume the same
  obstruction.

## HONESTY LEDGER

* ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new
  assumptions of any kind.
* Every manufactured square/pair is the corpus's own operator
  (`ambientOperator` / `gradedAmbientOperator` / `principalCutPairOfKernelStable`)
  — no independently selected cohomology action anywhere, no surjectivity
  statement, no algebraicity statement, no field says any Hodge class is
  algebraic.
* The named gates are carried OPENLY in their exact frozen shapes
  (`KernelStable` / `GradedKernelStable` / the spine law forms), never
  assumed away.  Every free row is a theorem of the corpus's own blades.
* Expected basis of every receipt: `[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgePrimitivePushforwardNaturality
open GSTClassicalHodgePrincipalCutSuccessorOperator
open GSTClassicalHodgeProjectivePointTransport
open GSTClassicalHodgeNativeOperatorCohomologyRealization
open GSTClassicalHodgeGradedNativeCohomologyRealization
open GSTClassicalHodgeGeometricSpineKernelReduction
open GSTClassicalHodgeCrossWeightNativePropagation
open GSTProjectivePointsGate
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTG0CArbitraryWorld
open GSTG0DArbitraryWorld
open GSTG0DLawsAtModelWorlds

open GSTGeometricRealizationStage2D
namespace GSTG0DLawsAtArbitraryV

/-! ## §0 The per-V honest datum at the gate's three functions -/

/-- **THE PER-V HONEST DATUM.**  The `HodgeBigradedBettiData V` assembled
from the frozen G0-C gate's fundamental-class map `D.fundamentalClass` on
the honest analytification `g0A_analytification_unconditional` and the
bigrading family `hbig` — the datum at which every row of this module is
stated, and the record's own assembled datum
(`canonicalGenuineHodgeDataOf` at the gate's three functions, §0 receipt).
Reducible so every projection melts at instance transparency (the
`arbitraryDatum`/`ambientGenuineDatum` cure,
`GSTG0DArbitraryWorld.lean:106-117`, `GSTG0DebtPn.lean:194-207`). -/
@[reducible]
noncomputable def perVDatum (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) :
    HodgeBigradedBettiData V where
  analytification := g0A_analytification_unconditional V
  hodgeBigrading := hbig V
  cycleClass := D.fundamentalClass V

/-- Field receipt: the per-V datum's analytification IS the honest G0-A
product (definitional). -/
theorem perVDatum_analytification (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) :
    (perVDatum D hbig V).analytification = g0A_analytification_unconditional V :=
  rfl

/-- Field receipt: the per-V datum's weight-`p` bigrading IS `hbig`'s
(definitional). -/
theorem perVDatum_hodgeBigrading (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (perVDatum D hbig V).hodgeBigrading p = hbig V p :=
  rfl

/-- Field receipt: the per-V datum's weight-`p` class map IS the gate's
fundamental-class map (definitional) — the V10 feed at the datum level. -/
theorem perVDatum_cycleClass (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (perVDatum D hbig V).cycleClass p = D.fundamentalClass V p :=
  rfl

/-- **THE DATUM IS THE RECORD'S OWN ASSEMBLED DATUM** (definitional): the
spine slot of `classicalG0InputsOfFundamentalClassData` demands
`canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
D.fundamentalClass V`, and `perVDatum` IS that assembly — the
`arbitraryDatum_eq_record_assembly` twin
(`GSTG0DArbitraryWorld.lean:136-143`). -/
theorem perVDatum_eq_canonicalGenuineHodgeData (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) :
    perVDatum D hbig V =
      canonicalGenuineHodgeDataOf g0A_analytification_unconditional hbig
        D.fundamentalClass V :=
  rfl

/-! ## §1 The four per-V gates (laws 1, 2, 3, 5 at the honest datum) -/

/-- **G0-D LAW 1 AT ARBITRARY V, PER-V FORM (`AlgebraicIsHodge`).**  Every
fundamental class of every native codimension-`p` cycle at the honest datum
lies in the rational Hodge fiber — the W3-C `ArbitraryAlgebraicIsHodge`
twin at the honest per-V datum, carried as a NAMED GATE (grade:
classical-unimplemented — the `(p,p)`-type of algebraic cycles). -/
def PerVAlgebraicIsHodge (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p)) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (Z : codimensionCycles V.X p),
    (perVDatum D hbig V).cycleClass p Z ∈
      rationalHodgeSubspace ((perVDatum D hbig V).hodgeBigrading p)

/-- **G0-D LAW 2'S PER-V KERNEL ROW AT ARBITRARY V (`KernelStable`).**  For
every smooth projective complex scheme, every weight, and every actual
scheme self-map, the native pushforward preserves the kernel of the born
fundamental-class map — the W3-C `ArbitraryPushforwardKernelStable` twin at
the honest per-V datum, the EXACT obstruction of the Gysin gate (grade:
classical-unimplemented — the functoriality of fundamental classes). -/
def PerVPushforwardKernelStable (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p)) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X),
    KernelStable (H := perVDatum D hbig V)
      (smoothProjectiveNativePushforward V f p)

/-- **G0-D LAW 3'S PER-V KERNEL ROW AT ARBITRARY V (`GradedKernelStable`).**
For every `(V, p)`, the geometry-built principal-cut successor preserves the
graded kernel of the born fundamental-class map — the W3-C
`ArbitraryPrincipalCutKernelStable` twin at the honest per-V datum, the
EXACT obstruction of the Lefschetz gate (grade:
classical-unimplemented — the hard-Lefschetz realization). -/
def PerVPrincipalCutKernelStable (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p)) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    GradedKernelStable (H := perVDatum D hbig V)
      (successorNativeOperator V p)

/-- **G0-D LAW 5 AT ARBITRARY V, PER-V FORM (`LefschetzPreservesHodge`).**
The manufactured graded ambient operator of the kernel-stable successor
preserves the rational Hodge sectors — the W3-C `ArbitraryLefschetzHodge`
twin at the honest per-V datum, carried as a NAMED GATE (grade:
classical-unimplemented — cup with a `(1,1)`-class preserves bidegrees). -/
def PerVLefschetzHodge (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (k3 : PerVPrincipalCutKernelStable D hbig) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat)
    (alpha : RationalSingularCohomology (perVDatum D hbig V).analytification (2 * p)),
    alpha ∈ rationalHodgeSubspace ((perVDatum D hbig V).hodgeBigrading p) →
      gradedAmbientOperator (successorNativeOperator V p) (k3 V p) alpha ∈
        rationalHodgeSubspace ((perVDatum D hbig V).hodgeBigrading (p + 1))

/-- **THE PURITY ROW FOR LAW 1 AT THE PER-V DATUM.**  Wherever the
rational Hodge fiber of the bigrading is the whole cohomology group, law 1
is FREE — the exact ℙⁿ mechanism (`ambientGenuineDatum_cycleClass_is_hodge`,
`arbitrary_algebraic_is_hodge_of_fiber_top`), isolated at the honest datum. -/
theorem perV_algebraic_is_hodge_of_fiber_top (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (htop : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      rationalHodgeSubspace (hbig V p) = ⊤) :
    PerVAlgebraicIsHodge D hbig := by
  intro V p Z
  show D.fundamentalClass V p Z ∈ rationalHodgeSubspace (hbig V p)
  rw [htop V p]
  trivial

/-- **THE PURITY ROW FOR LAW 5 AT THE PER-V DATUM.**  Wherever every TARGET
fiber is the whole group, law 5 is FREE — the ℙⁿ mechanism
(`ambient_principalCut_hodge`, `arbitrary_lefschetz_hodge_of_target_fiber_top`). -/
theorem perV_lefschetz_hodge_of_target_fiber_top (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (htop : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      rationalHodgeSubspace (hbig V p) = ⊤) :
    PerVLefschetzHodge D hbig k3 := by
  intro V p alpha halpha
  show gradedAmbientOperator (successorNativeOperator V p) (k3 V p) alpha ∈
      rationalHodgeSubspace (hbig V (p + 1))
  rw [htop V (p + 1)]
  trivial

/-! ## §2 The four per-V free-row blades (the crest twin's, at the honest datum) -/

/-- **LAW 2'S PER-V KERNEL ROW IS FREE AT A SUBSINGLETON TARGET.**  Wherever
the degree-`2p` rational singular cohomology of the honest analytification
is a subsingleton, every class is zero and kernel stability costs nothing —
the crest blade `kernelStable_of_subsingleton_target`
(`GSTG0DLawsAtModelWorlds.lean:254-261`) fired at the per-V datum. -/
theorem perV_pushforward_kernelStable_of_subsingleton
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X)
    (hsub : Subsingleton
      (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))) :
    KernelStable (H := perVDatum D hbig V)
      (smoothProjectiveNativePushforward V f p) :=
  GSTG0DLawsAtModelWorlds.kernelStable_of_subsingleton_target _ hsub

/-- **LAW 2'S PER-V KERNEL ROW IS FREE AT A ZERO BORN CLASS MAP.**  Wherever
the gate's weight-`p` fundamental-class map is the zero map, both sides of
the kernel condition are zero by construction — the crest blade
`kernelStable_of_cycleClass_zero` (`:277-284`) fired at the per-V datum. -/
theorem perV_pushforward_kernelStable_of_cycleClass_zero
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X)
    (hcl : D.fundamentalClass V p = 0) :
    KernelStable (H := perVDatum D hbig V)
      (smoothProjectiveNativePushforward V f p) :=
  GSTG0DLawsAtModelWorlds.kernelStable_of_cycleClass_zero _ hcl

/-- **LAW 3'S PER-V KERNEL ROW IS FREE AT A SUBSINGLETON TARGET.**  Same
blade, graded: the target weight `p + 1`'s cohomology is a subsingleton —
the crest blade `gradedKernelStable_of_subsingleton_target` (`:265-272`)
fired at the per-V datum. -/
theorem perV_graded_kernelStable_of_subsingleton
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hsub : Subsingleton
      (RationalSingularCohomology (g0A_analytification_unconditional V)
        (2 * (p + 1)))) :
    GradedKernelStable (H := perVDatum D hbig V)
      (successorNativeOperator V p) :=
  GSTG0DLawsAtModelWorlds.gradedKernelStable_of_subsingleton_target _ hsub

/-- **LAW 3'S PER-V KERNEL ROW IS FREE AT A ZERO TARGET CLASS MAP.**  Same
blade, graded: the gate's weight-`(p + 1)` fundamental-class map is the
zero map — the crest blade `gradedKernelStable_of_target_cycleClass_zero`
(`:288-295`) fired at the per-V datum. -/
theorem perV_graded_kernelStable_of_target_cycleClass_zero
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hcl : D.fundamentalClass V (p + 1) = 0) :
    GradedKernelStable (H := perVDatum D hbig V)
      (successorNativeOperator V p) :=
  GSTG0DLawsAtModelWorlds.gradedKernelStable_of_target_cycleClass_zero _ hcl

/-! ## §3 The per-V manufactured gates: the squares, the pairs, the
existence rows, the converse rows -/

/-- **THE PER-V GYSIN SQUARE, MANUFACTURED FROM KERNEL STABILITY (G0-D law
2 at one honest datum).**  The canonical ambient operator of the
kernel-stable native pushforward satisfies the exact Gysin square — the
crest twin's `gysinGateOfKernelStable` (`GSTG0DLawsAtModelWorlds.lean:148-155`)
fired at the per-V datum: the W3-C `ArbitraryGysinData.ofKernelStable`
single-datum twin. -/
noncomputable def perV_gysinGateOfKernelStable
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X)
    (hK : KernelStable (H := perVDatum D hbig V)
      (smoothProjectiveNativePushforward V f p)) :
    GeometricPushforwardNaturality V (perVDatum D hbig V) p f :=
  GSTG0DLawsAtModelWorlds.gysinGateOfKernelStable p f hK

/-- **THE MANUFACTURED SQUARE'S OPERATOR IS THE AMBIENT OPERATOR**
(definitional) — the crest twin's `gysinGateOfKernelStable_operator`
(`:159-164`) at the per-V datum. -/
theorem perV_gysinGateOfKernelStable_operator
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X)
    (hK : KernelStable (H := perVDatum D hbig V)
      (smoothProjectiveNativePushforward V f p)) :
    (perV_gysinGateOfKernelStable D hbig V p f hK).cohomologyPushforward =
      ambientOperator (smoothProjectiveNativePushforward V f p) hK :=
  GSTG0DLawsAtModelWorlds.gysinGateOfKernelStable_operator p f hK

/-- **EVERY PER-V GYSIN SQUARE FORCES LAW 2'S KERNEL ROW** (the exact
obstruction, converse side — `GeometricPushforwardNaturality.kernelStable`,
`GSTClassicalHodgePrimitivePushforwardNaturality.lean:64-70`). -/
theorem perV_gysinGate_kernelStable
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X)
    (N : GeometricPushforwardNaturality V (perVDatum D hbig V) p f) :
    KernelStable (H := perVDatum D hbig V)
      (smoothProjectiveNativePushforward V f p) :=
  N.kernelStable

/-- **THE PER-V GRADED PAIR, MANUFACTURED FROM GRADED KERNEL STABILITY
(G0-D law 3 at one honest datum).**  The corpus's own
`principalCutPairOfKernelStable`
(`GSTClassicalHodgeGeometricSpineKernelReduction.lean:199-202`) — the
manufactured pair whose native side IS the geometry-built principal-cut
successor. -/
noncomputable def perV_lefschetzPairOfKernelStable
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hK : GradedKernelStable (H := perVDatum D hbig V)
      (successorNativeOperator V p)) :
    GradedCycleClassOperatorPair V (perVDatum D hbig V) p (p + 1) :=
  principalCutPairOfKernelStable p hK

/-- **THE MANUFACTURED PAIR'S NATIVE SIDE IS THE PRINCIPAL-CUT SUCCESSOR**
(definitional) — the corpus's `principalCutPairOfKernelStable_native`
(`:210-214`) at the per-V datum. -/
theorem perV_lefschetzPairOfKernelStable_native
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (hK : GradedKernelStable (H := perVDatum D hbig V)
      (successorNativeOperator V p)) :
    (perV_lefschetzPairOfKernelStable D hbig V p hK).cycleOperator =
      successorNativeOperator V p :=
  principalCutPairOfKernelStable_native p hK

/-- **EVERY PER-V GRADED PAIR WITH THE NATIVE SIDE FORCES LAW 3'S KERNEL
ROW** (the exact obstruction, converse side —
`principalCut_kernelStable_of_pair`,
`GSTClassicalHodgeGeometricSpineKernelReduction.lean:186-195`). -/
theorem perV_lefschetzPair_kernelStable
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (T : GradedCycleClassOperatorPair V (perVDatum D hbig V) p (p + 1))
    (hT : T.cycleOperator = successorNativeOperator V p) :
    GradedKernelStable (H := perVDatum D hbig V)
      (successorNativeOperator V p) :=
  principalCut_kernelStable_of_pair p T hT

/-- **LAW 2'S GATE EXISTS AT EVERY `V` UNDER THE PER-V KERNEL ROW** — the
crest twin's `point/line/twelve_g0D_lawTwo_nonempty` shape
(`GSTG0DLawsAtModelWorlds.lean:400-421, :618-637, :744-753`), now at EVERY
smooth projective complex scheme: the corpus's own exact descent law
(`geometricPushforwardNaturality_nonempty_iff_kernelStable`,
`GSTClassicalHodgeGeometricSpineKernelReduction.lean:152-168`) turns the
per-V kernel family into the existence of the functoriality square. -/
theorem perV_g0D_lawTwo_nonempty
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (k2 : PerVPushforwardKernelStable D hbig)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X) :
    Nonempty (GeometricPushforwardNaturality V (perVDatum D hbig V) p f) :=
  (geometricPushforwardNaturality_nonempty_iff_kernelStable
    (H := perVDatum D hbig V) p f).mpr (k2 V p f)

/-- **LAW 3'S GATE EXISTS AT EVERY `V` UNDER THE PER-V KERNEL ROW** — the
crest twin's law-three existence shape at every `V`: the corpus's own
`principalCutPair_nonempty_iff_kernelStable`
(`GSTClassicalHodgeGeometricSpineKernelReduction.lean:216-225`) gives the
graded pair with the native side. -/
theorem perV_g0D_lawThree_nonempty
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    ∃ T : GradedCycleClassOperatorPair V (perVDatum D hbig V) p (p + 1),
      T.cycleOperator = successorNativeOperator V p :=
  (principalCutPair_nonempty_iff_kernelStable
    (H := perVDatum D hbig V) p).mpr (k3 V p)

/-! ## §4 THE SPINE FAMILY AND THE RECORD (the V10-fed G0-C builder
consumed; the crest twin's §4 at every `V`) -/

/-- **THE PER-V SPINE FAMILY, MANUFACTURED FROM THE KERNEL LEDGER.**  Law 1,
the two kernel-stability families, and law 5 at the manufactured cup give
the whole `GeometricCycleClassSpine` at EVERY `V` — the crest twin's
`worldSpineOfKernelLedger` (`GSTG0DLawsAtModelWorlds.lean:195-209`, through
the corpus's own reduced-spine constructor) fired at every honest datum:
the W3-C `theArbitrarySpineOfKernelStable` twin at the gate-fed datum. -/
noncomputable def perVSpineOfKernelLedger
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3) :
    ∀ (V : SmoothProjectiveComplexScheme),
      GeometricCycleClassSpine V (perVDatum D hbig V) :=
  fun V => GSTG0DLawsAtModelWorlds.worldSpineOfKernelLedger (t1 V) (k2 V) (k3 V) (t5 V)

/-- Receipt: the manufactured family's law-2 square at `V` carries the
ambient operator of the ledger's per-V kernel row (definitional) — the
crest twin's `worldSpine_pushforward_naturality_operator` (`:213-228`)
family-lifted. -/
theorem perVSpine_pushforward_naturality_operator
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X) :
    ((perVSpineOfKernelLedger D hbig t1 k2 k3 t5 V).pushforward_naturality p f).cohomologyPushforward =
      ambientOperator (smoothProjectiveNativePushforward V f p) (k2 V p f) :=
  GSTG0DLawsAtModelWorlds.worldSpine_pushforward_naturality_operator
    (t1 V) (k2 V) (k3 V) (t5 V) p f

/-- Receipt: the manufactured family's graded pair at `V` IS the corpus's
`principalCutPairOfKernelStable` at the ledger's graded row
(definitional) — the crest twin's `worldSpine_principalCutPair`
(`:232-247`) family-lifted. -/
theorem perVSpine_principalCutPair
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (perVSpineOfKernelLedger D hbig t1 k2 k3 t5 V).principalCutPair p =
      principalCutPairOfKernelStable (H := perVDatum D hbig V) p (k3 V p) :=
  GSTG0DLawsAtModelWorlds.worldSpine_principalCutPair (t1 V) (k2 V) (k3 V) (t5 V) p

/-- **THE M1 RECORD AT THE PER-V KERNEL LEDGER — V10's GATE TERM FEEDS
HERE.**  The G0-C record builder
`classicalG0InputsOfFundamentalClassData` (`GSTG0CArbitraryWorld.lean:460-473`)
consumed with the manufactured spine family: the record's
`cycleClass` field IS the gate's fundamental-class map — substituting
R9-V10's minted term `arbitraryFundamentalClassData_of_supply`
(`GSTFundamentalClassWeightOne.lean`, born at the D-fold component channels)
for `D` lands the BORN fundamental classes at the record — and the record's
G0-D spine field is a TERM manufactured from the per-V kernel ledger.  The
full `ClassicalG0Inputs` — G0-A honest, G0-B `hbig`, G0-C the gate term,
G0-D the manufactured spine family. -/
noncomputable def toClassicalG0InputsOfKernelLedgers
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3) :
    ClassicalG0Inputs :=
  classicalG0InputsOfFundamentalClassData D hbig
    (perVSpineOfKernelLedger D hbig t1 k2 k3 t5)

/-- Field receipt: the record's analytification field IS the honest G0-A
product (definitional). -/
theorem record_analytification
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3) :
    (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5).analytification =
      g0A_analytification_unconditional :=
  rfl

/-- Field receipt: the record's bigrading field IS `hbig` (definitional). -/
theorem record_hodgeBigrading
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5).hodgeBigrading V p =
      hbig V p :=
  rfl

/-- **FIELD RECEIPT — THE V10 FEED, DEFINITIONAL.**  The record's cycle-class
field at `(V, p)` IS the gate's fundamental-class map: substituting V10's
minted gate term for `D` makes the record's G0-C field the BORN
fundamental-class map at every weight-`≥ 1` slot, with zero further
content. -/
theorem record_cycleClass
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5).cycleClass V p =
      D.fundamentalClass V p :=
  rfl

/-- Field receipt: the record's spine field at `V` IS the manufactured
per-V spine — through the §0 datum identification and the builder's own
`where` projection, definitional. -/
theorem record_spine
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3)
    (V : SmoothProjectiveComplexScheme) :
    (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5).spine V =
      GSTG0DLawsAtModelWorlds.worldSpineOfKernelLedger (t1 V) (k2 V) (k3 V) (t5 V) :=
  rfl

/-- **EVERY RECORD FORCES LAW 2'S KERNEL ROW AT ITS OWN DATUM (the exact
obstruction, gate-free form).**  Any `ClassicalG0Inputs` — in particular
the record of §4 — carries a spine field at its own assembled datum, and
every spine forces kernel stability of the native pushforward (the crest
twin's `spine_pushforward_kernelStable`,
`GSTG0DLawsAtModelWorlds.lean:171-175`).  The `canonical_weight_zero_
generator_of_connected_augmentation_pin` gate-free idiom
(`GSTG0CArbitraryWorld.lean:530-542`), at the G0-D row. -/
theorem inputs_spine_pushforward_kernelStable (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X) :
    KernelStable
      (H := canonicalGenuineHodgeDataOf inp.analytification inp.hodgeBigrading
        inp.cycleClass V)
      (smoothProjectiveNativePushforward V f p) :=
  GSTG0DLawsAtModelWorlds.spine_pushforward_kernelStable (inp.spine V) p f

/-- **EVERY RECORD FORCES LAW 3'S KERNEL ROW AT ITS OWN DATUM** (the exact
obstruction, gate-free form — the crest twin's
`spine_principalCut_kernelStable`, `:183-187`). -/
theorem inputs_spine_principalCut_kernelStable (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    GradedKernelStable
      (H := canonicalGenuineHodgeDataOf inp.analytification inp.hodgeBigrading
        inp.cycleClass V)
      (successorNativeOperator V p) :=
  GSTG0DLawsAtModelWorlds.spine_principalCut_kernelStable (inp.spine V) p

/-- **THE RECORD'S SPINE FIELD FORCES LAW 2'S PER-V KERNEL ROW** — the
obstruction read at the record of §4 (the crest twin's
`modelWorlds_gates_pushforwardKernelStable_*` shape, `:961-1007`, at every
`V`). -/
theorem record_spine_pushforward_kernelStable
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X) :
    KernelStable (H := perVDatum D hbig V)
      (smoothProjectiveNativePushforward V f p) :=
  GSTG0DLawsAtModelWorlds.spine_pushforward_kernelStable
    ((toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5).spine V) p f

/-- **THE RECORD'S SPINE FIELD FORCES LAW 3'S PER-V KERNEL ROW** — the
graded obstruction read at the record of §4. -/
theorem record_spine_principalCut_kernelStable
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3)
    (V : SmoothProjectiveComplexScheme) (p : Nat) :
    GradedKernelStable (H := perVDatum D hbig V)
      (successorNativeOperator V p) :=
  GSTG0DLawsAtModelWorlds.spine_principalCut_kernelStable
    ((toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5).spine V) p

/-- **THE CLOSURE PAYOFF AT THE PER-V LEDGER.**  Given the gate term `D`
(V10's minted term substitutes directly), the bigrading, and the four
per-V law-gates, the two named closure gates C-1 (`canonical_fiber_finiteness`)
and C-2 (`canonical_live_chart_discharge`) at the constructed record imply
the owner's Universal GST Hypothesis for the canonical family of that
record — one application of `universal_GSTHypothesis_of_inputs`
(`GSTUniversalGenuineClosure.lean:387-397`), the W3-C closure row
`universal_GSTHypothesis_of_arbitraryG0D` at the honest V-indexed record. -/
theorem universal_GSTHypothesis_of_perVKernelLedgers
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3)
    (hC1 : canonical_fiber_finiteness
      (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5))
    (hC2 : canonical_live_chart_discharge
      (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5)) :
    GSTHodgeProofSpine.GSTHypothesis
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5)) :=
  universal_GSTHypothesis_of_inputs
    (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5) hC1 hC2

/-- **THE MANDATED STAGE-2G LANDING AT THE PER-V LEDGER.** -/
theorem universal_Stage2G_of_perVKernelLedgers
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (t1 : PerVAlgebraicIsHodge D hbig)
    (k2 : PerVPushforwardKernelStable D hbig)
    (k3 : PerVPrincipalCutKernelStable D hbig)
    (t5 : PerVLefschetzHodge D hbig k3)
    (h : GSTHodgeProofSpine.GSTHypothesis
      (canonicalGenuineFamilyOf
        (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5))) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V
        (canonicalGenuineFamilyOf
          (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5) V) :=
  universal_Stage2G_of_inputs
    (toClassicalG0InputsOfKernelLedgers D hbig t1 k2 k3 t5) h

/-! ## §5 The honest-slice bridge to the W3-C A-indexed ledger -/

/-- **THE HONEST-SLICE SEAM.**  A W3-C A-indexed substrate `D'` agrees with
the gate term `D` and the bigrading family at the honest analytification:
the substrate's bigrading field at `(V, g0A V)` IS `hbig V p`, and the
substrate's class map at `(V, g0A V)` IS the gate's fundamental-class map.
A pure identification seam between two "the fundamental class" map
families — zero Hodge content (the `AmbientFundamentalClassSeam` idiom,
`GSTG0DArbitraryWorld.lean:511-521`, at the honest slice). -/
def HonestSliceSeam (D' : ArbitraryBCInputs)
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p)) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    D'.hodgeBigrading V (g0A_analytification_unconditional V) p = hbig V p ∧
      D'.cycleClass V (g0A_analytification_unconditional V) p = D.fundamentalClass V p

/-- **THE DATUM EQUALITY UNDER THE SEAM.**  At the honest analytification
the W3-C assembled datum `arbitraryDatum D' V (g0A V)` IS the per-V honest
datum `perVDatum D hbig V` — the `arbitraryDatum_eq_record_assembly` twin
(`GSTG0DArbitraryWorld.lean:136-143`) transported along the seam's two field
agreements. -/
theorem arbitraryDatum_eq_perVDatum (D' : ArbitraryBCInputs)
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (s : HonestSliceSeam D' D hbig)
    (V : SmoothProjectiveComplexScheme) :
    arbitraryDatum D' V (g0A_analytification_unconditional V) =
      perVDatum D hbig V := by
  have e2 : (fun p : Nat =>
        D'.hodgeBigrading V (g0A_analytification_unconditional V) p) = hbig V :=
    funext (fun p => (s V p).1)
  have e3 : (fun p : Nat =>
        D'.cycleClass V (g0A_analytification_unconditional V) p) =
      D.fundamentalClass V :=
    funext (fun p => (s V p).2)
  show (⟨g0A_analytification_unconditional V,
          fun p : Nat => D'.hodgeBigrading V (g0A_analytification_unconditional V) p,
          fun p : Nat => D'.cycleClass V (g0A_analytification_unconditional V) p⟩ :
        HodgeBigradedBettiData V) =
    ⟨g0A_analytification_unconditional V, hbig V, D.fundamentalClass V⟩
  rw [e2, e3]

/-- **THE W3-C KERNEL FAMILY GIVES THE PER-V ROW (law 2, forward).**  The
A-indexed obstruction `ArbitraryPushforwardKernelStable` at the honest slice
IS the per-V kernel row — the datum equality transports the honest slice of
the W3-C family onto the per-V family. -/
theorem perV_pushforward_of_arbitrary (D' : ArbitraryBCInputs)
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (s : HonestSliceSeam D' D hbig)
    (K : ArbitraryPushforwardKernelStable D') :
    PerVPushforwardKernelStable D hbig := by
  intro V p f
  have h := K V (g0A_analytification_unconditional V) p f
  rw [arbitraryDatum_eq_perVDatum D' D hbig s V] at h
  exact h

/-- **THE PER-V ROW GIVES THE W3-C HONEST SLICE (law 2, backward).** -/
theorem arbitrary_honestSlice_pushforward_of_perV (D' : ArbitraryBCInputs)
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (s : HonestSliceSeam D' D hbig)
    (K : PerVPushforwardKernelStable D hbig) :
    ∀ (V : SmoothProjectiveComplexScheme) (p : Nat) (f : V.X ⟶ V.X),
      KernelStable
        (H := arbitraryDatum D' V (g0A_analytification_unconditional V))
        (smoothProjectiveNativePushforward V f p) := by
  intro V p f
  rw [arbitraryDatum_eq_perVDatum D' D hbig s V]
  exact K V p f

/-- **THE W3-C GRADED KERNEL FAMILY GIVES THE PER-V ROW (law 3, forward).** -/
theorem perV_principalCut_of_arbitrary (D' : ArbitraryBCInputs)
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (s : HonestSliceSeam D' D hbig)
    (K : ArbitraryPrincipalCutKernelStable D') :
    PerVPrincipalCutKernelStable D hbig := by
  intro V p
  have h := K V (g0A_analytification_unconditional V) p
  rw [arbitraryDatum_eq_perVDatum D' D hbig s V] at h
  exact h

/-- **THE PER-V ROW GIVES THE W3-C HONEST SLICE (law 3, backward).** -/
theorem arbitrary_honestSlice_principalCut_of_perV (D' : ArbitraryBCInputs)
    (D : ArbitraryFundamentalClassData)
    (hbig : ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      HodgeBigrading
        (RationalSingularCohomology (g0A_analytification_unconditional V) (2 * p))
        (2 * p))
    (s : HonestSliceSeam D' D hbig)
    (K : PerVPrincipalCutKernelStable D hbig) :
    ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
      GradedKernelStable
        (H := arbitraryDatum D' V (g0A_analytification_unconditional V))
        (successorNativeOperator V p) := by
  intro V p
  rw [arbitraryDatum_eq_perVDatum D' D hbig s V]
  exact K V p

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTG0DLawsAtArbitraryV.perVDatum
#check @GSTG0DLawsAtArbitraryV.perVDatum_analytification
#check @GSTG0DLawsAtArbitraryV.perVDatum_hodgeBigrading
#check @GSTG0DLawsAtArbitraryV.perVDatum_cycleClass
#check @GSTG0DLawsAtArbitraryV.perVDatum_eq_canonicalGenuineHodgeData
#check @GSTG0DLawsAtArbitraryV.PerVAlgebraicIsHodge
#check @GSTG0DLawsAtArbitraryV.PerVPushforwardKernelStable
#check @GSTG0DLawsAtArbitraryV.PerVPrincipalCutKernelStable
#check @GSTG0DLawsAtArbitraryV.PerVLefschetzHodge
#check @GSTG0DLawsAtArbitraryV.perV_algebraic_is_hodge_of_fiber_top
#check @GSTG0DLawsAtArbitraryV.perV_lefschetz_hodge_of_target_fiber_top
#check @GSTG0DLawsAtArbitraryV.perV_pushforward_kernelStable_of_subsingleton
#check @GSTG0DLawsAtArbitraryV.perV_pushforward_kernelStable_of_cycleClass_zero
#check @GSTG0DLawsAtArbitraryV.perV_graded_kernelStable_of_subsingleton
#check @GSTG0DLawsAtArbitraryV.perV_graded_kernelStable_of_target_cycleClass_zero
#check @GSTG0DLawsAtArbitraryV.perV_gysinGateOfKernelStable
#check @GSTG0DLawsAtArbitraryV.perV_gysinGateOfKernelStable_operator
#check @GSTG0DLawsAtArbitraryV.perV_gysinGate_kernelStable
#check @GSTG0DLawsAtArbitraryV.perV_lefschetzPairOfKernelStable
#check @GSTG0DLawsAtArbitraryV.perV_lefschetzPairOfKernelStable_native
#check @GSTG0DLawsAtArbitraryV.perV_lefschetzPair_kernelStable
#check @GSTG0DLawsAtArbitraryV.perV_g0D_lawTwo_nonempty
#check @GSTG0DLawsAtArbitraryV.perV_g0D_lawThree_nonempty
#check @GSTG0DLawsAtArbitraryV.perVSpineOfKernelLedger
#check @GSTG0DLawsAtArbitraryV.perVSpine_pushforward_naturality_operator
#check @GSTG0DLawsAtArbitraryV.perVSpine_principalCutPair
#check @GSTG0DLawsAtArbitraryV.toClassicalG0InputsOfKernelLedgers
#check @GSTG0DLawsAtArbitraryV.record_analytification
#check @GSTG0DLawsAtArbitraryV.record_hodgeBigrading
#check @GSTG0DLawsAtArbitraryV.record_cycleClass
#check @GSTG0DLawsAtArbitraryV.record_spine
#check @GSTG0DLawsAtArbitraryV.inputs_spine_pushforward_kernelStable
#check @GSTG0DLawsAtArbitraryV.inputs_spine_principalCut_kernelStable
#check @GSTG0DLawsAtArbitraryV.record_spine_pushforward_kernelStable
#check @GSTG0DLawsAtArbitraryV.record_spine_principalCut_kernelStable
#check @GSTG0DLawsAtArbitraryV.universal_GSTHypothesis_of_perVKernelLedgers
#check @GSTG0DLawsAtArbitraryV.universal_Stage2G_of_perVKernelLedgers
#check @GSTG0DLawsAtArbitraryV.HonestSliceSeam
#check @GSTG0DLawsAtArbitraryV.arbitraryDatum_eq_perVDatum
#check @GSTG0DLawsAtArbitraryV.perV_pushforward_of_arbitrary
#check @GSTG0DLawsAtArbitraryV.arbitrary_honestSlice_pushforward_of_perV
#check @GSTG0DLawsAtArbitraryV.perV_principalCut_of_arbitrary
#check @GSTG0DLawsAtArbitraryV.arbitrary_honestSlice_principalCut_of_perV
-- the consumed corpus anchors, side by side:
#check @GSTG0CArbitraryWorld.ArbitraryFundamentalClassData
#check @GSTG0CArbitraryWorld.classicalG0InputsOfFundamentalClassData
#check @GSTG0DLawsAtModelWorlds.worldSpineOfKernelLedger
#check @GSTG0DLawsAtModelWorlds.gysinGateOfKernelStable
#check @GSTG0DArbitraryWorld.ArbitraryPushforwardKernelStable
#check @GSTG0DArbitraryWorld.ArbitraryPrincipalCutKernelStable
#check @GSTClassicalHodgeGeometricSpineKernelReduction.KernelReducedGeometricCycleClassSpine.toGeometricCycleClassSpine
#check @GSTClassicalHodgeGeometricSpineKernelReduction.principalCutPair_nonempty_iff_kernelStable
#check @GSTClassicalHodgeGeometricSpineKernelReduction.geometricPushforwardNaturality_nonempty_iff_kernelStable
#check @GSTUniversalGenuineClosure.universal_GSTHypothesis_of_inputs

#print axioms perVDatum_analytification
#print axioms perVDatum_hodgeBigrading
#print axioms perVDatum_cycleClass
#print axioms perVDatum_eq_canonicalGenuineHodgeData
#print axioms perV_algebraic_is_hodge_of_fiber_top
#print axioms perV_lefschetz_hodge_of_target_fiber_top
#print axioms perV_pushforward_kernelStable_of_subsingleton
#print axioms perV_pushforward_kernelStable_of_cycleClass_zero
#print axioms perV_graded_kernelStable_of_subsingleton
#print axioms perV_graded_kernelStable_of_target_cycleClass_zero
#print axioms perV_gysinGateOfKernelStable_operator
#print axioms perV_gysinGate_kernelStable
#print axioms perV_lefschetzPairOfKernelStable_native
#print axioms perV_lefschetzPair_kernelStable
#print axioms perV_g0D_lawTwo_nonempty
#print axioms perV_g0D_lawThree_nonempty
#print axioms perVSpine_pushforward_naturality_operator
#print axioms perVSpine_principalCutPair
#print axioms record_analytification
#print axioms record_hodgeBigrading
#print axioms record_cycleClass
#print axioms record_spine
#print axioms inputs_spine_pushforward_kernelStable
#print axioms inputs_spine_principalCut_kernelStable
#print axioms record_spine_pushforward_kernelStable
#print axioms record_spine_principalCut_kernelStable
#print axioms universal_GSTHypothesis_of_perVKernelLedgers
#print axioms universal_Stage2G_of_perVKernelLedgers
#print axioms arbitraryDatum_eq_perVDatum
#print axioms perV_pushforward_of_arbitrary
#print axioms arbitrary_honestSlice_pushforward_of_perV
#print axioms perV_principalCut_of_arbitrary
#print axioms arbitrary_honestSlice_principalCut_of_perV

end GSTG0DLawsAtArbitraryV

end -- noncomputable section

/-!
MODULE STATUS (R9-V13 — G0-D laws 2 and 3 at arbitrary V: the per-V
kernel-stability rows at the honest gate datum, the manufactured spine
family, and the V10-fed record).

CONSTRUCTED (zero placeholder tokens, zero kernel-bridging tactics, zero
new assumptions; expected basis of every receipt above:
`[propext, Classical.choice, Quot.sound]`):

* §0 the per-V honest datum `perVDatum` (reducible) with the three
  definitional melt receipts and the record-assembly identification;
* §1 the four per-V gates — `PerVAlgebraicIsHodge` (law 1),
  `PerVPushforwardKernelStable` (law 2's obstruction),
  `PerVPrincipalCutKernelStable` (law 3's obstruction), `PerVLefschetzHodge`
  (law 5) — plus the two fiber-top purity rows;
* §2 the four per-V free-row blades (subsingleton target / zero class map,
  plain and graded) — every per-V vanishing input kills a kernel row
  outright;
* §3 the manufactured gates at every `V`: the per-V Gysin square and its
  operator receipt, the per-V graded pair and its native-side receipt, the
  two converse rows, and the two existence rows
  `perV_g0D_lawTwo_nonempty` / `perV_g0D_lawThree_nonempty`;
* §4 the manufactured spine family `perVSpineOfKernelLedger` with its two
  definitional operator receipts, the RECORD
  `toClassicalG0InputsOfKernelLedgers` (the V10-fed G0-C record builder with
  the manufactured G0-D spine), the four definitional field receipts (the
  cycle-class receipt IS the V10 feed), the gate-free obstruction rows at
  any record, the record-read converses, and the closure payoff
  `universal_GSTHypothesis_of_perVKernelLedgers` /
  `universal_Stage2G_of_perVKernelLedgers`;
* §5 the honest-slice bridge: `HonestSliceSeam`, the datum equality
  `arbitraryDatum_eq_perVDatum`, and the two two-directional transfer rows
  per law between the per-V families and the W3-C A-indexed kernel
  families at the honest slice.

OPEN (named, graded, with routes — the NOTES ledger): the classical
instantiation of the per-V kernel rows at arbitrary `V` (the
`KernelStable` / `GradedKernelStable` families — the exact Gysin /
hard-Lefschetz content), the law 1 / law 5 type gates, the bigrading family
`hbig` (G0-B), and the seam `HonestSliceSeam`.  The blades of §2 + the
model-world vanishings already discharge every row at the three model
worlds — the crest twin's own sections.

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT
of `GSTHodgeProofSpineLib` (append `"GSTG0DLawsAtArbitraryV"` after
`"GSTG0DLawsAtModelWorlds"` at lakefile.toml) and of `GSTSourceConstructionLib`
+ the long-lane trigger list; regenerate the inventory
(scripts/gst-proof/import-map.py).  Import cone: Mathlib + the registered
roots listed at the top of this file (all present in the lakefile roots
arrays at HEAD 337766c) — no model-world carrier modules, no
`GSTHypothesisSpanning*`, no `GSTDegenerateFamilyRefutation`.
-/
