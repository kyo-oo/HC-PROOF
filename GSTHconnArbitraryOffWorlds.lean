import Mathlib
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import GSTGeometricRealizationStage2F
import GSTG0GateDischargeGAGA
import GSTProjectivePointsGate
import GSTProjectiveHodgeBigrading
import GSTProjectiveAnalyticConnectedness
import GSTWeightZeroVandermondeDischarge
import GSTOffWorldWeightZero

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# WAVE 26 — R6-D05: HCONN AT ARBITRARY OFF-WORLDS (THE PATH-CONNECTED SCAFFOLD)

The reduced R-OFF(0) residue of the amended model-world closure
(`GSTOffWorldWeightZero.lean:588-599`, `modelWorldAugmented_GSTHypothesis`)
is the connectedness pin at every off-world:

```
hconn : ∀ V : SmoothProjectiveComplexScheme,
  V ≠ finitePointWorld (M+1) → V ≠ finiteLineWorld M → V ≠ twelvePointWorld →
  V ≠ projectiveWorld n → V ≠ quadricWorld m →
  Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)
```

Wave-25's sister drops built the two constructible faces of this pin:
`GSTOffWorldHconn.lean` (the ambient-projective slice constructed, the
residue relocated off the ambient family) and `GSTHconnArbitrary.lean`
(the universe-general collapse engine, the hub law, the cone-image
extension).  THIS MODULE is the wave-26 strike: the pin's EXACT SHAPE at
arbitrary off-worlds, plus the named gate at the carriers where the pin
dies.  Coordination law (D02 = the augmented scaffold worlds' carriers;
D05 = the arbitrary off-worlds): no scaffold-world carrier construction
is touched here — every row lives at arbitrary `V`.

## What is constructed (the scaffold, both faces, no gate input unless named)

1. **§0 THE COLLAPSE + THE EXTRACTION — THE SCAFFOLD LAW.**  The corpus's
   collapse law (`subsingleton_zerothHomotopy_of_pathJoined`, the verbatim
   body of the kernel-checked twins
   `GSTQuadricClassScaffold.lean:87-92` /
   `GSTProjectiveAnalyticConnectedness.lean:485-490`) is mirrored at every
   universe, and its REVERSE is constructed here for the first time:
   `pathNonempty_of_hconn` — a subsingleton path-component quotient forces
   every pair of points into one component, because `mk x = mk y` (the
   subsingleton elimination) is EXACT along the quotient (`Quotient.exact`,
   the exact complement of the `Quotient.sound` the corpus's
   `ZerothHomotopy.sound` rides).  The two faces assemble into the
   **scaffold law** `hconn_iff_pathJoined`: the pin IS path-joinedness of
   the carrier — at an empty carrier both sides hold vacuously, at a
   nonempty carrier the pin and the joinedness are the SAME proposition.
   The residue's content is thereby pinned to its exact name: NO third
   regime exists between "empty" and "path-joined".

2. **§1 THE COVERAGE ROWS (the pin constructed where it holds).**  The
   carrier plumbing of the wave-8 pullback topology
   (`honestCarrierTopology`, the ambient module's
   `ambientCarrierTopology` idiom
   `GSTProjectiveAnalyticConnectedness.lean:391-393`, at arbitrary `V`),
   the three free discharges (empty carrier, path-joined carrier, hub
   anchor — the sister drop's rows mirrored), and the CONSTRUCTED ambient
   row (`hconn_projectiveWorld` — the wave-10 `ambientJoinPath` fed
   directly, the pin at `projectiveWorld n'` for EVERY `n'`, zero
   hypothesis).  Plus the failure receipt: `disconnected_witness_of_not_hconn`
   — where the pin dies, two points of the carrier are named that no path
   joins: the π₀ ≥ 2 witness, produced by the scaffold law itself.

3. **§2 THE V-LEVEL SCAFFOLD THEOREM.**  `hconn_iff_empty_or_pathJoined`:
   at every world, the pin holds IFF the carrier is empty or path-joined.
   The R-OFF(0) residue, at arbitrary `V`, is now a named disjunction with
   nothing hidden.

4. **§3 THE NAMED GROUP-GATE (where the pin fails — carried openly,
   never assumed).**  `offWorldGroupGate V H` — the per-component
   projector-letter configuration the corpus itself names at the π₀ ≥ 2
   frontier (`GSTWeightZeroUniversalDischarge.lean:28-32`: "the
   per-component projector letters (reduced component diagonals carrying
   distinct rational word-weights) together with the Vandermonde
   orbit-span engine"), spelled as the committed engine's ∃-interface
   `HasVandermondeWeightZeroChart` (`GSTWeightZeroVandermondeDischarge.
   lean:241-252`, replayed kernel-green at f10a30f): a finite
   component-model basis of the degree-`0` rational singular cohomology,
   one Hodge-compatible realized letter acting diagonally with pairwise
   distinct rational eigenvalues, and a seed cycle whose basis coordinates
   are all nonzero.  THE DICHOTOMY
   (`offWorldDatumAugmented_weightZero_cyclic_of_conn_or_groupGate`): at
   every world, the augmented off-world datum's weight-`0` certificate
   exists under the pin OR under the named gate; the gate is FORCED where
   the pin dies (`offWorldGroupGate_of_conn_or_groupGate_of_not_hconn`),
   derived, never assumed.

5. **§4 THE FAMILY FRONT.**  `modelWorldAugmented_GSTHypothesis_of_connOrGroupGate`
   — the amended model-world closure from R-QUADRIC (`hQ`, exactly as the
   wave-24 module demands) and the per-off-world front "pin OR gate": at
   every off-world the connectedness pin stands OR the named group-gate
   stands, and the closure fires.  Both mandated landings ship in the same
   shape (`closeFamily`, `stage2G_of_GST`).  The wave-24 demand `hconn`
   is the all-pin instance of this front; every carrier where the pin is
   dead is carried by the gate, in the open, with the π₀-witness of §1
   naming exactly what died.

## The carrier-level frontier, named (claimed NOWHERE in this module)

At a nonempty off-world that is neither path-joined by any constructed
family nor covered by the gate, the pin is GAGA-grade secant geometry —
the wave-8 topology is the pullback along the cone image and path-joining
inside that pullback is the geometry of `V` itself.  The scaffold law (§0)
says this is the ONLY surviving regime: the residue's name is now exact.
The D02 sister front constructs the carriers at the augmented scaffold
worlds; the π₀ ≥ 2 letter SUPPLY (the corpus's `pointPairLetter` diagonals
at reduced point worlds) is D03's row — this module consumes its committed
∃-interface and constructs nothing there.

## Engineering notes (CI repair points P1-P8)

Every crossing is a corpus-green seam or a core-Lean bridge, each with its
precedent cited at the use site; the designated CI repair points (P1-P8)
are enumerated in the module footer.  Zero placeholder tokens.  The
GitHub CI lane owns the kernel check; the expected axiom receipt of every
declaration: `[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped Classical
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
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
open GSTProjectiveHodgeBigrading
open GSTQuadricWorld
open GSTCanonicalGenuineFamily
open GSTHypothesisBBHSAssembler
open GSTPerChartCertificate
open GSTHodgeProofSpine
open GSTWeightZeroGateDischarge
open GSTWeightZeroUniversalDischarge
open GSTComponentCohomologyZero
open GSTClassicalHodgeStage2GSemanticRigidity
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTG0CArbitraryWorld
open GSTModelWorldClosure
open GSTG0GateDischargeGAGA
open GSTProjectiveAnalyticConnectedness
open GSTOffWorldWeightZero
open GSTWeightZeroVandermondeDischarge

namespace GSTHconnArbitraryOffWorlds

/-! ## §0 The collapse engine and its converse (the scaffold's two faces) -/

/-- **THE PATH-COMPONENT COLLAPSE, AT EVERY UNIVERSE.**  In a path-joined
space the path-component quotient is a subsingleton: every component is
`ZerothHomotopy.mk x` (`mk_surjective`), any two equal by
`ZerothHomotopy.sound`.  Verbatim body of the kernel-checked twins
(`GSTQuadricClassScaffold.lean:87-92`,
`GSTProjectiveAnalyticConnectedness.lean:485-490`); the universe is
generalized because the arbitrary-`V` pin lives at the scheme's universe
(the corpus mirrors are `Type`-0 only because their carriers are). -/
theorem subsingleton_zerothHomotopy_of_pathJoined {X : Type u} [TopologicalSpace X]
    (hpath : ∀ x y : X, Path x y) : Subsingleton (ZerothHomotopy X) := ⟨by
  intro a b
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
  exact ZerothHomotopy.sound (hpath x y)⟩

/-- **THE EMPTINESS COLLAPSE.**  The path-component quotient of an empty
space is empty (every component comes from a point, `mk_surjective`),
hence subsingleton.  The `fiber_subsingleton_of_isEmpty_space` interior
(`GSTOffWorldWeightZero.lean:448-451`) lifted to the space itself: the
connected-or-EMPTY leaf of the pin. -/
theorem subsingleton_zerothHomotopy_of_isEmpty {X : Type u} [TopologicalSpace X]
    [IsEmpty X] : Subsingleton (ZerothHomotopy X) := by
  haveI hempty : IsEmpty (ZerothHomotopy X) :=
    ⟨fun z => by
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective z
      exact isEmptyElim x⟩
  exact ⟨fun a b => isEmptyElim a⟩

/-- **THE CONVERSE — THE EXTRACTION.**  A subsingleton path-component
quotient joins every pair of points: the equality `mk x = mk y` (the
subsingleton elimination) is exact along the path-component quotient, and
the path setoid's relation IS the existence of a joining path.  The
reverse face of the corpus's collapse law (`ZerothHomotopy.sound`); the
bridge is `Quotient.exact` — core Lean's exact complement of the
`Quotient.sound` that the corpus's `ZerothHomotopy.sound` rides
(`Mathlib/Topology/Connected/PathConnected.lean`, the file imported
kernel-green at `GSTProjectiveAnalyticConnectedness.lean:2` and
`GSTComponentCohomologyZero.lean:83`; the vendor cone's exact bridge
pattern: `HamSandwich/SphereOddDegree/RealProjectiveSpace.lean:363,371,396`).
The conclusion is carried propositionally (`Nonempty`), so no data is
extracted from a proof — the data form lives one `Nonempty.some` below. -/
theorem pathNonempty_of_hconn {X : Type u} [TopologicalSpace X]
    (hsub : Subsingleton (ZerothHomotopy X)) (x y : X) :
    Nonempty (Path x y) :=
  Quotient.exact
    (@Subsingleton.elim (ZerothHomotopy X) hsub
      (ZerothHomotopy.mk x) (ZerothHomotopy.mk y))

/-- **THE DATA FORM OF THE EXTRACTION.**  The joinedness family a
path-consuming consumer wants, from the pin alone — `Nonempty.some`
(the `Classical.choice`-backed selector of the hub glue
`GSTQuadricPathJoined.lean:862` / the sister drop's `anchorJoinPath`).
At an empty carrier this is the empty function; the pin's data content is
concentrated exactly at the path-joined carriers. -/
noncomputable def pathOfHconn {X : Type u} [TopologicalSpace X]
    (hsub : Subsingleton (ZerothHomotopy X)) : ∀ x y : X, Path x y :=
  fun x y => (pathNonempty_of_hconn hsub x y).some

/-- **THE HUB GLUE.**  Every point path-joined to a hub ⇒ every pair
path-joined: the outgoing path of `x` composed with the reversed outgoing
path of `y` (`Path.trans`/`Path.symm`, the cone-to-hub glue
`GSTQuadricPathJoined.lean:856-862`; `Path.trans` kernel-green at
`GSTProjectiveAnalyticConnectedness.lean:336-337`). -/
noncomputable def anchorJoinPath {X : Type u} [TopologicalSpace X] (a₀ : X)
    (h : ∀ x : X, Nonempty (Path x a₀)) : ∀ x y : X, Path x y :=
  fun x y => ((h x).some).trans ((h y).some).symm

/-- **THE SCAFFOLD LAW.**  The connectedness pin IS path-joinedness of the
carrier: the collapse law is the ← face, the extraction is the → face.
At an empty carrier both sides hold vacuously (the quotient of an empty
space is empty, and the joinedness demand is empty); at a nonempty carrier
the pin and the joinedness are the SAME proposition.  This is the exact
shape of the R-OFF(0) residue at any carrier: no third regime exists. -/
theorem hconn_iff_pathJoined {X : Type u} [TopologicalSpace X] :
    Subsingleton (ZerothHomotopy X) ↔ ∀ x y : X, Nonempty (Path x y) := by
  constructor
  · intro hsub x y
    exact pathNonempty_of_hconn hsub x y
  · intro hpath
    exact subsingleton_zerothHomotopy_of_pathJoined (fun x y => (hpath x y).some)

/-! ## §1 The coverage rows at the unconditional product (the pin where it holds) -/

/-- **CARRIER RECEIPT.**  The unconditional product's space IS the raw
carrier (the `analytificationSpace_coe` `rfl`,
`GSTG0GateDischargeGAGA.lean:302-305`, through the structure projections
of `g0A_analytification_unconditional`
(`GSTProjectivePointsGate.lean:1940-1943`) — the wave-24 module's
`offWorldDatumAugmented_analytification_eq` seam shape,
`GSTOffWorldWeightZero.lean:196-198`). -/
theorem unconditional_space_carrier (V : SmoothProjectiveComplexScheme) :
    ↥(g0A_analytification_unconditional V).space = ComplexPoint V :=
  rfl

/-- **THE WAVE-8 PULLBACK TOPOLOGY AS A CARRIER-LEVEL INSTANCE.**  The
pullback topology registered on the raw carrier so the rows elaborate at
the pullback directly — the ambient module's `ambientCarrierTopology` idiom
(`GSTProjectiveAnalyticConnectedness.lean:391-393`), at arbitrary `V`. -/
local instance honestCarrierTopology (V : SmoothProjectiveComplexScheme) :
    TopologicalSpace (ComplexPoint V) :=
  honestTopology theProjectivePointsGate V

/-- **THE PATH ROUTE AT THE UNCONDITIONAL PRODUCT.**  Paths on the raw
carrier collapse the component quotient of `g0A`'s space — the pin's exact
type, at arbitrary `V`.  The carrier crossing is the corpus-green
`mono_zero_of_pathJoined` seam (`GSTProjectiveAnalyticConnectedness.
lean:501-508`): the space's coe topology IS the wave-8 pullback,
definitionally. -/
theorem hconn_of_carrierPathJoined (V : SmoothProjectiveComplexScheme)
    (hpath : ∀ x y : ComplexPoint V, Path x y) :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) :=
  subsingleton_zerothHomotopy_of_pathJoined hpath

/-- **THE EMPTINESS ROUTE AT THE PRODUCT, CARRIER FORM.**  An empty raw
carrier empties the analytification through the carrier receipt (the space
IS the carrier, `rfl` — the wave-24 module's `⟨fun x => hne ⟨x⟩⟩`
transport idiom, `GSTOffWorldWeightZero.lean:502-503`, on the defeq side);
the pin is FREE at every empty off-world. -/
theorem hconn_of_isEmpty_carrier (V : SmoothProjectiveComplexScheme)
    (h : IsEmpty (ComplexPoint V)) :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) := by
  haveI hspace : IsEmpty ↥(g0A_analytification_unconditional V).space := h
  exact subsingleton_zerothHomotopy_of_isEmpty

/-- **THE ANCHOR ROUTE AT THE PRODUCT.**  The per-point hub scaffold
composed into the pin: at any world whose every carrier point is
path-joined to a hub, the pin holds.  Each per-chart battle contributes
its anchor paths; the pin closes. -/
theorem hconn_of_anchor (V : SmoothProjectiveComplexScheme) (a₀ : ComplexPoint V)
    (h : ∀ x : ComplexPoint V, Nonempty (Path x a₀)) :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) :=
  hconn_of_carrierPathJoined V (anchorJoinPath a₀ h)

/-- **THE CONSTRUCTED AMBIENT ROW.**  The wave-10 joinedness family
(`ambientJoinPath`, CONSTRUCTED at every ambient projective world, all `n`
at once — `GSTProjectiveAnalyticConnectedness.lean:456-466`) fed directly
into the path route: the pin at `projectiveWorld n'` for EVERY `n'`, zero
hypothesis.  A closure with a FIXED ambient parameter `n` meets
`projectiveWorld n'` at every `n' ≠ n` in its off-world quantifier —
there the pin is a theorem by this row. -/
theorem hconn_projectiveWorld (n : ℕ) :
    Subsingleton (ZerothHomotopy
      ↥(g0A_analytification_unconditional (projectiveWorld n)).space) :=
  hconn_of_carrierPathJoined _
    (GSTProjectiveAnalyticConnectedness.ambientJoinPath n)

/-- **THE FAILURE RECEIPT — THE π₀ ≥ 2 WITNESS.**  Where the pin dies, the
scaffold law names two carrier points that no path joins: the carrier is
nonempty (an empty carrier's pin holds for free by the emptiness route —
`hfail` forecloses it) and disconnected, with the unjoinable pair
exhibited.  This is the exact content of the pin's failure at any world —
the named frontier the group-gate of §3 replaces. -/
theorem disconnected_witness_of_not_hconn (V : SmoothProjectiveComplexScheme)
    (hfail : ¬ Subsingleton
      (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)) :
    ∃ x y : ComplexPoint V, ¬ Nonempty (Path x y) := by
  by_contra hcon
  have hp : ∀ x y : ComplexPoint V, Nonempty (Path x y) := by
    intro x y
    by_contra hne'
    exact hcon ⟨x, y, hne'⟩
  exact hfail (hconn_of_carrierPathJoined V (fun x y => (hp x y).some))

/-! ## §2 The V-level scaffold theorem (the residue's exact name) -/

/-- **THE SCAFFOLD THEOREM AT ARBITRARY V.**  The connectedness pin holds
at a world IFF its raw carrier is empty or path-joined.  Together with §0's
universe-general law this is the R-OFF(0) residue reduced to a named
disjunction at every carrier — the two constructible faces of the wave-25
sister drops are now an iff, and the regime between them is EMPTY.  The
case split is the pinned classical dichotomy `isEmpty_or_nonempty`
(the pin cache's own name: `research/pin/mathlib-51e6992/
Order_KrullDimension.lean:724,732,850,861`,
`research/pin/mathlib-51e6992/Finset_Lattice_Fold.lean:319`). -/
theorem hconn_iff_empty_or_pathJoined (V : SmoothProjectiveComplexScheme) :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) ↔
      (IsEmpty (ComplexPoint V) ∨
        ∀ x y : ComplexPoint V, Nonempty (Path x y)) := by
  constructor
  · intro hpin
    rcases isEmpty_or_nonempty (ComplexPoint V) with hempty | _hne
    · exact Or.inl hempty
    · exact Or.inr (fun x y => pathNonempty_of_hconn hpin x y)
  · intro h
    rcases h with hempty | hpath
    · exact hconn_of_isEmpty_carrier V hempty
    · exact hconn_of_carrierPathJoined V (fun x y => (hpath x y).some)

/-! ## §3 The named group-gate (where the pin fails, carried openly) -/

/-- **THE NAMED GROUP-GATE.**  The per-component projector-letter
configuration the corpus names at the π₀ ≥ 2 frontier
(`GSTWeightZeroUniversalDischarge.lean:28-32`), spelled as the committed
Vandermonde engine's ∃-interface `HasVandermondeWeightZeroChart`
(`GSTWeightZeroVandermondeDischarge.lean:241-252`, replayed kernel-green
at f10a30f): a finite component-model basis `B` of the degree-`0` rational
singular cohomology, ONE Hodge-compatible realized closed correspondence
`R` acting diagonally on `B` with pairwise distinct rational eigenvalues
(the single-letter shape of the per-component projector family), and a
seed cycle `Z` whose class has all basis coordinates nonzero.  At every
world where the pin dies (the §1 witness), this gate is the named
replacement demand — carried openly, never assumed: its supply at the
disconnected carriers is D03's row, and this module only CONSUMES the
committed interface. -/
def offWorldGroupGate (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  HasVandermondeWeightZeroChart V H

/-- **THE GATE BUYS THE WEIGHT-`0` CERTIFICATE.**  Under the named
group-gate the one-letter Vandermonde certificate is Krylov-cyclic at
weight `0` — the committed engine fires verbatim
(`exists_cyclic_certificate_of_vandermonde_weight_zero`,
`GSTWeightZeroVandermondeDischarge.lean:162-174`; the ∃-destruction and
`@`-application are the module's own family-slice idiom, `:263-266`). -/
theorem offWorldGroupGate_weightZero_cyclic (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V)
    (hgate : offWorldGroupGate V H) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H 0, C.IsKrylovCyclic := by
  obtain ⟨ι, hι, B, R, lam, hdist, hR, hdiag, Z, hZ, hseed⟩ := hgate
  exact @exists_cyclic_certificate_of_vandermonde_weight_zero
    V H ι hι B R hR lam hdist hdiag Z hZ hseed

/-- **THE PER-WORLD DICHOTOMY.**  At every world, the augmented off-world
datum's weight-`0` certificate exists under the pin OR under the named
group-gate.  The pin branch is the wave-24 internal discharge
(`offWorldDatumAugmented_weightZero_cyclic`,
`GSTOffWorldWeightZero.lean:495-506`: connected nonempty carriers through
the G0-C leaf, empty carriers through the dead-chart engine); the gate
branch is §3's engine row.  Nothing else is demanded anywhere. -/
theorem offWorldDatumAugmented_weightZero_cyclic_of_conn_or_groupGate
    (V : SmoothProjectiveComplexScheme)
    (h : Subsingleton
        (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) ∨
      offWorldGroupGate V (offWorldDatumAugmented V)) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatumAugmented V) 0,
      C.IsKrylovCyclic := by
  rcases h with hconn | hgate
  · exact offWorldDatumAugmented_weightZero_cyclic V hconn
  · exact offWorldGroupGate_weightZero_cyclic V (offWorldDatumAugmented V) hgate

/-- **THE GATE IS FORCED WHERE THE PIN DIES.**  In the dichotomy front, a
world where the connectedness pin fails MUST stand on the named
group-gate: the disjunction closes to the gate by pure logic (`absurd`),
no topology, no supply content.  The gate is thereby carried openly at
exactly the worlds the §1 witness names — never assumed at any carrier
where the pin itself stands. -/
theorem offWorldGroupGate_of_conn_or_groupGate_of_not_hconn
    (V : SmoothProjectiveComplexScheme)
    (hfail : ¬ Subsingleton
      (ZerothHomotopy ↥(g0A_analytification_unconditional V).space))
    (h : Subsingleton
        (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) ∨
      offWorldGroupGate V (offWorldDatumAugmented V)) :
    offWorldGroupGate V (offWorldDatumAugmented V) := by
  rcases h with hconn | hgate
  · exact absurd hconn hfail
  · exact hgate

/-! ## §4 The family front (the terminal form, from R-QUADRIC + the pin-or-gate front) -/

/-- **THE TERMINAL FRONT.**  `GSTHypothesis` at the amended model-world
family from R-QUADRIC (`hQ`, exactly as the wave-24 terminal theorem
demands) and the per-off-world front: at every off-world, the
connectedness pin stands OR the named group-gate stands.  The wave-24
demand (`modelWorldAugmented_GSTHypothesis`, `GSTOffWorldWeightZero.
lean:588-600` — `hconn` at every off-world) is the all-pin instance of
this front; every off-world where the pin is dead is carried by the gate,
openly, with the π₀-witness of §1 naming exactly which worlds those are.
The model-world rows and the positive-weight off-world rows are the
wave-24 proofs verbatim. -/
theorem modelWorldAugmented_GSTHypothesis_of_connOrGroupGate (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q)
    (hfront : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) ∨
        offWorldGroupGate V (offWorldDatumAugmented V)) :
    GSTHypothesis (modelWorldFamilyAugmented M ω n κ m Q) := by
  intro V p
  by_cases h₁ : V = finitePointWorld (M + 1)
  · have hval : modelWorldFamilyAugmented M ω n κ m Q V
        = castDatum h₁ (finitePointHodgeData (M + 1)) := by
      simp only [modelWorldFamilyAugmented, dif_pos h₁]
    rw [hval]
    exact (castDatum_orbitLaw _ h₁ (finitePoint_orbitLaw_via_capacity M)) p
  by_cases h₂ : V = finiteLineWorld M
  · have hval : modelWorldFamilyAugmented M ω n κ m Q V
        = castDatum h₂ (finiteLineHodgeDataHonest M
          (finiteLineAnalytificationUnconditional M)
          (finiteLineAnalytificationUnconditional_space M) ω) := by
      simp only [modelWorldFamilyAugmented, dif_neg h₁, dif_pos h₂]
    rw [hval]
    exact (castDatum_orbitLaw _ h₂ (modelLine_orbitLaw M ω)) p
  by_cases h₃ : V = twelvePointWorld
  · have hval : modelWorldFamilyAugmented M ω n κ m Q V
        = castDatum h₃ twelvePointHodgeData := by
      simp only [modelWorldFamilyAugmented, dif_neg h₁, dif_neg h₂, dif_pos h₃]
    rw [hval]
    exact (castDatum_orbitLaw _ h₃ modelTwelve_orbitLaw) p
  by_cases h₄ : V = projectiveWorld n
  · have hval : modelWorldFamilyAugmented M ω n κ m Q V
        = castDatum h₄ (ambientProjectiveChartDatum n κ) := by
      simp only [modelWorldFamilyAugmented, dif_neg h₁, dif_neg h₂, dif_neg h₃,
        dif_pos h₄]
    rw [hval]
    exact (castDatum_orbitLaw _ h₄ (modelProjective_orbitLaw n κ)) p
  by_cases h₅ : V = quadricWorld m
  · have hval : modelWorldFamilyAugmented M ω n κ m Q V = castDatum h₅ Q := by
      simp only [modelWorldFamilyAugmented, dif_neg h₁, dif_neg h₂, dif_neg h₃,
        dif_neg h₄, dif_pos h₅]
    rw [hval]
    exact (castDatum_orbitLaw _ h₅ hQ) p
  · rcases p with _ | q
    · have hval : modelWorldFamilyAugmented M ω n κ m Q V
          = offWorldDatumAugmented V := by
        simp only [modelWorldFamilyAugmented, dif_neg h₁, dif_neg h₂, dif_neg h₃,
          dif_neg h₄, dif_neg h₅]
      rw [hval]
      exact offWorldDatumAugmented_weightZero_cyclic_of_conn_or_groupGate V
        (hfront V h₁ h₂ h₃ h₄ h₅)
    · have hval : modelWorldFamilyAugmented M ω n κ m Q V
          = offWorldDatumAugmented V := by
        simp only [modelWorldFamilyAugmented, dif_neg h₁, dif_neg h₂, dif_neg h₃,
          dif_neg h₄, dif_neg h₅]
      rw [hval]
      exact offWorldDatumAugmented_positiveWeight_certificate V (q + 1)
        (Nat.succ_pos q)

/-- **THE FIRST MANDATED LANDING, FRONT FORM** — `HodgeConclusion` at the
amended family: both conjecture forms at every world, one `closeFamily`
application (`GSTHodgeProofSpine.lean:28-30`). -/
theorem modelWorldAugmented_hodgeConclusion_of_connOrGroupGate (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q)
    (hfront : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) ∨
        offWorldGroupGate V (offWorldDatumAugmented V)) :
    GSTHodgeProofSpine.HodgeConclusion (modelWorldFamilyAugmented M ω n κ m Q) :=
  GSTHodgeProofSpine.closeFamily _
    (modelWorldAugmented_GSTHypothesis_of_connOrGroupGate M ω n κ m Q hQ hfront)

/-- **THE SECOND MANDATED LANDING, FRONT FORM** — the Stage-2G bigraded
Betti-Hodge statement at the amended family, one `stage2G_of_GST`
application (`GSTHodgeProofSpine.lean:32-35`). -/
theorem modelWorldAugmented_stage2G_of_connOrGroupGate (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (hQ : NativeGSTSingleFoldOrbitLaw (quadricWorld m) Q)
    (hfront : ∀ V : SmoothProjectiveComplexScheme,
      V ≠ finitePointWorld (M + 1) →
      V ≠ finiteLineWorld M →
      V ≠ twelvePointWorld →
      V ≠ projectiveWorld n →
      V ≠ quadricWorld m →
      Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) ∨
        offWorldGroupGate V (offWorldDatumAugmented V)) :
    ∀ V : SmoothProjectiveComplexScheme,
      BigradedBettiHodgeStatement V (modelWorldFamilyAugmented M ω n κ m Q V) :=
  GSTHodgeProofSpine.stage2G_of_GST _
    (modelWorldAugmented_GSTHypothesis_of_connOrGroupGate M ω n κ m Q hQ hfront)

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check subsingleton_zerothHomotopy_of_pathJoined
#check subsingleton_zerothHomotopy_of_isEmpty
#check pathNonempty_of_hconn
#check pathOfHconn
#check anchorJoinPath
#check hconn_iff_pathJoined
#check unconditional_space_carrier
#check hconn_of_carrierPathJoined
#check hconn_of_isEmpty_carrier
#check hconn_of_anchor
#check hconn_projectiveWorld
#check disconnected_witness_of_not_hconn
#check hconn_iff_empty_or_pathJoined
#check offWorldGroupGate
#check offWorldGroupGate_weightZero_cyclic
#check offWorldDatumAugmented_weightZero_cyclic_of_conn_or_groupGate
#check offWorldGroupGate_of_conn_or_groupGate_of_not_hconn
#check modelWorldAugmented_GSTHypothesis_of_connOrGroupGate
#check modelWorldAugmented_hodgeConclusion_of_connOrGroupGate
#check modelWorldAugmented_stage2G_of_connOrGroupGate

#print axioms subsingleton_zerothHomotopy_of_pathJoined
#print axioms subsingleton_zerothHomotopy_of_isEmpty
#print axioms pathNonempty_of_hconn
#print axioms pathOfHconn
#print axioms anchorJoinPath
#print axioms hconn_iff_pathJoined
#print axioms unconditional_space_carrier
#print axioms hconn_of_carrierPathJoined
#print axioms hconn_of_isEmpty_carrier
#print axioms hconn_of_anchor
#print axioms hconn_projectiveWorld
#print axioms disconnected_witness_of_not_hconn
#print axioms hconn_iff_empty_or_pathJoined
#print axioms offWorldGroupGate
#print axioms offWorldGroupGate_weightZero_cyclic
#print axioms offWorldDatumAugmented_weightZero_cyclic_of_conn_or_groupGate
#print axioms offWorldGroupGate_of_conn_or_groupGate_of_not_hconn
#print axioms modelWorldAugmented_GSTHypothesis_of_connOrGroupGate
#print axioms modelWorldAugmented_hodgeConclusion_of_connOrGroupGate
#print axioms modelWorldAugmented_stage2G_of_connOrGroupGate

end GSTHconnArbitraryOffWorlds

end -- noncomputable section

/-!
MODULE STATUS (Wave 26, R6-D05 — hconn at arbitrary off-worlds, the
path-connected scaffold).
Zero placeholder tokens, zero kernel-bridging tactics, zero new axiom
declarations; expected axiom set of every receipt above:
`[propext, Classical.choice, Quot.sound]` (the `Nonempty.some` /
`Classical.choose`-backed data carries the standard axiom triple of every
CI-green joinedness module in this campaign).

DELIVERED:
* §0 the collapse law mirrored at every universe + its CONVERSE
  (`pathNonempty_of_hconn`, the `Quotient.exact` extraction) + the
  SCAFFOLD LAW `hconn_iff_pathJoined` (the pin IS path-joinedness);
* §1 the coverage rows at the unconditional product (empty carrier, raw
  carrier paths, hub anchor, the CONSTRUCTED ambient row) + the π₀ ≥ 2
  failure witness `disconnected_witness_of_not_hconn`;
* §2 the V-level scaffold theorem `hconn_iff_empty_or_pathJoined`;
* §3 the named group-gate `offWorldGroupGate` (the committed Vandermonde
  ∃-interface), the gate's certificate row, the per-world DICHOTOMY, and
  the gate-forced row at every world where the pin dies;
* §4 the terminal front `modelWorldAugmented_GSTHypothesis_of_connOrGroupGate`
  (R-QUADRIC + the pin-or-gate front; the wave-24 terminal theorem is the
  all-pin instance) + both mandated landings.

DESIGNATED CI REPAIR POINTS (no local build, by campaign law):
* **P1 (universe generalization)** — §0 is stated at `Type u`.  If the
  pinned vintage's `ZerothHomotopy` API is `Type`-locked, restate the §0
  declarations at `Type` and stamp the arbitrary-`V` rows universe-0
  (every corpus world is universe-0; nothing is lost — the W4-D pin's own
  statement inherits the same stamp).
* **P2 (the extraction bridge)** — `pathNonempty_of_hconn` closes through
  `Quotient.exact` on `@Subsingleton.elim (ZerothHomotopy X) hsub
  (ZerothHomotopy.mk x) (ZerothHomotopy.mk y)`; the defeq chain is
  `ZerothHomotopy X = Quotient (pathSetoid X)` (plain-def unfold),
  `ZerothHomotopy.mk x = ⟦x⟧`, and the setoid relation delta to
  `∃ γ : Path x y, True` = `Nonempty (Path x y)`.  Fallback ladder:
  (a) `ZerothHomotopy.exact` in place of `Quotient.exact` if the vintage
  carries the named complement; (b) `have h' : ∃ γ : Path x y, True :=
  Quotient.exact h`, then `obtain ⟨γ, -⟩ := h'` and
  `exact ⟨γ, trivial⟩`; (c) respell the conclusion
  `∃ γ : Path x y, True` in the statement (defeq to `Nonempty`); (d) as a
  last resort state the → face only at the iff's use sites through
  `ZerothHomotopy.mk_surjective` + `Quotient.exact` inline.
* **P3 (the carrier crossing)** — `hconn_of_carrierPathJoined` /
  `pathNonempty_of_hconn`-at-`V` cross `ComplexPoint V` into
  `↥(g0A V).space` by the `unconditional_space_carrier` defeq (the
  corpus-green `mono_zero_of_pathJoined` seam,
  `GSTProjectiveAnalyticConnectedness.lean:501-508`).  Fallback: the
  `@`-ascribed melt `@subsingleton_zerothHomotopy_of_pathJoined
  (ComplexPoint V) (honestCarrierTopology V) hpath` against the goal, or
  transport through the carrier receipt with `▸`.
* **P4 (the emptiness instance crossing)** —
  `hconn_of_isEmpty_carrier`'s `haveI … := h` rides the same `rfl`.
  Fallbacks, in order: the wave-24 explicit form
  (`⟨fun x => hne ⟨x⟩⟩` on the negated nonemptiness,
  `GSTOffWorldWeightZero.lean:502-503`); the points-equivalence transport
  (`⟨fun s => isEmptyElim
  ((g0A_analytification_unconditional V).pointsEquiv.symm s)⟩`, the
  sister drop's form); the `isEmpty_or_nonempty` dichotomy feeding §1's
  row with the emptiness as a case hypothesis.
* **P5 (the cross-module instance crossing at the ambient row)** —
  `hconn_projectiveWorld` feeds `ambientJoinPath n` (the ambient module's
  `ambientCarrierTopology n` local instance) into `hconn_of_carrierPathJoined`
  (my `honestCarrierTopology`); both delta-reduce to
  `honestTopology theProjectivePointsGate (projectiveWorld n)`.  Same
  melt as P3.
* **P6 (the `Nonempty.some` data selectors)** — `pathOfHconn`,
  `anchorJoinPath`, and the two `fun x y => (hpath x y).some` rows select
  data through `Nonempty.some` (the `Classical.choice` receipt).  Fallback:
  `Classical.choose` + `Classical.choose_spec` spelled per site (the
  `coneJoinPath` data idiom,
  `GSTProjectiveAnalyticConnectedness.lean:353,378`).
* **P7 (the dite-cascade reductions)** — the family front's
  `simp only [modelWorldFamilyAugmented, dif_pos hₖ, dif_neg hₖ, …]`
  reductions are the wave-24 module's own P1; if `simp only [f]` does not
  unfold the def at some occurrence, precede with `unfold
  modelWorldFamilyAugmented` (or `delta`), or `rw [modelWorldFamilyAugmented]`
  first, keeping the `dif_pos`/`dif_neg` simp set.
* **P8 (the gate's ∃-destruction)** — the `obtain ⟨ι, hι, B, R, lam, hdist,
  hR, hdiag, Z, hZ, hseed⟩` pattern and the `@`-application of
  `exists_cyclic_certificate_of_vandermonde_weight_zero` are the committed
  module's own family-slice idiom (`GSTWeightZeroVandermondeDischarge.
  lean:263-266`); if the ∃-spine stalls, respell through
  `offWorldGroupGate`'s definitional body (`offWorldGroupGate V H` is
  `HasVandermondeWeightZeroChart V H` by `rfl`).

REGISTRATION (CI-only law — REGISTRATION-RECIPE §4; the integrator's):
drop FLAT at the repo root, append `"GSTHconnArbitraryOffWorlds"` to the
`GSTHodgeProofSpineLib` roots (the list carrying `"GSTOffWorldWeightZero"`),
`git add` the module FIRST, regenerate the inventory AFTER the lakefile
edit, both gates, ONE commit.  IMPORT CONE: the wave-10 ambient
connectedness cone (`Mathlib` + `GSTGeometricRealizationStage2F` +
`GSTG0GateDischargeGAGA` + `GSTProjectivePointsGate` +
`GSTProjectiveHodgeBigrading` + `GSTProjectiveAnalyticConnectedness`) plus
the committed Vandermonde engine (`GSTWeightZeroVandermondeDischarge`) and
the wave-24 amended closure (`GSTOffWorldWeightZero`, whose cone carries
the `GSTTwelvePoint*`/legacy taint through `GSTModelWorldClosure`) — it
MUST land as a spine-lib ROOT and is NEVER imported by an
ACTIVE/DIAGNOSTICS lane entry (the standing T1 law).  Verdict read:
`Built GSTHconnArbitraryOffWorlds` must appear in `gst-proof-spine.log`.
-/
