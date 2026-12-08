# GST Hodge proof assembly: the original-X route

The active proof no longer imports the live twelve-point seed, the twelve-cell
Krylov table, or the finite-line and quadric receipts that depend on them.
Those results remain in the research corpus, not in this proof's imports.
The CI import guard rejects reintroducing the fixed-model dependencies.

[GST-only proof acceptance](gst-only-proof-scope.md) lists the exact
Lean declarations that may enter the proof and separates arithmetic
tests from unformalized geometric claims.

## Owner-native research route

**Active owner-native execution:** [single proof line and Worldtrace source return](gst-owner-native-execution.md). The historical classical-first investigations below do not enter this execution.

Resume the original GST wave/CM/N-cohomology and cardinal-world construction
from [the pure-curvature path law](gst-native-curvature-path.md). It derives
the all-N single-fold recurrence directly from the original wave readout and
adjacent curvature equations. [The connected root navigation theorem](gst-native-connected-fold.md)
removes the path-order restriction whenever two genuine words match a positive
connected coupler and the owner distance-ordered spectral labels, or a signed
tree coupler. Its exact determinant is proved in the note, with independent
rational checks, not claimed as a Lean graph-determinant proof. The geometric
objective is an actual original-X
word and a nonzero source that creates its next primitive channel. The classical
family and transfer trials recorded below are supporting results; they are not
the universal source-existence route. The owner-native target contract remains
unchanged.

## Proof order

1. [Rank-free GST hypothesis](../../GSTHodgeSingleHypothesisOrbitCore.lean):
   at each codimension of the original variety, produce one realized GST
   correspondence word and one native cycle with a spanning orbit in that
   variety's rational Hodge fiber.
2. [Triangular elimination](../../GSTTriangularNativeOrbit.lean): use an
   ordered finite list of channels whose length is not fixed in advance.
   Start at the native seed. If the fold of channel `n` equals a nonzero
   rational multiple of channel `n+1` modulo earlier channels, solve for
   channel `n+1` inside the span of the orbit. Repeat until the channels span
   the fiber. Each attained channel already has an original-X native cycle, even before the full fiber is covered.
3. [Original-X discharge](../../GSTHodgeTriangularDischarge.lean): construct
   an empty-word certificate on zero fibers. On live fibers, apply the new
   elimination proof to a geometric word and seed on the original variety.
   Both paths produce the **same** original GST hypothesis, not a weaker
   analogue. `stage2G_of_triangular` then applies the existing implication
   without changing the variety or its Hodge data.
4. [Scope regression](../../GSTHodgeProofScope.lean): an abstract Hodge datum
   can change its cycle-class map to zero without changing its Hodge fiber.
   A nonzero Hodge class rules out the GST law for that altered datum.
   This test is generic and no longer uses the twelve-point seed.

There is no fixed dimension cap. The new route proves cyclicity **from the
pivot equations**, not from a determinant postulated for the entire orbit.
It is not an existence proof of those geometric equations on arbitrary
smooth projective varieties. To complete the universal input, produce a
native seed and realized word on each live original-X fiber and derive its
nonzero pivots in the actual cycle-class-compatible Hodge data.

## Verify

```sh
lake build GSTTriangularNativeOrbit
lake build GSTHodgeProofSpineLib GSTTriangularOrbitLib GSTHodgeProofReceiptsLib
python3 scripts/gst-proof/import-map.py
```

The [Wolfram twelve-cell computation](twelve-cell-krylov.wl) is an archival
reproduction, not a proof input or CI requirement.

## Original-X geometric route under test

The [one-sided orbit bridge](../../GSTHodgeOneSidedOrbitBridge.lean) embeds a
single realized finite-left GST correspondence into the exact current native
word, preserving its orbit. This only applies once the original-X correspondence,
its cycle-class realization, and its seed have been built.

Use the two rejection tests before any orbit computation. A carrier with an
infinite family of distinct points over the same left point cannot be used as a
finite-left letter; this is why simply using an external product of an
intersection probe and a positive-dimensional source is not an automatic
realization of the matrix-unit fold. Also reject a proposed point action if it
takes two equal input cycle classes to unequal output classes. Neither test
rules out a different genuine finite-left correspondence with the desired
action. Next mathematical test: find such a concrete correspondence with a
nonzero primitive transition on an original-X test case.

## First verified Weil block step

[GSTQuadraticBlockOrbit.lean](../../GSTQuadraticBlockOrbit.lean) checks a
single-fold assembly with both the polarization-square line and the
exceptional two-plane present. If the seed is b + e, T b = λ b and the
quadratic factor q annihilates the exceptional component e, then q(T)(b+e)
extracts q(λ)b. When that scalar is nonzero, the orbit span contains b, e
and T e. This handles the full three-channel span, not merely the
exceptional two-plane.

For the existing GST [2+i] discriminator the scalar is 1600. For the
repo's all-d projector with m = d+1 it is
16 d m² (m²+d)², which is strictly positive. Both are checked in Lean
using the repo's GST spectral data. These checks do **not** construct the
geometric input. On the actual original Weil fourfold the next tests are:
construct the nonzero exceptional cycle on the original variety, then
match the strict transpose-isogeny graph action to the canonical
cycle-class map and the specified quadratic action. The secant extraction
in GSTWeilFourfoldAuxiliaryExtraction takes the actual ordinary-sheaf
character and the graph naturality as inputs; they are obligations, not
already established by the extraction theorem.

Standalone check: `lake env lean GSTQuadraticBlockOrbit.lean`.
The block calculation and adapter are registered in the integration workflow.

## Forward graph instead of native transpose

The native rule in `GSTClassicalHodgeFiniteClosedCorrespondence` enumerates
the reduced left fibre and attaches only the right residue weight. In contrast,
`strictGraphTransposeBettiTrace` identifies the analytical transfer for the
transposed graph with the pullback; it does not compare multiplicities with
the native rule. In particular, `finiteGraphPointCycleCompatibility` takes
the point-class equality as an input, not an output of graph construction.

Use the original isogeny's **forward** graph instead. The existing
`RealizedFiniteClosedCorrespondence.graphRealized` gives exactly the
canonical pushforward of the geometric spine, without any transpose
point-class comparison. Write T for Betti pullback, S for this forward action
and D for the positive degree. With ST = D·id on the same Hodge fibre:
- T b = λ b ⇒ S b = (D/λ)b.
- T²e = uTe + ve ⇒ S²e = −uD/v·Se + D²/v·e.
- D·Te = uD·e + v·Se, so the two proposed channel spans coincide.
- The forward separation scalar is
  −D²/(λ²v) times the pullback separation scalar. It cannot vanish under
  the same gap test when D, λ and v are nonzero.

For this fourfold D=q⁴ and v=−q⁴, so the forward and pullback quadratic
coefficients are identical, and D/λ=q². Exact Wolfram calculation checked
the coefficient and gap identities, including 1600 for [2+i].

The degree law in `GeometricFiniteDominantMap` is an input. It must be
instantiated for the **same** pushforward furnished by the geometric spine
and the actual analytical CM pullback; a freestanding degree packet does not
establish this comparison. Use the actual GST top pairing: if the given
forward map is adjoint to T and T rescales the pairing by D, then
B(STx,y)=B(Tx,Ty)=D·B(x,y), so injectivity of B on the first factor forces
ST=D·id. Also T is surjective on the three channels under the nonzero
eigenvalue and constant-term tests; hence the ambient degree comparison
forces the forward map to preserve the Hodge fibre in this case. Lean
checks both implications in GSTQuadraticBlockOrbit. The graph spine's
naturality on **already realized** cycle classes is not a proof of
adjointness on the full Hodge fibre: using its range to test every class
would assume the missing geometry.

The [forward graph adapter](../../GSTHodgeWeilForwardOrbit.lean) is now
under the same import guard as the original-X proof; check the integration
workflow at the exact commit before treating the combined graph proof as verified.

Separate this smaller compatibility test from the source problem: the older secant route gives a candidate at a seed period,
but the ordinary sheaf at the requested nonsplit period is not obtained by
`projectiveBundleSecantSheaf_birthOnOriginalFourfold`. The fallback internal
GST cross-support surgery in the 70-node record cancels only three local
diagonal obstructions; its next test is the full coupled
`D_(δ70)h=−At(F70)κ` system, including off-diagonals, not another local
rank calculation. Neither geometry obligation is implied by this spectral
transfer or a green build.

## The universal construction, not a fourfold shortcut

The fourfold is a discriminator for mechanisms, not the universal proof.
The main original-X lane is the bounded-complexity relative Chow return,
and the repo's quantized approximation theorem already makes its class
matching exact once the strict error and denominator bound are satisfied.
The unresolved mathematical input is to manufacture genuine effective
Chow cycle pairs on fibers accumulating at the original X with a profile
bound, or manufacture a new class directly on X. The alpha-marked period
gate exhibits a prescribed class with an isolated admissible period:
generic motion, even with canonical transport, is not universally
available. Keep a same-X construction for isolated periods. Reject any
GST source initially given as a fixed linear combination of already
available algebraic classes if it is claimed to create a class outside
their invariant algebraic image. A successful special seed may enter
the graph proof above, but must not change this global obligation.

### Current arbitrary-X source test

The [effective Chow return](effective-chow-return.md) combines the existing
GST quantized approximation with the actual projective degree trace.
For one effective numerator approaching the fixed ample shift of alpha,
the denominator bound supplies the degree and support budget after exact
quantization. The same note gives the compact-current alternative and the
precise determinantal fold input to try. Neither constructs universal
effective numerators or supplies the separate finite-left cyclic action.

The [calibrated-background test](calibrated-background-peel.md) quantifies
the exact geometric cancellation cost when removing growing ample cuts.
A generic transverse sheet cannot be used as a common carrier. This is
why small relative calibration error does not certify an original-X
cycle after the proposed subtraction. A smooth transverse ambient
component also consumes the entire shift by the normal top Chern
identity, at any determinant rank. Controlled excess is a separate test.

The [all-order determinantal source deformation](gst-determinantal-source-deformation.md)
extends the high-twist K0 comparison to arbitrary rank on the original X:
determinant-fixed matrix lifts and prescribed embedded lifts agree across
small extensions, with exact normal obstruction comparison. The new
trace-free H^2 criterion gives actual marked-family transport even when
scalar H^2 is nonzero, with examples in every middle dimension. The
unrestricted initial primitive source still requires an independent proof.

The [Fermat surface CM source pass](gst-fermat-surface-cm-source.md)
gives seven exact codimension-two correspondence targets for previously
uncovered minimal pair atoms, a concrete degree-44 K3 model, and a
constant-CM cyclic-fibration criterion for algebraizing matched profiles.
It supplies a direct original-degree-39 curve-divisor source, but does
not assert that the new higher correspondence targets are all algebraic.

The December 8 continuation checks the 115 remote heads and identifies
Dot's saved proof-round as a handoff without a push. The
[CM/Fermat/Delsarte proof](gst-cm-fermat-delsarte-closure.md)
uses the external CM theorem for full geometric source return on Fermat,
Delsarte, elliptic and Kummer products. The
[graph trace on residual cohomology](gst-rational-cover-residual-transfer.md)
works for any dominant rational map, including covers of higher dimension.
The [Tate-fiber source descent](gst-tate-fiber-source-descent.md)
returns actual cycles from a varying family with a geometric cohomology
basis and resolves the boundary by lower-codimension sources. The
[curve-base return](gst-pencil-niveau-source-return.md) treats actual
relative lower-degree sources and tests the scope on a Fermat pencil.
The [bounded integral marking theorem](gst-integral-mark-source-budget.md)
gives finite effective source budgets when generic detectors exist.
The [Weil obstruction rank](gst-weil-atiyah-obstruction-rank.md)
and [Mumford adjoint source test](gst-mumford-kuga-satake-source-test.md)
specify the actual local obligations for those two source constructions.
These scoped results leave universal original-X source existence open.

The [arithmetic rank test](gst-arithmetic-horizontal-source-rank.md)
identifies exactly when a finite Hilbert list supports a horizontal
detector. The [fixed-model degree theorem](gst-arithmetic-extra-cycle-degree.md)
computes the least effective degree of any reduction-only divisor
on a non-CM elliptic square and proves its divergence. The
[Mumford specialization test](gst-mumford-specialization-lefschetz-test.md)
shows that a maximal Lefschetz torus cannot turn an exceptional Mumford
class into a divisor product. The [stabilization sign audit](gst-stabilization-sign-audit.md)
checks two proposed repairs to the separate split-Weil mirror route.

The [affine interior residual](gst-affine-interior-residual.md)
identifies a single geometric affine complement carrying precisely
the residual Hodge structure and records the remaining universal
source obligation and checked routes.

## Single live status and complete inventory

- [Target contract and dependency gates](target-contract.md): the only
  completion definition, with the universal proof input separate from diagnostics.
- [Complete Lean module inventory](module-inventory.md): every module classified by
  its reachable proof lane, retaining the historical paths and citations.
- The active invariant-seed criterion rejects any orbit trapped in a proper
  invariant channel. The Weil seed discriminator supplies the mixed-seed forward-graph adapter; its numerical rank alone is not a geometric witness.

## Import map (includes historical lanes for comparison)

Lean modules inventoried: **1066**. Counts exclude Mathlib and other external packages.

| Lane | Entry module | Direct local imports | Transitive local dependencies |
|---|---|---:|---:|
| implication | [GSTHodgeProofSpine](../../GSTHodgeProofSpine.lean) | 1 | 212 |
| readout | [GSTHodgeProofTransport](../../GSTHodgeProofTransport.lean) | 1 | 213 |
| scope check | [GSTHodgeProofScope](../../GSTHodgeProofScope.lean) | 2 | 213 |
| triangular elimination | [GSTTriangularNativeOrbit](../../GSTTriangularNativeOrbit.lean) | 0 | 0 |
| original-X triangular discharge | [GSTHodgeTriangularDischarge](../../GSTHodgeTriangularDischarge.lean) | 2 | 214 |
| receipts | [GSTHodgeProofReceipts](../../GSTHodgeProofReceipts.lean) | 2 | 216 |
| one-sided orbit bridge | [GSTHodgeOneSidedOrbitBridge](../../GSTHodgeOneSidedOrbitBridge.lean) | 2 | 216 |
| Weil degree-dual arithmetic | [GSTQuadraticBlockOrbit](../../GSTQuadraticBlockOrbit.lean) | 0 | 0 |
| original-X forward graph | [GSTHodgeWeilForwardOrbit](../../GSTHodgeWeilForwardOrbit.lean) | 3 | 219 |
| invariant seed frontier | [GSTHodgeOrbitFrontier](../../GSTHodgeOrbitFrontier.lean) | 1 | 215 |
| effective Chow budget | [GSTNativeEffectiveChowBudget](../../GSTNativeEffectiveChowBudget.lean) | 0 | 0 |
| calibration cancellation | [GSTNativeCalibrationCancellation](../../GSTNativeCalibrationCancellation.lean) | 0 | 0 |
| local excess branch | [GSTNativeLocalExcessBranch](../../GSTNativeLocalExcessBranch.lean) | 0 | 0 |
| Weil seed discriminator | [GSTWeilSeedDiscriminator](../../GSTWeilSeedDiscriminator.lean) | 1 | 1 |
| original twelve-cell | [GSTHypothesisSpanningProof](../../GSTHypothesisSpanningProof.lean) | 2 | 3 |
| finite line | [GSTFiniteLinePointsGateDischarge](../../GSTFiniteLinePointsGateDischarge.lean) | 3 | 316 |
| quadric | [GSTQuadricFinalAssembly](../../GSTQuadricFinalAssembly.lean) | 17 | 381 |
| original X | [GSTActualXHodgeResidualProjection](../../GSTActualXHodgeResidualProjection.lean) | 7 | 246 |

## Universal GST research atlas

[Master atlas](atlas/MASTER.md): complete pinned Lean source inventory, classical toolbox, concrete route catalog, hybrid laws and dependency indexes. Research proposals are not unconditional proofs.
