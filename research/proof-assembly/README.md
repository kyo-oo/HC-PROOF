# GST Hodge proof assembly

Start at [GSTHodgeProofSpine.lean](../../GSTHodgeProofSpine.lean), not at the research
monolith or at a workflow name. This directory separates the owner's GST fold,
the native geometric hypothesis, and the exact implication to Stage 2G.
The rank-free core no longer imports the optional determinant route. The old import and the original theorem names and types still work.

## The proof chain

1. **Exact hypothesis:** `NativeGSTSingleFoldOrbitLaw V H` requires, at each
   codimension, one realized correspondence word on **this** variety and a
   genuine native seed whose orbit spans **this** rational Hodge fiber.
   See [the definition](../../GSTHodgeSingleHypothesisOrbitCore.lean).
2. **Implication:** `closeAt` applies that hypothesis to the same `V, H`.
   `closeFamily` applies it to every member of a specified Hodge-data family.
   `stage2G_of_GST` checks the exact Stage-2G conclusion without changing
   data between antecedent and consequent. The existing `GSTClayClosureOfGST`
   entries now call the same spine. No additional Hodge premise is used.
3. **GST transport:** [GSTHodgeProofTransport.lean](../../GSTHodgeProofTransport.lean)
   packages the route through an already-spanning GST source orbit. Supply a
   realized target word and seed, a surjective readout onto the target Hodge
   fiber, seed compatibility, and fold intertwining. The proof transports
   the entire orbit and its span, then applies the same GST implication.
   This does not require a preselected Chow inverse or a cycle for a prescribed
   Hodge class. It does require independently constructing the target word and
   seed. The source type can vary with codimension; the fixed twelve-cell
   receipt is **not** a rank-unbounded source.
4. **Scope check:** [GSTHodgeProofScope.lean](../../GSTHodgeProofScope.lean)
   applies the existing semantic countermodel to the exact orbit law. If a
   datum has a nonzero Hodge class, replacing only its unconstrained
   `cycleClass` field by zero makes the orbit law false. The universal route
   must supply the law for the independently justified geometric Hodge data
   of each variety, not for every inhabitant of an unconstrained record. The receipts module uses
   the owner's native twelve-point seed to instantiate that negative test.

## Receipts are not interchangeable

| Receipt | Exact scope |
|---|---|
| [Owner's twelve-cell theorem](../../GSTHypothesisSpanningProof.lean#L485-L532) | Typed rational wave spanning on `worldData`. The cycle-class map there is the identity. |
| [Native family](../../GSTClayClosureOfGST.lean#L149-L156) | The specified `NativeGSTWorld` family at its own data. |
| [Finite-line](../../GSTHodgeProofReceipts.lean) | Every `M ≥ 1` and supplied sphere class at the constructed finite-line data. |
| [Quadric](../../GSTClayClosureOfGST.lean#L286-L333) | Same GST implication at the assembled quadric data, with the theorem's named inputs. |
| [Original-X source work](../../GSTActualXHodgeResidualProjection.lean#L131-L184) | The target-coupled K₀ cycle detects a class once an independently algebraic source has a nonzero period. |

The remaining geometric input at the assembly boundary is a constructor for
`GSTOrbitReadout V (data V) p` at every original `V,p` **or** a direct
construction of `NativeGSTSingleFoldOrbitLaw V (data V)`. The readout route
is sufficient, not asserted necessary. An empty higher-weight slice in a
finite model does not supply a nonzero target fiber. The [original-X
divisor/curve cyclic fold](../../GSTOriginalXDivisorCurveCyclicChowFold.lean)
already rotates actual supplied source cycles and identifies its orbit span
with their span. Its supplied sources and canonical compatibility are the
geometric inputs to test against the readout interface, not to hide in the
word “complete.”

## Verify

```sh
lake build GSTHodgeProofSpineLib
lake build GSTHodgeProofReceiptsLib
python3 scripts/gst-proof/import-map.py
python3 scripts/gst-proof/import-map.py --lane implication --format dot
```

Wolfram Language reproduces the exact rational twelve-cell calculation and
rank graph in [twelve-cell-krylov.wl](twelve-cell-krylov.wl): determinant
`-1149656584000`, ranks 1 through 12. It checks the finite model, not
the geometric reach of the GST Hypothesis.

## Import map
Lean modules inventoried: **1056**. Counts exclude Mathlib and other external packages.

| Lane | Entry module | Direct local imports | Transitive local dependencies |
|---|---|---:|---:|
| implication | [GSTHodgeProofSpine](../../GSTHodgeProofSpine.lean) | 1 | 212 |
| readout | [GSTHodgeProofTransport](../../GSTHodgeProofTransport.lean) | 1 | 213 |
| scope check | [GSTHodgeProofScope](../../GSTHodgeProofScope.lean) | 2 | 213 |
| receipts | [GSTHodgeProofReceipts](../../GSTHodgeProofReceipts.lean) | 4 | 420 |
| original twelve-cell | [GSTHypothesisSpanningProof](../../GSTHypothesisSpanningProof.lean) | 2 | 3 |
| finite line | [GSTFiniteLinePointsGateDischarge](../../GSTFiniteLinePointsGateDischarge.lean) | 3 | 316 |
| quadric | [GSTQuadricFinalAssembly](../../GSTQuadricFinalAssembly.lean) | 17 | 381 |
| original X | [GSTActualXHodgeResidualProjection](../../GSTActualXHodgeResidualProjection.lean) | 7 | 246 |
