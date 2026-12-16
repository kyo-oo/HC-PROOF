# HC-PROOF — GST hypothesis to Hodge

The current original-X proof assembly is the active entry point.
The full historical research record is preserved separately.

## Start here

1. [Exact target contract](research/proof-assembly/target-contract.md)
2. [Proof assembly and construction routes](research/proof-assembly/README.md)
3. [Complete Lean module inventory](research/proof-assembly/module-inventory.md)
4. [GST-only proof scope](research/proof-assembly/gst-only-proof-scope.md)

The original universal target has not changed:
`GSTHodgeProofSpine.GSTHypothesis data` requires one genuine realized
native fold orbit spanning every rational Hodge fiber of every original X.
The existing theorem `GSTHodgeProofSpine.stage2G_of_GST` gives the Hodge
conclusion for that **same** family of Hodge data by modus ponens.

## Layout

| Path | Purpose |
|---|---|
| GSTHodgeProofSpine.lean | Stable hypothesis and implication API |
| GSTHodgeSingleHypothesisOrbitCore.lean | Exact rank-free per-variety target |
| GSTHodgeTriangularDischarge.lean | Original-X triangular construction adapter |
| GSTHodgeProofTransport.lean | Same-X orbit readout / transport |
| GSTHodgeOrbitFrontier.lean | Exact invariant-channel criterion |
| GSTHodgeWeilForwardOrbit.lean | Forward graph construction adapter |
| GSTNative* source diagnostics | Separate verified-or-pending arithmetic and local geometry tests |
| research/proof-assembly/ | Live status, proofs, computations and generated inventory |
| [HISTORICAL_RESEARCH.md](HISTORICAL_RESEARCH.md) | Original README's historical campaign records |

The historical Lean paths remain unchanged, so reorganization does not
break imports, existing experiments or citations. Twelve-cell, finite-line
and quadric successes are not universal proof certificates.

## Verify

```sh
python3 scripts/gst-proof/import-map.py
lake build GSTHodgeProofSpineLib GSTTriangularOrbitLib GSTHodgeProofReceiptsLib
lake build GSTHodgeOneSidedOrbitBridgeLib GSTHodgeWeilForwardOrbitLib GSTHodgeOrbitFrontierLib
lake build GSTNativeSourceDiagnosticsLib
```

After changing the module graph, regenerate the inventory:
```sh
python3 scripts/gst-proof/import-map.py --format inventory > research/proof-assembly/module-inventory.md
```

A green conditional-spine run verifies the implication and its registered
adapters, not independent existence of the universal native-orbit witness.
