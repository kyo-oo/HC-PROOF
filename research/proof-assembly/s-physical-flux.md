# S construction on the seven-axis graph

Self-review of the construction at 35a8683 and the new module `GSTSPhysicalFlux.lean`.

## Correction

The old `QuantaFlux.total_program` consumes a term. Its addresses come from that term. In `GSTQuantaFluxOrbit`, `raw` scales one seed and `fold` uses the same realized word. The converse `match_mem` puts every successful read inside that word's orbit span. I had assigned Quanta-Flux the job of replaying a program after making the geometric choices. This left the problem of source production untouched.

## Physical construction

Take the owner's single GST graph at energy E and height p. Set D = 3^p and t = floor(64 (E mod D) / D). Its first three carries are exactly floor(t/16), floor(t/4) mod 4 and t mod 4. The two right boundary digits come from that same t and the left digit d = floor(E/D) mod 3.

For each width N, write Δ(N) for three times the stepped potential minus the current potential in `unifiedState E N p`. The proof of `physical` uses `unified_equationIII_graph_exact` at widths 1 and 2. It identifies the S pulse with `read (Δ 1) (Δ 2)` at every energy and height. The pulse decoder itself comes from `GSTSConstructionField`.

A state x records one exponent x.k n below 3^n at every depth n, compatible under truncation. A pulse at index n is evaluated at height n+1. Three lifts of the current exponent are available. `choice_at` hits all three pulses, so the three lifts give distinct readings. This makes the forward and inverse constructions exact on the whole infinite state. `observe_build` and `build_observe` verify both orders.

## Quanta-Flux on failure

The new rule in this module is a proposed use of the owner's equations. At depth n two readings can be excluded by functions of n and the retained exponent. Keep the current exponent whenever possible. Otherwise use the surviving pulse, breaking ties in the order idle, plus, minus. `permanent_repair` proves both the exact trigger for a change and the stability of every repaired height at every deeper truncation.

In `escape_all`, exclude the unchanged reading and the nth competitor's reading at the same height. The output differs from every state on any given countable list. In `beyond_every_power` the competing read at n comes directly from energy 4^n. A single state defeats every fixed finite exponent. These statements concern a compatible tower. They do not assert that one natural exponent realizes the whole tower.

## Geometric boundary

The separation above compares physical graph readings. A difference between two readings does not imply a difference between the cohomology classes of two cycles on X. For example, multiplying an already chosen native zero cycle by either sign gives the same class. A read that vanishes on the entire native image would see the unchanged residual q(α − cl Z) = q(α) for every update Z. This identity does not assert such a read exists.

For Universal GST the construction must produce a native seed and a realized word on each genuine chart whose common orbit covers the independently specified Hodge fiber. This file has no theorem transporting physical separation to that assertion.

## Reproduction

Run `python3 scripts/gst-proof/import-map.py` and `lake build GSTSPhysicalFlux` with the pinned Lean version. The module prints the axioms of its main theorems.
