# Focused self-audit, 2026-12-14

Target: original X fixed, rational Hodge/Chow port at any grade
p, p<=dim X/2 for primitive statements. Universal GSTHypothesis
is unchanged. This note concerns only the new geometry/operator
subclaims, not an unconditional source theorem. Base revision
88782e5db4228c98378609b519b05e1f19189133.

| Obligation | Result and evidence |
|---|---|
| Projection finite, birational, C->X actual | Mathematical argument: ample projection, incidence count, resolution and normalization; resolution is a classical input. |
| Chow/Betti ports | Mathematical argument using ordinary blowup decomposition, excess, projective bundle and projection formula; same original return rho_*rho^*. |
| Primitive grade and sign | Input n,p becomes n+2,p+1, primitive exponent n-2p+1 unchanged; common Gysin term cancels exactly. Lean operator proof. |
| Finite quotient and degree | Flat base change u_ab; punctures all in G_m; equality of pulled back ample classes. Distinct old-point blowdown is not a finite self-map. |
| Trace kernel | Each residue fiber has d-1 independent balanced coordinates. Lean lower bound for actual observed quotient; geometry exact via blowup direct sum. |
| Ordinary log wave | Shifts codim-two purity (-4,-2), divisor Gysin (+2,+1), unit degree (1,1). The kernel of the Betti boundary pure weight -1 has no Tate vectors; explicit j_* product proves existence for every zero-sum tuple. Higher Chow localization and ordinary Betti realization compatibility are classical inputs. |
| Modular log batch | One actual native higher cycle gives genuine residue cycles; their determinant congruence is checked by existing GSTOwnerPrimeNativeBatch. No existential native cycle inserted. |
| Norm-one unit | Check numerator and denominator have equal degrees, giving no pole at infinity; exact norm formula and rational unit coboundary. |
| Physical Hodge norm | Exceptional self-intersection sign -h; push h=1; Hodge-Riemann sign changes by -1 so positive norm is coordinate energy. |
| Permanent coherence | Absolute mass unbounded under simultaneous nonzero dual read; rational bounded-energy counterexample is explicit. Lean abstract Archimedean bound, exact finite tests. |
| Independent strict defect/regularity bound or native higher residue hit | NOT established. No assumption of any one of these in original target. |

Classical geometric inputs listed here were used in their standard
forms, with a derivation from those inputs. External literature was
not independently searched in this round (owner's standing no-web
instruction); the geometry is not certified by the Lean algebra alone.
No claim of independent referee review. Local Lean operator proofs
were kernel-checked, with printed axiom dependencies restricted to
propext, Classical.choice, Quot.sound.

Verification:
    lake build GSTOwnerMatchingWaveBirthLib
    python3 research/proof-assembly/owner-compressed-chamber/check.py
    python3 scripts/gst-proof/import-map.py --format inventory
All prior owner workflow finite checks were also executed locally.
Wolfram independent finite matrix/jet arithmetic: wolfram-check.wl,
returned {21,True,144,True}. The Python tests use exact arithmetic
and include finite-energy examples, not a numerical universal proof.

Primary verdict on the universal source target: incomplete, with
the smallest missing implication being a native source-producing
step (a matching ordinary higher residue batch suffices) or an
independently proved strict defect/dual-wave regularity bound with
a valid bridge to genuine original residuals. Neither source
surjectivity nor the bound follows from cardinal transport alone.
