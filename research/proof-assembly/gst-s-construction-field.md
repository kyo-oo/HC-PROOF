# GST S construction field: closed, boundary-corrected birth packets

**Scope.** Native GST only. Source snapshot: `ded34934bebe77465211c96f8dd44721aa745bd8`. This is an exact construction and coverage test for authenticated GST events. It is not an unconditional geometric birth theorem or a Lean verification.

## 1. Start with the owner's unified equation

The permanent reserve and the two wave slots evolve by
```text
D_d(Σ, u, v) = (Σ, v, N_d v + u + B_d Σ).
```
On a genuine crossing with transport F, the last slot is N_d Fv + Fu + B_d Σ. Subtracting the two transported terms isolates the actual birth B_d Σ. See [persistent D-fold](gst-persistent-d-fold.md), unified equation and birth read, and [native crossing](../../GSTPersistentDFoldGraph.lean#L37-L72).

Fix the **same original X and one degree**. Use only events that have independently authenticated native returns to that X. For each such event e let P_e be its actual returned cycle, T_e its target read, and B_e its boundary read. The input certificate is

    cl_X(P_e) = T_e - B_e.

This is the single-slot form of the [native gluing decomposition](../../GSTExoticSourceExistence.lean#L339-L362). It must come from the native cycle/read square and genuine packet glue, not be defined backwards from the desired read. A physical forward edge by itself does not provide that certificate. Different carriers require an actual comparison to the common X before stacking events.

## 2. The S construction field

For a finite authenticated event set E, extend P, T and B by signed rational combinations. Let H be the actual target fiber, U the image of a chosen space of certified correction cycles, and q:H→H/U its quotient. Let ∂ denote ordinary graph incidence on the chosen common graph of events. To enforce closed contrasts and allow boundaries correctable by existing cycles put

    C = (∂, q B)
    S_X = ker C.

Here “field” means the GST construction space of admissible signed packets, not a ring-theoretic field. Σ retains genuine packets; the signs concatenate/subtract their reads. The endpoint condition ∂c=0 is a choice of closed-flow construction, not evidence of geometric gluing. If incoming wave states are involved, match their transported reads or extract each isolated birth before comparing endpoints.

**Exact return.** To build an original-X cycle for α, solve

    C c = 0,        q T c = q α.

Choose an actual correction Z from the certified carrier with

    cl_X Z = α - T c + B c ∈ U.

Then the native cycle **P c + Z** has class α: use the gluing identity and add the displayed correction. This returns the class itself, not just a nonzero pairing. No missing class is supplied as a correction: membership in U is part of the verified calculation, and a certified basis of U gives a concrete Z.

**Exact coverage rank.** Let M be the matrix stacking C above q T. The projection im M → im C is onto; its kernel is the image of qT on S_X. Therefore

    dim qT(S_X) = rank M - rank C.

This S-field and its certified corrections cover every prescribed direction iff the rank difference is dim(H/U). If α is missed, a finite obstruction certificate is a functional λ on H/U with λ(qα)≠0 and λ∘qT in the row span of C. This excludes α for the selected packets, not for every possible authentic event set. A basis of constraint columns and then a basis of corrected output columns compress the certificate to at most rank C + dim qT(S_X) event columns.

## 3. What the manipulation buys

Two formal event columns with identical incidence and boundary β, and certified reads α−β and −β, have signed contrast (1,−1). Neither event satisfies the boundary constraint alone, but their difference returns α. A third direction outside the span of these raw reads is untouched. This tests the algebra of cancellation and is **not** an example of a geometric source.

The graph recurrence extracts supplied births and transports them; it does not select authentic new source letters. See [physical graph overlay](../../GSTPersistentDFoldGraphCore.lean#L41-L77), [genuine birth coverage](../../GSTGenuineBirthCoverage.lean#L66-L106), and [permanent reserve coverage](../../GSTPermanentGeometryReserve.lean#L139-L166). The reserve's realized image is the actual native cycle image. Increasing addresses, iterating, or giving existing letters nonlinear weights does not by itself increase their genuine span. A mismatch of formal paths is also insufficient unless the two native returns and their boundary relation are certified.

**Next construction gate.** On the same original X, exhibit actual crossed birth packets with independent target reads after the closed/boundary constraint. For a single missing α, produce authenticated event columns and coefficients passing the displayed exact return equations; for universal coverage certify the rank on the whole actual Hodge fiber. The two-slot return, boundary cancellation and lift are now explicit. The geometry producing those packets for every direction is not proved here. No classical construction, external theorem, assumed target-cycle representative, axiom, or sorry is used in this derivation.
