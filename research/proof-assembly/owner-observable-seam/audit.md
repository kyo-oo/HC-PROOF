# Focused self-review, observable native seam round

Base remote 1d68d699d051e19bd38199ea6b6962953c8d6e95.
Original acceptance target: GSTHodgeProofSpine.GSTHypothesis for the
independently justified canonical family, with the strict native
correspondence definition unchanged. Verdict for that target:
incomplete; no new original general source theorem has been established.

This is a self-review, not independent third-party validation.

| Obligation | Status | Checks |
|---|---|---|
| Joint-rank iff a surviving packet | Passed (Lean) | Compare kernels of D and (D,M); strict dimension only on finite coefficient domain. Infinite-dimensional seam allowed. |
| Native read with W_j correction | Passed (Lean) | Actual cl0 square checked; scalar is nonzero; repair required only on its read. Missing-source exact kernel also checked. |
| Joined finite jet and seven-axis reaching | Passed (Lean) | Both initial and terminal errors retained; actual original Program.response/nativeRun used. |
| Genuine chart landing | Passed (Lean) | Same original codimensionCycles and H.cycleClass. Rank input only for a hypothetical missing x. |
| Repeated conic model | Mathematical self-review | Proper finite quotient, normality, connected torus homotopy, explicit sequence of smooth blowup centers. m=1 model smooth. |
| Defect kernel of contracted chain | Mathematical self-review + Lean arithmetic | Exceptional strict difference checked via adjacent blowup section and self-intersection sign; geometric push of interiors zero, dimension via actual quotient and surjective push. No ordinary PD on singular body assumed. |
| Moving different sections | Mathematical self-review | Smooth F, transversality, proper modification sequence and lowest weight. q=3 absolute degree gives codim 1 on E, codim 0 on S, so unconditional correction for original codim 2. |
| Intersection determinant | Mathematical self-review + exact computation | Raw intersection diagonal minus ordinary X form, signed middle pairing positive on selected primitive sector. Integral path saturations and read back; determinant recurrence and Kronecker formula. Two-chart 2-adic elimination does not require a fresh prime. |
| Graph intersection and involution | Mathematical self-review | Enlarge projective space so X proper. Basepointfree t_i ensures scheme intersection ideal equals I_X. Invariant conductor pairs equal (a,a). |
| Odd seam Hodge weight and algebraic chain | Mathematical self-review | Proper union Mayer–Vietoris, H_odd(P^N)=0; degree-zero cycle complexes dimension-indexed, exact degreewise split by integral support. No comparison to external higher regulator assumed. |
| Exact anti-edge source equivalence | Passed (Lean abstract maps + genuine chart) | Degree correction by actual L, anti-average does not change native boundary. No Hodge-to-Chow inverse used. |
| Universal source existence itself | Not proved | Neither the determinant equality nor original-source-complete defect invariance of explicit collision, nor arbitrary odd higher-edge lift, has been established. |

Independent exact finite arithmetic: Python check.py path m=1..32,
91 graded count examples, joint rank countertests, double graph degree
correction, determinant & prime valuations. Wolfram exact path check
m=2..16; Cartan determinants 1..12 yielded 2..13. A larger Wolfram
tensor request returned an internal error; independently checked with
Python, not silently counted as a Wolfram success.

Pinned compiler root verification: lake build GSTOwnerMatchingWaveBirthLib
completed successfully (8799 jobs). No sorryAx or added axioms reported
for new laws (only standard propext, Classical.choice, Quot.sound).
The scheme and higher Chow geometry remain mathematical proofs, not
kernel-checked geometry implementations.

The two new geometric programs remain live, different from the initial
product padding and abstract rank attempts:
1. Conic collision: attack genuine geometric defect equality or the
   actual read of an interior line chain; the locally repaired F seam
   is now solved, including unconditional codimension two.
2. Graph suspension: construct the actual admissible graph 1-chain
   with matching seam boundary by new independent geometric data.
3. Observable jet: use actual read-specific source subspaces and
   the joint rank test instead of a whole-chart width bound.

The stronger new results do not warrant changing the existing
target or marking any canonical family universal theorem proved.
