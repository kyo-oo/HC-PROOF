# Focused self-review: primitive-open grouped and cyclic source waves

Base remote 0d87ea56ae9c023f48a99e31c06a0900bc5340e5. Both remote CI
workflows at that exact commit were observed completed successfully.
The normalized target is unchanged GSTHodgeProofSpine.GSTHypothesis
on its independently justified canonical genuine family. Verdict for
the universal target: **incomplete**, since independent arbitrary-X
primitive-open source completeness or the small-character bound
has not been proved. The following is a self-review of new proofs,
not independent third-party validation.

| Obligation | Status | Decisive check |
|---|---|---|
| Ordered grouped conic resolution | Mathematical self-review | On the b_i chart s_(i+1)=b_i c the map is already defined; on the section chart remove the next factor. Over each base point omit local unit factors, so contiguous groups and F give the claimed chain. |
| Actual interior read T_i-T_(i+1) | Mathematical self-review | Push to prior blowup fixes first coordinate, multiplicity-one section intersection gives negative next coordinate; later centers disjoint. For moving F, strict restricted bundle remains a P^1 bundle since its center is Cartier. |
| Kernel of CH(R)->CH(Y) | Mathematical self-review | Lift each rational equivalence along a generically finite slice and norm its function; remaining formal cycle lies entirely on E. No assumption of source on F. |
| Horizontal/vertical kernel for E->S | Mathematical self-review | Pairwise support relations of the chain identify horizontal repeated copies and telescope F across singleton groups. All remaining kernel comes from vertical P^1 pulls. |
| Lowest Tate kernel | Mathematical self-review | Proper Mayer--Vietoris and modification exactness with weights; next H_(2k-1) has weight >=-2k+1. Strictness/pure semisimplicity lift the Tate part. Works when F has unknown native classes. |
| Primitive quotient vs cohomological projection | Mathematical self-review | For 2p<=n weak Lefschetz in degree 2p-2 and projection formula; above middle hard Lefschetz makes L onto. Quotient by native+L, not algebraicity of a primitive projector. |
| General signed path and partition coarsening | Passed (Lean) | Exact label equivalence, root-charge split and quotient equivalence without finite dimension; source rank from genuine coordinate quotient. |
| Graded lower source and bounded-jump landing | Passed (Lean) | Recursive raising through actual cl/raising square. Uses same Fiber H p and codimensionCycles. Geometric bound is a named input, not established by Lean. |
| Finite cyclic quotient | Mathematical self-review | Coordinate kth power map of A-bundles finite flat, ratio of twists exact, base change quotient. For sigma^k zero scheme nonreduced but its reduced F restricted bundle/section multiplicity is unchanged. |
| Invariant source defect and character spectrum | Mathematical self-review + Lean arithmetic | Finite quotient rational homology transfer, native proper/flat norm, exact average of class map; invariant ranks only for divisors of the one actual m. Divisor-sum uniqueness and signed average checked. |
| Recursive affine graph | Mathematical self-review + Lean algebra | Each actual integral cycle in a graph component; N>q+j makes both neighboring ambient Chow and BM groups vanish. Chain returns and Hodge class receipt use actual boundary isomorphisms, not a general higher regulator. |
| Affine dimension padding argument | Rejected as proof of universality | Local fiber-product exact sequence gives depth n+s at deepest seam, not arbitrary ambient N_s. Stable-range inequality remains off by at least p. |
| Universal source theorem | Not proved | New exact defect equals primitive-open residual, or one nontrivial character multiplicity. An independent source/bound is required. |

Boundary-case checks: m=1 is the smooth one-layer conic and no
contracted interior; all m equal gives just total charge; all
distinct gives m-1 open edges; a singleton group between repeated
groups contributes only F identifications, not an extra horizontal
copy. At p=0 the original fundamental class has zero defect; above
n/2 the ample raising map is onto Hodge classes. X of dimension 0
is already solved by points, and disconnected smooth X is handled
componentwise at source level. For general unknown lower-weight
classes the quotient is taken by native plus L image, avoiding
an unproved algebraic primitive projection. Nonreduced sigma^k in
the tower introduces no spurious k factor in the interior read:
the reduced restricted P^1 bundle intersects b_i=0 with multiplicity
one in its own local coordinates.

Independent arithmetic:
- check.py: 1,905 exact-Q partition masks incl. n=0/d=0, 72
  heterogeneous rational subspace/coordinate-return checks, and
  3,168 cyclic invariant-count checks through m=48; actual signed
  convolution verifies orthogonality, idempotence and total projector.
- Wolfram check.wl corrected partition calculation: {868,868,True}.
  Initial trial failed because KroneckerProduct returned 2D columns
  rather than flattened vectors, and MatrixRank[{}] was not handled.
  Corrected evaluator returned all true with a global-symbol warning;
  independent Python exact-Q checks passed. Cyclic Mobius computation:
  {280,280,True} through m=64.
- These are arithmetic tests only. No finite computation is taken
  as geometric source existence.

All new laws are authored as theorems, not axioms. Geometry is
a mathematical derivation using the previous blowup, Chow, weight
and graph mechanisms, with standard projection, weak/hard
Lefschetz and purity/comparison inputs as in the branch. Scheme and
MHS implementations are not kernel-checked in the new Lean modules.

Pinned compiler replay before publication: lake build
GSTOwnerMatchingWaveBirthLib completed successfully (8803 jobs).
The no-sorryAx log check passed, and the new declarations report
only the standard Lean axioms propext, Classical.choice, Quot.sound
(or a subset). New arithmetic check.py also passed after fixing
the column-elimination implementation.
