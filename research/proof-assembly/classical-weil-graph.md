# Actual strict GST graph closure on the discriminant-one Weil benchmark

The owner now permits classical mathematics alongside GST.

Let A be a Weil-type abelian fourfold over C for K=Q(i), discriminant 1,
rational Neron–Severi rank 1, and three-dimensional middle rational
Hodge fiber (polarization square plus two-dimensional Weil sector).

The repository records the theorem of Salvatore Floccari and Lie Fu,
*The Hodge conjecture for Weil fourfolds with discriminant 1 via singular
OG6-varieties*, arXiv:2504.13607v2. See
../records/2026-11-09-gst-entire-wave-cm-curvature-ncohomology-hypothesis-attack.md
section F and ../records/2026-11-10-gst-wave-cm-cosmology-geometric-curvature-residual-synthesis.md.
These records describe the geometric K3/OG6 bridge and its discriminant-one
scope. We invoke that classical theorem, not claim a new independent proof
of it or extend it to unknown discriminants.

Write a=theta^2, an algebraic polarization-square class. Choose a
nonzero rational Weil class e. The cited theorem gives a rational
algebraic cycle E with cl(E)=e. Let B be the product polarization cycle
and Z=B+E the actual native seed.

Take f=[2+i] using the K action. If the action is only in End(A)_Q,
use q(2+i) with q a positive integer clearing denominators. The q=1
form matches the branch's exact numerical block; general q merely
rescales degree-four pullback and forward matrices by q^4.

On H^1 the eigenvalues are 2+i and 2-i. On the polarization-square
line, f^*a=25a, since Rosati restricts to conjugation. On the two
Weil lines, pullback eigenvalues are (2+i)^4=-7+24i and its conjugate.
Their irreducible rational polynomial is t^2+14t+625. Thus e,f^*e
form a rational basis of the exceptional plane, and in (a,e,f^*e),

    M = [[25,0,0],[0,0,-625],[0,1,-14]].

The quadratic evaluated at 25 is 1600. Its blocks are coprime and
the pullback orbit of (1,1,0) has determinant 1600. Equivalently,
(M^2+14M+625I) cl(Z)=1600a; subtract a to obtain e, then apply M
to obtain the third direction.

The graph of f is an actual closed immersion with left projection
the identity. Its native operator is proper pushforward, with no
left-fiber ramification ambiguity. The isogeny has degree 625, so
f_* f^*=625 id and f_* is S=625 M^(-1) on the Hodge fiber.
The same seed is cyclic under S, since M=625 S^(-1) is a polynomial
in S by Cayley–Hamilton. For q>1 the pushforward is q^4 S, with
unchanged cyclic span. This is exactly the original forward-graph
GST proof, not a corrected aggregate.

All weights: connectivity/dimension give one generator in weights
0 and 4 (fundamental and point), and zero in p>4. Rank-one NS and
Lefschetz (1,1) give theta in p=1, hard Lefschetz gives theta^3 in
p=3. Each rank-one fiber has the zero word and its native nonzero
seed; the zeroth orbit already spans. Zero fibers use zero seed.
Thus the original NativeGSTSingleFoldOrbitLaw holds mathematically
for this scoped fourfold, with the original Hodge landing.

The Lean assembly adds weight_of_spanning_native_seed,
forwardGraph_weight_of_algebraic_weil_pair, and
gst_of_weil_middle_and_extremal_seeds to GSTHodgeWeilForwardOrbit.lean.
The classical source and canonical comparison remain theorem inputs in
that formalization. CI is not a formalization of the classical paper.

This closes a previously missing exceptional-source benchmark by
using genuinely algebraic cycles furnished by an existing classical
theorem. It does not prove the universal GST hypothesis.
