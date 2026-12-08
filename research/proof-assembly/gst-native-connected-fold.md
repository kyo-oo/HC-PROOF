# Connected N-hole GST: rooted native navigation without path geometry

This extends the owner's `GSTAllNConnectedCurvatureBirth.coefficientNeighbor`
and `GSTGraphV2WaveNShapeCompiler.channelShift` arithmetic, and the
one-curvature carry in `gst-native-curvature-path.md`. The new result is
an all-finite-N single-fold theorem for arbitrary rooted connected graphs,
not merely the path graph and not a new external Hodge theorem.

## 1. Exact connected-graph theorem

Let G be a connected graph on n>=1 vertices (the owner's Wave-II holes).
Write rho for one root, d_i for the graph distance from rho to i, and
order vertices by nondecreasing d_i, with rho first. Write D=diag(lambda_i)
with distinct positive rational lambda_i. In the original GST NShape the
values are exactly lambda_i=2+10*channel(s,i); one may select addresses
in increasing order of distance. Let A be the symmetric weighted adjacency:
A_ij=w_ij for an edge, zero otherwise, with positive rational weights.
Assume lambda_i>lambda_j whenever d_i>d_j. The conclusion also holds
for a tree with arbitrary nonzero rational weights and arbitrary distinct
positive lambda_i, without this distance ordering on lambda.

**Theorem (GST connected root navigation).** Some rational t>0, in fact
one of the integers 1,...,1+n(n-1)/2-sum_i d_i, makes

    F(t) = D + t A

cyclic from e_rho on the entire n-hole information space. This uses only
linear sums of two operators; there is no multiplication of geometric
correspondence letters. For n=1 there is nothing to prove and t=1 works.

### Proof of the leading coefficient

Consider K(t) whose kth column (k=0,...,n-1) is F(t)^k e_rho.
Every contributing walk in its (i,k) entry has diagonal stays (D)
and edge traversals (tA). At least d_i edge traversals are necessary
to reach i. Thus row i is divisible by t^d_i. With exactly d_i
traversals, the edges form a shortest path P=(rho=i_0,...,i_d=i);
all intermediate vertices have strictly smaller distance. In the
coefficient of t^d_i the diagonal stays may be allocated at the d+1
vertices of P in all possible ways. The coefficient for this path is

    w(P) * [z^(k-d)] product_(j=0)^d (1-lambda_(i_j) z)^(-1),
    w(P) = product_(j=1)^d w_(i_(j-1),i_j).

The coefficient is zero for k<d. The elementary rational identity

    z^d / product_(j=0)^d (1-lambda_(i_j) z)
      = sum_(j=0)^d
          1 / ( product_(l!=j)(lambda_(i_j)-lambda_(i_l)) )
          * 1/(1-lambda_(i_j)z)

follows by multiplying both sides by the denominator and evaluating
at its d+1 distinct roots z=1/lambda_(i_j); the remaining numerator
polynomials have degree at most d. Consequently the leading row,
after division by t^d_i and setting t=0, is a linear combination of
Vandermonde rows (1,lambda_j,...,lambda_j^(n-1)) for j along the
shortest paths. These rows are all earlier than i, except i itself.
Its own diagonal coefficient is

    c_i = sum_(P shortest rho->i) w(P) /
          product_(j in P, j!=i) (lambda_i-lambda_j).

For the root the empty path gives c_rho=1. Every summand is strictly
positive under the distance-monotone labels and positive adjacency.
For a tree there is exactly one path, so c_i is nonzero regardless
of weight signs or label order. Therefore the leading-row matrix
is B times the Vandermonde matrix V, with B lower triangular and
diagonal c_i. Its determinant is exactly

    (product_i c_i) * product_(i<j)(lambda_j-lambda_i) != 0.

Let s=sum_i d_i and q=n(n-1)/2. The determinant of K(t) is divisible
by t^s and its coefficient at t^s is the nonzero expression above.
Also its degree is at most q, by the degree bound k on column k.
Thus P(t)=det K(t)/t^s is a nonzero polynomial of degree <=q-s.
A nonzero rational polynomial of degree m has at most m distinct
roots (successive division by the linear factors of distinct roots).
Hence P is nonzero at one of 1,...,q-s+1. This proves the theorem
by a finite exact arithmetic search. For a path rooted at its endpoint,
s=q, the bound is exactly one candidate, and the previous path
recurrence is recovered. For a branching graph the bound remains finite
and explicit in the original N-hole distances.

## 2. Original-X strict fold and source construction

Fix actual canonical Hodge data on the original smooth projective X.
Let e_i be ordered rational Hodge coordinates (NOT presumed as cycle
classes). Suppose there is one actual native cycle Z_rho with class e_rho.
Suppose D and A are the Hodge actions of two actual strict realized
correspondence words W_D and W_A on this same X. In particular their
native operators satisfy the exact owner cycle-class square. No product
of strict geometric correspondences is invoked: form the literal list

    W_F = W_D ++ scaleRealizedWord(t,W_A).

The existing `GSTHodgeOrbitFrontier.realizedWordPair_append_cohomology`
and `scaleRealizedWord_cohomology` (namespace GSTHodgeProofSpine) give
its Hodge action F(t) exactly. This is the exact original strict word
type, not an abstract operator substituted for it.

For the integer t selected above define N as W_F's native operator and
Z_k=N^k Z_rho. The original `nativeOrbit_cycleClass` theorem gives
cl(Z_k)=F(t)^k e_rho. If alpha has coordinate column a, solve the
finite rational equation c=K(t)^(-1) a. Then the native cycle

    Z_alpha = sum_(k=0)^(n-1) c_k Z_k

has canonical class alpha, by linearity. Thus all target cycles are
explicitly constructed from only the root native cycle and two actual
strict words, with arbitrary connected branching. The final exact
weight clause is `IsKrylovCyclic`, not a modified hypothesis. The existing
`weight_of_realized_span_cyclic_fold` supplies the final compiler if the
operators are independently realized in the strict word span.

## 3. Scope of the new law and actual source test

The graph edges here are the OWNER's information-hole couplings. Their
nonvanishing becomes a real geometric claim only when A is independently
constructed and proved to act on the canonical Hodge classes. A formal
matrix identifying the graph with a chosen abstract Hodge basis cannot
supply that claim. In particular, if the root lies in the known native
image and D,A preserve it, the cyclicity theorem forces that image to be
the whole fiber; this means the missing source geometry is load-bearing.
One must either prove that a connected actual coupler exists on arbitrary
X or independently construct edge words with the native pivot fusion
conditions. This new calculation removes the path-order restriction and
the strict composition obstruction, but does not assert that every
connected graph has the necessary original-X geometric realization.

The independent `gst-native-connected-fold-check.py` checks leading-row
coefficients and finite search using exact rational arithmetic on trees
and connected graphs. The proof above is mathematical, not a Lean theorem
for the graph determinant. The strict-word compiler and the separate
path/pivot fusion statements are covered by their own Lean CI receipts.

## 4. Exact necessity of the graph-label guard

Connectivity alone for arbitrary distinct spectral addresses is not
sufficient. On the four-hole diamond with edges 0--1, 0--2, 1--3,
2--3 all of weight 1, set lambda=(32,2,22,12), all valid original
GST shifts of distinct addresses. With root 0, for every nonzero t,

    x(t)=(0,t,-t,10)

is an eigenvector of D+tA of eigenvalue 12. Indeed the root and
last-vertex edge terms cancel, and the middle coordinates give
2t+10t=12t and -22t+10t=-12t. This vector is nonzero and has
zero root coordinate. Since D+tA is symmetric, it is orthogonal
to every F(t)^k e_0. Thus the rooted orbit cannot span for any t,
including at t=0. This exact GST example explains why the stronger
positive distance-order condition (or one signed spanning tree)
is part of the new native graph theorem. It is not a counterexample
to the original universal Hodge/GST target.
