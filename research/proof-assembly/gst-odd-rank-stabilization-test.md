# GST odd-rank stabilization: exact carrier calculation

Base: 6e8d8742d6f2edf6045cb729dbb0957ffcf53dfa.
Independent attempt to make the older arbitrary quadratic carrier
unconditionally algebraic while preserving its prescribed source.
No original GST target is altered.

## 1. Small relative codimension does not suffice

For a smooth n-fold X in P^N with globally generated quadratic ideal,
select c-r general quadrics through X, c=N-n, with r>=n (when c>r).
Their common zero locus B is smooth along X: the first normal
derivatives are c-r sections of the rank-c conormal bundle, whose
failure to be independent has expected codimension r+1>n on X.
This follows by the universal surjective evaluation map and
dimension count on the determinantal incidence. Off X, successive
Bertini yields smoothness. Thus X can be made codimension r in a
smooth complete intersection B of many quadrics (for a fourfold,
take r=4). The exact earlier Cayley cylinder applies to the remaining
r equations on B. However, its fibers over the small P^(r-1) are
hypersurface sections of B, NOT individual quadrics in a projective
space. In dimension n=4,r=4 the smooth fibers have dimension 7 and
may carry a primitive H^7 variation. The old rank-stratum argument
does not kill this variation. This is not a proof of codimension-two
source birth for arbitrary X.

## 2. A new constant-odd-rank trick

Given any family of quadratic forms q_{F(t)}(x) on V parametrized
by P^s, where F_i are homogeneous forms of degree 2 in t, construct
a new quadric family in P(V direct sum V direct sum C^(s+1)):

    Q_t(x,y,z) = q_{F(t)}(x)+q_{F(t)}(y)+(sum_j t_j z_j)^2.

For every t in P^s, it is a nonzero quadratic form of rank
2 rank(q_{F(t)})+1, always odd, including points where q_{F(t)}=0.
All fibers are projective quadrics of the same geometric dimension
r=dim P(V direct sum V direct sum C^(s+1))-1. The total incidence
Y is projective and flat over P^s (a relative Cartier divisor with
the same fiber Hilbert polynomial). Any earlier original base
locus X embeds into Y times P^s via x -> (x,0,0), provided all q_i
vanish on X.

There is actually a complete calculation of the cohomology and
homology of Y. A possibly singular projective quadric of odd rank
has exactly one rational cohomology generator in degrees 0,2,...,2r,
zero in odd degrees; this is the dual of the earlier rank-stratum
cellular homology calculation. The ambient hyperplane class h gives
a nonzero power in each degree: its top power has integral nonzero
on a fundamental cycle, and lower powers cannot vanish while a
higher product is nonzero. This includes rank one (underlying
reduced hyperplane; nonreduced scheme does not affect cohomology).

Proper base change and the powers of the global h give an actual
quasi-isomorphism of rational sheaf complexes on P^s:

    direct sum_(j=0)^r Q[-2j] -> Rf_*Q_Y.

Indeed the adjunction image of the global class h^j gives the map
from the j-th summand, and on every stalk it is the isomorphism
onto that unique H^(2j) of the fiber. Hence all cohomology of Y
has basis h^j t^i with 0<=j<=r, 0<=i<=s. These classes are actual
products of algebraic divisor Chern classes, thus all cohomology
is Tate. We can also exhibit actual algebraic cycles spanning
ordinary rational homology: for each i,j take the top cycle of
f^(-1)(P^i) and intersect with r-j ambient hyperplanes, where P^i
is any general linear i-plane in P^s. This cycle has dimension i+j.
Against t^a h^b with a+b=i+j its period is zero if a>i, and is
2 if a=i, b=j (counting scheme multiplicities; degree of each
quadric is 2). For a fixed dimension, order cycles and basis
classes by i and a; the period matrix is triangular with nonzero
diagonal 2. Thus these actual cycles span homology in every degree;
no appeal to the Hodge conjecture on rank strata.

## 3. Why the construction cannot yet produce a universal source

The price of the perfect rank parity is exact destruction of the
primitive cylinder. For a prescribed primitive middle class alpha
on X^(2p), consider the actual closed map k:X x P^s -> Y above.
Its cylinder homology class is k_*(PD_X(alpha) x [P^s]).
Pair against every basis element h^j t^i of complementary degree.
The integral on X x P^s vanishes unless i=s and j=p, in which
case it is integral_X alpha h_X^p=0 by primitivity. Since these
elementary classes span all cohomology, the cylinder is identically
zero in rational homology. This applies equally to a nonzero
transcendental primitive class, so there can be no ordinary
cohomological inverse of this cylinder on the full primitive space.

This calculation separates two requirements that must be achieved
simultaneously: an odd-rank auxiliary carrier can have all homology
algebraic, but the previous source-return theorem cannot be used
unless the prescribed original class is actually retained. The
rank-doubling family is nonlinear and its base scheme is not the
original regular Cayley base locus, so the old exact splitting
does not apply. The result is an obstruction to this specific
stabilization, not a disproof of a GST source.
