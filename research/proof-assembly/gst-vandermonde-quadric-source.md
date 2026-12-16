# One plane and one fold in arbitrary codimension on a varying family of quadrics

Let n=2p, p>=1, r>=1, L=n+r+1. Choose L distinct complex numbers a_i
and define the complete intersection in P^(L-1) by

    X: sum_i a_i^j x_i^2=0,   j=0,...,r-1.                      (1)

All cohomology is rational. For ALL configurations the nontrivial
character spaces of the middle cohomology have the exact description
below. For VERY GENERAL configurations a single original-X plane and
an explicit sum of graphs generate the whole middle Hodge space. This
gives examples of arbitrarily large dimension and codimension without
requiring the parameter-stratum dimension bound of the incidence method.
It is a specially specified family when the number of equations is large.

## 1. Finite curve-product map on the original X

Write F(t)=product_i(t-a_i). The kernel of the r-by-L Vandermonde matrix
consists exactly of y_i=q(a_i)/F'(a_i) for polynomials of degree <=n:
the interpolation coefficient identity annihilates the r equations, and
the dimensions and injectivity agree. Coordinate squaring therefore maps
X finitely onto P^n of binary n-ics q, of generic degree 2^(L-1). Its
group G is the group of coordinate signs modulo global sign. These
quadrics form a smooth complete intersection: every support has at least
r+1 entries by Vandermonde independence, and the Jacobian on such a
support has full rank. Finite morphism and dimension give the expected
codimension; irreducibility also follows from independence of the square
roots of the distinct evaluation hyperplane ratios, using their divisors.

Let C be the smooth projective curve with function field obtained from C(t)
by adjoining u_i^2=(t-a_i)/(t-a_L), i<L. These square classes are independent
by valuations at the a_i, so this is a connected G-cover of P^1. Choose
w_i^2=1/F'(a_i). Over the dense open of ordered finite roots t_1,...,t_n
of q the formula

    x_i/x_L=(w_i/w_L) product_l u_i(t_l)                          (2)

maps C^n to X. It extends to a FINITE surjective morphism f because C^n
and X are finite over Sym^n P^1, X is normal, and the displayed inclusion
of function fields embeds its integral coordinate ring over each affine
base open in the integral closure for C^n. Equivalently X is the quotient
of C^n by K=ker(G^n->G) semidirect S_n, the homomorphism multiplying
the n signs. Indeed C^n -> Sym^n P^1 has degree |G|^n n!, while the
invariant expression (2) generates the degree-|G| intermediate field.
No lifting of cycles through a singular quotient or rational map is needed;
X and C^n are smooth and f is proper of the stated generic degree |K|.

Finite-group rational transfer identifies H^*(X) with H^*(C^n)^K.
One proof uses the finite direct image of the constant rational sheaf:
the invariants on each finite transitive fiber are the constant sheaf and
averaging is exact. On the smooth spaces proper push-pull also gives
f_* f^*=|K| id and f^* f_* is the sum of the K actions; for the latter
one may use the graph components of the fiber product, each with generic
multiplicity one (f is finite flat since smooth source and target of equal
dimension). Thus K-invariant algebraic classes descend by actual pushforward.

## 2. Exact sectors, including special fibers

The characters of G are even subsets I of {1,...,L}; a coordinate flip
acts by -1 just when its index lies in I. Write chi=chi_I. Künneth and
the product-kernel invariance require all n factors to carry the SAME
character, since multiplying two factors by g and g^(-1) is in that
kernel. The trivial-character sector after permutation invariance is
the cohomology of P^n. For a nontrivial chi, H^0(C) and H^2(C) have
no such character. The only contribution is in degree n, with each
factor H^1(C)_chi. The quotient by ker chi is the hyperelliptic double
cover C_I of P^1 branched precisely at the points of I, as follows
from the above square classes including their valuations at a_L.
Transfer shows H^1(C)_chi=H^1(C_I), since P^1 has zero H^1. Permuting
n odd-degree factors gives the Koszul sign. We obtain on EVERY smooth
fiber an isomorphism of rational Hodge structures

    H^n(X)_chi  =  exterior^n H^1(C_I),    dim=binom(|I|-2,n).      (3)

A binomial is zero when its upper index is smaller than n. All these
nontrivial sectors are primitive: cup by h preserves characters and the
target degree n+2 has trivial character. For Hodge classes, (3) by itself
imposes no genericity or unconditional assumption about exceptional Hodge
tensors on particular Jacobians.

## 3. Which eigenspaces contain more than one rational Hodge direction?

For very general ordered branch configurations the rational Hodge vectors
in (3) are exactly the symplectic invariants. We recall the argument.
For a subset with at least four points the monodromy on H^1 of its
hyperelliptic double cover is Zariski dense in the symplectic group.
Lift intervals between consecutive real branch points to vanishing circles
on the double cover. Their intersection graph is a chain: nonadjacent
intervals are disjoint and adjacent lifts cross once at the ramification
point after a small perturbation. The first 2g such circles, g=(|I|-2)/2,
are a basis over Q: the alternating chain matrix of even size has determinant
one by the two-step recurrence, and the topological genus is g.
A collision of adjacent branch points gives a Picard–Lefschetz transvection
in that vanishing vector. Full twists (squares) suffice for labeled points.
The other marked points can be kept away from the collision paths (or use
the forgetful fibration on ordered configurations, with connected fibers).
The Zariski closure contains the full one-parameter transvection subgroups
since it contains their infinitely many integer powers. Their infinitesimal
generators are proportional to e_i^2 under sp(V)=Sym^2(V).
Brackets produce e_i e_(i+1), and then e_i e_(j+1) successively by
bracketing e_i e_j with e_(j+1)^2 along the chain. These span Sym^2(V).
This proves the connected monodromy claim.

At a very general point any rational Hodge vector under consideration
stays Hodge on the entire universal cover: exclude the countably many
proper Hodge loci of rational flat vectors (classical algebraicity of the
Hodge loci gives the Zariski very-general formulation). Its monodromy orbit
spans a rational Hodge subspace of pure type (p,p). The polarized variation
on the exterior power restricts there to a definite rational form up to
sign. Monodromy preserves the lattice in this finite-dimensional rational
span and its definite form, so has finite image on the span. The connected
algebraic monodromy fixes it. Conversely the symplectic invariants in
exterior^(2p) of a 2g-dimensional symplectic space are exactly the line
of the p-th exterior power of the symplectic bivector for p<=g, and zero
otherwise. For instance a symplectic diagonal torus forces basis pairs
to occur together, permutations of symplectic pairs identify all their
coefficients, and the indicated nonzero exterior power realizes that
line. The symplectic bivector has Hodge type (1,1). These arguments apply
simultaneously to the finite list of I. The very-general middle Hodge rank is

    1 + sum_{even m>=n+2, m<=L} binom(L,m).                        (4)

When the symplectic invariants already account for all rational Hodge
classes in every relevant (3) at a specific fiber, the conclusion below
also holds for that individual fiber. No step extends a special Hodge
class to a very general point without the stated hypothesis.

## 4. Actual same-X seed and fold, with no chosen inverse cycle map

Take the product of p pairwise diagonals in C^(2p). Its fundamental
cycle Delta maps under f onto the linear plane

    P: x_i=w_i b(a_i),       deg b<=p.

Indeed on the paired tuples the roots of q occur in equal pairs and
u_i^2 is the rational function in (2). All polynomials b of degree p
with generic simple roots occur up to scalar, so the image is the entire
plane. The map on Delta is generically finite; therefore f_*[Delta] is a
positive integer multiple of [P]. This also verifies (1) directly since
deg(t^(r-1)b(t)^2)<=L-2. For each nontrivial chi the component of one
diagonal in H^1(C)_chi tensor H^1(C)_chi is the inverse symplectic
pairing, nonzero when g>0, because the diagonal acts as the identity and
distinct self-dual characters are orthogonal. Multiplying the diagonals,
averaging over K, and alternating the odd factors yields a NONZERO
multiple of the p-th exterior power of that bivector if g>=p.
The product-kernel subgroup acts trivially on this particular character
tensor, and permuting contributes exactly the normalized alternating
projection. Thus [P] has nonzero coordinates in all the lines of (4).
Its ambient component is also nonzero since int_P h^p=1.

For i<L let s_i flip the i-th coordinate. These involutions are independent
generators of G. Use the single finite graph word

    Gamma=sum_(i=1)^(L-1) 2^(i-1) Graph(s_i).

Its eigenvalue on character chi is sum_i 2^(i-1)chi(s_i); distinct
characters give distinct eigenvalues by binary uniqueness. On a very
general X we now have a native algebraic seed with a nonzero coordinate
in each of the one-dimensional Hodge sectors. Vandermonde, or the branch's
spectral isolator, shows the first (4) iterates form a basis. On other
weights use the ambient hyperplane power, with zero above the dimension.
Cycle-class compatibility follows directly from proper pushforward by the
same graphs. No periods were assumed algebraic to choose this seed.

For p>=2 one of the sign translates of P has nonzero period on any
prescribed nonzero primitive Hodge class on these fibers. There is a
direct nodal-cut construction with stable-base image equal to that plane
for every m>=4p max(1,r-1). In section 6 of
`gst-two-quadric-fold-and-nodal-detectors.md`, replace the normal sequence
by N(-1) = ker(O^(p+r)->O(1)^r). The signed r-by-r minors of each r+1
columns generate N(r-1), since the map is everywhere surjective.
For a general cut through the plane the node number is
[t^p](1+(m-1)t)^(p+r)/(1+(m-2)t)^r =
sum_(j=0)^p binom(r+j-1,j)(m-1)^(p-j). The same residue substitution
proves this coefficient formula. Nef testing on the point blowup of the
plane now uses (m+r-1)h-sum E. The inequality
2s(m)/m^p >= 3/2 > 4/3 >= (1+(r-1)/m)^(p-1) follows as in that proof
and forces the plane into every multiple's base. Sections of the square
of its linear ideal exclude all off-plane points. Hence the original
stable-base quantifier holds for this very-general family with arbitrarily
many defining equations. For r=2 the separate every-fiber two-node result
is stronger and needs no monodromy argument.

Review is a mathematical self-check. The classical ingredients include
finite transfer, the hyperelliptic vanishing-circle calculation, the
Picard–Lefschetz formula, and algebraicity of Hodge loci. None is being
reported as newly formalized in Lean. This family has a finite curve-product
cover and independent sign symmetries; these inputs are not available on
an arbitrary smooth projective variety from the hypotheses alone.
