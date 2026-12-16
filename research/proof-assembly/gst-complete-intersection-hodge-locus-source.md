# W04/H02: all-order actual source deformation of complete-intersection classes

Base: 1b8c9e49107da1f2b4a96251da4c87ddbefbbadf.
This is a direct continuation of the actual Fermat distribution
cycles, now on general smooth hypersurface parameter spaces. It
proves the precise local Hodge-locus lifting property for a
complete-intersection source; it does not assume general variational
Hodge algebraicity. Coefficients are complex for Jacobian rings and
rational for the marked cohomology cycle class.

## 1. Actual geometric parameter and the determinant colon identity

Let S=C[x_0,...,x_(2k+1)], k>=1, F a degree-d polynomial defining a
smooth hypersurface X in P^(2k+1). Assume an actual decomposition

    F = sum_(i=1)^(k+1) f_i g_i,
    deg f_i=a_i, deg g_i=d-a_i, 0<a_i<d,

where the homogeneous f_i form a regular sequence defining a
projective complete intersection Z of dimension k. Denote the
primitive part of its fundamental class by lambda. Set

    I=(f_1,g_1,...,f_(k+1),g_(k+1)),
    J=(partial F/partial x_j)_j,
    R=S/J, P=det Jac(f_1,g_1,...,f_(k+1),g_(k+1)).

There is no common projective zero of all the f_i and g_i:
at such a point the equation and every partial of F vanish,
contradicting smoothness. Their number is 2k+2=dim S, so they
form a homogeneous regular sequence (S is Cohen-Macaulay,
and their common affine zero set is the origin). The partial
sequence is regular for the same reason. In particular S/I and
S/J are finite-length graded complete intersections. By the chain
rule J<=I, and the matrix expressing partial F in terms of the
ordered generators of I is the Jacobian matrix of those generators
with the two columns in each pair swapped. Its determinant is P
up to an overall sign, which has no effect below.

**Exact colon identity.**

    (J:P) = I.                                            (1)

Proof without a rank assumption: the quotient map S/J->S/I
induces a map of their Koszul resolutions by that chain-rule
matrix in degree one, with degree-zero identity. In top exterior
degree it is the determinant. Applying Hom_S(-,S) and taking
Ext^(2k+2) therefore identifies the induced map (with the usual
internal degree shift) with multiplication by +/-P,

    S/I -> S/J.

It is injective. Indeed the short exact sequence with kernel
I/J shows Ext^(2k+1)(I/J,S)=0 is sufficient. Every finite-length
S-module supported at the origin has a filtration with factors
S/(x_0,...,x_(2k+1)); its Ext in degrees <2k+2 is zero by the
Koszul resolution of that residue field and induction on the
filtration. This applies to I/J. Thus the multiplication map is
injective; its kernel in S is exactly I, proving (1). The
opposite containment also follows directly from the adjugate
of the same chain-rule matrix. All maps and degree shifts come
from the actual equations, not an arbitrary chosen annihilator.

In particular P is nonzero in R because I is a proper homogeneous
ideal. Its degree is

    M=(k+1)d-(2k+2).

The same complete-intersection residue identity used in the
Fermat source proof identifies lambda with the residue of P,
up to a nonzero scalar. If Z is singular/nonreduced, the flat
regular-sequence deformation argument in that note gives its
fundamental cycle class with the correct multiplicities.

## 2. Infinitesimal Hodge locus equals geometric pair deformations

Work on a small simply connected analytic neighborhood of F in
the affine parameter space of smooth degree-d equations, so the
primitive class lambda is marked by parallel transport. Its local
Hodge locus is the common vanishing of its pairings with the
holomorphic Hodge filtration F^(k+1) of primitive degree 2k.
At a Hodge point, only the pole-order-k forms can contribute to
first derivatives of these equations: smaller pole orders stay
inside F^(k+1) to first order. Griffiths' residue variation formula
for a degree-d tangent polynomial G is obtained by differentiating
Q/F^k, giving -k GQ/F^(k+1). In the Jacobian ring this is ordinary
multiplication by G on R_(kd-(2k+2)). The Hodge-Riemann residue
pairing is the perfect socle multiplication pairing on R, with
socle degree (2k+2)(d-2). Therefore the tangent condition is

    P G Q=0 in the socle for all Q in R_(kd-(2k+2)),

which is equivalent to P G=0 in R_(M+d). If the complementary
degree is negative, that target degree is above the socle and both
conditions are vacuous. By (1) the exact tangent space of the
local marked Hodge locus in the degree-d equation space is

    T_F Hodge(lambda) = I_d.                              (2)

This is not a dimension count inferred from a formal period:
it computes the entire Jacobian-ring annihilator using the
actual F decomposition and the perfect graded pairing.

Independently, vary homogeneous pairs (f_i,g_i) in their affine
coefficient spaces, restricting to the open where F remains
smooth and (f_i) remains a regular sequence. The map

    Phi((f_i,g_i)) = sum_i f_i g_i

has at the given tuple the differential

    d Phi((delta f_i,delta g_i))
       = sum_i (delta f_i g_i + f_i delta g_i),

whose image is exactly I_d. Along this parameter space the
projective complete-intersection family of f_i is flat, has
constant Hilbert polynomial, and gives actual algebraic
fundamental cycles in the hypersurfaces Phi. On a connected
small neighborhood their primitive class is exactly the
transported lambda, since the cycle class of a flat proper
family is locally constant in the pulled-back local system.
Consequently the local geometric image lies in the Hodge locus.

## 3. The local source theorem is ALL-ORDER, not infinitesimal only

Let t=dim I_d. Choose a t-dimensional affine slice in the pair
parameter space through the original pair on which d Phi is
injective (choose a complement to its kernel). The analytic
constant-rank/inverse-function theorem, applied after projecting
to t independent target coordinates, shows that the image of a
small slice is an embedded analytic submanifold M of dimension t
through F. It is contained in the marked Hodge locus.

On the other hand, by (2) the holomorphic equations defining
that locus have differentials of corank t. Take independent
ones whose common zero germ N is a smooth t-dimensional
submanifold, by the implicit function theorem. Then M is
contained in the Hodge locus, which is contained in N, and M
and N have the same dimension and tangent space at F. A
same-dimensional submanifold inclusion is locally open; hence
after shrinking the germ of the Hodge locus is exactly M=N.
Even the analytic scheme germ is smooth/reduced, since all
remaining equations vanish identically on N and hence lie
in its local analytic ideal. In particular no unproved
higher-order obstruction vanishing is needed.

**Theorem.** Every nearby smooth hypersurface in the marked
Hodge locus of this actual complete-intersection class admits
an actual complete-intersection deformation of the same degree
profile whose primitive class is the marked lambda. It is
obtained from the slice of the Phi parameter. The codimension
of this Hodge-locus germ is exactly dim_C(S/I)_d, the coefficient
of t^d in the Hilbert series

    prod_i (1-t^(a_i))(1-t^(d-a_i))/(1-t)^(2k+2).           (3)

In particular (3) is an exact degree-dependent test of genuine
variation. The result applies to any F with the specified actual
complete-intersection source, not only a diagonal Fermat F.
It uses the standard complete-intersection residue identity,
Griffiths infinitesimal residue formula and perfect Jacobian
socle pairing; the determinant injection and all-order lifting
argument above are proved directly. No independent article
verification of those classical identities was retrieved in
this turn; we use their explicitly stated standard forms.

## 4. Proper Hilbert return and simultaneous known source frames

Suppose a smooth irreducible algebraic subfamily B of the marked
Hodge locus contains F and has globally marked rational class
lambda (or work on a cover with this property). By section 3
there are actual complete-intersection Hilbert points over a
neighborhood of F in B with the fixed degree profile and class
lambda. The relative Hilbert scheme with that polynomial is
projective over B. Its finitely many components, and the flat
cycle-class argument on their connected components, show that
some component bearing the prescribed class dominates B.
Its proper image is all B. Thus every point of such a B has an
actual algebraic source for the marked lambda, even if the
returned cycle at a special parameter need not itself be a
smooth complete intersection. This is genuine existence of a
source-bearing dominant component, as required by H02, without
asserting that an arbitrary Hodge locus has such a component.

The same local argument can be applied separately to finitely
many marked classes, each an actual complete-intersection class
at F. In their common local Hodge locus every class has its
own actual deformation, even if the intersection of their
loci is singular or the different source varieties cannot be
combined into one regular sequence. If those classes together
with the ambient power span all rational Hodge classes at F,
the same frame spans on very-general parameters of the common
locus: any additional flat rational Hodge section at a
very-general parameter has its Hodge condition identically on
the irreducible local branch by the usual countable Hodge-locus
argument, so it was already Hodge at F. Thus there is actual
full source coverage there, and the branch's strict compiler
gives its original all-weight GST law. This last assertion
requires full initial coverage by these classes; not every
cycle constructed via a product-return is itself a complete
intersection on F, and no such property is assumed.

## 5. Specialize to the direct distribution sources

For the p=2k+1, d=pc distribution cycle the degrees are

    (a_1,...,a_(k+1))=(c,2c,...,kc,p).

All a_i and d-a_i are positive. Equations (1)-(3) therefore
apply directly on the same Fermat hypersurface, in the FULL
hypersurface parameter space, not just the split-binary family.
The original complete-intersection source has nonzero primitive
coordinate by the residue coefficient formula in the preceding
commit. Its entire marked local Hodge locus carries actual
source cycles with exactly that Hilbert profile. For any
rational linear combination of individual marked sources on
their common Hodge locus, the same combination of the actual
returned cycles supplies the class on every covered parameter.
The locus genuinely varies in moduli for EVERY p>=3,c>=2,
not merely the tested cases. Indeed I_d contains the subspace
f_1 S_(d-c), of dimension binomial(d-c+p,p) since f_1 nonzero.
For c>=2 this is at least binomial(3p-2,p), which exceeds
(p+1)^2 for p>=3 (it is at least binomial(3p-2,3)).
The entire projective-coordinate orbit including scalars has
dimension at most (p+1)^2. Thus the smooth Hodge-locus germ
contains non-projectively-equivalent equations bearing the actual
class. This extends the distribution source into genuinely
varying non-Fermat hypersurfaces in all the stated degrees.

There are also many independent actual complete-intersection
source classes on common varying loci. The full Vandermonde
residue polynomial in the preceding note has nonzero coordinates
with first-coordinate characters 1+j c, for j=0,...,p-1.
Let g be the diagonal generator acting only on x_0. These give
p distinct eigenvalues, so the primitive classes of
Z,gZ,...,g^(p-1)Z are independent by a Vandermonde minor.
Each is an actual complete-intersection class with the same
degree profile, so its individual Hodge locus admits the
all-order lift. For any 1<=r<=p, the common Hodge locus of
the first r classes has local dimension at least

    binomial(d+p,p) - r * dim(S/I)_d.

This follows from the local dimension bound for intersections
of r smooth submanifolds of the stated codimension (no
transversality assumption). If this exceeds (p+1)^2, at least
one irreducible component varies nontrivially in projective
moduli and all r independent classes carry actual cycles along
it by the preceding all-order source theorem. Their independence
is preserved by parallel transport and their original primitive
Gram pairing is nondegenerate. For example the exact profile
checks give r=3 at (p,c)=(3,2) and (5,2), and r=2 at (7,2).
This constructs independent marked sources, not merely a
nonzero cycle and an abstract rank claim.

It does not show that every rational Hodge class on an arbitrary
hypersurface belongs to one of these complete-intersection
source loci. It also does not identify the (possibly larger)
Hodge locus of a sum with the intersection of the Hodge loci
of its summands. Those stronger assertions are not used in
this conditional source propagation theorem.

The companion exact checker computes codimension and a positive
projective moduli lower bound at p=3,5,7,11 and c=2,3,4.
The analytic proof and binomial inequality control the full
range, not just these tests.
