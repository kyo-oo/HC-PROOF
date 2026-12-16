# Returning Hodge classes to an arbitrary quadratic base locus

Base commit `eaa9c0c4202d450f4b32a97a8a9e804308b83ba9`.
All groups have rational coefficients, varieties are complex, and cycle
classes in this note are homological. A Hodge class of Borel–Moore homology
in degree 2a means a morphism Q(a) -> H^{BM}_{2a} of mixed Hodge structures.
Use the weight convention that Q(a) has weight -2a. Write Def_a for these
classes modulo the image of CH_a. For smooth projective varieties this is
the usual rational Hodge defect in complementary codimension.

## 1. An exact cylinder for any system of equations

Let B be smooth projective, let f_1,...,f_r be sections of a line bundle L,
r>=2, with base locus X. Reductions suffice for the homology and Chow
groups here. In B x P^(r-1) put
Y = { sum y_i f_i(x)=0 }. Assume the defining section is nonzero on every
component of the ambient space, so the inclusion e of Y is Cartier.
No codimension, independence of differentials, or smoothness assumption on X
or Y is needed. Write t for the parameter hyperplane; write b for projection
of the product to B and q:X x P^(r-1)->X. Write k for the latter product's
closed inclusion in Y. For every homological degree d the map

    (direct sum_{j=0}^{r-2} H^{BM}_{d-2j}(B)(j))
        + H^{BM}_{d-2r+2}(X)(r-1)  ->  H^{BM}_d(Y)                 (1)

is an isomorphism of mixed Hodge structures. The j-th map is
t^(r-2-j) cap e^! b^*, and the last map is k_* q^*. Here smooth
pullback in homology adds twice the relative dimension and the Cartier
Gysin map subtracts two. The same maps from the corresponding Chow groups
are jointly surjective. Consequently (1) induces the same direct-sum
decomposition on Def in even degree. In particular an algebraic cycle class
equal to the cylinder of a prescribed class on X implies that the prescribed
class has an algebraic representative on X.

Proof. On U=B minus X, evaluation O^r -> L is onto. The incidence is the
projective bundle of the kernel. The first r-1 maps are exactly the
projective-bundle isomorphism there, since the Cartier pullback of the
ambient relative fundamental class is the hyperplane bundle's fundamental
class. Compare the Borel–Moore localization long exact sequences for the
base contributions and the incidence; include the X summand on the closed
and total terms with the identity between them and zero on the open.
The comparison commutes with restrictions, proper pushes and boundary
maps by smooth pullback and the bivariant Cartier Gysin map. On the closed
locus the refined pullback of the Cartier equation, which vanishes
identically, is cap product with c_1(L)+t. Hence the closed comparison is

    u_j -> t^(r-2-j)(c_1(L)+t) q^*u_j,     v -> q^*v.

In the projective-bundle basis t^(r-1-j)q^*u_j, j=0,...,r-1, this is
triangular with identity diagonal. These statements hold in the adjacent
degrees too. Exactness gives (1). The same closed triangular comparison
is invertible on Chow groups. On the open, lift the projective-bundle
coefficients from CH(U) to CH(B) by Chow localization. After subtracting
their images, the residual cycle comes from the closed part by that same
localization. This proves Chow surjectivity. Compatibility with cycle classes
and uniqueness of (1) let one read off algebraicity on every summand.
This proof never pulls an algebraic cycle back along a singular inclusion
without a specified refined Gysin map.

Every smooth projective X has such a presentation by quadrics in a projective
space. Start with any embedding in P^s and choose d so that I_X(2d) is globally
generated. In the d-th Veronese embedding, its ambient Veronese is cut out
by quadratic binomial relations (standard Veronese ideal). Sections of
O(2d) on P^s are restrictions of quadrics there, by degree-d monomial
factorization. Add lifts of a spanning set of H^0(I_X(2d)) to those relations.
This cuts out the embedded X scheme-theoretically. Extra equations or zero
linear dependencies pose no problem for (1). For B=P^N every summand from
B is algebraic, so for every a there is an exact identification

    Def_a(X) = Def_(a+r-1)(Y).                                  (2)

This applies on the original X even if the auxiliary Y is singular.
It preserves an obstruction; it does not say the right-hand side vanishes.

## 2. Finding the possible sources in the parameter space

Project the same Y in the other direction to P^(r-1). Its fibers are
projective quadrics in P^N. Stratify the parameter space by rank, then
subdivide into finitely many smooth, connected locally closed pieces S
on which we can choose bases and diagonalize the nondegenerate quotient
with invertible diagonal entries. Such pieces exist by diagonalization over
each generic point and noetherian induction. Trivialize the radical, line
bundle, and splitting from the radical on the same pieces. On each S,
adjoining square roots of the units gives a finite etale sign cover.
Take a connected component T, a Galois cover with deck subgroup G of a
sign group. Over T the family is a product with a fixed split quadric Q.
Deck transformations act by the deck action on T and constant coordinate
signs on Q.

The split quadric of rank rho>0 has a cellular homology basis, all of whose
classes come from cycles. Write c=N+1-rho. Its vertex is P^(c-1) when c>0;
the complement is a vector bundle of rank c over the smooth quotient
quadric of dimension rho-2 when rho>=2. In rank one the reduced fiber is
the vertex hyperplane. Thus there is a single invariant line in each even
homology degree 2j, 0<=j<=N-1, with ONE extra line for even rho>=2 at
j=c+(rho-2)/2. The extra line is the difference of cones on the two middle
rulings; the character is the determinant on the nondegenerate even-rank
quotient (coordinate signs preserve or interchange rulings). The two rulings
represent independent middle classes on the smooth quadric; the affine-bundle
and vertex sequence lifts them to the two cone classes. The remaining lines
are supplied by linear sections or vertex subspaces. Degree-two examples
include rank two (two hyperplanes meeting at the vertex). For the zero form
the fiber is P^N and has only the invariant lines for 0<=j<=N. A disconnected
orientation double cover means that the extra character is trivial and
there are two invariant lines in the indicated degree.

In BM degree 2k, Künneth on T x Q and finite etale trace identify the homology
of the stratum upstairs over S with the direct sum of H^{BM}_{2(k-j)}(S)(j)
from the invariant lines, and the corresponding anti-invariant part from
the orientation double cover of S at the extra j. This uses no higher
cohomology of a local system beyond what is encoded in these covers:
pullback identifies the group downstairs with the G-invariants upstairs.
A coefficient in the extra character descends under the kernel of that
character. In the trivial-character case use a copy of S. Algebraic
representatives of the coefficients pull back to T, multiply by actual
quadric cycles, and push down divided by the covering degree. This proves
a sufficient source test on each stratum.

For smooth S, the lowest weight -2a in H^{BM}_{2a}(S) comes from a smooth
projective compactification. Indeed the next boundary group H^{BM}_{2a-1}
has weights >=-2a+1, and localization is strict for weights. The same weight
bound for BM of any complex variety follows by dualizing compactly supported
cohomology. Pure rational Hodge classes in the image lift to Hodge classes
on a smooth projective compactification by polarizability and semisimplicity.
Boundary induction uses the same argument: close a representative cycle
on the open stratum, subtract its class, and lift the residual Hodge class
from the closed locus. Strictness for the lowest weight and semisimplicity
there give a rational Hodge lift. Choose a filtration by closed unions
refining the stratification.

It follows that (2) vanishes if the following finite collection of ordinary
Hodge problems has algebraic solutions: for each S and each relevant j,
homology degree 2(k-j) on a smooth compactification of S, and for the extra
line the corresponding question on the orientation cover. One can equivalently
test only the needed lowest-weight classes on the opens. Indices outside
0<=k-j<=dim S contribute zero. A smooth projective base of dimension at most
three has algebraic rational Hodge classes in every degree: Lefschetz (1,1)
handles divisors, hard Lefschetz on a threefold sends divisor classes to the
degree-four Hodge classes by cup product with an ample class, and degree zero
and top degree are algebraic. This proves the stratum test unconditionally
for parameter spaces of dimension <=3, with arbitrary degenerations.

## 3. Consequences on the original variety and the first fourfold coefficient

In particular every smooth complete intersection of at most four quadrics
has algebraic rational Hodge classes in all degrees, on every smooth fiber.
One quadric is cellular. For two through four use (2) and section 2.
These are classical geometric deductions; no novelty is asserted for the
algebraicity of complete intersections. The return proof supplies a
same-variety cycle and works for a base locus defined by at most four
quadrics beyond the complete-intersection case as well.

On a smooth complete intersection there is a simpler explicit return. Now
Y is smooth: off X some derivative in a parameter direction is nonzero;
over X the independent differentials of the equations have no nontrivial
linear combination zero. The regular inclusion k has codimension r-1.
The normal exact sequence on X x P^(r-1) is

    0 -> N_k -> q^*O_X(2)^r -> q^*O_X(2) tensor O(1) -> 0.

In c_(r-1)(N_k) the coefficient of t^(r-1) is (-1)^(r-1).
Self-intersection followed by fiber integration gives

    (-1)^(r-1) q_* k^* k_* q^* = id                             (3)

on cohomology and Chow. This is an algebraic operation applied to an
upstairs cycle, with no inverse-Lefschetz correspondence assumed.

For a smooth complete intersection of FIVE quadrics of dimension 2p,
B=P^(2p+5) and parameter space P^4. A generic member is smooth by Bertini
off X and independence of the differentials on X. Over a dense open U
of full rank where the above diagonalization works, the orientation
double cover V is given over the function field by the square root of
the determinant (up to a nonzero complex constant). Its degree as a
discriminant form is 2p+6. The incidence fiber has dimension 2p+4;
in the degree returning middle cycles on X, k=p+4 and the extra fiber
line occurs at j=p+2. Its coefficient has homological degree FOUR,
i.e. surface classes on a fourfold, for every p. On U all invariant-line
coefficients are algebraic by lifting to P^4. The boundary strata have
dimension at most three and section 2 supplies all their sources.

In fact the middle defect of X is isomorphic to the anti-invariant degree-four
defect on V (or on any smooth equivariant projective compactification).
Here are the necessary two-way checks. On the split finite cover of U,
extract the coefficient of a fiber class by intersecting with a dual
algebraic class on the smooth split quadric and pushing to the base. Its
intersection pairing is perfect, with algebraic dual basis. Descent of
an algebraic coefficient follows by trace to V; the inverse construction
is the product and trace of section 2. For the total smooth projective Y,
restriction to the dense stratum surjects on lowest-weight Hodge classes
by localization, strictness and semisimplicity. Chow classes on the open
extend by closure. The kernel of restriction on the defect vanishes since
every Hodge class on the boundary returning in this degree is algebraic by
the same stratum argument. The identical proof for a compactification of
V uses boundary dimension <=3 (stratify and compactify each stratum);
taking the anti-invariant rational projector is exact. Combining this with
(2) gives the claimed isomorphism. If V splits, its anti part is a copy
of the classes on U and its defect is zero.

Thus this method gives an unconditional source result through four equations
and a precise fourfold problem at five. A general projective variety has
no proved four-equation presentation by this argument. Its presentation
from section 1 can have large parameter strata and their Hodge classes
are substantive inputs. In particular (2) alone cannot prove universal GST.
For existing same-X cycle to nodal detector conversion see
`smooth-determinantal-nodal-completion.md` and for the conditional Lean
statement see `GSTHodgeProofSpine.closeFamily`. Section 2 does not
require the simple-normal-crossing / local diagonal parameter model of
`quadric-discriminant-source.md`; it proves a result about algebraicity
of specific homological classes, without claiming a global decomposition
of the derived direct image. Review is a mathematical self-check; no new
Lean formalization of mixed Hodge structures or geometric incidence is claimed.

## 4. Removing all inherited stratum channels before testing the source

Choose linearly independent quadrics (a basis of their span suffices).
Write A=P^(r-1), l=N-1, u for the hyperplane on P^N and v for the hyperplane
on A. The projection f:Y->A is flat of relative dimension l: the universal
equation is a relative effective Cartier divisor, since it is nonzero on
every fiber. The same holds on any locally closed reduced base change S.
For 0<=i,j<=l define, on Chow and BM homology of the appropriate degrees,

    A_i(b) = u^(l-i) cap f^* b,      B_j(z) = (1/2) f_*(u^j cap z).

The combined rectangular maps A_*, B_* between the direct sum of base
channels and the total group satisfy, in every degree,

    (B_* A_*)_(j,i) = id if j=i, cap (v/2) if j=i+1, and 0 otherwise.

Indeed ambient pushforward of the relative fundamental operation multiplies
by 2u+v; then integrate along P^N. Only u^N integrates to one. Thus the
matrix is I+L with L strictly lower triangular, so its inverse is the finite
sum of powers of -L. The operator

    P = id - A_* (B_* A_*)^(-1) B_*

is a cycle-defined projector, compatible with restrictions, proper closed
pushes and BM localization boundary maps, by flat/Cartier base change.
Its image on a rank stratum is exactly the additional ruling channel
described in section 2, or zero in odd rank. This follows after the finite
splitting cover: the inherited hyperplane powers give a nonzero generator
in each ordinary channel, and integration of the difference of rulings
against every hyperplane power is zero. Equivalently choose the complement
by applying P to the extra class. Over a split trivialization any base twists
in the hyperplane can be removed by refining the strata. Finite trace recovers
the statement downstairs. For the projective base A the direct complement
of P is entirely algebraic in even degrees.

Therefore for arbitrary smooth projective X the sufficient source test in
section 2 needs ONLY the orientation coefficients for even-rank strata:
apply the idempotent to the localization sequences and use the same lowest
weight lifting and cycle-closure argument on its image. Over an odd-rank
stratum P also kills its rational Chow groups. To see this, classes on the
product of the splitting cover with its split cellular quadric are generated
by external products: filter the quadric by affine cells and use homotopy
invariance and Chow localization at each step. In odd rank there is one
cell class per dimension; hyperplanes span each rational fiber Chow group
(their degrees against complementary powers are nonzero). Descend by trace
and then induct over the strata. This Chow assertion matters: restriction
of an algebraic class to a supported cohomology channel need not otherwise
have an algebraic lift with the specified support.

## 5. Six quadrics and an orientation cover of a discriminant fourfold

Let X be a smooth complete intersection of r quadrics of dimension 2p,
N=2p+r. At a parameter with kernel K of dimension c>0 the vertex P(K)
misses X: otherwise the relation among the defining differentials at that
point violates smoothness of the complete intersection. Restrictions of
the other quadrics to P(K) therefore form a base-point-free system. Their
linear span has dimension at least c, since fewer than c positive-degree
homogeneous equations have a common projective zero on P^(c-1). In a
local block decomposition at this parameter, the fixed-corank locus is cut
out by vanishing of the symmetric Schur complement on K. Its differential
is the map from parameter tangents to quadrics on K just considered.
Consequently the tangent codimension of the fixed-corank locus is at least
c, and every such stratum has dimension <=r-1-c. At corank one the
discriminant is smooth by the same calculation.

Take r=6. The generic rank N+1=2p+7 is odd; the entire principal open has
zero projected BM homology in every degree and zero projected rational
Chow groups. For the BM statement apply localization after diagonalizing on
a stratification, and for Chow use the last paragraph of section 4. Thus
projected BM on the total incidence is isomorphic by proper pushforward to
projected BM on the closed discriminant; on Chow this pushforward is onto.
At corank one the quotient rank is 2p+6. The extra line occurs at j=p+3,
so k=p+5 returns dimension k-j=2 on the orientation double cover of the
smooth corank-one discriminant locus. All higher-corank strata have dimension
at most three. In particular the only potentially missing classes again are
surface classes on fourfolds.

More precisely the middle defect equals the direct sum of the anti-invariant
degree-four defects on smooth equivariant compactifications of the generic
corank-one orientation covers of the discriminant components. Shrink the
smooth corank-one locus to diagonalization opens, leaving a boundary of
dimension <=3. The localization/weight argument of section 3 applies on
the projected discriminant group even if the discriminant is singular.
On a splitting cover of an open, Chow groups of the product with the
split corank-one quadric are generated by external products by the cell
argument in section 4. Its homology cell classes are independent, so an
algebraic total class has algebraic coefficients on the split cover, and
finite trace descends them to the orientation cover. The converse uses
the cone on each ruling as the fiber cycle and the same trace. Closure
and projection supply representatives on the discriminant and proper push
supplies them on the incidence. Conversely Chow surjectivity from the
discriminant and the BM isomorphism established above let one recover the
open coefficient of an algebraic projected class. Boundary defects vanish
by the dimension bound; the same holds on compactifying the fourfolds.
Equation (3) returns the resulting cycles to the original X.

This gives an actual reduction for every smooth fiber of the five- and
six-equation families, including nontransversal discriminant strata.
Proving algebraicity of arbitrary degree-four orientation coefficients is
not a consequence of Lefschetz (1,1) or of the finite trace. No implication
from a positive-codimension example to every smooth projective X is used.

## 6. An index test for the universal obstruction, and a parity attempt

For a smooth original X of dimension 2p with any independent quadratic
presentation in P^N, the preceding proof gives a smaller list than checking
all Hodge classes on all parameter strata. For an even-rank stratum S set

    a(S) = p+r-1-N+rho/2,        s=dim S.

Only the anti-invariant coefficient in BM degree 2a(S) can be needed there.
If a(S) is outside [0,s], the group is zero. If min(a(S),s-a(S))<=1 within
that interval, its rational Hodge classes are algebraic: on a smooth
projective compactification this follows from top and degree-zero classes,
Lefschetz (1,1), and hard Lefschetz from H^2 to H^(2s-2).
Restriction and the rational anti projector give the result on the open.
Thus the universal construction gives actual cycles on X whenever each
stratum with

    2 <= p+r-1-N+rho/2 <= dim S-2                              (4)

has algebraic anti-invariant coefficients in that single degree. If there
are no such strata it is unconditional. In the complete-intersection case
a(S)=(r-1-c)/2, independent of p, and s<=r-1-c at positive corank c.
Here c denotes the kernel dimension of a quadric, not the codimension of X.
This accounts for the identical fourfold coefficient at five and six
equations. Passing the test gives middle algebraicity on X by (1)-(2);
a prescribed nonzero primitive alpha then pairs with an actual cycle by
Hodge–Riemann, and the branch's smooth-center construction converts this
to the requested stable-base cut.

One might change the parity of the generic rank by a harmless extra
coordinate and hope to remove all the conditions (4). This can be tested
for arbitrary input, without assumptions about Hodge algebraicity. Add
a coordinate z and the single equation z^2=0. The reduced base locus is
the original X, and the new matrix pencil is diag(M(lambda),t). Along
t=0 away from the new parameter vertex the old strata appear exactly.
Every old even rank retains the same nondegenerate quotient and orientation
cover. The new fiber index j rises by one and k also rises by one, so
a(S) stays exactly the same. Over t!=0 an old even rank becomes odd.
An old odd rank becomes even, but its orientation coefficient over this
new part is zero in BM homology. Indeed after trivializing on each base
stratum that part is S x G_m and its orientation cover is y^2=d(s)t for
a unit d(s). It is isomorphic to S x G_m via y, with deck action y->-y,
which is properly homotopic to the identity by circle rotations. There
is no anti-invariant homology. The new parameter vertex is a point and
has rank one. Thus this padding exactly preserves the old possible
obstructions while making no new nonzero open orientation channel.
Repeated square padding cannot convert (4) into unconditional vanishing.

There is also a direct test of the alternative claim that the rank strata
of a linear system of quadrics can always be taken as rational varieties
simply because their equations are determinants. On an affine chart w=1
of a projective parameter space, take any finite list of quadratic
equations q_i=0. Write each homogeneous quadratic, after homogenization,
as a sum of squares of linear forms, with vector of forms ell_i.
Place blocks

    [ w I       ell_i ]
    [ ell_i^t      0  ]

in a single symmetric block-diagonal matrix linear in the parameters.
On w=1 each block is congruent to diag(I,-q_i). Its rank is exactly the
size of the identity at q_i=0 and one higher elsewhere. The minimal-rank
stratum on this chart is precisely the given common zero locus. Add a
constant-times-w unit block if needed to make that minimal rank even.
The nondegenerate quotient there is split and constant, so its orientation
cover splits and the anti-invariant homology is a copy of the homology of
the original locus. If necessary add invertible-on-the-chart hyperbolic
blocks with entries [0,w; w,t_j] for the parameter coordinates t_j to
make the system linearly independent. These have constant determinant
on w=1 and do not alter this conclusion. By the Veronese construction
in section 1 this realizes an affine open of any smooth projective
variety as such a stratum. In particular rationality of rank strata
is false in this generality (take an elliptic curve). This does not
show that a specific nonalgebraic Hodge class exists, that all those
channels survive localization, or that the new base locus is itself
a smooth complete intersection. It rules out using determinantal shape
alone as the missing geometric input.
