# GST ordinary multiple-point tangent-cone source theorem

Base f89a83ebcd448f754cfd59978c94a2252e46c7c8.
The target remains GSTHodgeProofSpine.GSTHypothesis on canonical data.
This explores a different actually algebraic singularity geometry
than ordinary double points. It gives the exact global Hodge
extension space and its local tangent-cone capacity. No universal
existence of a detecting divisor is assumed or asserted.

## 1. Higher ordinary multiplicity points

Let X be smooth connected projective of complex dimension n=2p,
p>=2, H very ample, and D an integral divisor in |mH|.
Assume its only singularities are the distinct points x_i, and
each has multiplicity a_i>=2 with smooth projectivized tangent
cone Q_i subset P(T_(x_i)X)=P^(n-1), a smooth hypersurface
of degree a_i and dimension n-2=2p-2. Such a point is called
ordinary here; it need not be an ordinary double point.

Blow up all the x_i in X, pi:B->X, and let T be the strict
transform of D. It is smooth: in a local blowup chart the
equation is the degree-a_i leading homogeneous polynomial
in the affine direction variables plus higher terms multiplied
by the exceptional parameter. The smooth projective leading
zero locus makes the derivative in a direction variable
nonzero on Q_i. Away from the exceptional fibers pi is an
isomorphism and D is smooth. Let f:T->X be the induced map,
r:T->D the contraction. T is a smooth projective (n-1)-fold
and contracts each Q_i to x_i.

Set l=n-2=2p-2. The proper contraction exact sequence
(obtained by identifying T/Q_i with D, collapsing each
disjoint connected exceptional fiber to a point, or by proper
cohomological descent) gives a mixed-Hodge exact sequence

    0 -> H^l(D) -> H^l(T)
      -> direct_sum_i H^l(Q_i) --delta--> H^(l+1)(D).

Here H^(l-1)(Q_i)=0 by weak Lefschetz on the smooth hypersurface
Q_i in P^(n-1); l-1 is odd and below the middle. In degree n,
Poincare duality on Q_i implies H^(n-1)(Q_i)=0 as well, since
the dual degree is n-3, which is odd and below the middle.
The same contraction sequence therefore gives an injection

    r^*:H^n(D) -> H^n(T).

These exact statements require no conjecture about cycles.

## 2. Exact global primitive tangent-cone extension space

The generalized weak Lefschetz theorem for an ample Cartier
divisor (or duality and affine vanishing on X minus D) makes
H^l(X)->H^l(D) an isomorphism because l<n-1. Write q_i for the
hyperplane class on Q_i. The inherited one-dimensional
middle space Q q_i^(p-1) is a direct summand with primitive
orthogonal complement. The restriction of the exceptional
divisor class [E_i|T]^(p-1) to Q_i is (-q_i)^(p-1), nonzero,
and its restriction to other Q_j vanishes. Thus all the
inherited local lines lie in the kernel of delta. Subtracting
appropriate exceptional powers from any lift gives an exact
lift of its primitive tangent-cone projection, componentwise.

Define the actual extension space

    G_D = ker(delta) intersect direct_sum_i H^l_prim(Q_i).

This is a rational pure Hodge substructure of weight l:
the restriction and connecting maps in the proper contraction
sequence are morphisms of mixed Hodge structures, and
the primitive local summands are Hodge substructures.
The equality of image and kernel in section 1 shows

    H^l(T) /
      ( f^* H^l(X) + sum_i Q [E_i|T]^(p-1) )
        ~= G_D

by restriction followed by primitive projection.
This is an isomorphism of rational pure Hodge structures.
For injectivity, if the local restrictions are inherited,
subtract their unique indicated exceptional powers; the
result restricts to zero on every Q_i, hence comes from D
and thus X. Surjectivity follows from the contraction sequence.
The exceptional underived lines were removed exactly rather
than counted as new algebraic information.

Let P be the rational primitive Hodge subspace of H^n(X),
equivalently h alpha=0 for h=c1(H). The period of f^*alpha with
f^*beta for beta in H^l(X) is zero by the projection formula:

    int_T f^*alpha f^*beta = m int_X alpha beta h = 0.

The period with [E_i|T]^(p-1) is zero as well: apply
the divisor Gysin formula once to reduce to Q_i, where
f^*alpha restricts to zero because Q_i maps to a point.
Consequently the entire period readout factors through G_D.

For rational Hodge alpha its period kills the non-Tate
summand of G_D. Indeed after the proper Tate twist it is a
morphism to Q(0); polarizable pure Hodge semisimplicity
provides the rational Tate summand. Equivalently it suffices
to pair with Hdg^(p-1)(G_D), because complementary Hodge
pairing on the smooth projective T is perfect, and the Hodge
quotient map onto G_D is surjective on rational Hodge classes.

Define rho_D:P->Hdg^(p-1)(G_D)^* by this induced period.
The contraction injection in degree n, together with
Poincare duality and Hodge semisimplicity on T, gives the
exact kernel identity

    ker rho_D = ker(i_D^*:P->H^n(D,Q)).

In particular, independently of any Hodge conjecture,

    rank(i_D^*|P)
      <= dim_Q Hdg^(p-1)(G_D)
      <= sum_i dim_Q Hdg^(p-1)_prim(Q_i).

This is an exact Hodge-sensitive capacity law, not just a
Milnor-number or total Betti-number bound. If every local
tangent cone has zero rational primitive middle Hodge space,
NO rational primitive Hodge class on X is detected by D,
even when the tangent cones have enormous primitive Betti
numbers. If some cones do have large Tate spaces, their
classes still have to extend through the global delta kernel.
Neither dimension nor local algebraicity alone implies that.

Assuming codimension p-1 Hodge algebraicity on smooth varieties,
a nonzero rho_D(alpha) yields an actual cycle on X by choosing
a Hodge lift beta on T via the quotient, representing beta by
a rational cycle z, and pushing f_*z. The projection formula
gives the prescribed nonzero period. This is exactly the
same lower-codimension induction input as in the nodal route,
with no additional conjecture.

## 3. Explicit Hodge-number capacity for each ordinary point

For a smooth degree-a hypersurface Q in P^(2p-1) the standard
Griffiths residue description identifies its primitive
H^(p-1,p-1) with the degree p*a-2p part of the Jacobian ring
of its defining polynomial. The 2p partial derivatives
of a nonsingular homogeneous polynomial form a homogeneous
regular sequence, each of degree a-1, so its graded Hilbert
series is

    (1+t+...+t^(a-2))^(2p).

Thus the rational Tate capacity is bounded above by

    C(p,a) = [t^(p(a-2))] (1+t+...+t^(a-2))^(2p).

This is a Hodge-number upper bound, not an assertion that
every complex (p-1,p-1) class is rational. For a=2 the bound
is exactly 1 and recovers the ordinary-node capacity.
For a=3 it is binom(2p,p). Wolfram exact coefficient results
for a=2,3,4,5,6 respectively:

    p=2: 1, 6, 19, 44, 85
    p=3: 1, 20, 141, 580, 1751
    p=4: 1, 70, 1107, 8092, 38165
    p=5: 1, 252, 8953, 116304, 856945

The size of this bound shows why higher ordinary
multiplicities could be useful to a localization proof.
It does NOT prove large rational Hodge ranks on chosen cones
or large extendable period ranks on the original X.

## 4. Uniform high degree obstruction, even with arbitrary local cones

There is a direct generalization of the prior small-node
bound independent of all these large Hodge numbers.
If m>sum_i a_i, no primitive class on X detects on D.

Proof. On B, for each i the line bundle pi^*H-E_i is globally
generated: it is pulled back from the blowup of just x_i,
where the hyperplane sections through x_i give the projection
linear system. At any point outside x_i one can choose such
a hyperplane avoiding that point; along the exceptional
fiber the derivatives span O(1) because H is very ample.
The pullbacks remain globally generated on B. The divisor
class of T is

    m pi^*h - sum_i a_i E_i
      = (m-sum_i a_i) pi^*h + sum_i a_i (pi^*h-E_i).

All coefficients are strictly positive, except when the
empty singular set is handled by ordinary weak Lefschetz.
The product map from B to X and to the projective spaces
from the generated line bundles is finite: over any ordinary
point of X its fiber is a point, and each E_i is embedded
by the i-th projection system restricted to E_i (all
directions are available). Hence the displayed line bundle
is ample, as pullback of an ample external product
under a finite morphism.

Now T is a smooth ample divisor in B. Weak Lefschetz gives
H^l(T)=restriction H^l(B), and the blowup formula gives
H^l(B)=pi^*H^l(X) plus one class E_i^(p-1) per point
(up to nonzero signs; p-1>=1 and p-1<=n-1).
The quotient displayed in section 2 is therefore zero.
By the exact kernel identity no primitive restriction
survives. This holds for arbitrary positions and arbitrary
smooth tangent cones, not just generic nodes.

In particular choosing finitely many points with fixed
higher-degree tangent cones and twisting to arbitrarily
large m cannot solve the GST source problem, no matter
how many rational primitive Hodge classes the cones have.
To use this route one needs genuinely varying singular
multiplicity or special incidence that leaves this ample
chamber AND supplies a nonzero global extension and period.
The inequality m<=sum_i a_i is necessary, not sufficient.

## 5. Continuation and audit

This route changes the possible local geometry from
one ruling line per node to potentially many Hodge
directions on a higher-degree tangent cone. The exact
global obstruction delta remains explicit and the
source return remains in actual Chow on the original X.
It is not valid to replace G_D with the full local cone
cohomology; section 4 supplies a whole ample regime where
that replacement is wrong. Residue Hodge numbers are
classical geometry, and the coefficient calculations are
exact checks only. The universal source existence for
arbitrary X and prescribed primitive alpha is not established.

## 6. Explicit universal family with unbounded globally extending Tate rank BUT zero detector rank

The exact extension space in section 2 suggests trying to make
many tangent-cone Hodge classes extend. The following construction
proves that even this stronger condition is insufficient. It produces
actual divisors on EVERY smooth connected projective X of dimension
n=2p>=4. Their extension space has arbitrarily large rational Tate rank,
but every primitive period from X is zero. This is a counterexample
to a localization mechanism, not to universal GST.

### A. A geometric curve fibration from high-degree projection

Choose b sufficiently large and n general sections
s_1,...,s_n of O_X(bH). Their common zero scheme S is a nonempty
smooth zero-dimensional complete intersection (Bertini and
positive top intersection). The blowup B resolves their rational map:

    phi:B -> P^(n-1),    phi^*O(1)=b pi^*H-sum E_i.

Every exceptional E_i maps isomorphically to P^(n-1) because
the first derivatives of the n sections at its simple base
point form a basis of the cotangent space. A general fiber
is a smooth connected complete-intersection curve in X,
unchanged by blowing up points that are Cartier on the curve.

We require ALL fibers to have dimension one, not merely the
generic fiber. Here is a uniform dimension check for high b.
Choose ell>n-1 and ell*(floor(n/2)+1) general codimension-two
linear sections of the embedded X such that no point belongs
to more than floor(n/2) of them (general independent
hyperplanes). Any projective subvariety of dimension at
least two meets every such section by the projective
dimension theorem. Greedily select ell distinct points of
that subvariety, each lying on a different member of this
finite family: previously selected points can exclude at
most floor(n/2) members per point, so the family is large enough.

For a fiber parameter y in P^(n-1), the common equations
s(x) in the line y impose n-1 independent linear conditions
on the ordered n-tuple of section values at each chosen
point. If b>=ell-1, the evaluations of O_X(bH) at any ell
distinct points are independent: isolate a point by a
product of ell-1 hyperplanes through the other points
avoiding it, and multiply by an extra section nonzero there.
For each fixed selection of the distinct codimension-two
sets, all the marked points and y have dimension at most
ell*(n-2)+(n-1). The incidence of tuples with these ell
value constraints therefore has codimension at least

    ell*(n-1)-ell*(n-2)-(n-1)=ell-(n-1)>0.

There are finitely many choices of the codimension-two
sets. A general tuple admits no >=2-dimensional solution
of s(x) in y, for any y. Its strict transforms cannot have
higher-dimensional exceptional fibers since each E_i maps
isomorphically. Projective dimension gives each fiber a
curve and surjectivity also follows from any E_i. Thus phi
is proper equidimensional of relative dimension one.
It is flat by miracle flatness (B and the base are smooth).
General connected fibers and normality of the base imply
all fibers connected by Stein factorization.

### B. Prescribe an arbitrary smooth tangent cone

Fix any smooth hypersurface Q={F=0} of degree a>=2 in
P^(n-1). Set

    D={F(s_1,...,s_n)=0} in |a b H|,
    T=phi^(-1)(Q).

For general tuples D is smooth outside S even with this
FIXED F. At a tested point with nonzero section value and
F(value)=0, at least one partial derivative of F is
nonzero. First jets of the n sections are independently
surjective by very ampleness, so the vanishing of F(s)
and its n derivatives has codimension n+1 in the tuple
space at fixed x. Vary x adds only n dimensions. A general
tuple has no such singularity. At each x_i in S the
linear initial terms are coordinates, so the leading
term of F(s) is the smooth degree-a cone over Q; the
multiplicity is exactly a. The discussion of section 1
then shows T smooth everywhere. The map T->Q is proper
with connected fibers, and Q is connected, so T is connected.
A smooth connected T is integral; its image D is integral
as a reduced divisor (the smooth dense locus has
multiplicity one). The exceptional Q_i are all identified
with Q by phi.

### C. Exact cohomology of the smooth pullback T

Write Y=P^(n-1), V=Y minus Q, U=B minus T; V is affine,
and phi:U->V is still proper equidimensional of relative
dimension one. Let phi_V denote this map. The constructible
sheaves R^j phi_V* Q vanish for j>2. The ordinary
cohomological trace R^2 phi_V* Q -> Q_V is split surjective:
the trace is induced by the proper Gysin map (equivalently
Verdier duality on the smooth oriented total space and
base), and on a smooth fiber it integrates in degree two.
A relatively ample divisor class on U gives a global
section of R^2; its trace is the positive degree on a
general curve, a nonzero constant on connected V.
Divide that section by the degree to split the trace.
Over the dense smooth connected-fiber locus the trace
is an isomorphism, so its kernel is constructible
supported on a proper closed subset of V, dimension <=n-2.

By affine constructible vanishing, H^a(V,R^j)=0 for a>n-1,
and H^(n-1)(V,ker trace)=0 by the smaller support.
The Leray spectral sequence in total degree n+1 has
only the term (a,j)=(n-1,2); there are no incoming or
outgoing differentials by these degree bounds. Therefore
the Gysin map is an isomorphism

    phi_V*: H^(n+1)(U) -> H^(n-1)(V)

where the star here denotes pushforward, not pullback.
This follows from the naturality of Leray for the trace;
its action on the unique term is H^(n-1) of the trace.
By Poincare duality (the dualities pair ordinary and
compactly supported cohomology on U and V), the proper
pullback is an isomorphism

    phi_V^*: H_c^(n-1)(V) -> H_c^(n-1)(U).

Compare the two localization sequences:

    H^(n-2)(Y) -> H^(n-2)(Q) -> H_c^(n-1)(V) -> H^(n-1)(Y)=0,
    H^(n-2)(B) -> H^(n-2)(T) -> H_c^(n-1)(U) -> H^(n-1)(B).

The connecting maps commute with the proper pullback.
Since the first connecting map is surjective and the
middle compact-support pullback is an isomorphism, any
class on T can have its connecting image removed by
subtracting a pullback from Q. The remainder comes from B.
Consequently

    H^(n-2)(T)
      = im(H^(n-2)(B)->H^(n-2)(T)) + phi_T^* H^(n-2)(Q).

The blowup formula identifies the first term as the
inherited-plus-exceptional span in section 2.
On each Q_i the second term restricts by the isomorphism
Q_i->Q. After the primitive projections, only the diagonal
of H^(n-2)_prim(Q) remains. Every such diagonal vector
is attained from phi_T^*, and the first term has no
primitive local readout. We have proved the precise
global extension formula

    G_D = diagonal H^(n-2)_prim(Q)
           in direct_sum_(x_i in S) H^(n-2)_prim(Q_i).

In particular, large global extension really exists, not
just a large upper bound on its dimension.

### D. Every original primitive target period is still zero

Let alpha be ANY primitive rational middle class of X.
The periods against the inherited-plus-exceptional terms
vanish as in section 2. For the classes pulled back from
Q, compute the ordinary proper Gysin on B:

    phi_* pi^*alpha in H^(n-2)(P^(n-1),Q).

This space is one-dimensional, generated by h_Y^(p-1).
Its coefficient is zero, since the projection formula gives

    int_Y (phi_* pi^*alpha) h_Y^p
      = int_B pi^*alpha (b pi^*h-sum E_i)^p
      = b^p int_X alpha h^p = 0.

The second equality uses pi^*alpha E_i=0 (the restriction
of alpha to the center point is zero); the last uses
primitivity. Pulling the Gysin to Q commutes with the
Gysin of T->Q by the transverse cartesian square:
Q and T are smooth hypersurfaces, and the pullback
is the scheme-theoretically smooth divisor T, so their
normal bundles pull back isomorphically, with no excess.
Thus (phi_T)_*(f^*alpha)=0. For every eta in H^(n-2)(Q),

    int_T f^*alpha phi_T^*eta
      = int_Q (phi_T)_* f^*alpha eta = 0.

Section C covers every complementary class on T, so
Poincare duality gives f^*alpha=0, and the injection of
section 1 gives i_D^*alpha=0. This also rules out detecting
the non-Hodge primitive directions, not just rational Tate.

### E. Make the extending rational Tate rank unbounded

Take Q the smooth Fermat degree-a hypersurface with a>=3:

    sum_(j=1)^(2p) x_j^a=0.

For each of the a distinct roots zeta of -1, the equations

    x_(2j) = zeta x_(2j-1),  j=1,...,p

define a linear P^(p-1) contained in Q. These a planes are
pairwise disjoint (two different roots force all coordinates
zero). Their normal bundles in Q have Chern class

    (1+h)^p/(1+a h)

from the exact sequence of normal bundles for the smooth
linear subspace in Q contained in P^(2p-1).
The self-intersection of each plane is the top Chern
coefficient

    [h^(p-1)] (1+h)^p/(1+a h)
      = (1-(1-a)^p)/a,

which is nonzero for a>=3. The intersection matrix of the
a plane classes is therefore diagonal with nonzero entries,
so all a classes are independent rational algebraic Hodge
classes. Projecting off the one-dimensional inherited
hyperplane line loses at most one dimension. Consequently
dim_Q Hdg^(p-1)_prim(Q)>=a-1. By section C,

    dim_Q Hdg^(p-1)(G_D) >= a-1,     rank(i_D^*|P)=0.

This is an unbounded gap on actual projective varieties
for every X, as a increases. It decisively demonstrates
that arbitrarily many locally algebraic and globally
extendable tangent-cone classes do not force a nonzero
original-X period. Even leaving the ample chamber via
a relative-dimension-one map (here the semismall defect
is one) only opens a potential channel, not the desired
source. The remaining obstruction is now the actual
period rho_D, even after its domain is huge and geometric.

No extra assumptions on GST's original source or target
types were made. This is an additional falsification of a
proposed route, not a proof that the universal conjecture
is false.

Wolfram independently checked the self-intersection coefficient for p=2,...,6 and a=3,...,7; all 25 exact values match the closed form. The general identity is the binomial expansion, not an inference from the examples.

## 7. Exact positive criterion for more general curve fibrations

The curve-fibration calculation of section 6C does not depend
on the base being projective space. Let phi:B->Y be a proper
equidimensional morphism with connected fibers of dimension one,
with B and Y smooth connected projective of dimensions n and n-1.
Let Q be a smooth ample divisor of Y for which T=phi^(-1)(Q)
is scheme-theoretically smooth. Write U=B minus T and V=Y minus Q.
The same trace splitting and top-Leray argument gives

    phi_V^*:H_c^(n-1)(V) ~= H_c^(n-1)(U).

In the two localization sequences the base connecting map
now has image ker(H_c^(n-1)(V)->H^(n-1)(Y)),
which need not be the whole group. However phi^* on
H^(n-1)(Y) is injective: choose a relatively ample
divisor L on B, with phi_*c1(L)=d>0 in H^0(Y);
the projection formula gives
phi_*(c1(L) phi^*u)=d u. Therefore any class in the image
of the upper compact-support connecting map from T has,
under the displayed isomorphism, base image zero in
H^(n-1)(Y). It comes from H^(n-2)(Q).
Subtract the pullback of such a class as before. This proves

    H^(n-2)(T)
      = im(H^(n-2)(B)->H^(n-2)(T)) + phi_T^*H^(n-2)(Q)

for EVERY such curve fibration over an arbitrary smooth base.

Suppose pi:B->X is a proper generically finite map to the
original middle-dimensional X, and put z=pi^*alpha for a
rational primitive Hodge class alpha. Define theta=phi_*z.
The exact formula just proved and Poincare duality give

    z|T=0 iff
      (i) int_B z beta phi^*[Q]=0 for every beta in H^(n-2)(B),
      (ii) theta|Q=0.

Indeed (i) is precisely orthogonality to the inherited
summand, while (ii) by transverse Gysin base change and
duality on Q is orthogonality to the second summand.
Ordinary weak Lefschetz says H^(n-2)(Y)->H^(n-2)(Q)
is injective (the middle degree of Q). Thus (ii) is
equivalent to theta=0. When inherited periods vanish,
a curve-fibration cut detects the target EXACTLY when
its base pushforward theta is nonzero. The P^(n-1)
construction in section 6 misses it because theta=0,
not because the full extending cone space was small.

### Direct Chow source without requiring a cut

More generally let pi:B->X be proper generically finite
between smooth projective n=2p dimensional varieties,
let phi:B->Y be proper flat of relative dimension r,
1<=r<=p, to smooth projective Y of dimension 2p-r.
Suppose rational Hodge algebraicity holds in all codimensions
strictly less than p. For each prescribed target alpha put

    theta=phi_*pi^*alpha in H^(2(p-r))(Y,Q).

If theta is nonzero, it is a Hodge class of codimension p-r
because pullback and proper Gysin are Hodge morphisms with
the appropriate Tate twist. By perfect complementary
rational Hodge pairing choose beta in Hdg^p(Y)
with int_Y theta beta !=0. Hard Lefschetz gives

    h_Y^r : H^(2(p-r))(Y) ~= H^(2p)(Y),

and this is a Hodge isomorphism after the Tate twist.
So beta=h_Y^r gamma for a rational Hodge class gamma
of codimension p-r<p. The lower-codimension hypothesis
represents gamma by an actual algebraic cycle, and
intersecting with r ample divisors gives a cycle B_beta
of canonical class beta.

Now use actual flat Chow pullback and proper Chow pushforward:

    Z=pi_*(phi^* B_beta) in CH^p(X)_Q.

Its period on the ORIGINAL X is exactly

    int_X alpha cl(Z)
       = int_B pi^*alpha phi^*beta
       = int_Y theta beta !=0.

No exceptional correction or unproved algebraicity of an
inverse Lefschetz operator is used: the inverse is applied
to an EXISTING rational Hodge class in LOWER codimension,
whose algebraicity is precisely the allowed induction
input. The case r=p uses only degree-zero algebraicity.

This is a positive source-production law, not just a
necessary capacity bound. It holds for every proper
generically finite pi and proper flat phi with the indicated
smooth geometry. The universal missing construction would
be, for each alpha in the remaining annihilator, such a
fibration with theta!=0 (or the genuine nodal detector
from the earlier route). Existence of arbitrary projection
fibrations with theta=0, including the ones just constructed
with enormous global tangent-cone extension spaces, does
not imply that. The original GST orbit compiler can use
the actual cycle Z if the nonzero pushforward is supplied.

### Concrete source directions on every product Y times a curve

Let X=Y times C, dim Y=2p-1, C a smooth projective curve,
and choose the product polarization h=h_Y+h_C with int_C h_C=1.
For any primitive rational Hodge theta in H^(2p-2)(Y)
(i.e. h_Y^2 theta=0), the class

    alpha=(h_C-h_Y) theta

is primitive on X since h alpha=-h_Y^2 theta=0, and
projection to Y sends alpha to theta. Thus if theta!=0 the
preceding theorem supplies an actual detecting cycle on X
under the codimension p-1 induction assumption. In fact its
class is already algebraic by this lower-codimension input.

These are EXACTLY the primitive classes in the two even
Kunneth summands H^(2p)(Y) tensor H^0(C) and H^(2p-2)(Y)
tensor H^2(C): write such a class as a+theta h_C and compare
the two Kunneth components of h times the class. One obtains
a=-h_Y theta and h_Y^2 theta=0. All remaining primitive
classes on this product lie in the H^(2p-1)(Y) tensor H^1(C)
channel and the projection kills them. For a genuine Hodge
class there this is a rational Hodge morphism involving the
weight-one factor and the odd middle cohomology of Y, not
something the even-product calculation resolves. Hence the
positive fibration criterion covers a well-defined geometric
class of directions rather than silently covering the
unresolved cross channel.
