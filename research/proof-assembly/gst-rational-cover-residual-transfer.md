# Arbitrary-X residual transfer through dominant rational maps

Base 0be5b98612709cfe9fba03590ee3f9c53c0a01fb. The hypothesis is
GSTHodgeProofSpine.GSTHypothesis for the canonical data. In the
least possible counterexample dimension n=2p, the branch's
relative Hilbert descent and linkage notes reduce the source
claim to a rational primitive (p,p) class alpha with all actual
p-cycle periods zero. The proven lower-dimensional reduction
implies alpha restricts to zero on every proper closed subset.

## 1. Graph trace modulo proper supports

Work with smooth connected projective complex X,Y of dimensions
n and m=n+r. Let f:Y -->> X be a dominant rational map. Set
G=closure(graph f) in Y x X, with its actual fundamental cycle.
Choose a very ample divisor H on Y, represented cohomologically
by h. Use correspondences with proper pushforward, the usual
cycle class map, and grading by absolute cohomological degree.
Then the following comparison holds for some integer d>0:

    G o L_h^r o transpose(G) = d Delta_X + C
         in CH_n(X x X)_Q,                         (1)

where C has a representative supported on X x D for a
proper closed D subset X. Here L_h^r is Delta_Y with h^r
inserted, shifting cohomology by 2r. Thus (1) acts without a
degree shift on H^n(X).

Proof. Choose r general hyperplanes in |H| on Y. Their
intersection W is a smooth n-fold (r=0 means W=Y).
Over the generic point of X, their inverse images on G
have positive degree: the part over the domain of f maps
isomorphically to a dense open in the generic fiber closure
in Y, and H is ample on that closure. More explicitly the
generic fiber has dimension r. Its boundary in G over the
indeterminacy locus is proper. Its image inside Y over the
generic point is a subset of strictly smaller dimension:
projection G -> Y is an isomorphism on the domain of f,
and over the generic point the graph is contained in
Y_{C(X)} x {eta_X}, so projection to Y_{C(X)} is a closed
immersion. Consequently r general hyperplanes meet the
generic fiber in a nonzero finite scheme disjoint from
that boundary. Generic smoothness and Bertini on the
generic fiber make this finite scheme reduced over the
algebraic closure of C(X). The general choice can be
made over C: bad sections in the finite-dimensional
parameter space over C(X) cannot contain all C-points.

Write G_W=G intersect (W x X). Shrink X to a nonempty open
U so that G_W|U is finite étale of degree d and lies over
the domain of f. This follows from the preceding generic
fiber calculation and properness of G_W over X. On U its
scheme structure is that of the graph of f restricted to
W in the good locus, since G is the graph over the domain
of f. The cycle computation of the composition on X x U
uses G_W on the right and transpose(G) on the left.
Both graph conditions fix the same image f(y) at the
intermediate point y because y is in the domain of f.
Along G_W|U the section conditions on W and the
graph conditions have their usual transverse
intersection multiplicity one. Equivalently on the
domain of f apply the projection formula for its
graph, followed by the finite-étale trace for the
slice restricted to U. The resulting cycle is exactly
d times the restricted diagonal. Restriction to an
open commutes with the proper pushforward and refined
intersection defining composition. Localization in
Chow now proves (1). The proof does not require the
total graph to be smooth.

For any gamma in H^n(X,Q) with gamma|D=0, compatibility of
cap product with proper pushforward gives

    integral_X gamma (G o L_h^r o transpose(G))_*(gamma)
       = d integral_X gamma^2.                     (2)

Indeed the C term is the pairing of the cycle C with
the pullbacks of gamma from both factors. The right
one is zero on the support. The same calculation works
bilinearly with two marked classes if the tested
class from the right vanishes on D.

## 2. A source on the original X from a source on Y

Assume n=2p. Let alpha be a nonzero rational primitive
(p,p) class on X and suppose alpha|D=0 for the D of (1).
Set beta=transpose(G)_*alpha in H^n(Y,Q). It is a rational
(p,p) class, since the transposed graph shifts degree
by zero and respects Hodge type. Projection formula
and adjointness give

    integral_Y h^r beta^2 = d integral_X alpha^2 != 0.

The final inequality is Hodge--Riemann on the primitive
middle Hodge space of X. Thus beta is nonzero. If beta
is algebraic, the actual cycle G_*(h^r beta) on X is a
detector. More generally, ANY algebraic class z of
codimension m-p on Y with integral_Y beta cl(z)!=0
returns as G_*z in CH^p(X)_Q, with exactly that period.

In the least possible failure dimension, every
residual alpha vanishes on all D, so no X in that
dimension can be dominated by a smooth projective
Y satisfying the rational Hodge conjecture in
codimension p. In particular extra dimension of the
carrier is allowed. There is no need to assume
algebraicity on an arbitrary resolution of its graph
or on the centers used to produce that resolution.

## 3. Same-dimensional covers act on the intrinsic residual space

For any smooth projective n-fold Z define the rational Hodge
substructure

    B(Z)=intersection of ker(H^n(Z,Q)->H^n(D,Q))
           over proper closed D subset Z.

The intersections are of mixed Hodge morphism kernels,
and stabilize after finitely many intersections because
the ambient space is finite dimensional. For even n,
B(Z) consists of primitive classes: restriction vanishes
on a smooth ample divisor, and its Gysin makes cup
product by the ample class zero. Its middle pairing
is nondegenerate, by restriction of the polarization
to a Hodge substructure of primitive cohomology.

Suppose r=0. Both directions of the graph preserve B.
For example, to restrict transpose(G)_*gamma to a proper
closed W subset Y, first pull back to smooth resolutions
of the components of W. The refined pullback of the
graph along each of these maps in the Y-factor has
support on the graph above W, whose X-image is proper:
the graph is irreducible of dimension n, so the inverse
image of a proper closed set in Y has dimension <=n-1.
The pairing against any complementary test class on
a resolution of W vanishes by gamma's vanishing on that
X-image. Thus all resolved restrictions vanish.
The same hyperresolution argument as in the linkage
note gives the claimed zero restriction to W, by
strictness and injectivity on the weight-n graded piece.
The forward graph has the identical argument with the
roles of the projections reversed.

Consequently the error in (1) acting on B(X) has
image in B(X). Pairing it with any class of B(X) gives
zero since its output-side support is proper. The
nondegenerate primitive pairing therefore kills the
error as an operator on B(X). Hence for r=0

    G_* transpose(G)_* = d id on B(X).

This gives a split embedding of the residual Hodge
structure into a cover, realized by actual graphs.
For even n the rational primitive Hodge residual
equals B(X) intersect Hodge classes when lower-dimensional
Hodge algebraicity is available. One direction is the
prior restriction lemma. The other follows because
every actual p-cycle is supported on a proper subset
of X and its period factors through restriction to it.

## 4. Audit and exact missing hypothesis

A tempting stronger assertion replaces B(X) by all
of H^n(X) in the graph identity without accounting for
C. Even for a blowdown map reversed as a rational map,
the exceptional classes are lost. For instance the
graph of the inverse rational map P^2 -->> Bl_pt P^2
has zero transposed pullback on the exceptional class,
whose square is -1. The support of C in (1) is essential.

The proof produces a detector when there is an
independently supplied dominant rational cover with
the specified source theorem, or when beta is already
detected on Y. It does not supply such a cover for
every original X. In particular a blowup of P^N along
X carries X in its exceptional cohomology, so using
that blowup as an independently algebraic source
would leave the same issue. Self-review at the pinned
commit checks grading, finite graph trace, bad
support and the counterexample; no new Lean claim is
made here.

## 5. The CM rational-cover route has an explicit obstruction with H^1=0

Even when r>0, equation (1) proves injectivity of transpose(G)_*
on B(X): pair gamma against a second element of B(X) and use
the nondegenerate primitive pairing. Thus B(X) is a rational
sub-Hodge structure of H^n(Y) for any dominant rational cover Y.
In particular, it must itself have CM type if H^n(Y) has CM
type. This statement concerns the actual rational map, including
its exceptional loci, and uses neither a source nor the Hodge
conjecture.

There are simply connected examples of dimension 2p for every
p>=1 violating this necessary condition. Take a non-CM elliptic
curve E, W=H^1(E,Q), and S=Kum(E x E), the Kummer K3 surface.
The Hodge group of W is SL_2: a proper connected reductive
subgroup of SL_2 would be a torus and would give a commutant
larger than Q on its irreducible rational rank-two representation.
A rational weight-one Hodge endomorphism is an abelian
endomorphism up to isogeny, whereas End^0(E)=Q.

Kunneth gives
    H^2(E x E,Q)=Q(-1)^3 + Sym^2 W.
Blow up the sixteen two-torsion points and quotient by the
lift of the sign involution. This gives the Kummer surface.
The involution acts trivially on H^2 of the abelian surface
and fixes the exceptional classes. Rational cohomology of the
finite quotient equals the invariant cohomology. Hence
    H^2(S,Q)=Q(-1)^19 + Sym^2 W
as rational Hodge structures. The last summand contains the
nonzero (2,0) line and is an irreducible SL_2 representation.

Take X=S^p and n=2p. The natural highest-weight summand
Sym^(2p) W in (Sym^2 W)^(tensor p) is rational and irreducible.
It contains the line H^(n,0)(X). For any proper closed D in X,
the top holomorphic class restricts to zero on each smooth
resolution of a component by dimension. The top-weight and
strictness argument from section 3 gives zero on D itself.
Consequently B(X) contains the entire irreducible summand
Sym^(2p) W, because their intersection contains a holomorphic
line and is a rational Hodge substructure. Its Hodge group
has noncommutative image of SL_2. Therefore no dominant
rational map from a smooth projective Y with CM H^n(Y)
to X exists, even allowing arbitrary extra source dimension.

These examples have H^1(X)=0 and are simply connected.
They are themselves covered by the positive source theorem
in the companion CM/elliptic-product note. The example
refutes using CM rational domination as a universal
reduction of all X. It does not refute universal source
existence.
