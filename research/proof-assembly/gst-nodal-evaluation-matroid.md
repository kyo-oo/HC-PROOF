# W02/W03: Hilbert-evaluation matroid bound for actual nodal source packets

Base 961e17f9e51099a03d31b3ce4467c5412b1e62fd. The public target
remains GSTHodgeProofSpine.GSTHypothesis on canonical data. This is a
new necessary condition on the geometric localization step, with a
positive actual example. It does not assert that every primitive
Hodge class has a detecting nodal cut.

## 1. An interpolation lemma at one lower degree

Let X be smooth projective of dimension n=2p, p>=2, H very ample,
and S a finite reduced set of distinct points. Define the evaluation
rank r_k(S) to be the rank of the complex-linear map

    H^0(X,O(kH)) -> direct_sum_(x in S) O(kH)|x.

The rank is independent of fiber trivializations. If r_k(S)=|S|,
then I_S((k+1)H) is globally generated.

Proof: choose sections s_x of O(kH) whose evaluations are Kronecker
delta values in chosen trivializations. For y outside S, if some
s_x(y) is nonzero, multiply s_x by a section of H that vanishes at
x but not y. The product vanishes on S and is nonzero at y. If all
s_x(y)=0, take a section t of O(kH) nonzero at y, subtract its
evaluation interpolation on S, then multiply by a section of H
nonzero at y. Here O(kH) is globally generated for k>=0. At x in
S, the sections s_x times the hyperplanes through x generate the
fiber of I_S((k+1)H) at x, since very ampleness gives every first
derivative and s_x(x) is nonzero. Nakayama yields generation there.
This proves the lemma at all points, not only at the nodes.

## 2. Actual independent vanishing cycles from independent evaluations

Let D in |mH| be integral with only ordinary double points S and
let D_t be a nearby smooth member. Use the local vanishing lines
v_x in H_(n-1)(D_t,Q) and local relative thimbles t_x from the
existing nodal localization note. For each subset T of S with
r_k(T)=|T|, suppose m>2(k+1). Then the v_x, x in T, are independent.

First blow up T in X, pi:B->X, with E the sum of exceptional
divisors. By Section 1, M=(k+1)pi^*H-E is globally generated.
The morphism defined by M restricts on each exceptional P^(n-1)
to its complete O(1)-system, because the ideal generators generate
all first derivatives at each center. Consequently the product
of this morphism with pi followed by the H-embedding has finite
fibers. The pullback of an ample product polarization is
pi^*H+M, hence it is ample. Both summands are nef, so the
positive combination

    m pi^*H-2E = 2M+(m-2(k+1))pi^*H

is ample: each positive integral combination is ample by the
same finite product-map argument.

The subsystem I_T^2(mH) is generated away from T, since squares
of sections of I_T((k+1)H) times sections of O((m-2(k+1))H)
supply a nonvanishing value there. General members are smooth
off T by Bertini; the ordinary node condition at T is nonempty
open in this subsystem, since the given D satisfies it. Choose
a general member D' arbitrarily close to D and with precisely
the nodes T. It is integral: on B its strict transform is
smooth and ample, hence connected, hence integral. Its strict
transform is a smooth ample divisor in B, as a single blowup
resolves an ordinary double point.

For D' the exact small-node argument from
gst-nodal-localization-rank.md applies using this ampleness
in place of the old numerical hypothesis m>2|T|. Explicitly
b_n(strict D')=b_(n-2)(X)+|T| by weak Lefschetz and duality.
The restriction H^n(strict D')->sum H^n(Q_x), with Q_x the
exceptional smooth even quadrics, is surjective using
the p-th powers of the exceptional divisor classes, and
H^(n-1)(Q_x)=0. The contraction sequence therefore gives
b_n(D')=b_(n-2)(X)=b_n(D'_smooth).
Specialization on H_n is injective, since its composition
with the map to X is the injective smooth-hyperplane map
(the dual statement follows from weak and hard Lefschetz).
It is thus an isomorphism. The local degeneration exact
sequence says the boundary map from Q^T to H_(n-1)(D'_smooth)
is injective. These boundary directions are the actual
v_x for D'.

As in the existing support proof, take disjoint Milnor balls
around the nodes of D and compare nearby smooth parameters
of D and D' inside a sufficiently small discriminant-complement
ball. The persistent local vanishing lines in each ball are
identified by parallel transport up to sign. This returns
independence to the corresponding directions at D, not just
a numerical independence assertion on a different nodal divisor.

## 3. The all-X rank bound and matroid comparison

For EVERY subset T of S the two matrix ranks obey

    rank_Q {v_x:x in T} >= r_k(T)       (m>2(k+1)).

Indeed choose a maximal independent subcollection of the evaluation
functionals on T; its points have independent evaluation and hence
independent vanishing cycles by Section 2.

In particular, define delta_k(S)=|S|-r_k(S). The local relation
space ker(V), V:Q^S->H_(n-1)(D_t,Q), satisfies

    dim_Q ker V <= delta_k(S).

The target readout on relations is the map to primitive Hodge
periods obtained from closed thimble combinations, as in
gst-nodal-localization-rank.md. Therefore

    rank(i_D^*|P_X) <= dim ker V <= delta_k(S).

This is a uniform bound on the actual rational Hodge detection
rank in terms of a single algebraic evaluation matrix on the
actual nodes. No position-genericity assumption is made. It
also applies to all subsets: every nonzero vanishing-cycle
relation has support on a set of nodes with dependent degree-k
evaluations. It does NOT identify the relation coefficients
with coefficients of an evaluation relation, nor assert the
converse rank inequality.

For a general configuration of s<=h^0(X,O(kH)) distinct points,
r_k=s: successive independent evaluation functionals exist since
a nonzero remaining section is nonzero at some point outside the
finite chosen set. Independence is open, so it holds generically.
Such configurations cannot be the nodes of a primitive-detecting
degree-m divisor when m>2(k+1).

Taking k=floor((m-3)/2), for m>=3, the generic rank capacity is
asymptotically h^0(kH)=deg_H(X) k^n/n!+O(k^(n-1)). This replaces
the old linear-in-m bound for dispersed nodes with an actual
Hilbert-function constraint of order m^n. For special node sets
the exact quantity is the evaluation rank, not their size.

## 4. Boundary equality m=2(k+1)

For m=2(k+1), a set T of independent degree-k evaluations
still gives a generated strict-transform system 2M rather
than an ample one. The free-divisor kernel theorem in
gst-stable-base-locus-localization.md implies
pi^*alpha|strict D'=0 for primitive alpha: cup with
2M kills pi^*alpha because H alpha=0 and E lies over points.
Contraction injectivity on top weight gives alpha|D'=0.
The local deformation transports any closed combination of
the thimbles at T to a closed combination with the same original
absolute H_n(X,Q) image (the local Milnor traces stay in fixed
balls and the surrounding smooth fibers are isotopic in X).
Thus every relation supported on T has zero primitive readout.
This does not imply independence of the vanishing lines at
equality.

For a maximal independent evaluation subset T, quotient ker V
by its subspace of relations supported on T. The quotient injects
into Q^(S minus T) by coordinate projection. Its dimension is
<=|S|-|T|=delta_k(S). Since the primitive readout kills the
subspace, its rank is likewise <=delta_k(S). Hence the Hodge
rank inequality alone holds already for m>=2(k+1), whereas
the stronger boundary-matrix rank statement above uses strict
inequality.

## 5. Actual positive fourfold fixture

Take X=P^2_x times P^2_y, with a,b the hyperplane classes and
H=a+b, alpha=a^2-ab+b^2. Then H alpha=0 and the center
Z=P^2_x times {[1:0:0]} has integral_Z alpha=1.

For m>=2 choose a general divisor D of bidegree (m,m)
containing Z. Its equation is y_1 F_1+y_2 F_2 with F_i
of bidegree (m,m-1). It is smooth off Z by Bertini,
and integral by irreducibility Bertini (the system gives
an image of dimension at least two, indeed separates points
off Z for m>=2). Along Z the two normal derivative sections
are independent general degree-m forms g_1,g_2 on P^2.
Their transverse intersection S consists of m^2 points by
Bezout. The local equation is sum u_i a_i in a system of
four analytic coordinates, given by the two normal coordinates
and the two transverse derivative functions; hence each is
an ordinary double point. No other singularities occur.

Since Z lies on D, alpha|D is nonzero. For k<m the evaluation
rank r_k(S)=binom(k+2,2): restriction from X to Z is surjective,
and the complete-intersection ideal (g_1,g_2) on P^2 has no
nonzero degree-k forms. Thus delta_k(S)=m^2-binom(k+2,2).
This is an actual positive source (not an example of arbitrary
points presumed to be nodes). It explains how the special center
produces the algebraic evaluation dependencies required by the
rank bound. The necessary dependencies do not themselves
guarantee a nonzero period: e.g. projective space has no
primitive middle cohomology at all.

This new test can filter the global affine thimble packets of
the GST signed-word construction before attempting localization:
any successful packet must carry enough actual Hilbert-function
defect on the SAME divisor. A rank-full global modular word
with evaluation-independent local support cannot solve this
problem. The proof still requires construction of a
target-sensitive special node configuration, not random nodes.
