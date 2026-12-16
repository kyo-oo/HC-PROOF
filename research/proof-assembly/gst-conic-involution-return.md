# Universal conic involution return and the rational-base primitive problem

Base: 7ae6d9bfbef81e33e60aba27e09aa6314415ee96.
Target: the unchanged `GSTHodgeProofSpine.GSTHypothesis` on canonical cycle
and Hodge data. The branch's odd-dimensional quadric ruling construction
is specialized to relative dimension one and upgraded to an explicit
Chow retraction on all fibers. Then projection and embedded resolution
put any least-dimensional possible Hodge obstruction into this family.
All cohomology and Chow groups below have rational coefficients.
Classical geometric derivations, not new Lean theorem receipts.

## 1. Smooth total space and two ruling components

Let B be a smooth projective connected complex variety, L a line bundle,
and s a section of L^2 whose zero divisor D is reduced, smooth (possibly
disconnected), with connected components D_i. Assume D is nonempty. Let
P_B(L+L+O) denote the projective bundle of lines in that vector bundle.
Inside it take the conic fibration

    f:Y -> B,              u v = s w^2.

Here u,v are the two L-valued coordinates and w is the ordinary coordinate;
the equation is a section of the correctly twisted relative O(2).
The total space is smooth: at smooth points of each conic the fiber
derivative suffices, and over D its only singular fiber point is [0:0:1],
where ds is nonzero. There are two disjoint global sections [1:0:0] and
[0:1:0]. The involution tau:[u:v:w] -> [v:u:w] is algebraic and over B.
Each f^{-1}(D_i) is the union of two relative lines E_i and E'_i exchanged
by tau. They are smooth projective line bundles in the sense of P^1 bundles
over D_i, intersecting along their node section with multiplicity one.
Write j_i,j'_i for their inclusions in Y and g_i,g'_i for their
projections to D_i. Denote the inclusion D_i in B by i_i.

There is a concrete blowup description. Set P=P_B(L+O), with fiber
coordinates [a:b]. The map k:Y->P agrees with [u:w] where defined and
with [s w:v] on the complementary chart; the latter pair lies in the
same projective fiber by dividing the common line-bundle twist. The two
pairs agree by the conic equation. Here v!=0 gives the second pair if
the first vanishes. The map is an isomorphism outside the disjoint
centers C_i over D_i on the section [0:1] of P. Locally near C_i, in a
trivialization and on b!=0, the center has ideal (a/b,s).
The w!=0 chart of Y has a/b=u/w and s=(u/w)(v/w); this is one
blowup chart. The v!=0 chart has coordinates w/v, a/b=s(w/v),
the second blowup chart. Outside those centers no blowup is needed.
Thus k identifies Y with Bl_{union C_i} P, E_i={u=0 over D_i} with
the exceptional divisor over C_i and E'_i with the other component.
In particular f is flat of relative dimension one, and Y is rational
whenever B is rational: the generic conic has a rational point from
the sections, or simply use the displayed birational blowup.

### A second actual finite map: the double-cover quotient

The morphism pi:Y->P_B(L+O) given by [u+v:w] is defined everywhere:
u+v=w=0 and uv=sw^2 force u=v=w=0, impossible in the projective
fiber. It is the degree-two quotient by tau. Over [a:b] the two
L-valued roots are u,v of T^2-aT+sb^2; the double cover is locally
the monic equation z^2=a^2-4sb^2, with z=u-v (using the local
trivialization of O(1) tensor L). Thus it is finite flat with
smooth branch divisor a^2-4sb^2=0. This branch has no point over b=0,
and on b!=0 it is smooth by the derivative in a when a!=0 and by ds
when a=0. The ramification divisor is itself smooth, and is the
double cover of B defined by the square root of s on the affine
chart b!=0. Both Y and its quotient P_B(L+O) are rational for
rational B. The relative degree-two cover is generally branched.

On cohomology and Chow, pi^* pi_* = id+tau^*: the fiber-product
cycle is the sum of the two graph components with generic
multiplicity one, and finite flat pullback and proper pushforward
implement its action. Thus the anti-invariant projector is also
id-(pi^* pi_*)/2. This is an actual algebraic projector on the
coefficient groups, although the strict branch's reduced-fiber
point action should use the graph expression rather than an
unweighted ramified correspondence. Every class supported on the
ramification divisor is invariant after pushforward to Y, since tau
fixes it pointwise. In particular cycles pulled from the quotient
and cycles pushed from the fixed locus together cannot supply a
nonzero anti-invariant class. Actual ruling differences in section 2
give the needed complementary support.

## 2. Anti-invariant extraction and an actual rational Chow inverse

For every degree d define the Hodge-theoretic map from D_i

    A_i(a) = (j_{i*} g_i^* a - j'_{i*} g_i'^* a)/2.

These maps shift cohomological degree by 2 and Hodge bidegree by (1,1).
The identical expression using algebraic pullback and pushforward
acts on Chow groups. Let A=sum_i A_i. It takes values in the (-1)
eigenspace of tau. Flat base change for the fiber divisor gives, both
on Chow and cohomology,

    j_{i*}g_i^* a + j'_{i*}g_i'^* a = f^* i_{i*} a.            (1)

For Chow this follows by flat pullback of a cycle in D_i: it has the two
relative lines, each of generic multiplicity one, over every point of
that cycle. For cohomology use the homological version of the same
flat pullback, equivalently specialization to the normal bundle of
the regular fiber divisor and additivity of its fundamental cycle.
One can avoid that base-change comparison entirely for the retraction:
the intersection E_i∩E'_i is a transverse section, so the restriction
of the second pushforward to E_i is its section pushforward, for
any cohomology class a by the transverse Gysin identity.

Define the extraction on the total conic

    R_i(z) = -g_{i*} j_i^* z.

The pullback here is between smooth varieties and is an ordinary
cohomology pullback or the operational Chow pullback, not a singular
cycle restriction. Since E_i is exceptional in the displayed blowup,
its normal bundle has degree -1 on every P^1 fiber. Thus the
self-intersection formula and integration give

    g_{i*} j_i^* j_{i*}g_i^* a = -a,
    g_{i*} j_i^* j'_{i*}g_i'^* a = a.

The second equality uses the transverse section just described.
For k!=i the divisors are disjoint, so the corresponding expressions
are zero. Consequently

    R_i A_k = id if i=k, and 0 otherwise.                     (2)

Equations (1)-(2) construct both directions in the actual algebraic
correspondence category. In particular an arbitrary rational Hodge
class a on D_i is algebraic if and only if A_i(a) is algebraic on Y.
There is no reliance on the conjectural algebraicity of a chosen
inverse to a Betti map.

In fact A is the whole anti-invariant part. By the blowup and
projective-bundle formulas, the underlying cohomology decomposes as

    H^d(Y) = k^*H^d(P) + direct sum_i j_{i*}g_i^*H^(d-2)(D_i),
    H^d(P) = H^d(B) + xi H^(d-2)(B).

The first plus sign is a direct sum, and xi is the relative
hyperplane class on P. The corresponding direct sum holds in Chow.
Replace the exceptional terms by A_i using (1); the change is triangular
with diagonal identity. Replace k^*xi by the average of k^*xi and
tau^*k^*xi. This average restricts to the hyperplane generator on the
smooth general conic: k is an isomorphism there and tau has degree one.
In the displayed decomposition the coefficient of k^*xi in tau^*k^*xi
is therefore 1. In degree two all other coefficients are pullbacks from
B or constants on the D_i. After multiplying by pullbacks from B the
same triangular transformation holds in every degree. It also holds
in Chow, using the fiber degree of the relative line bundle in CH^1
and the projection formula. Hence the replacement again gives a
direct sum. Its two base summands are invariant and all A_i are
anti-invariant. We obtain the exact group isomorphisms

    H^d(Y)^- = direct sum_i A_i H^(d-2)(D_i),
    CH^q(Y)^- = direct sum_i A_i CH^(q-1)(D_i).

The inverse in both theories is the explicit R_i. The invariant parts
are identified by the two invariant base terms with the indicated
groups on B. Let Def^q(W) be the rational Hodge space in H^(2q)(W)
modulo the image of CH^q(W). Compatibility of the displayed direct
sums with cycle classes gives

    Def^q(Y)^- = direct sum_i Def^(q-1)(D_i),
    Def^q(Y)^+ = Def^q(B) + Def^(q-1)(B).                     (3)

This is a literal defect decomposition, even if some of the D_i
have unknown Hodge classes. The signs are forced by the two divisors.

## Primitive multiplication and the GST signed Gram identity

Let t=c_1(O_Y(1)), using the lines convention of section 1, and l=c_1(L).
On E_i=P_(D_i)(L|D_i + O) the restriction of t is the relative
hyperplane xi_i. Its projective-bundle relation and fiber integral are

    xi_i^2 = -g_i^*(l|D_i) xi_i,      g_{i*} xi_i=1.

The node section is cut by the L-valued coordinate v of E_i and has
class sigma_i=xi_i+g_i^*l. Since E_i+E'_i=f^*D_i and the restriction
of D_i is 2l|D_i (the other disjoint components restrict trivially),

    j_i^*[E_i] = 2g_i^*l - sigma_i = g_i^*l - xi_i.

Use these identities and the projection formula to calculate the exact
action of the relative hyperplane on the anti-invariant source:

    R_i(t A_i(a))
      = (1/2) g_{i*}(xi_i (xi_i-g_i^*l) g_i^*a
                       + xi_i (xi_i+g_i^*l) g_i^*a)
      = g_{i*}(xi_i^2 g_i^*a)
      = -(l|D_i) a.

The formula works in Chow as well as cohomology. As t is invariant,
t A_i(a) lies in the anti-invariant piece and (2) determines it
uniquely, so

    (t+f^*l+f^*b) A_i(a) = A_i((b|D_i) a)                    (4)

for every divisor class b on B. The class ell=t+f^*(l+b) is ample
on Y for all sufficiently positive b, since t is relatively ample.
It is invariant under tau. For a smooth D_i of dimension 2p and a
rational middle Hodge class alpha primitive for b|D_i, (4) proves
that A_i(alpha) is a rational primitive middle Hodge class on Y of
codimension p+1.

For any a,b' of complementary cohomological degrees on D_i,

    integral_Y A_i(a) A_i(b') = - integral_Di a b'.          (5)

Expand the four terms. The two self-products have fiber degree -1
(the normal bundle) and the two mixed products have fiber degree +1
(the transverse node section); their signed sum divided by four
is -1. Cross terms from distinct components vanish. Thus for middle
Hodge vectors sign-corrected Hodge–Riemann pairings match exactly:

    (-1)^(p+1) integral_Y A_i(alpha) A_i(beta)
      = (-1)^p integral_Di alpha beta.

This is the GST two-channel sign cancellation on genuine primitive
Hodge structures, with no scalar loss in the positive Gram form.
If an algebraic cycle detects A_i(alpha), the extraction R_i on
its class gives a detecting cycle on D_i, up to a sign. Indeed for
a general z of complementary degree on Y, only its anti-invariant
projection can pair with A_i(alpha), and by (2),(5) that pairing
equals minus the pairing of alpha with R_i((z-tau^*z)/2). Every
operation producing the corresponding cycle is algebraic. This also
applies to an actual detected primitive class from a successful nodal
construction on Y once its algebraic detecting cycle is obtained by
the branch's stable-base and lower-codimension return.

For example, any smooth even-degree hypersurface of even dimension
embedded in ordinary projective space is itself the single smooth
discriminant in this conic construction. Its primitive source problem
(on that exact hypersurface) is equivalent to the anti-invariant
primitive source problem on the explicitly rational total space with
polarization ell above. The equivalence follows from (2),(4),(5) and
the sign projector and applies on every smooth fiber, including
special Hodge loci. Rationality of the total conic is therefore not a
substitute for a source construction in this primitive anti-sector.

## 3. Every possible first obstruction occurs in this conic family

Suppose, for a fixed n, all rational Hodge classes on smooth projective
varieties of dimensions <n are algebraic. Let X be ANY smooth
connected projective n-fold. Use a sufficiently ample projective
embedding and general linear projection to P^(n+1). Its image H is
an integral hypersurface and the projection is birational. To see
generic degree one for an embedding in P^N, choose a general center
of dimension N-n-2 disjoint from X. The incidence of distinct pairs
whose secant line meets the center has dimension at most
2n-(n+1)=n-1 for general center: for each line the meeting condition
has codimension n+1 in the Grassmannian of centers. Thus a dense open
of X has no other point in its fiber. A finite projection follows
also from the ampleness of the pullback of O(1) when the center is
disjoint from X. If N<=n+1 no projection is necessary (one can enlarge
by a linear embedding when X=P^n). Characteristic zero turns generic
injectivity into a birational map. Let P_X be the hypersurface equation.
If deg P_X is odd, multiply by the equation of a general hyperplane;
if even, keep P_X. The resulting reduced divisor on P^(n+1) has even
degree and includes H with multiplicity one.

Take an embedded log resolution of this reduced divisor, an ambient
sequence of smooth blowups with centers of codimension at least two.
One can require an isomorphism outside the nonsimple-normal-crossing
locus (or use an embedded resolution along all singular intersections).
Each center has dimension at most n-1. The resulting base B_0 is smooth
and rational, and the strict transform H_0 of H is smooth, birational
to X. The full transformed divisor is sum m_i D_i with SNC support.
Retain the components with odd multiplicity; their reduced sum is
linearly equivalent to twice a line bundle, by subtracting the even
parts from the original even-degree pullback. H_0 is retained.

Blow up one nonempty pairwise intersection of retained components at
a time. Each such smooth center (possibly disconnected) has dimension
n-1. The two strict transforms become disjoint; no new intersections
between previously disjoint strict transforms can appear. The new
exceptional has even multiplicity in the pullback of the retained
divisor, so is discarded. The remaining strict transforms still have
SNC support and even total line class. Since the number of pairs drops
each time, this terminates. Now B is smooth rational, D=sum D_i is
smooth, with disjoint connected components, and D is the divisor of a
section of L^2. H_0's final strict transform D_h remains birational
to X. Every other D_i is birational either to a hyperplane or to a
projective-space bundle over a smooth blowup center of dimension at
most n-1.

By the induction assumption and the blowup formula, all Hodge classes
on B are algebraic, since its initial projective space and every center
satisfy that property. Also every non-H component D_i has all Hodge
classes algebraic: projective-bundle formula and birational invariance
under this induction assumption apply in dimension n. Specifically
weak factorization of a smooth projective birational map into smooth
blowups and blowdowns compares the two defects by the explicit blowup
decompositions; all centers have dimension <n. These decompositions
are compatible with geometric push-pull and Tate twists. Thus one
gets a defect isomorphism for any chosen weak factorization between
X and D_h, with maps realized by finite sums and compositions of
algebraic correspondences on the successive varieties. It works in
all degrees, and does not assume Hodge algebraicity on either X or D_h.

Combining (3) with these facts gives

    Def^(q+1)(Y)^- ~= Def^q(X),
    Def^j(Y)^+ = 0 for every j,

and all other discriminant components contribute zero defect.
The resulting Y has dimension n+2, is smooth projective rational,
and has an explicit involution and a rational conic fibration over the
smooth rational base B of dimension n+1. This is a universal transfer
of any possible obstruction at its least dimension. The maps are
algebraic in both directions; in particular any actual algebraic
representative for the transferred class returns an actual algebraic
representative on the original X, up to the algebraic lower-dimensional
center contributions.

It follows by dimension induction that the original Hodge conjecture
for all smooth complex projective varieties is equivalent to its
anti-invariant version for the conics constructed here over rational
bases. In canonical data the earlier strict GST converse and
`GSTHodgeProofSpine.closeFamily` give the same equivalent source law.
This reduction does not rely on arbitrary-X symmetry assumptions.
It is more specific than testing every rank stratum of a large
quadratic incidence space: only the two rulings of a split conic over
a disjoint smooth discriminant are involved.

## Unconditional reduction to anti-invariant PRIMITIVE middle classes

There is also a more direct universal construction, which dispenses with
the least-dimensional assumption in section 3 and makes no birational
replacement of X. Let X be arbitrary smooth connected projective of
dimension n and choose an embedding X in P^N of codimension c>=2.
Let B_0=Bl_X P^N, with exceptional divisor E=P_X(N_(X/P^N)), and let
H be the pullback of the ambient hyperplane. B_0 is rational. Choose m
sufficiently large and EVEN. The line bundle O(mH-E) on B_0 is very
ample for all sufficiently large m: O(-E) is relatively ample, and
tensoring it by a sufficiently positive pullback makes it ample and
generated with the needed jet separation. Equivalently use the
closed immersion into the graph of the globally generated ideal from
a high twist of I_X. Choose a general member F of this line bundle.
It is smooth and intersects E transversely by Bertini on B_0 and E.
The divisor E+F has line class mH and is SNC.

Blow up B_0 along the smooth intersection E∩F, denoting its
exceptional by W and the resulting rational base by B. The strict
transforms E_1,F_1 are disjoint and smooth. The total line class
of their sum is mH-2W, which is twice a line class. Moreover
E_1 is ISOMORPHIC to E, since its map is the blowup of E along
the Cartier divisor E∩F. If the intersection were empty the same
assertions hold without blowing up. The constructed conic Y over B
has D_1=E_1 as one of its discriminant components. It is smooth
projective rational and the graph of tau is an actual algebraic
involution over B.

Write e:D_1=E->X for the projection and eta for its relative
hyperplane class. For any class alpha of codimension q on X,
the two maps

    alpha -> A_1(e^*alpha) in H^(2q+2)(Y)^-,
    z -> e_*(eta^(c-1) R_1(z)) in H^(2q)(X)                 (6)

are algebraic maps on cohomology AND Chow and their composition
is the identity, by (2) and e_*(eta^(c-1))=1. In particular the
transferred class is algebraic if and only if alpha is algebraic.
This is an exact faithful return for EVERY smooth projective X,
without an induction assumption, a bound on its defining equations,
or arbitrary-X automorphisms. The base itself may have nonalgebraic
Hodge classes; the anti-invariant projection makes its invariant
contribution irrelevant to (6).

It is sufficient to test only PRIMITIVE MIDDLE classes on this conic
family and its products with projective spaces; those products are
again conic fibrations of the SAME structural form over rational
bases, with the pulled-back smooth disjoint discriminant. The same
family also consists of smooth rational finite double covers of
rational projective bundles with smooth branch by section 1.

To prove sufficiency take the class z=A_1(e^*alpha) and polarize Y
by any tau-invariant ample line bundle (a tensor product of an ample
bundle with its tau-pullback suffices). Its Lefschetz decomposition
is a sum ell^j b_j, with each b_j primitive and rational Hodge.
Since tau preserves ell and the decomposition is unique, each b_j
is anti-invariant. For a summand in degree 2a_j of Y of dimension d
set r_j=d-2a_j>=0. On Y x P^(r_j), with v the projective hyperplane,
construct the actual cohomological class

    beta_j=sum_(i=0)^r_j (-1)^i ell^i b_j v^(r_j-i).

This is the branch's `GSTMiddlePrimitiveTelescoping` construction.
It is anti-invariant under tau x id, primitive for ell+v, of middle
degree, and its proper push to Y is b_j. These identities follow
from cancellation of consecutive terms, ell^(r_j+1)b_j=0 and
v^(r_j+1)=0, and integration of v^(r_j). Hence if every such
primitive anti-invariant class on these rational conic bundles
has an algebraic representative, proper push and multiplication
by ell yield an algebraic representative of z. Formula (6) then
returns the exact class alpha to the original X. Every geometric
operation in this return preserves cycle classes.

The converse follows immediately by applying universal Hodge
algebraicity to the smooth projective conics. Combined with the
branch's strict converse, this proves an equivalence with universal
GST on its canonical data, now formulated solely as a source problem
on smooth RATIONAL conic total spaces, in their anti-invariant
primitive middle degree. It does not assert the cohomology of a
rational variety is generated by divisors. It requires the
algebraic source existence precisely for those transferred primitive
classes, and leaves that implication as a research target.

## 4. Exact limitation of the component products, and the next source input

Does the actual exchange of two new components prove all their classes
algebraic by itself? Equation (2) tests that claim exactly. For example
take B=P^(n+1) and D a smooth even-degree hypersurface of dimension n
(the parity requirement gives L=O(deg D/2)). Define the cycle subalgebra
of CH(Y) generated by pullbacks of base cycles, the two sections, and
the classes of the ruling divisors. Its R-image in CH(D) lies in Q[h_D].
Indeed on E the restriction of every one of these divisors is a linear
combination of the relative hyperplane on E, the pullbacks of L and
D, and the class of a section of E. The latter is also a relative
hyperplane plus a pullback of a line bundle built from L and D by the
explicit coordinates of the blowup. More explicitly E is the P^1
bundle of the rank-two normal bundle of the center, with two summands
L|_D and O(D)|_D (the center is the transverse intersection of
the zero section [0:1] and the pullback of D). The relative divisor
classes of E's coordinate sections therefore differ only by pulls of
these two line bundles. The opposite ruling restricts to its node
section, the exceptional self-restriction is the negative relative
hyperplane, and the other two global sections restrict to a coordinate
section or zero. Integration of any polynomial in these classes
returns a polynomial in their Chern classes by the projective-bundle
formula. On this B those Chern classes are all multiples of h_D.
Thus the assertion holds for all products, not just for individual
fiber components. It also holds after applying the involution or its
rational projectors because the generator set is invariant.

In particular on an even-dimensional quadric D the nonzero primitive
ruling difference is orthogonal to the whole returned subalgebra in
its complementary degree. Its transferred anti-invariant class A(a)
cannot be constructed by the listed component products: otherwise
R(A(a))=a would be in Q[h_D]. This is a counterexample to the proposed
source-generation mechanism, NOT to the GST hypothesis. The class is
algebraic on D by the independent quadric ruling construction, and
therefore on Y as well.

Astra's `hodgeMatrixUnit` in
`GSTClassicalHodgeRankFreeArsenalIrreducibility.lean` supplies abstract
coordinate maps with the irreducibility law. The corresponding
`RealizedFiniteClosedCorrespondence.graphRealized` permits actual
endomorphism graphs with the proved cycle-class naturality. Here tau's
graph really gives the operator with eigenvalues -1,+1. But on any
anti-invariant coefficient space of dimension >1 its powers and rational
polynomials are scalar. Therefore one seed and this sign involution
alone cannot be cyclic on that whole space. Additional actual sources
or non-scalar realized correspondences on the anti-invariant coefficients
are needed. The exact retraction (2) makes their required effect
testable on D_i, and on the original X in section 3.

## 5. Verification and scope

- Smoothness, flatness and the blowup charts were checked at the two
  sections and the node of every singular fiber.
- The two extraction signs and the signed Gram identity follow from the
  normal bundle and transverse section, independently of basis. Equation
  (4) also tracks the precise ample primitive constraint.
- The Chow decomposition uses only smooth blowups, projective bundles,
  flat pulls and regular restrictions; no surjectivity of cycle class
  on an unknown D_i is inferred from its presence in Y.
- The induction uses ordinary projection, embedded resolution, parity,
  and weak factorization. It does not claim that all rational varieties
  have algebraic Hodge classes by rationality alone.
- The new theorem is a mathematical derivation using standard classical
  properties and the branch's exact source-to-fold implication. It is not
  a new kernel-checked Lean proof of the universal source law.

The required next implication is that every rational Hodge class in
the anti-invariant group of these conics is algebraic, without assuming
the same claim on the smooth discriminant components. The present
construction proves the precise transfer and return, and makes clear
why component birth and the sign projection need additional geometric
source formation to achieve that implication.

## 6. Independent arithmetic check

The companion `gst-conic-involution-check.py` checks the exact ruling matrix
[[-1,1],[1,-1]], return of the half-difference, Gram coefficient -1, and
hyperplane multiplication coefficient -l in Q[xi,l]/(xi^2+l xi).
It also verifies telescoping for padding r=0..24 and parity in the two
successive blowup coordinates for even m=2..28. Wolfram independently
returned the same Gram matrix, extraction vector (1,-1), Gram -1,
hyperplane coefficient -l, and True for the telescoping tests r=0..20.
These are finite arithmetic receipts accompanying the symbolic formulas;
they do not establish the missing universal geometric source.
