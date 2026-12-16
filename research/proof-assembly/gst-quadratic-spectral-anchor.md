# Quadratic spectral anchor: exact nonsplit criterion on arbitrary X

Base: 931a67fe0c035af45446164cec585ed89340f15f.
This is an all-variety, all-codimension mathematical source theorem and
converse, not a closed Lean term of `GSTHypothesis`. It upgrades the October
24 polynomial spectral approximation and nonlinear anti-deck source by
recovering the **linear prescribed class** from a quadratic trace. No
canonical map, target definition, or strict correspondence rule is changed.

## 1. Fixed auxiliary world and statement

Let X be connected smooth projective complex, n=dim X, 1<=p<=n, and
alpha in H^{2p}(X,Q). Put Y=X x P^n, h=pr_2^*c1(O(1)), and

    gamma = pr_1^*alpha + h^p.

Choose a smooth affine Jouanolou torsor q:J -> Y (an affine-space bundle).
Its analytic fibers are contractible; a continuous section exists since
it is an affine bundle over the compact paracompact Y. Its image K is a
compact core; q|_K is a homeomorphism and K -> J induces a cohomology
isomorphism, using fiberwise contraction along the section.

**Quadratic anchor certificate:** a nonzero integer m, a regular function
D on J, |D−1|<1/2 on K, the principal open U=J[D^{-1}], and a matrix
S in Mat_{2r}(O(U)), with

    S^2=D I, tr(S)=0.

Require D nonsquare in C(J). Let V=Spec_U(O_U[t]/(t^2−D)), finite etale
of degree two with deck involution t -> −t. Over K there are two continuous
sheets K_+,K_- via t=±sqrt(D), the square root near 1. Let

    F = im((I+S/t)/2) on V.

The final certificate condition is ch_p(F|_{K_+})=m gamma|_K under the
canonical identification. The complementary condition on K_- follows
from the triviality of the sum of the positive and negative eigenspaces.
There is no assumed Chow lift in the certificate.

**Theorem.** For every X,p,alpha as above, alpha has an actual rational
Chow preimage on X if and only if a quadratic anchor certificate exists.
The implication from certificate to cycle uses the explicit formula below;
the converse explicitly ensures genuinely nonsplit D, not D=1. No claim
is made that certificates exist for all rational Hodge classes.

## 2. Nonlinear return and the external anchor

The equation S^2=D I makes (I+S/t)/2 a genuine algebraic idempotent.
Its image F is a vector bundle on V; deck pullback exchanges it with the
complement. Both have rank r. For p>0 this gives

    ch_p(F|_{K_-}) = −m gamma|_K.

Form the actual rational Chow class on U

    b_U = f_* (ch_p^CH(F) * ch_p^CH(F)) in CH^{2p}(U)_Q.

Here f:V->U is finite etale, hence proper, and the product exists on the
smooth V. Chow-Betti compatibility of proper pushforward, restriction
and products, plus the two-sheet trace, gives

    cl(b_U)|_K = (m gamma)^2 + (−m gamma)^2 = 2m^2 gamma^2.

This is a genuine pushforward of an algebraic product, not a signed
selection of analytic sheets in Chow. No resolution or extension of F
through the branch locus is needed: the Chow localization sequence
surjects CH^{2p}(J)_Q -> CH^{2p}(U)_Q, so choose a lift b_J by closing
cycles. Every lift has the same Betti class since its restriction to K
is fixed and K -> J is a cohomology equivalence. Chow affine-bundle
homotopy invariance makes q^* an isomorphism; put b_Y=(q^*)^{-1}b_J.
It has canonical Betti class 2m^2 gamma^2 on Y.

The explicit return is

    Z_alpha = (1/(4m^2)) pr_{1*}(b_Y * h_CH^{n−p}) in CH^p(X)_Q.

Indeed, in the ring H^*(Y,Q), h^{n+1}=0 and pr_{1*}(h^n)=1. Therefore

    pr_{1*}(gamma^2 h^{n−p})
      = pr_{1*}(alpha^2 h^{n−p} + 2 alpha h^n + h^{n+p})
      = 2 alpha.

The alpha^2 term has insufficient projective-fiber degree (p>0);
the last term is zero. This proves cl_X(Z_alpha)=alpha exactly. In
particular the old linear cancellation f_*ch_p(F)=0 is irrelevant to
this nonlinear return. The projective anchor is crucial: without it,
returning alpha^2 does not in general recover alpha.

## 3. Constructing a genuinely nonsplit certificate from a Chow target

This direction characterizes the exact strength of the certificate; it
is not a method of supplying an unknown Hodge cycle.

Assume alpha has a Chow preimage. Then gamma does also on Y. Choose
integral codimension-p subvarieties Z_i of Y and integers a_i, m>0 such
that sum a_i cl(Z_i)=m gamma. Pull them back by q to W_i in J. These are
proper algebraic closed sets; their flat pullback cycle classes give
q^*cl(Z_i). Choose a nonzero f_0 in the product of their defining ideals
in O(J). The finite union is proper; O(J) is a domain. Since the anchor
is nonzero, a nonempty support can be used and f_0 is nonconstant.

For a small nonzero lambda in C put D=1+lambda f_0. Choose it so that
|lambda f_0|<1/2 on K AND the fiber f_0=−1/lambda is smooth and nonempty.
Such choices exist: a nonconstant map from the smooth integral J to A^1
has nonempty smooth fibers over a nonempty Zariski open of A^1 by
constructibility and generic smoothness in characteristic zero. Thus the
excluded values are finite. A prime component of that smooth fiber
has valuation 1 on D, proving D nonsquare in C(J). This establishes an
integral double cover, with no rational selection of its two sheets.

The W_i lie in U where D=1. Their inverse images in V split exactly as
W_i^+, W_i^−, each mapped isomorphically onto W_i by f. Define in K0(V)
(using smooth affine V, so coherent classes have projective resolutions)

    v = sum a_i ([O_{W_i^+}] − [O_{W_i^−}]).

The exact finite-module pushforward of each pair is equal, so
f_*v=0 in K0(U), with no use of numerical equivalence. On the analytic
K_+ sheet, ch_p(v)=m gamma: the minus supports are disjoint from K_+
and the plus supports coincide locally with W_i under f. The leading
Chern character of a codimension-p structure sheaf is its fundamental
cycle, and on the other sheet the sign is reversed.

Write v=[E_0]−[G_0] with vector bundles represented by finite projective
modules. As V is affine, G_0 has a complement G_1 with G_0+G_1 trivial
of rank k. Thus E=E_0+G_1 is an actual vector bundle satisfying

    [E] = v + [O_V^k],       [f_* E] = [O_U^{2k}].

The second identity uses that O_V as an O_U-module is free on {1,t}.
An equality of finite projective classes in K0 of the affine U gives
stable isomorphism after adding a projective module; complementing
that module inside a free module gives f_*E stably free. Make the
added free rank even (add one further trivial summand if necessary),
say 2ell. Replacing E by E + O_V^ell makes f_*E actually free. None of
these trivial summands changes the positive-degree Chern character
on a sheet. Over U, f_* of a vector bundle is again a vector bundle.

Choose a free basis for f_*E. Multiplication by t defines a regular
matrix S in that basis. It satisfies S^2=D I. Over the generic point,
E has rank r over the quadratic field C(J)(t), so its multiplication
matrix has characteristic polynomial (z^2−D)^r; tr(S)=0. On V, the
idempotent (I+S/t)/2 cuts out E itself (the base change decomposition
f^*f_*E = E + sigma^*E). This proves the certificate including the
prescribed ch_p, and completes the converse.

## 4. Uniformity of the cover across every degree on a fixed X

Use the same Y=X x P^n, J and K for each p=1,...,n. The rational
algebraic-image subspaces A^p(X) are finite dimensional. Choose actual
cycles representing a basis of each A^p, and the anchor cycles h^p.
Taking the product of the finitely many support ideals in §3 gives a
single f_0 and one nonsquare D close to 1 on K. The construction of
§3 works individually for every basis target with this SAME D.
Thus the actual algebraic image in every degree can be recovered from
one quadratic world by a finite collection of matrices. This statement
is existential in the algebraic basis; it does not compute that basis.

## 5. Approximation and the true obstruction

The October 24 alpha-selected polynomial spectral record supplies the
analytic starting point for ANY rational even alpha. More explicitly,
rational topological K-theory Chern character on the compact finite CW
Y permits a virtual rank-zero class whose only positive-degree Chern
character is m gamma, for some m>0. Add a complement to the negative
bundle to represent it as E−trivial. Take a complement E' to E and
stabilize both ranks to the same r by trivial summands, preserving
ch(E') in positive degree as −ch(E). Pull back to Stein J. Oka–Grauert
realizes the splitting by a holomorphic projector P on a trivial bundle,
using the holomorphic triviality of the topologically trivial sum.
Write H=2P−I and M=max(1,sup_K ||H||).

If a regular S with S^2=D I on a Zariski open containing K is within
      delta < 1/(32 M^3)
of H on K in the operator norm, then |D−1|<=delta(2M+delta)<1/2.
The principal root t=sqrt(D) has |t|>1/sqrt(2) and |t−1|<=|D−1|.
For P_S=(I+S/t)/2 on K, we have

    ||P_S−P|| <= (delta + M |D−1|)/(2 |t|)
              <= (1+3 M^2)delta/sqrt(2).

Hence ||(P_S−P)(2P−I)||<1. The map

    U_c = P_S P + (I−P_S)(I−P)
        = I+(P_S−P)(2P−I)

is invertible and satisfies P_S U_c=U_c P. This guarantees the same
positive eigenspace topological class, including m gamma. If D is a
rational square already, normality ensures its root is regular and
invertible over the open where D is a unit; we have an actual algebraic
projector (or the same split double-cover return). If D or S is given
only on a Zariski open containing K, the closure argument of §2 still
works. The sufficient condition is therefore exact scalar-square
algebraic approximation, not approximation of matrix entries alone.

A Hodge-insensitive approximation theorem for this scalar-square cone
is FALSE. On X=E x E for E=C/(Z+i Z), use rational coordinates a_j=dx_j,
b_j=dy_j and alpha=a_1 wedge a_2−b_1 wedge b_2. This is the nonzero
real part of dz_1 wedge dz_2, hence has type (2,0)+(0,2), not (1,1).
The analytic H exists as above, but a scalar-square approximate S
within the given norm threshold would, by §2, give a divisor cycle
with this non-(1,1) class. Thus common-column/defect approximation
must use genuine Hodge-type information to be a universal proof.

## 6. Why an automatic polynomial dilation loses the target

For an arbitrary square matrix Q over any commutative ring and scalar D,
the tempting defect-correcting construction

    S = [[Q, D I-Q^2], [I, -Q]]

satisfies S^2=D I and trace zero without a single assumption on Q.
But on t^2=D with t invertible, the positive eigenspace is exactly

    { ((Q+t I)y, y) : y arbitrary }.

Projection to the lower block is a global algebraic trivialization,
so every positive-degree Chern character vanishes. The analogous
construction with an invertible commuting off-diagonal block has the
same defect. Thus the dilation does not even preserve a known nonzero
algebraic target. Exact Wolfram checks of these identities and the
anchor coefficient are in the companion .wl file.

If the analytic starting ch is pure in degree p, the formal Chern
series of E is exp((-1)^(p−1)(p−1)!m gamma u^p). Its c_{2p} is
((p−1)!m)^2 gamma^2/2. For alpha nonzero, gamma^2 is nonzero by the
anchor pushforward calculation. Thus rank E>=2p (and similarly for
E'), so a 2-by-2 scalar-square matrix cannot represent this pure
starting data. Rank expansion alone cannot fix the trivial dilation.

## 7. Recover the certificate from coupled polynomial spectral clusters

This bridges the earlier polynomial approximation construction without
requiring the approximate matrix Q itself to satisfy a quadratic equation.
Use U,V,D,t as in §1, with rings R=O(U), B=R[t]/(t^2−D). Let Q be any
2r-by-2r matrix over R. Suppose its characteristic polynomial factors

over B as g_+ g_−, with monic degree-r factors g_−=sigma(g_+) and with
resultant a unit in B. (A resultant merely nonzero over K suffices after
shrinking U by its norm; localization and closure apply as before.)
Assume on the positive core sheet g_+ selects the entire eigencluster
of Q near +1 and g_− selects the one near −1. Internal eigenvalue
collisions in either factor are permitted.

By Bezout over B choose u,v with u g_+ + v g_−=1. Put

    P = v(Q) g_−(Q).

The factors commute, and Cayley–Hamilton gives g_+(Q)g_−(Q)=0.
The Chinese remainder relation makes P idempotent, reducing to 1
modulo g_+ and to 0 modulo g_−. This also shows that P is independent
of the Bezout pair, and that sigma(P)=I−P. Its image is the full
selected generalized eigenspace, of rank r (check on each geometric
fiber using the coprime factors). Consequently

    S = t(2P−I)

is invariant under sigma, so its matrix entries belong to R. It satisfies
S^2=D I, tr S=0, and has the required eigenbundle whenever the initial
Q has the target Chern character on its separated cluster. Thus a
quadratic conjugate factorization, even with higher-degree factors,
gives the exact new return. Conversely a scalar-square S already has
the factors (z−t)^r and (z+t)^r. This is an algebraic cluster condition,
not the analytic Riesz splitting, and not a claim that a general Q
admits it. Wolfram verified the exact degree-two factor example
g_±=(z∓t)^2−u: resultant 16 t^2(t^2−u), idempotency, deck invariance,
scalar square and trace zero. This checks the CRT algebra, not target
Chern topology, since the companion realization is free. It avoids the full symmetric-group averaging obstruction
from the November 3 selected-cluster transfer derivation.

There is a necessary MODULE distinction that rules out a tempting
solution by simply prescribing the characteristic polynomial. Suppose
Q is a global companion matrix, or more generally the R[z]-module
R^{2r} on which z acts as Q has a cyclic generator on a Zariski
neighborhood containing K. Then this module is R[z]/(g_+g_−) (over that
neighborhood); the change of scalars to B and Chinese remainder
splitting make im P the free B-module B[z]/(g_+) of rank r. Hence
ch_p(im P)=0, and the desired class m gamma cannot occur. For a cyclic
generator, the powers 1,z,...,z^(2r−1) map onto the module, so the
square matrix of these generators is invertible; Cayley–Hamilton gives
the displayed presentation. Therefore it is not enough to enforce
quadratic Galois grouping of the eigenvalues: the corresponding
spectral module must have nontrivial bundle topology on K. In particular,
a companion realization of a fitted characteristic polynomial can never
supply even the nonzero anchor h^p.

The nonsplit support construction in §3 achieves that nontriviality
using actual algebraic support cycles. Producing it from Hodge type
alone is the genuinely independent problem.

## 8. Exact one-function world: anti-source equals the support return

There is a useful fully computable geometric version of the coupled
world. Let J0 be smooth affine integral, f0 a nonzero nonunit regular
function, W=V(f0) a nonempty effective Cartier divisor (possibly singular),
and introduce an auxiliary
affine coordinate y. On J0 x A^1 take the nonsquare D=1+f0 y, and let

    V = {t^2=1+f0(x)y, t != 0}.

Nonsquareness follows already at the generic point of J0 since D is
linear in y and has a simple zero over C(J0). The projection to the
open D!=0 is finite etale, so V is smooth. The deck sigma acts by −t.
The two algebraic maps s_+,s_-:J0->V are x -> (x,0,±1). On
J0\W the cover V is (J0\W) x G_m via (x,t), since y=(t^2−1)/f0.
Over W it has the two closed divisor sheets W^±=W x A^1 with t=±1.
The maps s_± meet their own W sheet transversely and avoid the other.

**Claim.** For p>=1, the image of the anti-invariant rational Chow
subspace CH^p(V)_Q^− under s_+^* is exactly

    i_* CH^{p−1}(W)_Q  inside CH^p(J0)_Q,

where i:W->J0 is the inclusion and CH^{p−1}(W) means the cycle group
with dimension dim(W)−p+1 if W is singular. This class is the difference readout
(up to the factor 2), not an assumption of nontrivial coupling.

Proof: on V above J0\W, Chow homotopy invariance and localization
for the trivial A^1-bundle give CH^*( (J0\W) x G_m )=CH^*(J0\W).
The deck involution acts trivially on that group. An anti-invariant
class restricts to zero there (rational coefficients), so Chow
localization writes it as a sum of pushforwards from W^+ and W^−.
Their Chow groups are those of W, by affine-line invariance. Averaging
with (1−sigma^*)/2 shows that the anti-invariant subspace is generated
by j_{+*}pr^* b−j_{-*}pr^* b for b in CH^{p−1}(W)_Q. Transverse
refined pullback along s_+ then sends this difference to i_*b, as
claimed. This is valid even for singular W: on the plus neighborhood
where t+1 is a unit the section is y=0, since t−1=f0 y/(t+1).
Intersection with W^+ is the zero section of its affine-line bundle,
so the refined pullback has no extra Tor corrections. The cycle
formulation does not require a Chow-ring multiplication on W.

The same support restriction holds in Betti cohomology without assuming
W smooth: on J0\W the two sections are homotopic via any path in
G_m from +1 to −1, with y determined by (t^2−1)/f0. An anti-class
has opposite restrictions and consequently vanishes there. Thus a
trivial new world coordinate does not by itself synthesize new primitive
geometry. It returns precisely the available divisor-supported cycles. This ties the quadratic algebraic recipe to the
previous nodal localization/canonical-support route; a nontrivial
primitive target must already be localized to suitable geometry or
arise from more general coupled branch data.

## 9. Exact topological comparison and holomorphic scalar-square lift

For the same one-function world in §8, let H^k denote rational singular
cohomology of analytic spaces, cohomology with supports H^k_W(J0)
being relative cohomology H^k(J0,J0\W). For every k the image of
H^k(V)^− under s_+^* is exactly

    ker(H^k(J0) -> H^k(J0\W)).                         (A)

The necessary inclusion was proved in §8. Conversely take any class
on the right, lifted to H^k_W(J0) by the exact sequence for the pair.
Define a neighborhood of W^+ in V above |f0(x)y|<1/2 using the
principal root t=sqrt(1+f0 y). This neighborhood is analytically
isomorphic to {(x,y): |f0(x)y|<1/2} in J0 x A^1. The latter retracts
along y -> u y, 0<=u<=1, to J0, preserving W x A^1 and its complement.
By excision for supports and this pair homotopy equivalence, the
support class lifts to H^k_{W^+}(V), with s_+^* equal to the given
support lift. Its image c in H^k(V) pulls back to the original class on
s_+, and to zero on s_- (which avoids W^+). Then c−sigma^*c is anti
and has exactly the requested plus-section restriction. This proves (A)
without smoothness of W and without HC.

The same proof works with a global projective base X and an arbitrary
algebraic divisor W on it: use the total space of L^{-1} for the y
coordinate, where f0 is replaced by the section of L defining W.
Off W the section trivializes L; over W each sheet is the restriction
of the line bundle. Thus a genuine anti-class on this quadratic world
is an *exact* topological certificate of coniveau-one support, not
merely a numerical localization rank. There is no assertion that every
primitive Hodge class has such support in a chosen W.

Now return to smooth affine J0, U=(J0 x A^1)[D^{-1}], and its smooth
affine double cover V. Given a positive even degree class beta in
H^{2p}(J0,Q) lying in the kernel (A), we can construct an exact
**holomorphic** scalar-square matrix on U with the same algebraic D,
whose plus-section eigenbundle has ch_p=m beta. Indeed, take the pure
degree anti-class c constructed in (A). The rational topological
K-theory Chern character of finite-CW-type V is an isomorphism.
Choose a virtual integral topological K class w with ch(w)=m0 c
for m0>0 (all other degrees zero). Replace w by w−sigma^*w, so its
Chern character becomes 2m0 c, and its finite-cover K-theory transfer
is exactly zero in integral K0 (not merely rationally). On a finite
CW type space any finite-rank bundle has a finite-rank complement in
a trivial bundle. As in §3, convert this difference to an actual
bundle E with trivial stable transfer and stabilize with trivial
bundles on V until f_*E is topologically trivial on U. Here transfer
is the topological direct sum over the finite cover, and f_* of a
trivial rank-one bundle is itself trivial because the cover is the
analytic realization of the free algebra on {1,t}.

Oka–Grauert on the Stein V supplies a holomorphic E with that topology;
Oka–Grauert on U makes its holomorphic direct image f_*E trivial.
Multiplication by t then supplies a holomorphic S satisfying S^2=D I
and tr S=0, with the required plus-section Chern character. This is
an exact identity with a regular algebraic D but holomorphic matrix
entries. It is not an algebraic certificate. In particular comparison
(A) offers a precise bridge between the branch's singular-hyperplane
localization and its spectral-world algebraization routes. The
remaining algebraization of the holomorphic E is not implied by Oka.

## 10. Hodge-type use: holomorphic one-function lift plus dimension descent

There is a direct connection to an earlier GST primitive-middle route
which does not require algebraizing the entire holomorphic spectral matrix.
Let X be smooth connected projective n-fold, W any proper divisor on X,
and alpha a rational Hodge class of codimension p. Form the one-function
world with W's defining line-bundle section, and pull it back along a
Jouanolou torsor J0->X. The total line bundle over affine J0 is affine,
so the holomorphic construction in §9 applies unchanged. The affine
bundle equivalences hold on X and on X\W. Hence the following are
equivalent:

* alpha restricts to zero on X\W;
* on this specific pulled-back quadratic world, there exists an anti-deck
  rational class restricting to q^*alpha on the plus section;
* for some m!=0 there is an exact holomorphic scalar-square S on the
  principal open D!=0 whose plus-section degree-2p Chern character is
  m q^*alpha (it suffices to check on the compact core).

The first equivalence is (A); the second follows from the K0/Oka
construction and, in the reverse direction, from the complementary
eigenspace identity. This equivalence is topological/holomorphic; it
contains no assertion that the entries are regular algebraic.

**Dimension-descent theorem.** If HC is established in all dimensions
<n, then any of these three conditions implies that alpha is algebraic
on X. In codimension p=2 this implication is unconditional (only
lower-dimensional divisor Hodge classes are needed).

To verify the statement even for singular W, put k=2n−2p. Poincare
and Borel–Moore duality, and the localization sequence, identify a
class supported on W with an image in H_k(X) of H_k(W). With rational
mixed Hodge structures the target H_k(X) is pure of weight −k.
Strictness gives a preimage in the weight −k part of H_k(W). This
weight piece is generated by images from smooth projective resolutions
of strata of W: for a proper resolution T->W an isomorphism off a
closed smaller-dimensional S, the proper modification sequence has

    H_k(T) + H_k(S) -> H_k(W) -> H_{k−1}(T x_W S).

The last term has weights >=−k+1, since it is the homology of a proper
variety. Strictness therefore gives surjectivity on weight −k from
the first two terms; resolve S and recurse on dimension. Reducible W
can be handled by resolving each component, taking S to include
intersections and the singular locus. Dimension drops strictly and
all eventual smooth projective sources have dimension <n. Their
homology H_k is pure, and its image in H_k(X) is a pure polarizable
Hodge substructure. By semisimplicity of rational polarizable Hodge
structures, a rational Hodge homology class in the image has a rational
Hodge lift of the same type in the direct sum of these H_k groups.
For a source T of dimension d≤n−1 this is, by Poincare duality, a
rational Hodge class in codimension d−(n−p)≤p−1 (if this integer
is negative the source group is zero). Apply HC in dimension d and
proper-push the resulting algebraic cycles to X. Their sum has
canonical class alpha. For p=2, the source codimensions are only 0
and 1, so connected-component cycles and Lefschetz (1,1) suffice.

Thus a universal proof could alternatively construct the HOLomorphic
quadratic-world certificate for a suitable algebraic divisor W on
arbitrary X, using Hodge type and the GST localization laws. Unlike §1,
this approach would not need to algebraize S itself. But finding such
a divisor W for every rational higher Hodge class is precisely the
independent coniveau-one problem; the universal statement is not
established by the comparison or by the known affine thimble ranks.

## 11. Weaker detector sufficient for the full inductive GST landing

The prescribed-class holomorphic matrix in §10 can be weakened even
further. Fix X of dimension n, 1<=p<=n/2, and the rational Hodge space
H_p. Set B(a,b)=integral_X a b h_X^{n−2p} for an ample h_X.
This pairing is nondegenerate on H_p by the rational Lefschetz
decomposition: its primitive rational (p-j,p-j) summands (multiplied
by h_X^j) are mutually orthogonal and each restricted form is definite
up to its Hodge–Riemann sign. The Lefschetz decomposition respects
the rational Hodge subspace. Let A_p be the actual algebraic subspace.
If A_p is proper, its B-orthogonal in H_p contains a nonzero alpha
(no positive-definiteness of A_p is needed).

It suffices to find ANY algebraic divisor W (including singular ones)
and ANY topological anti-class c in H^{2p} of its one-function world
(not necessarily Hodge and not necessarily alpha itself), with

    B(alpha,s_+^* c) != 0.                                  (B)

By §9, s_+^*c is in the support image L_W=ker(H^{2p}(X)->
H^{2p}(X\W)). This is a pure rational Hodge substructure by mixed
Hodge functoriality and strictness. Since alpha and h_X are rational
Hodge, B(alpha,-) on L_W is a morphism to the rational Tate structure
Q(−p), nonzero by (B). Polarizable pure Hodge semisimplicity provides
an actual rational (p,p) beta in L_W with B(alpha,beta)!=0. By §10 and
inductive HC in lower dimensions, beta is an actual algebraic class.
This contradicts alpha being orthogonal to A_p. In codimension two,
the algebraicity of beta here requires only Lefschetz (1,1).

Consequently a universal proof of the detector (B) for every nonzero
orthogonal Hodge residual, on arbitrary X, implies all A_p=H_p by
induction on dimension for p<=n/2. For p>n/2 Hard Lefschetz identifies
H_p with h_X^{2p−n} H_{n−p}; multiplication by the ample class is
algebraic. The strict converse then supplies GST's original realized
word. The detector need not reproduce alpha and need not be an
algebraic matrix, so this is the less restrictive way to connect
GST's localization attempt to the spectral world. The hard universal
localization coupling (B) remains an independent requirement.

## 12. Exact relation to the existing GST landing

For any actual canonical Hodge family, the theorem gives a sufficient
source condition on every rational (p,p) class including primitive
ones. The degree-zero case is generated by connected components.
If every such class admitted the certificate, §2 would supply actual
original-X rational cycles; the existing
[universal strict converse](universal-strict-converse.md) then constructs
individually realized native correspondence letters and the cyclic word
for the canonical cycle data. This feeds precisely the existing
`GSTHodgeProofSpine.GSTHypothesis`, then `stage2G_of_GST` and
`closeFamily`. That conditional theorem is untouched.

Research status: §§2–11 are independent mathematical deductions using
Chow localization, affine bundle invariance, finite etale transfer,
leading Chern characters, affine projective-module K0, rational
topological K theory and Oka–Grauert. No new geometric axiom or Lean
theorem is asserted. The remaining independent construction is an
actual scalar-square matrix retaining the prescribed Hodge eigenspace
for all X,p,alpha. Its existence is equivalent to the cycle assertion,
not a logical shortcut around it. The converse in §3 cannot be used to
pretend that an unknown alpha has already been realized.
