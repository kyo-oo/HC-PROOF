# The GST thimble-to-source route: exact singular-hyperplane return

This continues the owner's November 13 derivation
GST_20261113_alpha_global_thimble_survival_node_localization.tex.
Its primitive carry, smooth-cut death, and global thimble survival
remain unchanged. The following supplies a precise geometric return
once a nonzero restriction on a genuine singular cut is constructed.

## 1. Exact primitive detection by a resolved singular hyperplane

Let X be smooth projective of dimension 2p, p>=2, and let P be the
rational primitive middle Hodge space of weight (p,p). For an integral
projective hyperplane section D in a sufficiently high ample embedding,
write i:D->X, take a projective resolution r:Y->D, and put f=i r.
Assume the rational Hodge conjecture in codimension p-1 on this
smooth (2p-1)-fold Y. Then for every alpha in P,

  i^* alpha != 0  iff  f^* alpha != 0
                  iff  some rational cycle z in CH^(p-1)(Y)_Q
                       has integral_Y f^*alpha cl(z) != 0.

Proof of the first equivalence: the mixed Hodge structure on
H^(2p)(D,Q) has weights <=2p, and pullback to a smooth projective
resolution is injective on Gr^W_(2p). This last property also follows
from a smooth proper hyperresolution of D: its degree-zero term
contains Y, and the weight-2p edge map is injective into H^(2p)(Y).
The image of the pure weight-2p Hodge structure H^(2p)(X,Q) is pure
of weight 2p by strictness of morphisms. Hence its intersection with
W_(2p-1) is zero. A nonzero restriction survives in the resolution.

For the second equivalence, f^*alpha is a nonzero rational Hodge
class of degree 2p. Poincare duality and polarizable Hodge structures
give perfect pairing between rational Hodge classes of complementary
degrees on Y; its complex dimension is 2p-1. There is therefore
a rational (p-1,p-1) class beta with nonzero pairing with f^*alpha.
The lower-dimensional Hodge input supplies the actual cycle z for
beta. The reverse implication is the projection formula.

The actual proper pushforward Z=f_*z is a codimension-p rational
cycle on the original X, and

  integral_X alpha cl(Z) = integral_Y f^*alpha cl(z) != 0.

Thus no independent primitive cycle-source problem remains AFTER
the genuine same-fiber detection step, provided the dimension
induction hypothesis holds. Importantly, a global thimble relation
in the affine complement is not yet an i^*alpha of this kind.
This argument cannot infer nonzero restriction from local analytic
node coefficients or from a formal GST event.

In dimension four (p=2) the lower-dimensional input is just
Lefschetz (1,1) on the smooth threefold resolution, so it is
unconditional. Any successful singular-cut detection of a Weil
direction then gives an actual codimension-two source on the fourfold.

## 2. A single-cut universal induction criterion

Fix X and p as above and assume Hodge algebraicity in all weights on
smooth projective varieties of smaller dimension. Then the following
are equivalent:

(A) every rational primitive middle Hodge class on X is algebraic;
(B) for some integral normal high-degree hyperplane D, the map
    i^*:P -> H^(2p)(D,Q) is injective;
(C) for every nonzero alpha in P there is such a D with i^*alpha != 0.

(A) implies (B): choose a finite rational Hodge basis a_1,...,a_s
of P. The polarization on primitive middle classes is definite
up to the sign (-1)^p, so its matrix on this basis is nondegenerate.
Under (A), write each basis class as a finite rational cycle.
The union B of their supports is a proper algebraic subset of
dimension p, possibly empty if P=0. For high k, I_B(k) is globally
generated, and a general degree-k divisor containing B is integral
and smooth off B (Bertini, since the linear system is birational off
its base). It is smooth at every generic point of every p-dimensional
component of the reduced B: the full conormal system is available
at the generic smooth locus, and the condition that all first
normal derivatives vanish is proper. Thus its singular locus has
dimension at most p-1, codimension at least p>=2 in D.
As a hypersurface in smooth X, D is Cohen-Macaulay and hence S2;
regularity in codimension one gives normality by Serre R1+S2.

Any alpha restricting to zero on D pairs to zero with each cycle
supported in D, by naturality of cap product and proper pushforward
of its fundamental homology classes. In particular it is orthogonal
to every a_j. Nondegeneracy on P implies alpha=0. Hence one integral
normal D suffices for the entire finite Hodge space.

(B) implies (C) directly.

(C) implies (A): let A be the span of primitive projections of all
actual codimension-p cycles. Primitive projection is algebraic
under the dimension induction hypothesis: the nonprimitive
summand has the form h gamma, with gamma a rational Hodge class in
H^(2p-2)(X). Rather than assume an inverse Lefschetz correspondence
on X, use a smooth hyperplane H: weak Lefschetz identifies
H^(2p-2)(X) with H^(2p-2)(H), and the class h gamma is the push of
gamma|_H, which is algebraic by the lower-dimensional Hodge input.
In particular subtracting the nonprimitive summand from any cycle
class remains algebraic.

If A is proper, the nondegenerate (definite up to sign) primitive
pairing yields a nonzero rational alpha in its orthogonal complement.
By (C) find a detecting D. Section 1 constructs an actual cycle Z
with nonzero alpha-period. Since alpha pairs to zero with h gamma,
the primitive projection of cl(Z) has that same nonzero period.
It belongs to A, contradiction. Therefore A=P, and all primitive
Hodge classes are algebraic.

This is an exact criterion in the middle degree given the stipulated
lower-dimensional Hodge input. One must NOT combine it naively with
projective primitive carry and dimension induction: projective carry
can increase dimension, so that argument could be circular. The
following codimension induction avoids that problem.

## 3. Universal codimension induction: no dimension-increase cycle

Let X have ANY dimension n and let 2<=p<n. For this section assume
Hodge algebraicity in codimension p-1 on all smooth projective
varieties, regardless of dimension. Put

    W=H^(2p)(X,Q) intersect H^(p,p)(X),
    Wdual=H^(2n-2p)(X,Q) intersect H^(n-p,n-p)(X).

The pairing between W and Wdual is perfect by Poincare duality and
semisimplicity of rational polarizable Hodge structures. The following
three conditions are equivalent:

(A') W is generated by actual algebraic codimension-p classes.
(B') A single integral normal high-degree hyperplane D has injective
     restriction on Wdual.
(C') Each nonzero alpha in Wdual has a nonzero restriction to at
     least one such D.

Proof. The argument (A)->(B) in section 2 works verbatim with the
finite algebraic basis of W and perfect complementary pairing. Its
base locus now has dimension n-p, and the same generic smoothness
argument gives singular locus of dimension <= n-p-1, codimension
>= p >= 2 on D, so D is integral normal. (B')->(C') is immediate.

For (C')->(A'), choose a nonzero alpha in the annihilator of the
algebraic image if that image is proper. By (C') pick D detecting
alpha, and let f:Y->X be its resolved inclusion. The mixed-Hodge
weight argument of section 1, with 2n-2p in place of 2p, gives
f^*alpha != 0. Its complementary rational Hodge degree on Y is

    2(n-1) - (2n-2p) = 2(p-1).

The codimension p-1 induction hypothesis supplies an actual z
with nonzero pairing. Its proper push to X is an actual
codimension-p cycle with nonzero alpha-period, contradiction.

Now if p>n/2, a smooth hyperplane already detects Wdual: its degree
2n-2p<n is in the weak-Lefschetz injection range. Hence no special
geometry is needed in this range. For 2<=p<=n/2, reduce the
annihilator to the primitive sector as follows. Write L for cup
with an ample h. Under the codimension induction hypothesis,
the entire subspace L Hdg^(p-1)(X) in W is algebraic.
Every alpha annihilating actual cycle classes annihilates this
subspace. Perfect complementary pairing then implies L alpha=0
(the nonzero class L alpha would have a complementary rational
Hodge class of codimension p-1). By hard Lefschetz,

    alpha = L^(n-2p) gamma,
    gamma in Hdg^p(X), L^(n-2p+1) gamma = 0.

So gamma is primitive. The genuine new source target is:

    for each nonzero primitive rational gamma of degree 2p,
    find integral normal ample D with
    i^*(L^(n-2p) gamma) != 0.

If this is established for every n and every 2<=p<=n/2,
codimension induction starting with the ordinary divisor theorem
p=1 gives Hodge algebraicity for all X, all p. The induction never
increases the codimension being proved: the resolved-cut witness
always comes from codimension p-1, even when X has large dimension.
For p=n the point class is algebraic on each connected component.
The strict same-X converse then gives the original universal
GSTHypothesis mathematically. Conversely, universal GST through its
original landing gives (A') and thus (B') and the stated primitive
detection. This is a full equivalence at the mathematical level,
not an unconditional construction of the detecting hyperplane.

## 4. Where to attack the construction

For smooth D the owner's earlier primitive-death proof shows
i^*|_P=0. The necessary new mechanism is therefore a genuinely
singular hyperplane, with one common detection map for all primitive
directions. Neither weak Lefschetz for smooth divisors, generic
controlled-excess cuts through known centers, nor the scalar
Picard-Lefschetz relations alone supply this injection.

This is a codimension-inductive formulation of the singular-hyperplane
route related to Thomas's nodal criterion; only the exact deduction
above is asserted. In particular no theorem producing the required
singular cut from arbitrary global thimbles is claimed. The test is
an actual restriction of canonical Betti classes, not an abstract
matrix with the right rank or a pre-assumed target Chow lift.

## 5. Finite-stratum rank test at each degree, and exact eventual stabilization

Continue with the codimension p-1 induction hypothesis. Let A_p be
the rational algebraic image in W and A_p^ann its annihilator in
Wdual. For degree k, let B_k be the integral normal locus in
|O_X(kh)|, and put

    K_k = intersection_(D in B_k) ker(i_D^* | Wdual).

For fixed k this intersection is a finite one in a geometrically
meaningful sense, without assuming finiteness of possible equations.
The universal projective hyperplane family pi over B_k has a
constructible sheaf R^(2n-2p) pi_* Q. Stratify the parameter space
into finitely many connected algebraic strata on which this is a
local system. The pullback from X gives a morphism from the
constant system Wdual to this sheaf. On each connected stratum,
parallel transport identifies all resulting linear maps on
Wdual, so their kernels are identical. One representative
per stratum therefore suffices to compute K_k in principle.
This is an exact topological rank test, not an enumeration of
finitely many points in an unrestricted real parameter space.

There is also eventual stabilization, even if no universal
algebraicity assumption is supplied. Each alpha in A_p^ann must
restrict to zero on every D by the resolved-source return
(section 3); otherwise we obtain an actual detecting cycle,
contradicting the annihilator. Hence A_p^ann is contained in K_k
for every k.

Choose a finite actual algebraic basis of A_p, and let B be the
union of the supports of its cycle representatives. The Bertini
construction in section 2 gives, for every sufficiently large
k, an integral normal hypersurface D_k containing B. Its restriction
kernel is contained in A_p^ann by pairing with these basis cycles.
Together with the preceding containment,

    ker(i_Dk^* | Wdual) = K_k = A_p^ann   for every k >= k0.

Thus the maximum rank of actual singular-hyperplane restriction
at every sufficiently high degree is exactly dim_Q A_p, and the
eventual joint-kernel test is exact. No need to prove monotonicity
of the rank in arbitrary small degrees. To finish GST using this
test, prove that the eventual kernel vanishes, or construct one
full-rank normal hyperplane in each original-X case.

Caution: k0 here depends on an existing basis of the algebraic
image, and this proof supplies no a priori degree bound in terms
of the input X alone. Finite-stratum testing and eventual
stabilization cannot convert an unknown stopping degree to a
universal proof. They do replace an infinite search within each
fixed degree with a finite rank criterion.

## 6. The sharp singular-locus dimension budget

Let 2<=p<=n/2, r=n-2p, d=n-1, and
alpha=L^r gamma for a primitive gamma. Thus L alpha=0.
If an integral normal hypersurface D detects alpha, then

    dim Sing(D) >= r.

Proof, using the intersection complex with the usual perverse
normalization. Since D is a pure local complete intersection,
Q_D[d] is perverse. The canonical map Q_D[d] -> IC_D restricts
to the identity on its regular part; it is epimorphic in the
perverse category since IC_D is simple for integral D.
Write K for the perverse kernel. It is supported on Sing(D).
If s=dim Sing(D), then proper cohomology of K vanishes outside
degrees [-s,s], by the cohomological bounds for a perverse sheaf
with support of dimension s. The exact triangle gives

    H^(j-d)(D,K) -> H^j(D,Q) -> IH^j(D,Q)
                      -> H^(j-d+1)(D,K).

Consequently ordinary and intersection cohomology agree in
both complementary degrees

    k=2n-2p=d+1+r,  l=2p-2=d-1-r

whenever s<r: both adjacent K groups are then outside [-s,s].
For smooth D they agree in all degrees.

By weak Lefschetz for a projective ample lci hypersurface in
smooth X, H^l(X,Q)->H^l(D,Q) is an isomorphism since l<d.
Intersection Poincare duality pairs IH^k(D) perfectly with
IH^l(D). Under the above comparison isomorphisms its pairing
on ordinary classes is evaluation of the ordinary cup product
on the fundamental class of D. This compatibility follows from
the canonical constant-complex to intersection-complex map
and its Verdier dual (the fundamental class morphism).
Thus for every beta in H^l(X,Q),

    pair_IH(i^*alpha,i^*beta)=integral_D i^*(alpha beta)
        = integral_X alpha beta [D] = 0,

since [D] is a multiple of h and L alpha=0.
These i^*beta span the entire complementary IH^l(D),
so nondegeneracy makes the IH image of i^*alpha zero.
The comparison in degree k is injective, so i^*alpha=0.
Contradiction.

In particular isolated nodal hyperplanes cannot be the required
universal mechanism for nonmiddle codimension p<n/2. Their
singular-locus dimension is 0, whereas r>0. The original middle
thimble route may use nodes when r=0, but the codimension
induction needs higher-dimensional singular strata in general.
This proof uses lci perversity and intersection duality, not
a conjectural inverse Lefschetz correspondence.

## 7. Sharpness with an explicit genuine variety and source

For EACH n>=2p and p>=2 take X=P^p x P^(n-p), write a,b for
the two hyperplane classes and h=a+b. Let Z={point} x P^(n-p),
so cl(Z)=a^p. Set

    alpha=sum_(j=0)^p (-1)^j a^j b^(n-p-j).

Every term is rational algebraic Hodge. Multiplication
telescopes to b^(n-p+1)+(-1)^p a^(p+1)b^(n-2p)=0.
Thus alpha is a nonzero complementary primitive class, of the
form h^r gamma by hard Lefschetz. Its actual period is

    integral_X alpha a^p = integral_X a^p b^(n-p) = 1.

For every sufficiently large k, take a general divisor D of
bidegree (k,k) containing Z. It is smooth off Z and integral by
Bertini. Along Z its first normal derivative is a general
section of N*_(Z/X) tensor O_X(k,k)|Z = O_Z(k)^p, because
the fiber's conormal is trivial and the full system of such
sections is available from the bidegree equations.

Consequently its singular locus is the transverse common zero
locus of p general degree-k forms on P^(n-p), of pure dimension
n-2p=r and degree k^p. It is nonempty and smooth as a complete
intersection (a finite reduced set when n=2p). Since it has
codimension 2p-1>=3 on D, D is normal by R1+S2.
Locally use p normal coordinates u_i and p independent
derivative coordinates v_i at the singular stratum. The equation
can be written sum_i u_i v_i=0, taking v_i as the actual local
coefficients of an expression in the ideal (u_1,...,u_p).
The Jacobian of these 2p local coordinates has full rank
by transversality. Hence the transverse singularity is an ordinary
double point of complex dimension 2p-1, times a smooth r-stratum.

Since Z is contained in D, zero restriction of alpha to D would
force integral_Z alpha=0, contradicting the explicit period 1.
Thus this construction attains exactly the lower bound on singular
locus dimension in every allowed pair (n,p). For instance n=7,p=2,
k=3 gives a transverse threefold node along a smooth
3-dimensional complete intersection of degree 9.

The calculation identifies the right singularity dimension and
a realizable normal geometry. In arbitrary X the same construction
through a known smooth codimension-p source has expected singular
dimension r, but it cannot be invoked without finding that source
or an independently justified singular hyperplane. The example
does not assume an unknown algebraic primitive class.
