# GST stable-base-locus localization and the exact nodal center

Target unchanged: `GSTHodgeProofSpine.GSTHypothesis` on canonical data.
Continuation of quadratic-world and nodal relative-monodromy localization.
The theorem below works for actual smooth projective varieties in every
dimension. It identifies the algebraic support that a successful nodal
packet must produce; its construction from every arbitrary Hodge residual
is not assumed. Geometric proofs use classical decomposition, Lefschetz,
cycle and blowup theorems; no new axioms in the GST proof spine.

## 1. Free-divisor kernel theorem (all degrees)

Let B be a smooth projective complex variety, L a globally generated
line bundle, T a smooth member of |L|, and a in H^j(B,Q). Then

    a|_T = 0  iff  c1(L) a = 0.                             (1)

The implication from left to right is Gysin and the projection formula.
The reverse is not the usual weak Lefschetz theorem for ample bundles;
L need not be ample, big, or define a semismall map.

Proof. Let f:B->Z be the projective morphism defined by |L| to its image
in projective space, A=O_Z(1). L=f^*A. If Z is a point, a general member
is empty, and the statement for smooth members is trivial. Otherwise
choose a general hyperplane H transverse to a Whitney stratification of
the projective pushforward K=Rf_*Q_B (shift it by dim B in applying the
decomposition theorem). It has smooth inverse image T by Bertini.
By the decomposition theorem for a proper algebraic morphism from
smooth B, K is a finite direct sum of shifted semisimple intersection
complexes P, each a pure polarizable Hodge module's underlying perverse
sheaf. Proper base change identifies K|_H with R(f|_T)_*Q_T. Cup with
c1(A) and restriction are natural in each derived summand, so it suffices
to prove the kernel identity in every hypercohomology degree q of P.

For q<0, hard Lefschetz for the pure polarizable summand on projective
Z makes cup c1(A):H^q(Z,P)->H^{q+2}(Z,P) injective. Thus there is no
nonzero kernel to test. For q>=0, the Gysin map

    G: H^q(H,i^*P) -> H^{q+2}(Z,P)

is injective. Indeed, transversality gives i^!P=i^*P[-2] (with the usual
Tate twist in the Hodge category), and makes G dual to restriction
H^{−q−2}(Z,DP)->H^{−q−2}(H,i^*DP) under Verdier duality. This restriction
is an isomorphism: Z\\H is affine, DP is perverse, and the restriction
triangle with compact supports on Z\\H plus Artin vanishing gives
isomorphism in all degrees <−1. Here −q−2<=−2. The Gysin composite with
restriction is cup c1(A) by the divisor projection formula. Injectivity
of G therefore gives the required kernel equality. Shift each direct
summand back; this treats every degree of K and proves (1) for general T.

For every smooth member of |L|, the same kernel identity follows because
the smooth-member locus is a nonempty Zariski open in a projective space,
thus analytically path connected. The universal smooth proper family
has a cohomology local system; restrictions of any fixed a from B
are flat sections. Zero at one fiber is zero on all. This also deals
with disconnected smooth members and avoids imposing transversality on
an arbitrarily chosen smooth member. If the smooth divisor is empty,
L is trivialized by its section and both sides vanish.

External inputs in (1): decomposition theorem, hard Lefschetz for
polarizable intersection cohomology / pure Hodge modules, Artin vanishing
for perverse sheaves on affine complex varieties, transverse Gysin and
Verdier duality. None of these is a Hodge-conjecture assumption.

## 2. Exact stable-base-locus theorem, without positivity of L

Let T now be any smooth effective divisor on smooth projective B, with
L=O_B(T), and let a in H^j(B,Q) satisfy c1(L)a=0. For EVERY k>=1 put
Z_k=Bs|L^k| (reduced support). The section defining kT shows Z_k⊂T.
Then

    a|_T=0  iff  a|_{Z_k}=0.                               (2)

In particular we can replace Z_k by the stable base locus B(L): the
closed sets Bs|L^(k!)| form a descending chain, which stabilizes by
Noetherianity, and every power divides a sufficiently large factorial.
Hence B(L) equals some Z_k. The reverse inclusion in (2) is the content;
no Hodge type is needed for this theorem.

Proof. Suppose a|_{Z_k}=0. Resolve the base ideal of |L^k| by a projective
birational morphism mu:B'->B from a smooth projective B', so that

    mu^*L^k = M + F

in additive divisor notation, M globally generated, F effective with
simple-normal-crossing support over Z_k. All smooth components F_i of
F map into Z_k. Write a'=mu^*a. Then a'|_{F_i}=0, so c1(F_i)a'=0 by
Gysin. Summing the multiplicities gives c1(F)a'=0. Since c1(mu^*L^k)a'=0,
also c1(M)a'=0. The free-divisor theorem (1) shows that a' restricts to
zero on a general smooth moving divisor T' of |M|, or the empty moving
divisor if M is trivial. Thus a' vanishes on every component of the
resolved total transform of a general section of L^k.

We must return to the given smooth T, not incorrectly assume a generic
member of |L^k| is smooth or cohomologically equivalent to kT. Let U
be a small analytic tubular neighborhood of T in B with retraction
r:U->T. Choose general sections s_e of L^k arbitrarily close to s^k,
where s defines T. For sufficiently small e, the full divisor T_e of
s_e lies in U: off a smaller tube s^k is bounded away from zero by
compactness and the sections converge uniformly. Its resolved moving
part is smooth by Bertini. The total transform is T'_e+F, with
multiplicities, and mu_*(T'_e+F)=T_e as effective cycles, since mu is
birational. Each component maps into U (F maps into Z_k⊂T).

As a compact-cycle homology class in U, [T_e]=k[T]. To see this, use
the localized Euler class of the line-bundle section, supported in
U: the straight-line homotopy between s_e and s^k is nonzero outside
a closed smaller tube. Its relative first Chern class is invariant
under this homotopy, and its localized zero cycle is the fundamental
class with divisor multiplicities. For s^k this is k[T]. Equivalently,
intersect with small normal complex disks and use the local winding
number k, which is unchanged by the perturbation. Retraction pushes
the cycle classes to k[T] in H_{2dim T}(T,Q), componentwise.

For any b in complementary degree H^{2dim T−j}(T,Q), pullback of a
from U equals r^*(a|_T) because r is a deformation retraction. Therefore

    k integral_T (a|_T) b
       = integral_{T'_e+F} (a'|_{T'_e+F}) (r mu)^*b = 0.

The sum is interpreted separately on the smooth moving and fixed
components, with their multiplicities; exceptional components that
push to zero cause no problem. Poincare duality on smooth T gives
 a|_T=0. The forward implication of (2) is functoriality since Z_k⊂T.
This proves (2), even when L is not nef and even if |L^k| has no smooth
member. In particular a semiample L cannot give a nonzero restriction
of any class killed by cup L, since some Z_k is empty.

## 3. Nodal detector becomes an actual canonical algebraic center

Take smooth projective X of dimension n, very ample H, and integral
ordinary-nodal divisor D in |mH| with finite nodal set S. Let
pi:B=Bl_S X->X, E=sum E_x. The strict transform T is smooth (the tangent
cone of each node is a smooth projective quadric), and

    L=O_B(T)=m pi^*H−2E.

For any positive degree a in H^j(X,Q) with Ha=0, put a'=pi^*a.
Then a' L=0 because the restriction of a to every center point is zero,
and Gysin gives a'E_x=0. Consequently (2) gives

    a'|_T != 0  iff  a'|_{B(L)} != 0.                    (3)

If a has a nonzero restriction to D, it has a nonzero restriction to
T as well. Indeed the restriction image from smooth projective X is
pure of weight j in H^j(D); pullback to a projective resolution is
injective on the weight-j graded piece (proper smooth hyperresolution,
or the proper modification sequence by weights). Conversely nonzero
restriction to T trivially implies nonzero on D. Thus (3) is an exact
stable-base-locus characterization of the original nodal detector.

Set Z=pi(B(L))⊂D. This is an ACTUAL proper algebraic closed subset;
if a'|_{B(L)}!=0 then a|_Z!=0 by functoriality. In fact the reverse
also holds: Z⊂D so nonzero restriction on Z implies nonzero on D.
We obtain the exact kernel equality

    ker(H-primitive | D) = ker(H-primitive | Z).           (4)

This is much stronger than the nonample Nakai-center inequality: the
canonical stable base image ITSELF has the missing target period, and
it works simultaneously for every primitive coefficient, not merely
for one curve causing failure of ampleness.

For a complementary source target a of degree j=2(n−p), the base image
must have dimension >=n−p. If its dimension is exactly n−p, its top
rational cohomology is dual to the fundamental classes of the
maximal-dimensional irreducible components. Thus nonzero a|_Z gives
one actual integral component C⊂X, dim C=n−p, with

    integral_C a != 0.

No lower-dimensional HC input is needed for this component extraction.
In codimension two, if |L| has at least two distinct projective members,
then its base locus has dimension <=n−2: a fixed prime divisor would
have to be the integral T, fixing the full divisor and leaving a
one-dimensional vector space of sections. Therefore every detected
codimension-two direction comes directly from a top component of Z.
This applies in particular to fourfolds, with middle primitive a.
For larger p and higher-dimensional Z the earlier Hodge dimension
return applies to each smooth projective resolution of the support.

### Nef-and-big refinement: a target-bearing null center

If the resolved nodal line bundle L is nef and big, Nakamaye's theorem
identifies its augmented base locus B_+(L) with the null locus, the union
of positive-dimensional integral W'⊂B with (L^dim W') [W']=0.
The stable base locus lies in B_+(L). Therefore any detected a has
nonzero pullback restriction to this null locus. Its finitely many
irreducible components are themselves null subvarieties. Indeed if a
component W' had L|W' big, the nef and big null locus theorem on W'
(or after a resolution) would make its internal null locus proper;
points outside the other components would have to be covered by null
subvarieties lying inside W', a contradiction. The image of H^j(B) in H^j(B_+(L))
is pure of weight j. For a proper reduced variety the top weight-j
piece injects into the direct sum of H^j of smooth projective
resolutions of its irreducible components (the proper hyperresolution
edge map, or the proper modification argument by weights). Thus a'
restricts nontrivially to at least one null component W'. This component
cannot lie in any exceptional E_x because L|E_x=O(2) is ample. Its
image W on X has the same dimension r, and a|W!=0 by functoriality.

The blowup intersection calculation now gives the EXACT equal-density
constraint on this target-bearing center:

    m^r deg_H W = 2^r sum_(x in S cap W) mult_x(W).       (7)

In particular r>=j/2, unlike the earlier Nakai inequality that produced
an arbitrary center of possibly smaller dimension with no known target
period. If j=2r, W is itself a direct original-X period detector.
Nakamaye is only used in the stated nef-and-big case; we do not infer
semiampleness from nefness or claim (7) in the non-nef case.

## 4. Exact recovery of a prescribed smooth center by asymptotic nodes

This proves a constructive center-recovery theorem; it starts with a
known smooth center, so it is not an existence theorem for arbitrary
unknown Hodge classes. Let X be smooth projective of dimension 2p,
p>=2, Z⊂X a smooth closed connected p-fold and H very ample. For all
sufficiently large m, choose a general D in |I_Z(mH)|. It is smooth off
Z and its normal derivative along Z is a general section of
N^*_{Z/X}(mH). Surjectivity onto its global sections holds for large m
from the exact sequence I_Z^2(mH)->I_Z(mH)->N^*(mH) and Serre vanishing.
The normal bundle twist is globally generated; a general section has
finite reduced zero set S (regular rank-p derivative), of length

    s_m = integral_Z c_p(N^*_{Z/X}(mH))
        = m^p deg_H Z + O(m^(p−1)).                     (5)

At each point of S, choose local coordinates (u normal, v tangent)
with Z={u=0}. The equation has leading form sum u_i v_i plus arbitrary
quadratic terms in u, since the derivative of the normal section is
invertible. This has invertible Hessian, so every singularity is an
ordinary node. There are no other singularities. Bertini gives integral
D since large-degree sections containing Z separate points off a proper
base locus of codimension p>=2. Blow up S in X and Z, with strict Z
identified with Bl_S Z. As before L=m pi^*H−2E on B.

**Theorem.** For every k>=1, the reduced base locus of |kL| is exactly
the strict transform of Z. In particular its stable base locus equals
that transform, and the primitive restriction kernel of D is exactly
the kernel of restriction to the original Z.

Proof of containment (the nontrivial direction). Choose a fixed C>=0
such that N_{Z/X}(CH) is globally generated. The regular derivative
section has zero ideal I_{S/Z}, and contraction with it gives a
surjection N_{Z/X}(-mH)->I_{S/Z}. Thus I_{S/Z}((m+C)H) globally generated.
On Bl_S Z the divisor M_Z=(m+C)H−sum E^Z_x is globally generated, hence
nef. Every section of kL is a section of I_S^{2k}(kmH) on X. Suppose
one has nonzero restriction to Z; its zero divisor G on Z is effective,
with multiplicity r_x>=2k at every point of S. Its strict transform is
effective with class kmH−sum r_x E^Z_x. Intersect it with M_Z^(p−1).
All mixed pullback/exceptional terms vanish, since centers are points,
and (E^Z_x)^p=(−1)^(p−1). Hence

    0 <= G' M_Z^(p−1)
       = km(m+C)^(p−1) deg_H Z − sum_x r_x
       <= k[m(m+C)^(p−1) deg_H Z − 2s_m].                (6)

But by (5) the bracket is −m^p deg_H Z + O(m^(p−1))<0 for all sufficiently
large m, independently of k. Contradiction. Every section of kL vanishes
identically along the strict transform of Z; closure extends vanishing
also on its exceptional directions.

For the other containment, large m makes I_Z^2(mH) globally generated
on X. This subspace of sections lies in I_S^2(mH), and hence lifts to
sections of L on B. Away from Z it has no base points. On E_x⊂B,
its leading quadratics span Sym^2 of the conormal space of Z at x;
indeed generation of I_Z^2(mH) gives generation of its quotient modulo
m_x I_Z^2(mH), since Z smooth. Evaluation of some such quadratic is
nonzero at every tangent direction not lying in T_x Z. The remaining
projectivized tangent directions are precisely E_x∩strict(Z). Thus
Bs|L|⊂strict(Z), and powers of sections give Bs|kL|⊂Bs|L|. This proves
equality in every power. The equality of primitive kernels follows
from (4) since pi(strict Z)=Z. The same proof works for finitely many
disjoint smooth p-fold centers with sufficiently large common m:
normal jets on the disjoint union are independently globally generated,
and (6) applies separately to each component.

This strengthens the previous sharp nodal support construction by
recovering its imposed center intrinsically as the stable base locus,
with a uniform all-power inequality, not just a first-order incidence
estimate. It also proves that ordinary nodal tests through such known
centers cannot detect another primitive direction orthogonal to them.
For a smooth p-dimensional connected Z, H^{2p}(Z,Q)=Q, so the exact
detector is simply integration against [Z].

## 5. First-jet tangent span and polynomial node lower bound

For S the full nodal set in §3, let V_S=H^0(X,I_S^2(mH)). The ordinary
base locus B_S of this system on X contains S, and agrees off S with
the image of Bs|L| on the blowup. The difference is at most finitely
many isolated points of B_S, which cannot affect positive-degree
restriction from X. By (2) with k=1, the kernel in (4) is therefore
already the restriction kernel to B_S; no asymptotic computation is
required to obtain the exact detector.

Use the complete embedding j_m:X->P(H^0(X,mH)^*) and let T_x^aff be
the (n+1)-dimensional vector space dual to the first-jet evaluation at
x, embedded in H^0(X,mH)^*. Very ampleness gives surjective first-jet
evaluation. This is the affine cone over the embedded projective
tangent space. By taking annihilators of the combined jet kernel,

    B_S = j_m(X) intersect P(sum_(x in S) T_x^aff).        (8)

Indeed a point is a common zero of the jet-kernel sections precisely
when its evaluation functional is in the span of the dual jet spaces.
This is an actual algebraic linear-section scheme (take reduction for
cohomology), and the formula uses only the finite first-jet matrix.
It describes the tangent-span intersection, not the tangency/contact
locus of a chosen tangent hyperplane.

If a of degree 2r>0, Ha=0, detects on D, (4) and (8) imply that B_S
has an irreducible component W of dimension d>=r. The vector span of
j_m(W) is contained in the tangent span, of dimension <=(n+1)|S|.
Its vector dimension is the rank of restriction of degree-m sections
to W, at least binomial(m+d,d): choose d+1 general hyperplane sections
of H with no common zero on W. They define a finite surjective map
W->P^d (ample pullback of O(1), hence finite), and degree-m monomials
in these sections are independent on W and all come from sections on X.
Consequently

    |S| >= ceil(binomial(m+r,r)/(n+1)).                   (9)

For the middle primitive target r=p=n/2 this is order m^p, not order m.
The bound does not use Hodge type; the exact kernel statement controls
arbitrary primitive coefficients. A sharper test for an actual W is
(n+1)|S| >= rank(H^0(X,mH)->H^0(W,mH)).

A second independent bound uses only simple-point interpolation. Put
b=floor(m/2). If a section of I_S(bH) is nonzero at a point x, square it
and multiply by a section of (m−2b)H nonzero at x. The result lies in
I_S^2(mH) and is nonzero at x. Therefore B_S is contained in the simple
base locus of I_S(bH). Restriction of sections of bH to W thus factors
through the |S|-dimensional point-evaluation map, giving

    |S| >= binomial(floor(m/2)+r,r).                      (9b)

The bound is also valid at b=0, when the point evaluation has rank one
for a nonempty S. Combine (9) and (9b) by taking their maximum. This
improves the fourfold leading lower bound from m^2/10 to m^2/8. The same
derivation works with a local packet A, using its own jet-kernel system
and the deformation argument below. Both inequalities are intrinsic
necessary conditions, not claims that their numerical thresholds suffice
for a genuine geometric detector.

### Support of a local packet, even if other nodes cannot be smoothed

Here is a strengthening of (9) to a target-bearing relation on a subset
A of the nodes, not necessarily the full set. In the middle case n=2p, j=2p, suppose local vanishing
thimble coefficients supported on A have zero boundary and give a
primitive absolute class with nonzero a-period. Then

    |A| >= max(ceil(binomial(m+p,p)/(2p+1)),
               binomial(floor(m/2)+p,p)).                (10)

We must NOT assume independent smoothing parameters for the other
nodes. Instead work in the algebraic subsystem V_A=H^0(I_A^2(mH)),
which contains the original equation. Choose a general member D' of
this subsystem arbitrarily close to the original nodal D. No new
singularities appear outside the disjoint original Milnor balls by
compactness and smoothness there. At each old ball a unique critical
point moves holomorphically by the invertible Hessian, and it is either
smoothened or still an ordinary node. The nodes in A are fixed and
remain ordinary. The selected thimble lines are identified, up to
individual orientation signs, on the all-smooth nearby fibers in this
same neighborhood: in the selected disjoint Milnor balls the local
critical-value complements give the rank-one Picard-Lefschetz local
systems; the global relative local system preserves the absolute
primitive subspace pointwise because the ambient X is fixed. Thus the
chosen boundary relation, including its nonzero absolute pairing,
transports to the selected local thimbles of D'. One can take a path in
the small all-smooth parameter complement joining small smoothings of
D and D'; its restriction to each selected local Milnor fibration
transports the vanishing disk. Signs are absorbed in the coefficients.
This argument only preserves the already local packet, not arbitrary
global meridians. The exact ordinary-nodal criterion of the previous
nodal note implies a|D'!=0.

For clarity, a general (possibly singular) member of ANY linear
subsystem of a line bundle L0 satisfies the base-locus kernel identity
on ker(c1(L0) cup), without requiring a smooth original member. Resolve
the base ideal of that subsystem, with free moving system M and SNC
fixed part F. If a vanishes on the base, its pullback annihilates F
and M by Gysin, and (1) applied to the free subsystem makes it vanish
on its general smooth moving divisor. All fixed components also have
zero restriction. Their smooth projective images jointly cover the
original general divisor and dominate each component birationally;
proper hyperresolution / strictness of top weights shows that the
restriction of the pure ambient class to the divisor is zero. The
reverse follows from base containment. Thus a|D'!=0 forces nonzero
restriction to B_A itself, even if D' has other forced moving nodes.
Now (8) and the square-of-simple-section test applied to A, not to the
entire new nodal set, prove (10) exactly. No assertion is made about relations whose
absolute primitive class is zero, since those do not detect a target.

This gives a new universal quantitative test of the earlier global
modular circuit construction. The previous necessary length ceil(m/2)
is insufficient: any rational local packet carrying a true absolute
primitive period must have polynomial length (10). A relation of
smaller support may exist as an abstract modular relation but cannot
have the required geometric target return on a nodal member.

## 6. Explicit uniform density threshold

In the center-recovery theorem write d0=deg_H Z and
b_i=integral_Z c_i(N^*) H^(p−i), i>=1, B0=sum |b_i|. The exact
Chern expansion in (5) gives s_m>=d0 m^p−B0 m^(p−1) for m>=1.
Once m is large enough for the generation steps, a sufficient explicit
numerical window is m>=4B0/d0 and m>=4(p−1)C. Then 2s_m>=3d0 m^p/2.
The binomial series bound (1+C/m)^(p−1)<=1/(1−(p−1)C/m)<=4/3
follows by bounding each binomial coefficient by (p−1)^j. Thus the
right-hand budget in (6) is <=4d0 m^p/3, strictly below 2s_m.
This is uniform in the power k and only requires the finite normal
Chern data of the given center.

As an explicit calibration for X a smooth degree-d hypersurface in
P^(2p+1) containing a plane P^p, d>=2, N is the kernel of
O(1)^(p+1)->O(d). The partial derivatives normal to the plane are
basepoint-free degree-(d−1) forms on it. The Koszul syzygies generate
N(d−2), so use C=d−2. The Chern polynomial gives

    s_m = [z^p](1+(m−1)z)^(p+1)/(1+(m−d)z)
        = sum_(j=0)^p (m−1)^(p−j)(d−1)^j.

In codimension two, put a=m−1,b=d−1. Then the density gap is

    2s_m−m(m+d−2) = a(a+b−1)+b(2b−1)>0

for all m>=1,d>=2. In general p>=2, if a>=4p b then the budget
(a+1)(a+b)^(p−1) <= (9/8)(4/3)a^p < 2 a^p <= 2s_m.
The geometric generation of I_Z^2(mH) holds for m>=2, since the plane
ideal is generated by linear forms; normal-section surjectivity follows
from H^1(P^p,O(m−d))=0. Thus the explicit window m>=4p(d−1)+1 is enough
for the exact stable base recovery in this calibration (and m>=2 for
p=2). Wolfram exact polynomial and node-bound tests are in the companion
.wl file. These examples verify the density calculation, not the general
existence of a plane or an unknown Hodge source.

## 7. Arbitrary singular hyperplanes: resolution-ideal complexity

This removes the ordinary-node restriction from the canonical support
mechanism. Let D be any integral member of |mH| in smooth projective X,
and pi:B->X an embedded projective log resolution, isomorphic off
Sigma=Sing D, with smooth strict transform T and pi^*D=T+F (effective
exceptional F with SNC support). Let L=O_B(T). For every positive-degree
a on X with Ha=0, there is the exact simultaneous kernel comparison

    a|_D=0 iff (a|_Sigma=0 AND a|_(pi(B(L)))=0).          (11)

Indeed the right side kills a'=pi^*a on all exceptional components of F.
Gysin gives F a'=0 and therefore L a'=0. Its restriction to B(L) is zero
as well, and (2) yields a'|T=0. The top-weight argument of §3 transfers
this back to D. The forward implication is just subset functoriality.
This theorem is for the actual chosen embedded resolution and works even
when the exceptional centers are positive dimensional.

Let I=pi_*O_B(−F)⊂O_X and V=H^0(X,I(mH)). Equivalently V consists of
all degree-m sections s with vanishing order along each exceptional
prime E_i at least its multiplicity in F (linear valuation conditions).
Projection formula identifies V with H^0(B,L). Outside Sigma its base
locus is exactly the image of Bs|L|. Hence if a|Sigma=0, vanishing on
B_V=Bs(V) and on pi(Bs|L|) are equivalent for this ambient class:
B_V differs from pi(Bs|L|) at most inside Sigma, and the restriction
image from smooth projective X is pure of weight j, so its vanishing
on both closed pieces implies vanishing on their union by the top
weight hyperresolution argument. Conversely B_V contains the image
off Sigma, and any extra exceptional image is in Sigma. Using (2) at
k=1 gives the joint kernel formula with B_V instead of the stable image.
The union with Sigma is explicit and algebraic, not a numerical obstruction.

If j=2r and dim Sigma<r, all nonzero target detection must come from
B_V. As in §5 this base locus must then have a component W of dimension
>=r, and the restriction map to W factors through H^0(X,mH)/V. Thus

    codim V >= binomial(m+r,r).                         (12)

For isolated singularities, I has finite-colength quotient supported
at the singular points; so sum_x length(O_X,x/I_x) >= binomial(m+r,r).
This controls arbitrary singularities by their ACTUAL resolution ideals,
not by counting singular points regardless of singularity complexity.
For any x choose q_x bounding a_i/nu_i(m_x) on all exceptional valuations
above x (ceilings, with nu_i(m_x)>0). Then m_x^q_x⊂I_x, hence
length(O_X,x/I_x)<=binomial(q_x+n−1,n) by regularity of X. This yields
a further computable necessary constraint from the resolution orders.

For ordinary multiplicity-d_x isolated singularities (smooth projective
tangent cones, d_x>=2), a single blowup at each point resolves D and
F=sum d_x E_x. The ideal at x is m_x^d_x, of colength binomial(n+d_x−1,n).
In this case (12) becomes

    sum_x binomial(n+d_x−1,n) >= binomial(m+r,r).         (13)

Moreover m>=sum_x d_x would make L globally generated: it is the tensor
product of d_x copies of pi^*H−E_x (pullback of the generated system
of hyperplanes through that individual point) and the remaining
m−sum d_x copies of pi^*H. By (1), no detector is possible then.
Thus any detecting ordinary-multiple-point cut also satisfies
sum d_x>m. If all d_x=d, the simple-section-power argument of §5 gives
|S|>=binomial(floor(m/d)+r,r). These statements connect the older nodal
complexity theorem to non-nodal but ordinary multiple points, and do
not confuse Jacobian/Milnor number with the required resolution-ideal
colength. For a prescribed resolution the conditional return is exact;
there is no universal existence assertion about such singularities.

## 8. New universal construction target and proof status

The GST one-function quadratic world detects support on an actual
algebraic divisor (previous spectral anchor note). For an ordinary
nodal such divisor, (4) identifies the exact obstruction with the
stable base center of double-point equations. Simultaneous thimble
relation rank is therefore the rank of restriction to that intrinsic
center. If this center has the minimal possible dimension n−p, one
gets native cycles directly from its irreducible components. A global
meridian packet or a small polynomial approximation does not yet
produce that center. For middle primitive rational Hodge targets in dimension 2p with p>=2,
one must construct integral nodal configurations whose double-point stable
base image has nonzero target restriction. The unqualified p=1 integral
version is false: on P^1 x P^1, alpha=h1-h2 restricts to zero on every
integral divisor of class m(h1+h2). The surface case is handled by
Lefschetz (1,1), or by reducible nodal cuts. See the [corrected target
and smooth degeneracy-source theorem](gst-smooth-degeneracy-source.md). Equations (4)–(6) supply
an exact geometry and a uniform asymptotic test of such a construction.
They do not assert its universal existence. The original GST conditional
landing is unchanged. No claim of Lean formalization of the geometric
statements is made.
