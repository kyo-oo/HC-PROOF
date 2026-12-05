# GST same-X calibration: the exact common-carrier test

**Scope.** Original smooth projective X, fixed p, prescribed rational
Hodge class alpha. The proposed GST determinantal construction makes
smooth closed integral currents with a growing ample background. The
aim here is to determine when that background can be removed while
obtaining a sequence to which the repository's *fixed integral class*
calibration theorem applies. This note does not assert the existence
of such a sequence for all alpha, and does not change the orbit target.

## Defect is an absolute quantity

Let phi be the fixed Kahler calibration and let
delta(T)=M(T)-T(phi). For 0 <= eps < 1, delta(T) <= eps M(T) implies
delta(T) <= eps T(phi)/(1-eps). Hence a *uniformly bounded trace*
converts relative decay into absolute decay. When the trace grows, this
instead requires eps T(phi) -> 0 merely to obtain absolute decay; it
still does not give a fixed class.

In fact, for any closed integral current U and any nonzero effective
ample complete-intersection current H, delta(U+nH) <= delta(U) by
subadditivity and delta(H)=0, while M(U+nH) >= U(phi)+n H(phi) -> infinity.
Consequently the normalized defect of U+nH tends to zero independently
of whether the primitive direction is Hodge. The repository's
[non-Hodge projective abelian calibration test](../records/20261016-projective-abelian-nonhodge-calibration-gap.md)
already exhibits different shifted classes with positive absolute minima.
The new test below pinpoints what a successful *actual subtraction*
must control. Merely normalizing the previous examples cannot close it.

## The exact subtraction cost

Suppose genuine integral currents T_j lie in the integral homology
classes gamma + [A_j] on X. Here gamma is fixed and PD_Q(gamma)=m alpha
+ k0 h^p for fixed m>0 and fixed integer k0; A_j is an actual effective
algebraic cycle representing only the extra growing background. Put
R_j=T_j-A_j, so the integral class of R_j is genuinely gamma, not just
an approximately similar cohomology coordinate. Since A_j is calibrated,

    delta(R_j) = delta(T_j) + [M(R_j)+M(A_j)-M(T_j)].

The bracket is nonnegative by the triangle inequality. Its precise
value on an effective background is

    2 integral max(0, a_j - max(0,t_j)) dH^k,

where k=2(dim X-p), a_j is the positive integral multiplicity on the
rectifiable support of A_j, and t_j is the signed multiplicity of T_j
*in the calibrated orientation of A_j*, taken as zero off the support
of T_j. Rectifiability gives the same approximate tangent plane almost
everywhere on the overlap of the two supports. At such a point the
local norm calculation is |t-a|+a-|t|; outside the background all
terms cancel. Thus oppositely oriented total sheets do not pay down
the background budget. A total sheet transverse to the background
has no common carrier of positive k-dimensional measure, and its
subtraction cost is exactly 2 M(A_j), even if its homology class
contains the background exactly.

**Sufficient test.** Construct actual T_j and A_j with both
delta(T_j) -> 0 and weighted uncovered background -> 0. Then R_j has
fixed integral class gamma and delta(R_j) -> 0. The repo's
[fixed-X calibration minimum](../records/2026-10-23-MATHBOX-CALIBRATION-INFIMUM-AND-CONIVEAU-DIRECT-CHOW-ATTEMPT.md)
produces an effective algebraic representative of gamma. Subtract the
fixed genuine ample cut k0 H and divide by m, giving the desired
rational Chow class on original X. General numerical smallness of
delta(T_j)/M(T_j), absolute smallness alone with growing class, and
topological cancellation alone each fall short of this test.

## First construction attempt and restriction

The [same-alpha GST determinantal fold](../records/2026-10-24-gst-original-alpha-twisted-determinantal-two-center-algebraic-return.md)
suggests arranging for nested twists to share an actual calibrated
component. Multiplying every entry of a source evaluation matrix
by a common ample section s does *not* do that in the required
codimension. If the expected rank-drop locus uses maximal minors of
size r-p+1, each such minor acquires the factor s^(r-p+1), so the
new degeneracy locus contains the whole divisor s=0. For p>=2 this
introduces an excess codimension-one component, not the promised pure
codimension-p current. This rejects the common-scalar construction,
not general determinantal sources. A viable incidence construction
must produce common components of actual codimension p and quantify
their signed coverage while preserving the prescribed class and
absolute calibration estimate. If instead the parity-correct bundle
itself can be made holomorphic, the earlier effective-numerator path
does not require this subtraction estimate at all.

### Independent normal-jet restriction on the first real candidate

The existing [excess-component construction](../records/2026-10-21-gst-original-x-excess-component-source-geometry.md)
uses independent cuts and proves cofinality for an already specified
algebraic component, not forcing of a nonambient primitive one.
To test its use as a common background, take a smooth
positive-dimensional complete intersection A cut by p sections of
O_X(dh). Consider the actual GST determinantal evaluation
O_X^(r-p+1) -> E(th) with rank of E equal to r. Assume its rank is
exactly r-p at *every* point of A and its normal derivative is
transverse there. Then the kernel K on A is a line, the cokernel C
has rank p, and the normal derivative identifies N_(A/X) with
Hom(K,C). These are stronger than generic smoothness of one component.

Taking determinants in the kernel and cokernel sequence gives
det C = det(E(th)|_A) tensor K, hence

    det N_(A/X) = det(E(th)|_A) tensor K^(1-p).

For p>=2 and the GST pure Chern input c_1(E)=0 in rational Betti
cohomology, the ample degree comparison gives

    p d deg_h(A) = r t deg_h(A) + (1-p) deg_h(K).

The dual of K is a quotient of the trivial bundle, so deg_h(K)<=0.
Consequently p d >= r t. In minimal rank r=p, K is the trivial
source line, so d=t. This rejects a proposed transverse peel with
one smaller equal-degree complete intersection in the minimal-rank
fold. At d=t that complete intersection has the entire ambient
trace of the minimal-rank top Chern source when alpha is primitive
with zero ample trace. The residual fixed trace is zero, so any
remaining nonzero primitive class cannot have absolute defect
tending to zero. Indeed its mass would equal its defect, contrary to
its nonzero pairing with some fixed smooth closed test form.

### The full transverse pure-ambient obstruction, at every rank

The candidate r=p+1 above determinant degree is not enough. For
example p=2, r=3, t=2 and d=3 passes the first degree equation,
but the second Chern-character moment would require d^2=3t^2.
In general the first two pure moments for equal-degree cuts imply
p d^2 = r(r-p+1)t^2; the first three pure moments with nonpositive
kernel slope would force the minimal rank. In fact a stronger
bundle argument removes the equal-degree restriction and all
rank exceptions as follows.

Write G=E(th) and s=r-p+1. From the actual kernel/image/cokernel
sequences on A, the virtual bundle V=G|_A-O_A^s equals C-K and has
rank p-1. Transversality identifies V tensor K^dual with N_(A/X)-O_A
in K-theory. The top degree-p Chern term of a virtual
rank-(p-1) bundle is unchanged by a line twist. In the total-Chern
series this is the identity
c_u(V tensor L)=(1+l u)^(p-1) c_(u/(1+l u))(V);
for i<p the coefficient of degree p-i in (1+l u)^(p-1-i) vanishes.
The i=p term carries coefficient one. Consequently

    c_p(N_(A/X)) = i^* c_p(G).

On any smooth positive-dimensional codimension-p background A of
*differentially transverse* constant rank as above, the normal
self-intersection formula therefore gives

    integral_X ([A]^2 h^(dim X-2p))
      = integral_X ([A] c_p(G) h^(dim X-2p)).

This includes *unequal-degree* complete intersections and does not
require the normal bundle to split. Take the relevant range
1<=p<=dim X/2 and assume the background has pure ambient class
[A]=b h^p with b>0, while the GST pure source has c_p(G)=a h^p + w,
where w has zero ample trace. The two sides reduce to
b^2 deg(X) and b a deg(X). So b=a **at every rank**. The hoped-for
smaller smooth transverse ample background cannot have positive
trace left over for a nonzero primitive residual. A sequence in that
residual class with defect tending to zero would have mass tending to
zero, contrary to a fixed nonzero cohomological test pairing. This
closes the proposed common *smooth transverse ambient component*
route, not the original GST conjecture or the direct holomorphic
bundle route.

### Exact next geometry: controlled excess on the shared component

A known smooth common A with nonambient class is not excluded,
but its pairing with the residual must vanish by the same formula.
For an ambient A, the first remaining route is to retain constant
rank along A and allow its normal derivative
N_(A/X) -> Hom(K,C) to fail to be an isomorphism on a controlled
closed subset of A, while it is an isomorphism at the generic point.
If the map is holomorphic and A is integral, it is injective as a
sheaf map, and its cokernel Q is a torsion sheaf on the normal
degeneracy support. Then [Hom(K,C)]=[N_(A/X)]+[Q] in K-theory and
the same twisting argument gives an exact correction

    i^* c_p(G) - c_p(N_(A/X))
      = sum_(j=1)^p c_(p-j)(N_(A/X)) c_j(Q).

The weighted intersection of this correction must equal
b(a-b)deg(X) for a pure-ambient A in the pure primitive setup.
Now the test is to construct an actual controlled normal torsion
sheaf with this correction from the GST incidence/excess-component
mechanism, not to choose its Chern numbers freely. The constant rank,
purity of the codimension-p components and the actual mass-coverage
condition still have to be proved; uncontrolled excess or the
common-scalar divisor above will not serve. The repo's
[excess-component construction](../records/2026-10-21-gst-original-x-excess-component-source-geometry.md)
supplies incidence and cofinality for already specified algebraic
components, not the missing universal nonambient source.
An explicit local incidence with the correct support already passes
the first test. In codimension two, in local smooth coordinates
(u,v,w,...) with A=(u=v=0), take the two columns
(u,wv,0)^T and (0,0,1)^T. Their maximal minors generate (u,wv),
which is exactly (u,v) intersect (u,w), hence has two reduced
codimension-two branches and no excess divisor. Along A the first
normal jet modulo the second column is diag(1,w): it is an
isomorphism off w=0, with torsion cokernel on w=0. Wolfram checked
these minors and the determinant w exactly. Adding normal
coordinates with independent entries extends the local diagram
to any p (ideal (u_1,...,u_(p-1),w u_p)). The next global test is to
realize the local factorization as actual GST sections with the
fixed nonambient Chern target and a compatible glued residual,
not an ambient-split bundle whose global components both have
only ample classes. Local purity and support do not solve this
global factorization.

Independently keep the direct integrable-bundle return open.

**Evidence.** [Lean](../../GSTNativeCalibrationCancellation.lean) checks
the budget inequality, exact scalar peel and density identities,
relative-dilution counterexample, and the rank-(p-1) twist coefficient using the pinned toolchain and no
project axioms. The rectifiable-current application above is a
mathematical derivation using the repo's usual current conventions and
fixed-class compactness result; it is not a formal Lean current theory.
Wolfram exactly verified the piecewise density for all real t and
a >= 0; at a=3, t=0,1,2,3 the costs are 6,4,2,0.
