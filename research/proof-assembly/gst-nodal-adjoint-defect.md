# W02/W03: adjoint evaluation controls the primitive nodal GST readout

Base 961e17f9e51099a03d31b3ce4467c5412b1e62fd.
The original target is unchanged. This theorem works on arbitrary smooth
connected projective X of dimension 2p, p>=2, without Hodge algebraicity
in any codimension. It gives a considerably sharper Hodge-specific
necessary condition for actual nodal packets than the low-degree
evaluation matroid bound. The geometric proof is not Lean-formalized.

## The theorem

Let D be an integral ample Cartier divisor in X, with only ordinary
double points, and let S be its finite reduced node set. Write

    L_adj = K_X+pD,
    delta_adj(D) = h^1(X,I_S(L_adj)).

Here additive line bundle notation denotes the indicated tensor powers.
By Kodaira vanishing and the ideal sequence, delta_adj is exactly the
cokernel dimension of the actual evaluation of sections of L_adj at S:

    delta_adj(D) = |S| - rank(H^0(X,O(L_adj))->⊕_(s∈S) O(L_adj)|s).

Let P_X be the rational primitive Hodge space in H^(2p)(X,Q) for the
polarization [D] (equivalently H when D in |mH|). Then

    rank_Q ( P_X -> H^(2p)(D,Q) ) <= delta_adj(D).          (A)

In particular any nodal cut detecting even ONE primitive rational
Hodge class must fail to impose independent conditions in the
adjoint degree K_X+pD. The assertion concerns the actual nodes of
one divisor, not merely a set of global transported meridians.

## 1. Blowup and a twisted-form vanishing lemma

Put n=2p, r=p-1. Blow up S, pi:B->X, with disjoint exceptional
divisors E_i=P^(n-1), E=sum E_i. The strict transform T of D is
smooth projective and T=pi^*D-2E. It contracts its exceptional
quadric intersections to the nodes of D.

For 0<=a<=r, d>=1 and 0<=b<=n-1-a, the following vanishing holds:

    H^q(B, Ω_B^a ⊗ pi^*O_X(-dD) ⊗ O_B(bE))=0
      if q>a and q+a<n.                                   (V)

Proof of the untwisted-exceptional case b=0. The pushforward of
Ω_B^a is Ω_X^a: a form downstairs off the finite centers extends
uniquely across them because Ω_X^a is locally free and X normal,
and its pullback agrees on a dense open. Higher direct images
are supported at the points. They vanish in positive degree
q≠a, as follows by formal functions. On each E_i the exterior
conormal sequence has pieces Ω_E^a and Ω_E^(a-1)(1), with the
second term absent if a=0. In fact these pieces split on E
(the conormal sequence splits because H^1(T_E(1))=0, by the
Euler sequence). The graded layers of the E-adic thickening
are these pieces tensored with O_E(l), l>=0. For all l>=1
both have zero positive-degree cohomology by the ordinary
Bott cohomology of differential forms on projective space.
At l=0 the only possible positive-degree cohomology is the
one-dimensional H^a(E,Ω_E^a) when a>0. The cohomology long
exact sequences for the thickenings and formal functions
thus give the stated vanishing of higher direct images.
Projection formula with O_X(-dD) and Leray now yield (V) for
b=0: in total degree q>a the only possible E2 term is
H^q(X,Ω_X^a(-dD)), which vanishes by negative
Kodaira-Akizuki-Nakano when a+q<n. The positive-degree
skyscraper term cannot contribute in total degree >a.

For each 1<=l<=b, use the exceptional divisor exact sequence
from twist (l-1)E to lE. The quotient restricted to E has
pieces Ω_E^a(-l) and Ω_E^(a-1)(1-l). The first is acyclic
for 1<=l<=n-1-a by Bott (equivalently its dual top-degree
test is at or below the H^0 threshold); the second at l=1
is Ω_E^(a-1), and for l>=2 is acyclic in the stated range.
In particular its H^q is zero for q>a. Induction through
these exact sequences proves (V). The a=0 case uses only
the first piece; if S is empty the same proof is just KAN.

## 2. Exterior conormal resolution; only one possible new term

For the regular smooth divisor T⊂B the conormal is O_T(-T).
Exterior powers of the conormal sequence give an exact
resolution of Ω_T^r by the terms

    C_j = Ω_B^(r-j)|_T ⊗ O_T(-jT), j=0,...,r,

with C_j in complex degree -j and Ω_T^r in degree zero.
This is the locally exact exterior Koszul sequence for
the inclusion of a line in a vector bundle. The hypercohomology
spectral sequence has E1^(-j,q)=H^q(T,C_j).

Consider total degree r. For 1<=j<r put a=r-j and q=r+j.
Then H^q(T,C_j)=0. Indeed use the restriction exact sequence

    0 -> Ω_B^a(-(j+1)T) -> Ω_B^a(-jT) -> C_j -> 0.

Both adjacent groups H^q(B,Ω_B^a(-jT)) and
H^(q+1)(B,Ω_B^a(-(j+1)T)) vanish by (V): q>a,
a+q=2r=n-2 and a+q+1=n-1, and the larger exceptional
twist is 2(j+1)<=n-1-a=p+j, since j<=p-2.
This proves the intermediate diagonal vanishings.

For j=0 the image of H^r(B,Ω_B^r) surjects onto
H^r(T,C_0). Indeed the next group H^(r+1)(B,Ω_B^r(-T))
vanishes by (V), with a=r, d=1, b=2, q=r+1. The same
inequalities hold since p>=2.

Consequently on the total-r diagonal only the ambient
j=0 term and the leftmost j=r term can contribute.
The rightmost spectral sequence edge is precisely the
ambient restriction H^r(B,Ω_B^r)->H^r(T,Ω_T^r);
the induced quotient has dimension at most the dimension
of the other term. Thus

    dim_C H^(r,r)(T)/im H^(r,r)(B)
      <= h^(2r)(T,O_T(-rT)).                              (B)

Here the Hodge identification is ordinary Dolbeault on
smooth projective B,T. No spectral sequence differential
is assumed zero; the bound works even if they kill some
of the leftmost classes.

## 3. The leftmost term is precisely the adjoint evaluation defect

Since dim T=2p-1 and K_T=(K_B+T)|T, Serre duality gives

    h^(2r)(T,O_T(-rT)) = h^1(T,O_T(K_B+pT)).

For the point blowup K_B=pi^*K_X+(2p-1)E, so

    K_B+pT     = pi^*(K_X+pD)-E,
    K_B+(p-1)T = pi^*(K_X+(p-1)D)+E.

The standard point blowup pushforwards are
pi_*O_B(-E)=I_S and pi_*O_B(E)=O_X with higher direct
images zero for both sheaves. For -E this follows from
0->O(-E)->O->O_E->0 and the point evaluation surjection;
for E use 0->O->O(E)->O_E(-1)->0 and acyclicity on E.
One can obtain R^q pi_*O=0 either by the same formal
functions argument or from the projective bundle fibers
and their positively twisted conormal layers.

Kodaira vanishing on X for (p-1)D (positive since p>=2)
therefore annihilates H^1 and H^2 of O_B(K_B+(p-1)T).
The restriction exact sequence for these two adjoint
bundles identifies

    H^1(T,O_T(K_B+pT))
       ~= H^1(B,O_B(K_B+pT))
       ~= H^1(X,I_S(K_X+pD)).                            (C)

Combining (B) and (C) proves the desired upper bound on
the excess complex (p-1,p-1) space of T.

## 4. From Hodge defect to the actual GST readout

Write f:T->X for the composition. If alpha in P_X,
pi^*alpha multiplied by T is zero: the D piece kills
alpha by primitivity, and the exceptional piece kills
it because alpha has positive degree and restricts to
zero at the center points. Thus by projection formula
the functional beta↦int_T f^*alpha beta on H^(r,r)(T)
annihilates the ambient image H^(r,r)(B). Poincare and
Hodge duality give perfect complex pairing between
H^(p,p)(T) and H^(r,r)(T). Hence the dimension of the
image of f^* on the complex span of P_X is no larger
than the dimension in (B). Rational ranks are unchanged
on complexification.

Finally T->D is a resolution whose exceptional fibers
are smooth quadrics of complex dimension 2p-2. They
have zero odd cohomology, so the contraction exact
sequence makes H^(2p)(D,Q)->H^(2p)(T,Q) injective
(the preceding term is the sum of H^(2p-1) of those
quadrics). Therefore the ranks of restriction to D and
pullback to T on P_X are identical. This establishes (A).

If the lower-codimension Hodge induction is given, this
is also an upper bound on the number of independently
returnable original primitive directions in the native
source construction; the theorem itself needs no such
induction.

## 5. SHARP actual family in every middle dimension

Let X=P^p_x × P^p_y, H=a+b, and set

    alpha=Σ_(j=0)^p (-1)^j a^(p-j) b^j.

Then H alpha=0, alpha≠0; P_X has dimension one by the
product cohomology ring and the telescoping multiplication
by H. Take Z=P^p_x × {[1:0:...:0]}.
For m>=2, a general member D of |mH| containing Z is integral,
smooth away from Z (Bertini) and nodal at exactly the common
zero scheme of the p first normal derivative sections along Z.
These are arbitrary general sections g_1,...,g_p of O_P^p(m),
because the equations y_i F_i of bidegree (m,m) give independent
normal derivatives. Their zero scheme S is a transverse complete
intersection of m^p points. At each zero the p normal
coordinates and the p derivative functions along Z give
2p independent local coordinates, so the equation is
Σ_(i=1)^p u_i v_i; the Hessian is nondegenerate.
Irreducibility follows from the system separating points off Z
(I_Z((m-1)H) globally generated for m>=2).
Since int_Z alpha=1, the restriction rank is exactly one.

Here L_adj=(pm-p-1)H. Put k=pm-p-1=p(m-1)-1>=1.
The restriction of its sections from X to Z is surjective.
For the reduced projective complete intersection S of p
degree-m equations in P^p, its homogeneous coordinate ring
has Hilbert series

    (1-t^m)^p/(1-t)^(p+1) = (1+t+...+t^(m-1))^p/(1-t).

The coefficient at k is the cumulative sum of the coefficients
of (1+t+...+t^(m-1))^p up to its penultimate degree. The sum
of all coefficients is m^p; the final coefficient is exactly 1.
The ideal is the saturated complete-intersection homogeneous
ideal, so this coefficient is the actual evaluation rank.
Therefore

    rank eval_adj = m^p-1,
    delta_adj(D)=1,
    rank(i_D^*|P_X)=1.

Equality in (A) occurs on an actual integral nodal divisor
on every P^p×P^p, p>=2, not just on formal relation vectors.

## 6. Consequence for the outstanding universal target

The adjoint-evaluation matrix has degree about pm rather than
m/2 and gives an exact upper bound on Hodge readout rank. In
the sharp family, its single deficiency is produced by an
actual complete-intersection node scheme on a geometrically
distinguished center, and agrees with a nonzero original period.

This does NOT prove that an adjoint deficiency always yields
a nonzero original primitive period: (B) is an upper bound and
the period map can kill the excess. Nor has a construction of
a target-sensitive adjoint dependency on every original X
been obtained. The next genuinely new geometric requirement
is to produce such a dependency with nonzero target readout
on the same nodal member, rather than merely achieve
large global affine monodromy or a numerical node count.

## 7. Exact adjoint defect and rational Tate extensions for sufficiently high m

There is a stronger theorem if D is a member of |mH| for m sufficiently
large (a bound depending only on X,H,p, not on S). In this range,

    H^(r,r)(T) / im H^(r,r)(B)
        ~= H^1(X,I_S(K_X+pD))^*                           (D)

as complex vector spaces via the conormal edge and Serre duality.
In particular (B) is then equality, and delta_adj is exactly the
dimension of the extendible local primitive quadric-ruling space,
not just an upper bound on it.

First strengthen (V) in the range q>a and q<n, without requiring
q+a<n, when D=mH and m is sufficiently large. By Serre duality
and Serre vanishing, H^q(X,Ω_X^a(-d mH))=0 for q<n, for every
d=1,...,p and 0<=a<=r, simultaneously after a fixed threshold.
The higher-direct-image and exceptional twist proof of (V)
is otherwise unchanged. The new range is uniform in S, since
the exceptional Bott computations are independent of the
number and positions of the points.

Now study the possible outgoing spectral sequence differentials
from the leftmost term E1^(-r,2r)=H^(2r)(T,C_r):
a differential of length s (1<=s<=r) lands at
E_s^(-r+s,2r-s+1). Write j=r-s. If j>=1, its E1 term
H^(r+j+1)(T,C_j) vanishes by the strengthened (V):
in the restriction sequence the largest q is r+j+2<=n-1,
q>a=r-j, and the same twist bound 2(j+1)<=p+j holds.
For j=0 the potential target is H^(r+1)(T,C_0).
It is identified with H^(r+1)(B,Ω_B^r) by restriction
and the strengthened (V), since both q=r+1,r+2 are <n.

This remaining ambient target survives to E_infinity without
any incoming differential, because the ambient restriction
H^(r,r+1)(B)->H^(r,r+1)(T) is injective. Here is a proof
independent of a nodal projective defect formula. The blowup
formula identifies H^(n-1)(B,Q)=pi^*H^(n-1)(X,Q), because
n-1 is odd. The generalized weak Lefschetz injection
H^(n-1)(X)->H^(n-1)(D) follows from the affine complement
and compactly supported cohomology vanishing below n.
Under contraction T->D the kernel of H^(n-1)(D)->H^(n-1)(T)
is the image of sum H^(n-2)(Q_i) by the contraction exact
sequence. This kernel has weights <=n-2; the image of the
pure weight n-1 Hodge structure of X intersects it trivially
by strictness. Thus ambient restriction in degree n-1
is injective, and so is its indicated Hodge component.
The spectral sequence edge is that ambient restriction.
It follows that no differential can kill any part of the
ambient target, including the potential d_r from the leftmost
term. There are no incoming differentials to the leftmost
term. It survives in full, and the filtration of the
total-r diagonal proves (D). For p=2 the same argument
just treats the single possible d_1.

There is a rational geometric interpretation. For l=n-2,
the contraction sequence and generalized weak Lefschetz give
the exact quotient

    H^l(T,Q) /
       (f^*H^l(X,Q) + Σ_i Q [E_i|T]^r)
      ~= ker(δ: ⊕ H^l(Q_i,Q) -> H^(l+1)(D,Q))
              ∩ ⊕ H^l_prim(Q_i,Q).

This is the local-to-global extension space G_D of
gst-ordinary-multiple-point-source.md. The quadric inherited
line is lifted by the exceptional power; all primitive
quadric lines have pure rational Tate type (r,r).
Consequently the quotient is a pure Tate Hodge structure
and its rational dimension equals the dimension of the
complex quotient in (D). The ambient image in (D) is
exactly that in this rational quotient, after taking
(r,r), by the cohomology blowup formula and strictness.
Hence, uniformly for all actual nodal members of |mH|
of sufficiently high m,

    dim_Q G_D = delta_adj(D).

In particular for a fourfold the whole global excess
is represented by rational divisor classes on T by the
Lefschetz (1,1) theorem; higher p needs the existing
codimension-(p-1) algebraicity input.

## 8. Exact target-sensitive adjoint obstruction class

For sufficiently high m, (D) identifies the primitive
restriction period functional with a unique adjoint
evaluation cokernel class

    Θ_D(alpha) ∈ H^1(X,I_S(K_X+pD))
       = coker(ev_adj).

The definition is precise: pair f^*alpha with
H^(r,r)(T), pass to the quotient (it kills ambient),
identify the quotient by (D) with the dual cokernel,
and take the dual functional. The exact criterion is

    Θ_D(alpha)=0 iff alpha|D=0.

The maps here are complex-linear on the complexified rational
primitive Hodge space. No rational structure on the section
evaluation coordinates is claimed; their canonical rational
Hodge interpretation is through G_D. Thus a nonzero class
Θ_D is not the same as merely a nonzero cokernel.

This pins down one algebraic linear-system target for the
Hodge-sensitive singular-member attack: construct a nodal
equation and a nonzero Θ_D(alpha) simultaneously. A weaker
condition delta_adj>0 leaves the original period entirely
undetermined. For example X=P^(2p) admits nodal cuts containing
a p-plane with positive adjoint defect (for high m), yet its
primitive middle space is zero, so every primitive readout
vanishes. Even on nontrivial primitive X the known
algebraic span can account for all detected directions.

## 9. Effective cohomological construction of Θ_D by successive lifts

This is a target-sensitive construction of the adjoint cokernel
class, not merely its dimension. Retain the high-degree range
of Section 7. The Serre-dual of the exterior conormal resolution
is the exact coresolution of Ω_T^p with terms

    Cdual^j = K_T⊗C_j^*
             = Ω_B^(p+1+j)|T ⊗ O_T((j+1)T),
    j=0,...,r.

The last term is O_T(K_B+pT). The complex differentials are
dual to the exterior conormal differentials (locally wedge
and contraction against the derivative of a local equation,
with the indicated conormal line twists). Compute hypercohomology
on any affine cover of T with affine finite intersections, using
Cech cochains for these locally free sheaves. Their total degree
is Cech degree plus j. The edge from the initial sheaf
Ω_T^p computes the usual H^p(T,Ω_T^p).

For alpha in P_X, start with a Cech p-cocycle representing
f^*alpha and include it into Cdual^0. Its cohomology
class in H^p(T,Cdual^0) vanishes: by Serre duality the
edge is dual to H^r(T,C_0)->H^r(T,Ω_T^r), whose image
is ambient, and the primitive period annihilates ambient.
Solve for a Cech coboundary, subtract the total
coboundary of the solution, and move the representative
into column j=1.

In each intermediate column 1<=j<r the new residual
is a Cech (p-j)-cocycle. Its cohomology group is
H^(p-j)(T,Cdual^j), dual to H^(r+j)(T,C_j), which
vanishes by the intermediate diagonal computation.
Solve the next coboundary and continue. The resulting
last-column Cech 1-cocycle represents an element of

    H^1(T,O_T(K_B+pT)) ~= H^1(X,I_S(K_X+pD)).

The signs are those of the standard total differential.
Dualizing the exact survivor/quotient computation of
Section 7 shows that this last-column edge is injective
onto the annihilator of ambient and that the returned
class does not depend on the intermediate choices. It
is precisely Θ_D(alpha) under that Serre-dual identification
(up to the common sign convention in the total complex).
Finally the ideal sequence identifies the returned
class with a vector of node evaluations modulo the
evaluation image of global adjoint sections.

This is an explicit finite cohomology computation for
a supplied D and supplied Dolbeault cohomology class;
it needs the actual section and its derivatives, not
arbitrary modular thimble vectors. At high m the target
is exactly a nonzero last-column class. The missing
universal result is the existence of a D for which this
computed class is nonzero for each prescribed alpha.
