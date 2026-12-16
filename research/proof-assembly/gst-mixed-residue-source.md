# H02/W04: mixed exceptional and plane classes have actual all-order sources

Base: 852fef21bb0436730a2ffcabe063bf853d824a20. This executes
H02/W04 of the atlas using the actual distribution complete intersections
and the individual all-order source theorem in the preceding two commits.
The issue addressed is different from simultaneous deformation under
separate Hodge constraints: here only the **sum** is assumed to stay
Hodge. The actual cycles are produced independently of that assumption.

## 1. A direct-sum residue theorem for arbitrary smooth hypersurfaces

Let F be a smooth degree-d hypersurface of even dimension 2k and S its
homogeneous ambient coordinate ring. Let R=S/(partial F) and M=(k+1)d-2k-2.
Suppose Z_i are genuine complete intersections of dimension k on F,
with positive degree pair profiles in a decomposition F=sum_j f_ij g_ij.
Let lambda_i be their primitive rational cycle classes, with residue
polynomials P_i in R_M. Define

    A_i: R_d -> R_(M+d), G |-> P_i G,   r_i=rank A_i.

Two independently checkable rank conditions are

    rank(vertical stack A_i) = sum_i r_i,                 (1)
    rank(horizontal concatenation A_i) = sum_i r_i.      (2)

Condition (1) says the map from R_d to the direct sum of the individual
images is surjective. Condition (2) says the sum map from those images
into R_(M+d) is injective. Consequently for arbitrary nonzero complex
c_i (in particular rational coefficients), the rank of sum_i c_i A_i
is sum_i r_i, and its kernel is the intersection of the kernels:

    R_d -> direct_sum_i im A_i -> direct_sum_i im A_i -> R_(M+d)
             surjective           diagonal(c_i)             injective.

The two rank conditions are inherited by every subset of the indices.
This proves the same formula for coefficients with zeros by dropping the
zero indices. In particular the primitive classes are linearly independent.
The statement is independent of separate nonzero normalizations of P_i.

By the preceding complete-intersection Hodge-locus source theorem, each
individual marked Hodge locus is a smooth analytic germ of codimension r_i
in the smooth equation parameter space, with actual local flat complete
intersection cycle sources at every point. Its tangent is the preimage
of ker A_i in S_d. Equation (1) implies these loci meet transversely:
combine independent local defining functions from each; their differential
has rank sum_i r_i. Their common locus L is a smooth analytic germ of
codimension sum_i r_i. It lies inside the Hodge locus of every rational
linear combination lambda=sum_i c_i lambda_i.

For nonzero coefficients on the chosen subset, the first derivative of
that sum Hodge locus, by the same Griffiths variation and socle pairing
as in the preceding theorem, has codimension exactly sum_i r_i by (1)-(2).
Pick that many independent Hodge equations for the sum. Their common
zero N is a smooth germ containing L, of the same dimension as L.
Thus L=N locally, and the entire Hodge locus of the sum lies between
these equal germs. Remaining Hodge equations vanish identically on N,
so its analytic scheme germ is also the same reduced smooth germ.

**Conclusion:** in a neighborhood of F, every smooth hypersurface where
only the marked sum class is Hodge admits actual deformations of all the
participating Z_i; their rational weighted fundamental cycles, with the
algebraic polarization parts subtracted, realize the prescribed primitive
sum class. This is an all-order result, not an infinitesimal assertion.
The common locus supplies the entire independent native source frame.
The proof applies to any smooth hypersurface with the actual CI anchors
and (1)-(2), not just the explicit Fermat examples below.

For an irreducible algebraic marked family in the resulting local germ,
the proper relative Hilbert argument of the preceding theorem propagates
its source to all fibers: each fixed Hilbert polynomial has a component
with the required class dominating the marked base; its proper image
is the whole base. Use separate components for the separately marked
classes, or their fiber product. No target-matching Hilbert point is
assumed in advance on the new fiber.

## 2. Exact arithmetic example: Fermat decic fourfold

Take F=x_0^10+...+x_5^10. The distribution source from p=5,c=2 is

    Z: e_1(x_0^2,...,x_4^2)=e_2(x_0^2,...,x_4^2)=0,
       x_5^5 - gamma*x_0*x_1*x_2*x_3*x_4=0, gamma^2=-5.

Its actual CI pair degrees are (2,8),(4,6),(5,5). Its residue, up to
nonzero scalar/sign, is

    P=4000 gamma x_5^4 product_(0<=i<j<=4)(x_j^2-x_i^2).

Let rho be a primitive 20th root, zeta=rho^2, and define a genuine plane
Pi_(a,b,c) by x_1=rho*zeta^a*x_0, x_3=rho*zeta^b*x_2,
x_5=rho*zeta^c*x_4. Since each tenth power of the root is -1,
the plane lies on F. Its pair decomposition comes from polynomial
division (x_j^10+x_i^10)/(x_j-root*x_i). Its Jacobian determinant
is the product over these three pairs of

    -10 sum_(t=0)^8 root^(t+1) x_i^t x_j^(8-t).

A second distribution source is obtained by swapping coordinates 4,5
and applying a diagonal automorphism with powers (0,1,2,3,4,5) of zeta
in the residue substitution. The automorphism is algebraic and fixes F;
its effect on the residue includes at most a further nonzero scalar, which
does not affect (1)-(2). All these are actual codimension-two cycles.

The ring is R=C[x_0,...,x_5]/(x_i^9); we use multiplication R_10->R_34.
Individual ranks from the proved colon formula are respectively

    [t^10] (1-t^2)(1-t^4)(1-t^5)^2(1-t^6)(1-t^8)/(1-t)^6 = 877,
    [t^10] (1-t^9)^3/(1-t)^3 = 57.

Wolfram independently evaluated both integers, the parameter dimension
binomial(15,5)=3003, and the modular root identities below.

## 3. Finite exact certificates imply characteristic-zero theorem

All residue coefficients may be taken in Z[rho]. Choose gamma as
rho^5*(1+2*(rho^4+rho^(-4))), which squares to -5. Reduce by the ring
map Z[rho]->F_101 given by rho->32; 32 has order 20, hence satisfies
Phi_20, and gamma reduces to one of +/-46 (the choice of sign is immaterial).
Every nonzero modular minor certifies a nonzero minor in characteristic
zero; the upper bound on each stack or concatenation is the sum of
the exact individual ranks above. Thus when the modular ranks reach
this bound, the equality is proved over C, not just estimated numerically.

The monomial basis is grouped by the three pair-sum parities. All these
residue polynomials preserve parity since P has only even exponents and
each plane term has even pair-degrees. The checker uses four blocks.
A plane's matrix decomposes into rank-one blocks by pair multidegree,
where a domain of pair sums (s_1,s_2,s_3) maps to output sums (s_i+8).
The block is zero if some s_i>8, and otherwise its matrix is a rank-one
outer product with no zero entries: in each pair the coefficient is a
nonzero geometric progression. The certificate verifies each outer
product identity modulo 101 and retains a spanning row and column per
block for exact rank computations. Gaussian elimination is modulo 101
with integer operands, no floating-point rank threshold.

### Certified frames

The fixed lists `ONE`, `TWO`, and `GENERIC` in
[gst-mixed-frame-check.py](gst-mixed-frame-check.py) specify all plane
triples, not a randomized success claim. The exact checked ranks are:

| Frame | Distribution anchors | Planes | Degree-10 vertical and horizontal ranks |
|---|---:|---:|---:|
| ONE | 1 | 24 | 2245 |
| TWO | 2 | 18 | 2780 |
| GENERIC | 1 | 14 | 1675 |

Thus the first two frames yield local all-order algebraic sources for
any rational sum of respectively 25 or 20 independent primitive
classes, even when only the sum is required to remain Hodge. The
common local loci have affine equation dimensions 758 and 223,
respectively. Subtracting at most 36 for equation scaling and projective
coordinate change gives moduli dimension lower bounds 722 and 187.
These are genuinely varying hypersurfaces, not coordinate copies of F.

## 4. Full generic Hodge-source theorem, not merely a specified frame

Here is a stronger algebraic criterion for the common Hodge locus.
Continue the setup of section 1 with M>=d and d>=2. Let I_i=(f_ij,g_ij)_j
be the CI ideals, and I=intersection_i I_i. By the exact colon theorem,
J is contained in each I_i and the common marked Hodge tangent is I_d.
Suppose the extra degree-(d-1) condition holds:

    S_(d-1) -> direct_sum_i (S/I_i)_(d-1) is surjective.     (3)

**Claim: I is generated in degrees <=d.** There is an exact graded
sequence

    0 -> S/I -> direct_sum_i S/I_i -> C -> 0.

The cokernel C is generated in degree zero (being a quotient of a
module generated in degree zero). Condition (3) gives C_(d-1)=0,
hence C_t=0 for all t>=d-1. The Koszul resolution of the residue field
of S gives Tor_2^S(C,Cfield)_t=0 for t>d: its degree-t homological-2
term is a direct sum of C_(t-2), zero there. By the long exact Tor
sequence, Tor_1^S(S/I,Cfield)_t vanishes for t>d as well: the group
on its other side is the direct sum of the corresponding Tor_1 groups
of the S/I_i, zero in that range because each I_i has generator degrees
at most d-1. Since Tor_1(S/I,Cfield)=I/(x_0,...,x_(2k+1))I, graded
Nakayama gives the claimed bound on generator degrees.

Now let P' in R_M be the residue of any primitive Hodge class at F
whose infinitesimal Hodge locus contains the common source tangent.
Then P'I_d=0 in R. If a homogeneous generator a of I has degree s<=d,
we have a*S_(d-s)<=I_d, so P'a*R_(d-s)=0. Every element of the
complementary degree R_(M-s) is a linear combination of products
of an element of R_(d-s) and one of R_(M-d), because R is standard
graded and M>=d. Therefore P'a*R_(M-s)=0 in R_(2M). The perfect
Gorenstein pairing forces P'a=0 in R_(M+s). Thus P' annihilates I.
In particular P' belongs to the orthogonal complement of I_M/J_M
under the perfect pairing R_M x R_M -> R_(2M). Its dimension is

    dim (S/I)_M = sum_i dim (S/I_i)_M = number of anchors.

The first equality of dimensions uses C_M=0, and the second uses
that each S/I_i is an Artinian complete intersection with socle degree
M (each pair degree sums to d), hence its degree-M part is one
dimensional. The independent P_i are inside this annihilator and span
it. Consequently **every** primitive rational Hodge class at F whose
Hodge equations vanish on the common source tangent belongs to the
complex span of the marked rational lambda_i, hence to their rational
span by extension of scalars and rational linear independence.

On a simply connected small connected common Hodge locus L, identify
all rational cohomology fibers by parallel transport. This is a
countable rational vector space. Every rational primitive class not in
the marked rational span either fails to be Hodge already at F or,
by the preceding tangent argument, has a proper analytic Hodge locus
in L. Removing this countable collection of proper analytic subsets
leaves a dense very-general subset (Baire). On that subset the entire
primitive rational Hodge space is exactly the span of the actual
marked source classes. There is no unproved generic source assumption
here. If the common locus is viewed in a marked algebraic family,
the same statement follows outside the corresponding proper Hodge
loci, which are algebraic by the Hodge locus theorem.

In particular for a SINGLE actual CI anchor, (3) is automatic, and
I is visibly generated in degrees <=d; thus whenever M>=d, this proves
the entire very-general primitive rational Hodge space on its local
marked Hodge locus is one-dimensional, generated by the actual anchor.
The argument is not restricted to Fermat starting points.

## 5. Full original GST orbit law on a new varying family

Use the GENERIC subframe of 1 distribution anchor and 14 planes.
The degree-9 ranks by the same CI Hilbert series are 750 and 52;
the fixed certificate verifies the stacked degree-9 rank 1478,
exactly 750+14*52, so (3) holds in characteristic zero. The degree-10
rank 1675 was independently verified in both directions.
Thus the common source locus is smooth of affine dimension
3003-1675=1328, with moduli dimension at least 1292. On its very-general
members X, the primitive rational (2,2) space has dimension exactly 15,
and the full rational middle Hodge fiber dimension exactly 16, including
h^2. All 16 have independently constructed algebraic representatives.
Other rational Hodge weights are generated by the polarization powers:
weak Lefschetz and Poincare duality apply to smooth hypersurfaces of
dimension four, with the powers nonzero by the degree integral.

To make this the **original GST native orbit**, choose a rational basis
v_0,...,v_15 of the middle Hodge fiber given by these classes, with
actual rational cycles Z_i. Hodge-Riemann plus the nonzero ample square
pairing makes the Gram matrix invertible. Its rational inverse supplies
actual complementary probe cycles B_i with integral cl(Z_j)cl(B_i)=
Kronecker delta. The algebraic correspondence sum_(i=0)^14 B_i x Z_(i+1)
acts as the nilpotent successor v_i -> v_(i+1), v_15 -> 0. For the
branch's stricter finite-closed native letter definition, apply the
independently established strict matrix-unit compiler in
[universal-strict-converse.md](universal-strict-converse.md), sections
1-4, to these actual dual probes and source cycles. It realizes each
coefficient as a strict word and their rational sum as one word, with
the exact native/Betti square on every cycle. Start from actual seed
Z_0. Its orbit is v_0,...,v_15,0,..., hence cyclic. In the other weights
use the one-dimensional or zero-dimensional cases of that compiler.
This supplies the mathematical content of `NativeGSTSingleFoldOrbitLaw`
from `GSTHodgeSingleHypothesisOrbitCore.lean` on these actual varieties,
with `RealizedCorrespondenceKrylovCertificate` from
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean`; the
unchanged `GSTHodgeProofSpine.closeAt` is the landing once canonical
actual data and the geometric compiler are formalized.

This is a full all-weight source and orbit theorem for the stated
very-general varying hypersurface family, **not** for arbitrary X.
The remaining universal geometric existence is not inferred from it.
No new Lean kernel receipt is claimed; the proof uses the already
stated classical residue/variation identities, branch strict compiler,
and exact arithmetic certificates. It does not change GSTHypothesis.

Reproduction (Python with NumPy):

    python research/proof-assembly/gst-mixed-frame-check.py
    GST_TEST_DEGREE=9 python research/proof-assembly/gst-mixed-frame-check.py

The degree-9 check only needs the vertical stack; the degree-10 check
verifies both directions. The original four-plane dependent trial is
kept in `gst-mixed-residue-source-rank-check.py`; it illustrates why
one cannot simply presume all plane lists have independent constraints.
