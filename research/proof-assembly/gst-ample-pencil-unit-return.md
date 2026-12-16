# GST ample pencil: exact unit return and the single curve-local source channel

Continuation of gst-multi-equation-dfold-native-return.md.
Base remote 8eec2f8ea7cbc59f89b7ea0b438f3c9f3b8f6dd4.
The original target is unchanged. The new construction is a projective
smooth two-dimension increment with exact coefficient -1, and with
algebraic Hodge classes on the smooth and ordinary nodal fibers in
the relevant degree under the existing lower-codimension induction.
This is a reduction of the unrestricted source problem, not its proof.

## 1. An ample native D-fold with no normal denominator

Let X be any smooth connected projective n-fold, embedded by quadratic
ideal generators in B=P^N, of codimension c>=2. Let Bhat=Bl_X B, with
exceptional divisor E and H the pullback of a hyperplane of B. The
line bundle A=3H-E is very ample: the quadratic generators present
Bhat as the closed graph in B x P^(r0-1) of the ideal's projective
linear system, and O(1,1) on the product pulls back to 3H-E.
This uses the graph realization of the blowup of the ideal sheaf,
not a set-theoretic replacement of the ideal.

Intersect c-2 general divisors of A in Bhat to obtain M, smooth
projective of dimension n+2. If c=2 take M=Bhat. By the same
Bertini argument the intersection E_M=E intersect M is smooth of
dimension n+1. Each fixed divisor has, on the exceptional fiber
P^(c-1) over x in X, one linear equation. For a general x the
c-2 normal rows are independent: at a fixed x all normal
evaluations are onto by the generating ideal, so independence
is a nonempty open condition. Hence over a dense open of X,
E_M has fibers P^1.

Choose a sufficiently high power L=A^m|_M. Choose two general
global sections s0,s1 of L, whose common zero scheme B0 is
smooth of codimension two, and whose restricted base locus on
E_M is also smooth of codimension two (or empty). Generality
can meet both conditions by very ampleness and Bertini. The
actual pencil total is

    Y = { (y,[u:v]) in M x P^1 : u s0(y)+v s1(y)=0 }.

It is the blowup of M along B0, hence smooth projective of
dimension n+2. Let F = Y intersect (E_M x P^1). This is the
corresponding blowup of E_M along its pencil base, also smooth.
Let j:F->Y be the divisor embedding and q:F->X the map induced
by E->X. The generic P^1 fiber of E_M->X has no common zero
of the two pencil sections: on a fixed such P^1 the restrictions
form a basepoint-free linear system, so a general pair has
no common zero, and properness gives the same condition on
an open of X. The incidence over that fiber is the graph of the
pencil map to its parameter P^1. In particular q has generic
fiber P^1, and projection to the exceptional P^1 is an
isomorphism on this fiber.

Define actual operations

    T=j_* q^*,                R=q_* j^*.

The divisor F is the pullback of E_M, and its normal line on
the generic q-fiber is O_E(E)=O_(P^(c-1))(-1) restricted to
that actual P^1. It has degree -1, INDEPENDENT of the pencil
degree m. Therefore the self-intersection and projection
formula give

    R T(a) = q_*(c_1(N_(F/Y)) cup q^*a) = -a.             (1)

The equality holds on integral cohomology and rational Chow
with their respective pullbacks and pushforwards. For Chow,
the factor q_*c_1(N) is the degree -1 in CH^0(X).
There is no unknown normal coefficient or nonunit denominator.

For an actual upstairs cycle W with reading T(a)+3b,
the ACTUAL original-X cycle -R(W) has reading a mod 3.
This is the precise owner Worldtrace unit-digit return on the
original carrier. Equation (1) is stronger than that digit
condition: it returns any exact class as well. It works for
all X and all codimensions, with only a two-dimensional
auxiliary increment. It does not assert W exists.

## 2. The fibers have no unresolved even Hodge classes in the inductive degree

Take n=2p. The smooth pencil fibers V_t in M have dimension 2p+1.
We show all their rational Hodge classes are algebraic, provided
lower codimensions <=p-1 on X are algebraic. In particular
for an arbitrary original fourfold (p=2) this part requires
no unresolved algebraicity premise.

The blowup cohomology decomposition, with algebraic summand maps,
is

    H^k(Bhat) = H^k(P^N) + direct_sum_(i=1)^(c-1)
                          H^(k-2i)(X)(-i).

The maps for the exceptional summands are pullback to its
projective bundle, cup powers of the relative hyperplane, and
proper Gysin. For even k<=2p, a Hodge class in the exceptional
summand is of original codimension k/2-i<=p-1. The ambient
projective term is algebraic. Thus all these Hodge classes
on Bhat have actual cycle representatives under the stated
lower-codimension premise.

By weak Lefschetz the restriction from Bhat to M is an
isomorphism in degrees <=2p+1 (strictly below dim M=2p+2).
Likewise restriction to each smooth ample pencil fiber V_t
is an isomorphism in degrees <=2p (strictly below its
dimension 2p+1). Both are compatible with Hodge types and
algebraic cycle restriction. Therefore in even degrees <=2p
the Hodge classes of V_t are algebraic. The fiber has odd
dimension, so hard Lefschetz takes these classes to all even
degrees above the middle; ample multiplication is algebraic.
This proves all rational Hodge classes on each smooth V_t.

There is no similar inference for the total Y, whose even
middle Hodge classes need not be inherited from LOW degrees
of X. That is precisely why (1) can preserve the original
unknown class.

## 3. Nodal fibers in the needed homology degree

One can choose m high enough and the pencil general so that
its singular fibers have precisely one ordinary quadratic
point each, with nonzero vanishing cycle. Here we specify
the classical Lefschetz input and why nonzero matters.

For large powers of a very ample line bundle the relevant
finite jets at one or two distinct points are separated.
The incidence of singular sections with their singular
point is irreducible; the generic singular section has one
ordinary quadratic point (nondegenerate Hessian is an open
nonempty jet condition; the incidence of a second
singular point has smaller dimension). Thus the
discriminant is irreducible, with a dense smooth nodal
open. A general line in the linear system meets only that
open and transversely, and has smooth base. The usual
Lefschetz vanishing-cycle theorem says the vanishing cycles
are conjugate up to sign and generate the variable middle
cohomology of a smooth member. In our odd dimension
d=2p+1, that variable space is not zero for sufficiently
large m: the nonmiddle Betti numbers of the smooth ample
section are fixed by weak and hard Lefschetz and Poincare
duality, while its Euler characteristic from the adjunction
Chern class is a polynomial in m with nonzero leading
term (-1)^d m^(d+1) integral_M c_1(A)^(d+1).
Hence the middle Betti number grows beyond the fixed
ambient rank. This uses the standard Lefschetz pencil
theorem including generation of vanishing cohomology,
not an inference from the fact that nodes exist.
By conjugacy each nodal fiber's single vanishing cycle
is nonzero. The pencil genericity conditions in section 1
are simultaneous open conditions and are retained.

For a nodal member V_0, the local smoothing sequence has

    H_(d+1)(V_t) -> H_(d+1)(V_0) -> Q
                    -> H_d(V_t),

with the last arrow the single vanishing cycle. It is injective
by the nonzero condition, so the first arrow is onto. The
fundamental-class restriction/cap map from H^(d-1)(M) to
H_(d+1)(V_t) is an isomorphism by weak Lefschetz and duality.
Its composition with the collapse to V_0 is exactly the
fundamental-class cap map to the singular fiber; this follows
from specialization of fundamental classes and cap
naturality for ambient cohomology. As a result the algebraic
mixed-Hodge-compatible map

    H^(d-1)(M) -> H_(d+1)(V_0),
    b |-> b|_(V_0) cap [V_0]

is surjective. With the appropriate Tate twist it maps a
pure polarizable rational Hodge structure onto the target,
and thus every Tate class of the target lifts to a Hodge
class of type (p,p) on M. Those classes are algebraic by
section 2 and the blowup formula. Intersect their actual
cycle representatives by the effective Cartier fiber
divisor using refined Gysin. The resulting rational cycles
represent the target on V_0. This does not identify a
general singular fiber with a smooth Hodge structure, and
does not assert that all nodal defects are zero in arbitrary
pencils with many simultaneous nodes.

Therefore every singular fiber in this chosen pencil has
algebraic Tate homology in degree d+1=2p+2, the exact
degree that can support the return class on Y.

## 4. A genuine residual is forced into ONE curve-local-system channel

Let a be a nonzero rational primitive middle (p,p) class on X
annihilating ALL actual codimension-p cycle classes under the
intersection pairing. This is the usual hypothetical native
residual; if it does not exist, the original source target
is already satisfied. Assume all lower codimensions as in
section 2 (unconditional for p=2).

Set b=T(a), a rational Hodge class in H^(2p+2)(Y), nonzero by (1).
For general smooth fiber V_t we claim b|_(V_t)=0.
Indeed by the transverse base change formula for the regular
divisor j on the smooth open of both Y->P^1 and F->P^1, for
any rational Hodge class beta in H^(2p)(V_t),

    integral_(V_t) b|_(V_t) cup beta
      = integral_(F_t) q_t^* a cup j_t^* beta
      = integral_X a cup (q_t)_* j_t^* beta
      = 0.

The last equality uses ACTUAL cycles: beta has a cycle
representative by section 2, the refined restriction to F_t
and proper push to X give an actual codimension-p cycle,
and a annihilates that class. The pairing between rational
Hodge classes of complementary degrees on the smooth fiber
is nondegenerate by hard Lefschetz, Lefschetz decomposition
and Hodge-Riemann. Therefore b|_(V_t)=0 as claimed.
By smooth proper parallel transport, the restriction is zero
on every smooth fiber of this connected pencil open.

Remove the finitely many singular parameters, and if needed
one additional smooth parameter to obtain a nonempty affine
open U of P^1; write Y_U for its inverse image. If b became
zero on Y_U, localization in BM homology would express its
dual as a push from the union of the removed fibers. Weight
strictness and polarizable semisimplicity lift this Tate
class to the lowest-weight Tate homology of those fibers.
Sections 2--3 supply actual cycles for these classes; their
push produces b on Y. Then (1) makes a algebraic on X,
contradicting its nonzero primitive self-pairing and its
annihilation of every actual cycle. Thus b is nonzero on Y_U.

On the affine smooth base curve U the Leray spectral sequence
of the smooth proper family has only columns 0 and 1, since
a punctured projective line has the homotopy type of a graph
and higher local-system cohomology vanishes. In degree 2p+2
it gives

    0 -> H^1(U, R^(2p+1) f_* Q)
      -> H^(2p+2)(Y_U,Q)
      -> H^0(U,R^(2p+2) f_* Q) -> 0.

Since b has zero restriction to every fiber, its nonzero
restriction belongs to the left-hand group. Accordingly
a hypothetical original primitive residual is returned by
an exact unit from a nonzero, Hodge-marked curve-local-system
class, where neither the even-degree fiber cycles, nor
ordinary nodal support, nor the native return denominator
can account for it.

## 5. Exact next source target; no proof by dimension alone

For every original X, (1) gives the geometric native return
with denominator one. For a first failing codimension p,
sections 2--4 force any residual into the indicated H^1
variation channel of this particular ample pencil. In p=2
these deductions are unconditional up to the hypothetical
residual itself. A sufficient source theorem now is an
actual algebraic cycle realization (or the owner's actual
one-digit witnesses) for that marked class in the open
family. If a rational representative on Y_U is obtained,
its closure on Y differs from b by support on the removed
fibers. The same Tate lift and actual cycle correction in
section 4 produce a representative of b, and -R returns a
cycle on X. Testing algebraicity of each smooth fiber is
NOT a proof of this remaining relative source theorem:
the odd-degree varying local system is a substantive input.
No axiom, surrogate datum, or change of GSTHypothesis has
been made. The derivation does not claim Lean has formalized
the above algebraic geometry.
