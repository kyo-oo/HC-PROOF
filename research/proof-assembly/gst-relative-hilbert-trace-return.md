# Relative Hilbert trace: exact descent of an inherited source

Base: 4476c7892f0201a9ed8661393e171bc7212f97ed.
Target: original universal GST source and realized fold, unchanged.
This is an actual Chow descent for independently varying algebraic
source candidates, not an inference that a Hodge class is algebraic.
It complements the explicit signed-copy primitive return in
`gst-connected-ample-primitive-return.md` and works for a much more
general base than the conic construction.

## 1. Basepoint-free families: the universal source trace

Let B be smooth connected projective over C, A a very ample line
bundle, and V a finite-dimensional basepoint-free subspace of H^0(B,A).
Assume the nonempty open S of P(V) parametrizes smooth connected
hyperplane sections (in the given system). Write n=dim B-1 and
X_s=Z(s), i_s:X_s->B. All coefficients are rational.

The universal incidence I over the COMPLETE parameter space P(V)
(not merely its smooth open) is

    I = { (x,[s]): s(x)=0 }.

Because evaluation V tensor O_B -> A is surjective, its kernel K
is a vector bundle and I is P_B(K) in the lines convention. Let
p_B:I->B and p_S:I->P(V) be the two projections. The relative
hyperplane xi=c1(O_P(K)(1)) is precisely p_S^*c1(O_P(V)(1)).
Thus the ordinary projective-bundle formula gives

    CH^q(I) = sum_j xi^j p_B^* CH^(q-j)(B).

For restriction to any smooth fiber X_s, xi restricts to zero:
the associated line bundle comes from its constant parameter point.
Consequently every global cycle on I restricts on X_s to the
restriction of an actual Chow cycle on B. No cohomological
projection or conjectural Lefschetz inverse occurs here.

## 2. Spread a target-matching cycle without assuming variational HC

Use the relative Hilbert schemes of the smooth projective family
I_S->S, formed with a fixed relative projective embedding. They
are projective over S and each has finitely many irreducible
components for a fixed Hilbert polynomial. There are countably
many polynomials. Also take all finite fiber products of these
Hilbert schemes over S; there are still countably many components.
Remove the closed proper images in S of every non-dominating
component of every such product. Denote the very-general set
left after this countable removal by S_good. It is nonempty over C.

Fix s in S_good and suppose a class inherited from B is algebraic:

    i_s^*alpha = cl(sum_j lambda_j [W_j])

for alpha in H^(2q)(B,Q), W_j integral codimension-q subvarieties
of X_s, lambda_j rational. Take the product of their Hilbert
schemes. The point corresponding to the tuple lies on some
irreducible component T, which must dominate S by construction.
The universal flat families over T produce relative codimension-q
cycles with exactly the specified rational combination. The class
of this combination is a flat section of the pullback cohomology
local system. This uses the cycle-class compatibility of flat
families of proper cycles in a smooth proper family; it applies
also at singular Hilbert parameters by specialization, or by
pullback to curves from a smooth open. The pullback of the fixed
class alpha likewise gives a flat section. They agree at the
specified tuple, so on the analytically connected T they agree
at every point. No assumption that every Hodge class remains
algebraic has been used: the flat families arise from actual
Hilbert points and their dominating component.

Choose a projective multisection T' of T->S generically finite
of degree m>0 (cut by relative hyperplanes until its generic
fiber is zero-dimensional and take a dominant component).
In characteristic zero, shrink to a nonempty open S' on which
it is finite etale. The relative combination of the universal
cycles on I_S' x_S' T' pushes properly to I_S'. Divide by m.
On every s' in S' the restriction of this traced cycle has class

    (1/m) sum_(t' lying over s') i_s'^*alpha = i_s'^*alpha.

Proper pushforward and smooth-fiber Gysin restriction commute
in this finite-etale square. This is a finite trace of actual
cycles, not an averaging of arbitrary linear Hodge operators.

Take the closure of the traced rational cycle in projective I.
By section 1 its restriction to X_s' is the restriction of a
single c in CH^q(B). Therefore

    i_s'^*(alpha-cl(c))=0.

Since the maps from the constant local system H^(2q)(B,Q) into
R^(2q)(I_S/S)_*Q respect parallel transport, the equality holds
on ALL smooth fibers of the connected S. In particular it holds
at the original s; the multisection need not pass through the
original Hilbert tuple after shrinking.

We have proved the exact equivalence, for s in S_good,

    i_s^*alpha is algebraic
      iff exists c in CH^q(B) with i_s^*alpha = i_s^*cl(c).    (1)

If 2q<=n, weak Lefschetz gives injectivity of i_s^*, so (1)
strengthens to

    i_s^*alpha is algebraic iff alpha is algebraic on B.      (2)

The proof works equally for a symmetric basepoint-free subsystem,
including the norm-section cyclic copy construction. It does
not require irreducible vanishing monodromy. Combining all the
Hilbert factors before tracing was necessary: one individual
cycle need not have the inherited class even when their rational
combination does. Equation (2) does not assert anything about
algebraicity of an arbitrary non-inherited primitive Hodge class.

## 3. High full systems: exact generic source space in every degree

For the full sufficiently high ample system, the preceding
connected-ample note proves by Picard-Lefschetz and the Hodge
locus argument that every rational Hodge class of every degree
on a very-general X_s is inherited from B. In the high degrees
use hard Lefschetz on X_s and the lower-degree restriction
isomorphism; the ample multiplication is itself restricted
from B. Intersect that very-general set with S_good.

Writing Alg^q(W)=cl(CH^q(W)) and Hdg^q(W) for the rational Hodge
subspace, we now get the exact all-degree identity

    Alg^q(X_s) = i_s^* Alg^q(B).                            (3)

For 2q<=n the restriction is injective and the whole Hodge
space is inherited, so the Hodge-source quotient also has an
exact identity

    Hdg^q(X_s)/Alg^q(X_s) = Hdg^q(B)/Alg^q(B)               (4)

via restriction. In degree 2q=n, the extra primitive condition
on X_s corresponds exactly to ell^2 alpha=0 on B, with
ell=c1(A), by the Gysin formula and injectivity in degree n+2
of i_s* (dual weak Lefschetz). Thus very-general middle
primitive source existence is identical to the corresponding
algebraic primitive source existence on B in degree n.
For 2q>n (3) still holds, but (4) is not asserted without
checking the restriction kernel. This avoids an implicit
algebraic hard Lefschetz inverse.

## 4. Dimension descent: actual cycle lifting below middle

Let B have dimension N and suppose the rational Hodge conjecture
holds for all smooth projective varieties of dimension <N. For
2q<N, restrict an arbitrary rational (q,q) Hodge class alpha on B
to a smooth very-general ample hyperplane X_s. It is algebraic
there by the dimension hypothesis. Since 2q<=N-1, equation (2)
returns an actual rational Chow representative on B. This is an
algebraic return, not the invalid inference from algebraicity of
ell alpha to algebraicity of alpha by an unproved algebraic
Lefschetz inverse.

For 2q>N, ordinary hard Lefschetz and compatibility with Hodge
type write alpha=ell^(2q-N) beta for a rational Hodge beta of
codimension N-q, already covered by the lower-degree step.
Multiplication of its ACTUAL returned Chow representative by
ell^(2q-N) gives the desired source. When N is odd these two
steps cover every degree. When N is even, hard Lefschetz's
primitive decomposition also covers the nonprimitive middle
summand ell H^(N-2)(B), again by the below-middle return.

Consequently any minimal-dimensional possible failure is in
primitive middle degree on an even-dimensional smooth projective
variety. Lefschetz (1,1) settles dimension two, so in such a
failure N=2p>=4. The branch's p>=2 singular-cut source route
now has a full dimension-induction return in every OTHER degree.
Compare `singular-hyperplane-universal-source.md`: the remaining
middle detector still must be constructed on the actual B; this
new descent does not assert its existence. In particular an
odd-dimensional minimal Hodge failure cannot occur.

## 5. Application to GST varying-fiber source frames

For the universal connected-ample conic family Y_s->B, use the
actual anti-invariant ruling map A_s and its algebraic inverse R_s.
If a class on Y_s has the form A_s(i_s^*alpha), then algebraicity
of the class on a very-general Y_s implies that i_s^*alpha is
algebraic and hence descends to an actual cycle on B in the
range of (2). Conversely an algebraic source on B produces
actual independent relative sources by restriction and ruling
pushforward across the smooth open. In particular every known
algebraic primitive basis on B gives actual varying-fiber
algebraic classes on Y_s; its intersection Gram is transported
by the two explicit correspondence maps, allowing the existing
strict native-word compiler on exactly that covered source block.

For signed copies beta(alpha)=B_0(alpha)-B_1(alpha), the explicit
extraction of the preceding note then returns the original alpha
on Z. An independently constructed algebraic cycle on a
very-general Y_s detecting all transferred primitive directions
would therefore solve the original coefficient source gate,
not merely a rank test. The Hilbert trace shows precisely that
moving the branch parameter and taking multisections alone cannot
make an inherited nonalgebraic class become algebraic. It does
not exclude other constructions with a genuinely new base/source.

No general Hodge-source assertion has been assumed in the proof
of (1)-(2). The stronger claims (3)-(4) additionally use the
proved generic Hodge-space description for high full systems.
The new result identifies the source-descent mechanism and its
exact reach; it does not assert arbitrary alpha is algebraic.
