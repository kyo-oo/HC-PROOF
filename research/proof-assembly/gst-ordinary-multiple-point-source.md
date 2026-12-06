# GST ordinary multiple-point tangent-cone source theorem

Base f89a83ebcd448f754cfd59978c94a2252e46c7c8.
The target remains GSTHodgeProofSpine.GSTHypothesis on canonical data.
This explores a different actually algebraic singularity geometry
than ordinary double points. It gives the exact global Hodge
extension space and its local tangent-cone capacity. No universal
existence of a detecting divisor is assumed or asserted.

## 1. Higher ordinary multiplicity points

Let X be smooth connected projective of complex dimension n=2p,
p>=2, H very ample, and D an integral divisor in |mH|.
Assume its only singularities are the distinct points x_i, and
each has multiplicity a_i>=2 with smooth projectivized tangent
cone Q_i subset P(T_(x_i)X)=P^(n-1), a smooth hypersurface
of degree a_i and dimension n-2=2p-2. Such a point is called
ordinary here; it need not be an ordinary double point.

Blow up all the x_i in X, pi:B->X, and let T be the strict
transform of D. It is smooth: in a local blowup chart the
equation is the degree-a_i leading homogeneous polynomial
in the affine direction variables plus higher terms multiplied
by the exceptional parameter. The smooth projective leading
zero locus makes the derivative in a direction variable
nonzero on Q_i. Away from the exceptional fibers pi is an
isomorphism and D is smooth. Let f:T->X be the induced map,
r:T->D the contraction. T is a smooth projective (n-1)-fold
and contracts each Q_i to x_i.

Set l=n-2=2p-2. The proper contraction exact sequence
(obtained by identifying T/Q_i with D, collapsing each
disjoint connected exceptional fiber to a point, or by proper
cohomological descent) gives a mixed-Hodge exact sequence

    0 -> H^l(D) -> H^l(T)
      -> direct_sum_i H^l(Q_i) --delta--> H^(l+1)(D).

Here H^(l-1)(Q_i)=0 by weak Lefschetz on the smooth hypersurface
Q_i in P^(n-1); l-1 is odd and below the middle. In degree n,
Poincare duality on Q_i implies H^(n-1)(Q_i)=0 as well, since
the dual degree is n-3, which is odd and below the middle.
The same contraction sequence therefore gives an injection

    r^*:H^n(D) -> H^n(T).

These exact statements require no conjecture about cycles.

## 2. Exact global primitive tangent-cone extension space

The generalized weak Lefschetz theorem for an ample Cartier
divisor (or duality and affine vanishing on X minus D) makes
H^l(X)->H^l(D) an isomorphism because l<n-1. Write q_i for the
hyperplane class on Q_i. The inherited one-dimensional
middle space Q q_i^(p-1) is a direct summand with primitive
orthogonal complement. The restriction of the exceptional
divisor class [E_i|T]^(p-1) to Q_i is (-q_i)^(p-1), nonzero,
and its restriction to other Q_j vanishes. Thus all the
inherited local lines lie in the kernel of delta. Subtracting
appropriate exceptional powers from any lift gives an exact
lift of its primitive tangent-cone projection, componentwise.

Define the actual extension space

    G_D = ker(delta) intersect direct_sum_i H^l_prim(Q_i).

This is a rational pure Hodge substructure of weight l:
the restriction and connecting maps in the proper contraction
sequence are morphisms of mixed Hodge structures, and
the primitive local summands are Hodge substructures.
The equality of image and kernel in section 1 shows

    H^l(T) /
      ( f^* H^l(X) + sum_i Q [E_i|T]^(p-1) )
        ~= G_D

by restriction followed by primitive projection.
This is an isomorphism of rational pure Hodge structures.
For injectivity, if the local restrictions are inherited,
subtract their unique indicated exceptional powers; the
result restricts to zero on every Q_i, hence comes from D
and thus X. Surjectivity follows from the contraction sequence.
The exceptional underived lines were removed exactly rather
than counted as new algebraic information.

Let P be the rational primitive Hodge subspace of H^n(X),
equivalently h alpha=0 for h=c1(H). The period of f^*alpha with
f^*beta for beta in H^l(X) is zero by the projection formula:

    int_T f^*alpha f^*beta = m int_X alpha beta h = 0.

The period with [E_i|T]^(p-1) is zero as well: apply
the divisor Gysin formula once to reduce to Q_i, where
f^*alpha restricts to zero because Q_i maps to a point.
Consequently the entire period readout factors through G_D.

For rational Hodge alpha its period kills the non-Tate
summand of G_D. Indeed after the proper Tate twist it is a
morphism to Q(0); polarizable pure Hodge semisimplicity
provides the rational Tate summand. Equivalently it suffices
to pair with Hdg^(p-1)(G_D), because complementary Hodge
pairing on the smooth projective T is perfect, and the Hodge
quotient map onto G_D is surjective on rational Hodge classes.

Define rho_D:P->Hdg^(p-1)(G_D)^* by this induced period.
The contraction injection in degree n, together with
Poincare duality and Hodge semisimplicity on T, gives the
exact kernel identity

    ker rho_D = ker(i_D^*:P->H^n(D,Q)).

In particular, independently of any Hodge conjecture,

    rank(i_D^*|P)
      <= dim_Q Hdg^(p-1)(G_D)
      <= sum_i dim_Q Hdg^(p-1)_prim(Q_i).

This is an exact Hodge-sensitive capacity law, not just a
Milnor-number or total Betti-number bound. If every local
tangent cone has zero rational primitive middle Hodge space,
NO rational primitive Hodge class on X is detected by D,
even when the tangent cones have enormous primitive Betti
numbers. If some cones do have large Tate spaces, their
classes still have to extend through the global delta kernel.
Neither dimension nor local algebraicity alone implies that.

Assuming codimension p-1 Hodge algebraicity on smooth varieties,
a nonzero rho_D(alpha) yields an actual cycle on X by choosing
a Hodge lift beta on T via the quotient, representing beta by
a rational cycle z, and pushing f_*z. The projection formula
gives the prescribed nonzero period. This is exactly the
same lower-codimension induction input as in the nodal route,
with no additional conjecture.

## 3. Explicit Hodge-number capacity for each ordinary point

For a smooth degree-a hypersurface Q in P^(2p-1) the standard
Griffiths residue description identifies its primitive
H^(p-1,p-1) with the degree p*a-2p part of the Jacobian ring
of its defining polynomial. The 2p partial derivatives
of a nonsingular homogeneous polynomial form a homogeneous
regular sequence, each of degree a-1, so its graded Hilbert
series is

    (1+t+...+t^(a-2))^(2p).

Thus the rational Tate capacity is bounded above by

    C(p,a) = [t^(p(a-2))] (1+t+...+t^(a-2))^(2p).

This is a Hodge-number upper bound, not an assertion that
every complex (p-1,p-1) class is rational. For a=2 the bound
is exactly 1 and recovers the ordinary-node capacity.
For a=3 it is binom(2p,p). Wolfram exact coefficient results
for a=2,3,4,5,6 respectively:

    p=2: 1, 6, 19, 44, 85
    p=3: 1, 20, 141, 580, 1751
    p=4: 1, 70, 1107, 8092, 38165
    p=5: 1, 252, 8953, 116304, 856945

The size of this bound shows why higher ordinary
multiplicities could be useful to a localization proof.
It does NOT prove large rational Hodge ranks on chosen cones
or large extendable period ranks on the original X.

## 4. Uniform high degree obstruction, even with arbitrary local cones

There is a direct generalization of the prior small-node
bound independent of all these large Hodge numbers.
If m>sum_i a_i, no primitive class on X detects on D.

Proof. On B, for each i the line bundle pi^*H-E_i is globally
generated: it is pulled back from the blowup of just x_i,
where the hyperplane sections through x_i give the projection
linear system. At any point outside x_i one can choose such
a hyperplane avoiding that point; along the exceptional
fiber the derivatives span O(1) because H is very ample.
The pullbacks remain globally generated on B. The divisor
class of T is

    m pi^*h - sum_i a_i E_i
      = (m-sum_i a_i) pi^*h + sum_i a_i (pi^*h-E_i).

All coefficients are strictly positive, except when the
empty singular set is handled by ordinary weak Lefschetz.
The product map from B to X and to the projective spaces
from the generated line bundles is finite: over any ordinary
point of X its fiber is a point, and each E_i is embedded
by the i-th projection system restricted to E_i (all
directions are available). Hence the displayed line bundle
is ample, as pullback of an ample external product
under a finite morphism.

Now T is a smooth ample divisor in B. Weak Lefschetz gives
H^l(T)=restriction H^l(B), and the blowup formula gives
H^l(B)=pi^*H^l(X) plus one class E_i^(p-1) per point
(up to nonzero signs; p-1>=1 and p-1<=n-1).
The quotient displayed in section 2 is therefore zero.
By the exact kernel identity no primitive restriction
survives. This holds for arbitrary positions and arbitrary
smooth tangent cones, not just generic nodes.

In particular choosing finitely many points with fixed
higher-degree tangent cones and twisting to arbitrarily
large m cannot solve the GST source problem, no matter
how many rational primitive Hodge classes the cones have.
To use this route one needs genuinely varying singular
multiplicity or special incidence that leaves this ample
chamber AND supplies a nonzero global extension and period.
The inequality m<=sum_i a_i is necessary, not sufficient.

## 5. Continuation and audit

This route changes the possible local geometry from
one ruling line per node to potentially many Hodge
directions on a higher-degree tangent cone. The exact
global obstruction delta remains explicit and the
source return remains in actual Chow on the original X.
It is not valid to replace G_D with the full local cone
cohomology; section 4 supplies a whole ample regime where
that replacement is wrong. Residue Hodge numbers are
classical geometry, and the coefficient calculations are
exact checks only. The universal source existence for
arbitrary X and prescribed primitive alpha is not established.
