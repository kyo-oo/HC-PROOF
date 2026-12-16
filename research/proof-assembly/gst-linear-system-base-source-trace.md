# Linear-system base-source trace, including singular cut families

Base: 54a336ee400637745c83367b552d490b403d44b5.
This extends `gst-relative-hilbert-trace-return.md` to actual ambient
cycle classes on cuts with a fixed base locus, allowing singular cuts.
The immutable target is the original primitive source and GST word.
No smoothness of the cut is required for the ambient source trace.
All coefficients are rational.

## 1. Statement and exact scope

Let X be smooth connected projective of dimension n, L a line bundle,
and V a nonzero linear subsystem of H^0(X,L), with dim P(V)=r>=1.
Assume each member is an effective Cartier divisor D_s of X. Let Z
be the reduced common zero locus of V, and j:Z->X its inclusion.
Let d be a nonnegative dimension, at most n-1. For a very-general
parameter s in P(V), the following containment holds for ambient
cycle classes (proper pushes along D_s->X):

    cl_X(CH_d(D_s))
      <= c1(L) cl_X(CH_(d+1)(X)) + cl_X(j_* CH_d(Z)).       (1)

In fact the same equality holds here, since every cycle on Z lies
in every D_s, and multiplication by c1(L) on a cycle of dimension
d+1 can be realized by its refined Cartier intersection with D_s.
No cycle-class statement on the possibly singular D_s is assumed
in this notation: cl_X means the class on the smooth original X.
This is an equality of rational subspaces of H^(2n-2d)(X), not an
assertion of equality of Chow groups of the cuts themselves.

## 2. The fixed ambient class spreads on a dominating Hilbert component

The universal divisor I is a Cartier hypersurface in X x P(V),
with its proper maps to X and P(V). Every nonzero section has an
effective Cartier zero scheme and the universal divisor is flat
over P(V) (fiberwise regularity of the defining section). It
need not be smooth, and the argument does not require it to be
irreducible or reduced. Use the relative Hilbert schemes of
I->P(V), with the fixed X-polarization. Remove from P(V) the
countable union of proper closed images of non-dominating
irreducible components. The resulting very-general set has the
property that every integral W of dimension d in D_s is a point
on a Hilbert component T dominating the whole parameter space.

The universal flat W-family over T, viewed as subschemes of the
FIXED X, has constant ambient homology class on connected T.
This is the usual compatibility of cycle classes and flat families
on a smooth projective ambient; no cohomological local system of
singular cuts is needed. Let beta be the class of W in X.
Choose a generically finite dominant multisection T'->P(V) as
in the preceding note, and shrink to a finite-etale open of
degree m. Trace the relative fundamental cycles by proper push
into I over this open and divide by m. Their ambient fiber classes
are all beta. Closing the traced cycle gives

    C in CH_(d+r)(I).

Over a nonempty parameter open its restriction, pushed into X,
has class beta. It is enough to compute that class for ANY such
fiber; it equals the class of the original W on X even if that
original point is outside the smaller open. Rational combinations
of W are covered by linearity. This construction needs actual
Hilbert points, never an abstract Hodge-class extension premise.

## 3. The projective bundle away from the fixed base

Put U=X\Z. Away from Z the evaluation V tensor O_U->L|U is
surjective; its kernel K is a vector bundle of rank r. Hence

    I_U = P_U(K),      xi = c1(O_P(V)(1))|I_U.

The projective-bundle formula in homological grading writes

    C|I_U = sum_(j=0)^(r-1) xi^j p_U^* b_j,
    b_j in CH_(d+1+j)(U).

Lift each b_j to an actual Chow cycle class bbar_j of dimension
d+1+j on X by localization. In the smooth ambient X x P(V),
form the flat pullbacks of bbar_j and take their refined Gysin
intersection with the Cartier divisor I, then multiply by xi^j.
These are honest cycles C_j in CH_(d+r)(I); restricted to I_U
they equal the indicated projective-bundle terms. Indeed over U
the incidence is flat over U, so this Cartesian square gives
ordinary flat pullback in the refined Gysin formula.

By the Chow localization sequence for I_U open in I, the
difference C-sum C_j lies in the image of

    CH_(d+r)(Z x P(V)) -> CH_(d+r)(I).

Here the reduced closed complement is exactly Z x P(V), because
all sections vanish on Z. Chow groups and their localization
are unchanged by reduction. The product projective-bundle formula
writes a preimage of that difference as

    sum_j xi^j p_Z^* z_j,    z_j in CH_(d+j)(Z).

This works even when Z is singular. No inverse pullback from
singular X_s has been introduced.

Push all these cycles to X x P(V) and restrict to an arbitrary
parameter point using the regular Gysin map into the SMOOTH
product. For j>0 all terms with xi^j restrict to zero, by the
projection formula with the parameter hyperplane line bundle.
For C_0 the push to the product is the intersection of the
flat pull of bbar_0 with the class of I. That class is

    [I] = pr_X^* c1(L) + pr_P^* c1(O_P(V)(1)).

Thus its restriction to X is c1(L) cap bbar_0. For the terms
supported on the base only z_0 remains, with ambient image j_*z_0.
For parameters in the open where the traced family is finite
etale and flat, restriction of its pushforward really is the
traced fiber cycle; this is proper-push/Gysin compatibility.
Its ambient class is beta, so we have established

    beta = cl_X(c1(L) cap bbar_0 + j_* z_0).                (2)

This proves (1). The lifts bbar_j need not be unique; different
choices change the base-supported correction, but not (2).
No Chow moving lemma on a singular cut is needed. The converse
containment in (1) follows from the refined Gysin map for its
Cartier embedding: D_s proper-push of that map equals c1(L) cap,
and the inclusion Z->D_s gives the other summand. The resulting
ambient equality is valid for all very-general s simultaneously
in a fixed finite-dimensional linear system.

## 4. Exact primitive detection criterion for a varying nodal system

Let n=2p, d=p, take L=H^m for an ample H with h=c1(H), and let P
be the rational primitive middle Hodge space of the original X.
For every alpha in P the first summand of (1) pairs to zero because
h alpha=0. Consequently for very-general s,

    exists an actual p-cycle on D_s detecting alpha on X
      iff exists an actual p-cycle on Z detecting alpha on X. (3)

In terms of annihilator subspaces of P, equation (3) is an equality
for the whole primitive space at once, including arbitrary rational
linear combinations. No assumption of Hodge algebraicity is used
in this AMBIENT CYCLE assertion. It remains valid for singular,
reducible or nonreduced Cartier members, since the trace is through
the fixed smooth X and its ordinary Chow groups.

Suppose now additionally p>=2, D_s is integral, and Hodge
algebraicity is known in codimension p-1 on its projective smooth
resolution. The branch's `singular-hyperplane-universal-source.md`
proved that a nonzero alpha restriction in H^(2p)(D_s,Q) is
equivalent to an actual p-cycle on D_s detecting alpha: top-weight
strictness passes it to the resolution, the Hodge pairing and
lower-dimensional source hypothesis give an algebraic complementary
probe, and proper push returns to D_s. The reverse follows by
cap-product naturality. Combining with (3) gives

    alpha|D_s != 0
      iff some actual p-cycle on Z pairs nontrivially with alpha,

for very-general integral cuts in ANY given system, including a
system whose general members are nodal. In particular when dim Z<p
no middle primitive direction can be detected on a very-general
member under that lower-dimensional source hypothesis, even if the
members are singular. When dim Z=p, the available detecting vectors
are precisely the span of the classes of its p-dimensional components
modulo primitive orthogonality. Higher-dimensional Z uses CH_p(Z)
instead. This is the exact stable-base source budget on a fixed
varying linear system, as an equality rather than a necessary rank
estimate.

Together with the relative Hilbert trace dimension descent, at a
minimal possible failure of GST's geometric Hodge source the only
problem is even primitive middle. Varying integral nodal cuts over
linear systems with fixed base must then supply actual detecting
base cycles (for their very-general members). A special fiber can
still have independent extra sources on Hilbert components not
dominating the parameter. Nonlinear families or genuinely changing
base loci need not obey this fixed-system budget without further
analysis. This theorem neither assumes nor establishes existence
of a suitable universal base cycle; it gives an exact extraction
of any claimed varying-family source into original-X cycles.

## 5. Explicit prescribed-node degree boundary, including moving nodes

Let H be very ample, n>=2, and S={x_1,...,x_k} any k distinct points
of X, k>=1. Impose double vanishing at S and consider

    V_S = H^0(X,I_S^2 tensor H^m),   m>=2k+1.

The common zero support of this system is exactly S. Indeed for
any y outside S choose sections l_i of H passing through x_i but
not y. Their squared product has degree 2k, vanishes to order at
least two at all x_i, and is nonzero at y. Multiply by a section of
H^(m-2k) nonzero at y. This proves the assertion for every y, not
only generic y. A fixed nonzero such squared product times a
nonzero section of H^(m-2k-1) and all sections of H gives a
subsystem inducing the original embedding on a nonempty open.
Thus the map of the full system is birational onto its image,
and Bertini irreducibility applies (no fixed divisor and image
of dimension n>=2).

At x_i, choose a product of squared sections through the other
points, all nonzero at x_i. Its degree is 2(k-1). Multiply by
products of two sections of H vanishing at x_i and by a section
of any remaining power nonzero at x_i. Very ampleness generates
all cotangent directions at x_i, so the quadratic initial forms
of this subsystem span Sym^2 T^*_(x_i)X (after using a line-bundle
trivialization). The nondegenerate Hessian condition is therefore
a nonempty open at each x_i; the finite intersection of these
opens is nonempty. Bertini off S gives smoothness elsewhere.
Hence the very-general member is integral with precisely k
ordinary nodes, one at each x_i.

For n=2p with p>=2, section 4 shows that on such a very-general
member no actual p-cycle detects any primitive middle direction
on X: its fixed base support S is finite. If the codimension-(p-1)
Hodge source is known on a smooth resolution of the member,
then every primitive rational Hodge class restricts to zero.
For p=2 the lower-dimensional input is unconditional by
Lefschetz (1,1). For larger p it follows under dimension induction.
This is a sufficient degree boundary, not a claimed optimal bound.
In particular node count and the ordinary-node Hessian conditions
by themselves cannot establish the requested universal detector.

The statement also holds jointly for a very-general collection of
moving ordered nodes and a very-general member with those nodes.
For clarity, the ordered distinct-point configuration T is an
irreducible open of X^k. The first-jet evaluation maps at the
k points are surjective simultaneously in degree m>=2k-1:
for each x_i multiply a section with its desired first jet by the
squared product through the other points, nonzero at x_i, and
use other powers nonzero at x_i. The contributions vanish to
order two at every other point. This gives independent arbitrary
jets, including the constant terms, so the kernels form a vector
bundle over T. Its projectivization P is the full parameter for
ordered nodes with their chosen sections, before requiring the
open ordinary-node conditions.

Apply relative Hilbert schemes to the universal divisor over P,
which still lives in the fixed X. Remove the countable proper
closed images of non-dominating Hilbert components. Every actual
cycle on a very-general pair lies on a dominating component,
proper over P and hence surjective onto P, with constant ambient
cycle class. Fix ANY one node configuration t0 in T and take a
very-general section in its linear-system fiber for which (1)
holds. Each dominating component contains a Hilbert point above
this pair, so its ambient class is also represented on that
fixed very-general section. By (1) the class is c1(L) times an
ambient class (the fixed base is finite). Thus every actual
ambient p-cycle class of a very-general moving-node pair is
also in the Lefschetz-source sector. The same primitive
vanishing conclusion follows under the stated Hodge input.

This rules out the very-general prescribed-node regime even
when both the nodes and the cuts genuinely vary. It does not
rule out special incidence components, tightly constrained
lower-degree systems, or families whose nodes force a new
positive-dimensional base locus containing a detecting cycle.
The original GST universal source construction must supply
such additional geometry, not merely increase unconstrained
node count within a high-degree system.
