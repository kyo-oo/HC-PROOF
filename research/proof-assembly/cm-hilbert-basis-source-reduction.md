# Finite primitive-source reduction for every fixed simple CM abelian variety

This is a further classical–GST theorem. It uses the exact original
individually realized graph-word category and the multiplicity-free
fold compiler in classical-graph-representation-fold.md.

## Canonical CM character decomposition

Let A/C be a simple CM abelian variety of dimension g, with CM field K
of degree 2g in End^0(A). Write the Hodge group torus as T.
Over C,

    H^1(A,C) = direct sum_{sigma:K->C} L_sigma,

where each L_sigma is a one-dimensional eigenspace. Restrict its
character to T and denote it by chi_sigma in X^*(T_C). Polarization
gives chi_(bar sigma) = -chi_sigma (additive character notation).
Since -I is in the Hodge group, a zero-sum nonnegative character
combination has even total degree.

For each r>=1, put V_sigma=C^r. The exterior algebra of
H^1(A^r,C) has Hodge-invariant weight-p space

    W_p(A^r)_C =
      direct sum_{k_sigma in [0,r],
                  sum k_sigma = 2p,
                  sum k_sigma chi_sigma = 0}
        U_k(r),
    U_k(r) = tensor_sigma wedge^(k_sigma) V_sigma.

The equality with rational Hodge classes tensored with C uses the
canonical Hodge group (not just the stabilizer of a single
Hodge circle over C). This avoids confusing complex (p,p) classes
with rational classes.

End^0(A^r) contains M_r(K). Over C its invertible group is
the product of GL_r factors indexed by sigma. The actual
isogenies given by nonsingular matrices over an order of K are
Zariski dense in this product: choose a Z-basis of the order;
the embedding matrix is invertible over C by separability of K;
a polynomial vanishing on every lattice point outside the
determinant norm hypersurface is zero. The pushforward span
equals the pullback span by clearing a rational denominator
of an inverse isogeny, and the degree formula.

Every U_k(r) is irreducible for this product group. Distinct k
give nonisomorphic modules (their independent centers have
distinct characters). Hence the original graph word algebra
is multiplicity-free on every weight of every power of A.

## Finite sources, not infinitely many arbitrary targets

Form the balanced nonnegative semigroup

    S = { k in N^(2g) : sum k_sigma chi_sigma = 0 }.

It is the integral lattice points of the rational polyhedral cone
cut out by those integer linear equations and k_sigma>=0.
Gordan's lemma gives a finite Hilbert basis B of nonzero
indecomposable generators. This is a finite arithmetic object
computed from the character relations of the exact Hodge group.
For h in B set

    r_h = max_sigma h_sigma,    p_h = (sum h_sigma)/2.

The component U_h(r_h) therefore occurs in the canonical
Hodge weight p_h on A^(r_h).

**Finite source test:** for every h in B, there is a genuine
rational algebraic cycle on A^(r_h) whose class has nonzero
projection on U_h(r_h) after complexification.

Conjugate h may be tested together: a rational cycle with
nonzero projection on one member of a Galois orbit has
the corresponding nonzero projections on its conjugates.

### Theorem: the finite source test is equivalent to strict GST on all A powers

Necessity is the original GST implication: if the graph/finite
word condition holds on every power and weight, all rational
Hodge classes are algebraic. Their complexified span equals
each canonical Hodge space, so each U_h has a nonzero projection
of an actual rational native cycle.

For sufficiency, fix r,p and any balanced multi-index k with
0<=k_sigma<=r and sum k_sigma=2p. Write

    k = h^(1)+...+h^(t),   each h^(j) in B.

Each r_(h^(j))<=r, since the coefficients are nonnegative.
By the finite source test, there is an algebraic class with
nonzero projection onto U_(h^(j)) on that smaller power.
Pull back under the projection A^r -> A^(r_(h^(j))).
Its nonzero h-component survives as exterior inclusion in
the first coordinates.

The complexified span of the algebraic classes is stable under
all actual graphs and hence under the product matrix algebra
of their complex representation. Applying the block projector
and arbitrary block endomorphisms (as complex linear combinations
of the same actual graph pushforwards) shows that the entire
U_(h^(j))(r) is in that complexified algebraic span. This does
not assume a geometric projector from an arbitrary complex matrix:
it uses the graph-span theorem above, and only asserts membership
in the complexification of a rational span of actual cycles.

For each sigma, choose disjoint coordinate subsets
I_(j,sigma) of sizes h^(j)_sigma, possible because their total
size is k_sigma<=r. The corresponding pure exterior monomial
u_j is in U_(h^(j))(r), hence belongs to the complexified
algebraic span. Their cup product is, up to sign, the pure
exterior monomial with the union of all these subsets.

    u_1 cup ... cup u_t != 0 in U_k(r).

The product of algebraic classes is algebraic; as the factors
are complex linear combinations of rational algebraic classes,
the product remains in the complexification of their algebraic
span. Repeating for all coordinate subsets proves
U_k(r) is contained in that span. Doing this for each balanced
k gives the full W_p(A^r)_C; equality descends by dimension to Q.

More importantly for the ORIGINAL strict GST law, choose a
rational algebraic seed with nonzero projections on every
U_k(r). Such a seed is a rational combination of the finitely
many products just constructed, outside a finite union of
proper subspaces. The graph representation is multiplicity-free,
so Section 1 of classical-graph-representation-fold.md gives
one finite rational word of individually realized actual
isogeny graphs whose orbit of this native seed spans W_p.
This proves NativeGSTSingleFoldOrbitLaw on every A^r, and the
original Hodge landing applies. No aggregate-only correspondence
has entered the proof.

**Consequence:** for a fixed simple CM A, the infinite collection
of GST requirements on all powers and all codimensions reduces
exactly to a finite list of primitive geometric source tests.
The character arithmetic identifies precisely which geometric
sources are needed, but does not itself prove them algebraic.

## Explicit balanced relation example matching the two Weil channels

Suppose the four paired weights have only the one relation
chi_1+chi_2+chi_3+chi_4=0, besides their negative conjugates.
Equivalently choose three free characters e1,e2,e3 and take
chi_4=-e1-e2-e3. Put d_i=k_i-k_(bar i).
The balanced equations say d_1=d_2=d_3=d_4=t.

If t>=0, subtract t copies of the positive four-channel vector;
if t<=0 subtract -t copies of its negative counterpart. What
remains is a nonnegative sum of the four pair vectors.
Each pair vector and each four-channel vector is indecomposable.
Thus the Hilbert basis is exactly the four elementary pairs
and the two complementary exceptional vectors:

    h_i=e_i+e_(bar i)    (i=1,2,3,4)
    h_+=e_1+e_2+e_3+e_4
    h_-=e_(bar1)+e_(bar2)+e_(bar3)+e_(bar4).

All six r_h equal 1. Pair source classes are provided by
pullbacks/linear combinations of the polarization under
K-endomorphisms; on complexification their components can
be separated using distinct center characters. The two
exceptional components are conjugate and need one nonzero
rational Weil source. Once that one source exists, the theorem
proves all powers and all weights in the strict GST graph
category.

This is a character-lattice computation under the stated
one-relation condition; it does not assert this is the exact
Hodge torus of every Weil fourfold.

## Limits

For a general CM type the Hilbert basis can have higher
coordinates, so some finite primitive tests concern higher
powers. Gordan's lemma gives no proof of those geometric
tests. For non-CM and non-abelian varieties this character
argument is not the relevant representation decomposition.
The universal GST statement for arbitrary smooth projective X
is not inferred.

## Constructive bounded word search

The graph-span proof also yields an explicit finite search
rather than an unbounded appeal to density. Write matrices
over a Z-basis of the endomorphism order, with s=[K:Q],
and write their determinant norm as a polynomial Delta of
degree sr. Pullback on H^(2p) is polynomial in the matrix
entries of degree 2p. If a functional on the operator span
vanishes on all nonsingular matrices in the integer grid
{0,...,2p+sr}, multiply its evaluation polynomial by Delta.
The resulting polynomial vanishes on the complete grid:
on singular matrices Delta is zero. Its degree in each
variable is at most 2p+sr, so interpolation proves that it
vanishes identically. Since Delta is a nonzero polynomial,
the evaluation polynomial is zero. Thus this one finite
grid spans the full rational representation algebra.
Convert every pullback in the grid to a nonzero rational
multiple of the pushforward of an actual inverse-clearing
isogeny. A basis of the span is extracted by exact elimination.

If D=dim W_p and a seed satisfies the nonzero-block condition,
the Krylov determinant in the coefficients of a graph-algebra
basis has total degree D(D-1)/2 and is nonzero as a polynomial.
Interpolation again ensures a grid of coefficients
{0,...,D(D-1)/2} contains a successful tuple. The word uses
at most dim S graph-basis elements. All arithmetic is rational
and finite. Its huge worst-case size is not an efficiency
claim; the point is that the geometric source problem and
a finite exact compiler are now separated.
