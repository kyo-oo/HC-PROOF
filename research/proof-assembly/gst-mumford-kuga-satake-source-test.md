# Mumford square source from an algebraic adjoint correspondence with a non-scalar mark

Base 0be5b98612709cfe9fba03590ee3f9c53c0a01fb.
The December 8 saved proof-round identified the exceptional
codimension-two cycle on the square of a Mumford-type
abelian fourfold as a concrete missing source. This derivation
tests an adjoint (Kuga--Satake) approach to that named source.

Let A be a Mumford-type abelian fourfold with V=H^1(A,Q), so
over a splitting field the connected Hodge group acts as
SL(V_1) x SL(V_2) x SL(V_3) on V_1 tensor V_2 tensor V_3,
each V_i of dimension two. The symplectic form on V is
the tensor product of the three alternating forms.
We suppress Tate twists in the tensor notation below.
All Hodge claims refer to the actual rational Hodge
group, and all Chow transfers are on actual products of A.

## 1. Exact tensor calculation

In V_i^(tensor 4), let x_i,y_i,z_i be the invariant tensors
obtained by the matchings (12)(34), (13)(24), (14)(23) from
the alternating form, with increasing order in each pair.
They obey x_i-y_i+z_i=0. The tensor square of the adjoint
block Sym^2 V_i has its invariant inverse form proportional
to y_i+z_i=2y_i-x_i: this is the symmetric part in each
of the first and last pairs. The one-dimensional trivial
block has inverse form proportional to x_i.

The adjoint substructure in Sym^2 V is the sum of the
three blocks Sym^2 V_i tensor wedge^2 V_j tensor wedge^2 V_k.
Its respective inverse forms in V^(tensor 4) can be normalized as

    u_i=(2y_i-x_i) x_j x_k,    {i,j,k}={1,2,3}.

Permuting the tensor slots 1 and 3 acts on each (x,y) factor
by x->x-y, y->-y. The transposition (24) induces the same
action on the invariant two-space. Thus the alternating
projection in the pairs (13),(24) is P=(1-(13))/2 on this
tensor invariant space. Its effect on a difference is

    P(u_i-u_j)=(y_i x_j-x_i y_j)(2x_k-y_k) != 0.        (1)

This follows by applying the two displayed substitutions.
The span of coefficient triples with sum zero is the
irreducible standard representation of the group
permuting the three i labels. It follows from (1) that P
is injective on this sum-zero space.

Every divisor-generated tensor in the H^1^4 Kunneth slot
is in the span of x_1x_2x_3, y_1y_2y_3, z_1z_2z_3.
Indeed Hodge classes in degree two on powers of A are
polarization pairings between pairs of copies, since V
is irreducible with endomorphism Q. The three resulting
contractions are fixed under permutations of i. After
applying P, this fixedness remains. Therefore

    if the three a_i are not all equal,
    P(sum_i a_i u_i) has a non-divisor part.              (2)

The trace-zero part in the a_i identifies its nonzero
nontrivial label-permutation component; the equal
coefficient part cannot cancel it.

The pair antisymmetrization is realized geometrically:
pull back on A^4 along the map A^2->A^4 that sends
(a,b) to (a,b,a,b). In cohomology, on the H^1^4
Kunneth summand this cups slots 1,3 and 2,4, with a
common Koszul sign and no mixing of named weights.
The exterior quotient is exactly the above projection
up to nonzero normalization. Algebraic Kunneth projectors
onto H^1 of each A factor are available by interpolation
in pullback by multiplication by an integer >1, with
different eigenvalues on the distinct degrees.

For comparison, among equal label coefficients,
the matching calculation gives

    P(u_1+u_2+u_3) = P(y_1y_2y_3+z_1z_2z_3).

An explicit way to verify it is to expand z_i=y_i-x_i
and apply P using x->x-y, y->-y in all three labels.
Thus the canonically equally weighted adjoint inverse
form alone supplies no exceptional source by the
A^2 restriction. This is an obstruction to this
particular contraction. It does not exclude unrelated
cycles or unequal algebraically realized weights.

## 2. An actual conditional geometric source theorem

Suppose there is a smooth projective K3 surface S with
a rank-nine transcendental Hodge structure T, and an
ACTUAL rational algebraic correspondence
C in CH^2(S x A^2)_Q whose H^2 action identifies T
with the adjoint sum above in H^1(A) tensor H^1(A).
After applying the algebraic projectors for T and
for the two H^1 slots, assume C has exactly that
action on the indicated Kunneth terms.

Suppose furthermore that an actual endomorphism
correspondence R on S acts on T as an element a of
the totally real cubic endomorphism field F, with
a not in Q and with the three embeddings of F
corresponding to the adjoint blocks. This second
hypothesis is not needed if the unweighted pushed
inverse form below already has unequal coefficients.

The algebraic projector onto T for a K3 surface is
obtained from the degree-two diagonal projector
by subtracting the Neron--Severi projector, using a
basis of divisor classes and the inverse of their
intersection matrix. Let U_T in CH^2(S x S)_Q
be this diagonal piece. Its class is the inverse
cup-product pairing on T. Apply C on the two
S-factors to obtain an actual codimension-two
cycle on A^4. Also apply C R on one factor and
C on the other to obtain a second actual cycle.
There is no reliance on the unknown algebraicity
of the Kuga--Satake Hodge map in this step: C is
the explicit additional geometric premise.

The H^1^4 classes so obtained are respectively
sum_i c_i u_i and sum_i c_i sigma_i(a) u_i,
with each c_i nonzero. This follows from
nondegeneracy of the inverse form on the three
inequivalent adjoint factors and invertibility
of C on their sum. If the three c_i are unequal,
the first class satisfies (2). If they are equal,
the three sigma_i(a) are distinct and the second
class satisfies (2). Pulling the appropriate
cycle to the ORIGINAL A^2 as in section 1
gives a genuine exceptional codimension-two
cycle, outside the divisor-generated subspace.

Thus algebraic realization of the adjoint map
and one non-scalar real multiplication on its
K3 carrier would give the requested source on
this Mumford square. The two hypotheses are
separated: an abstract Hodge embedding alone
does not give C, and the fact that real
multiplication preserves the Hodge structure
does not give R.

## 3. Geometry versus Hodge data

Galluzzi, Abelian fourfold of Mumford-type and
Kuga--Satake varieties (Indag. Math. 11 (2000),
547--560, DOI 10.1016/S0019-3577(00)80024-5),
constructs the Hodge-theoretic relation between
Mumford fourfolds and the relevant Kuga--Satake
variety. Real-multiplication Hodge theory and
polarization issues are also discussed by van
Geemen, Real multiplication on K3 surfaces
and Kuga--Satake varieties, Michigan Math. J.
56 (2008), DOI 10.1307/mmj/1224783519.

Neither of the named inputs is being used as
proof of C or R. A Hodge isometry theorem for K3
surfaces does not directly algebraize a generic
element of the totally real endomorphism field:
the latter is self adjoint and is an isometry
only if its square is one. A precise next
geometric test is an actual realization of C
whose pushed inverse pairing has unequal weights,
or an independent algebraic realization of
non-scalar real multiplication together with C.

The finite companion checker verifies the tensor
identities and the two independent trace-zero
projections, not the two geometric hypotheses.
This work is a proof of a sufficient source
construction, not an unconditional solution for
Mumford fourfolds or universal GST.

## 4. Those same actual inputs suffice for all powers

There is an all-weight tensor return directly from C and R,
independent of whether some unrelated exceptional cycle was
known before this test. Keep all coefficients in a finite
splitting field of the representation while constructing
the tensor operators. This is harmless for rational cycle
surjectivity by scalar extension of rational subspaces.

Using the polarization tensor on V, view the two actual
H^1^4 classes of section 2 as endomorphisms of V tensor V.
Their actions are supported on the adjoint sum and are
scalar on each of the three distinct blocks. Choose a
rational linear combination of the two such that the three
nonzero eigenvalues are pairwise distinct. Each forbidden
coincidence excludes at most one rational projective
ratio: the two coefficient vectors on any pair have
distinct ratios because the sigma_i(a) are distinct.
There are only finitely many exclusions. The algebraic
tensor algebra therefore contains the three independent
spectral projectors, by polynomial interpolation including
the zero eigenvalue on the complement.

Here are the actual geometric closure operations used in
this assertion. Permute slots by algebraic coordinate maps,
multiply tensors by external product of cycles, and
contract a pair of H^1 slots by pulling to their diagonal,
multiplying by the (g-1)st power of the polarization on the
merged factor, then pushing along that factor (g=dim A).
This gives the nondegenerate alternating form with its
rational normalization. The inverse pairing is the actual
Poincare divisor class on a pair after identifying A with
its dual up to polarized isogeny. These are genuine
algebraic operations with the appropriate H^1 projectors.
In particular polynomials of the tensor endomorphism and
the identity are realized by actual cycles.

Under End(V)=V tensor V^* the i-th adjoint block is
sl(V_i) tensor id_(V_j) tensor id_(V_k).
Rearranging the tensor of its spectral projector using
the polarization gives its inverse trace-form Casimir
as an operator on two copies of V. The trace form from
End(V) restricts to 4 tr on sl(V_i), since the product
of the two other dimensions is 4. In a basis of V_i,
the full matrix trace Casimir is sum_(a,b) E_ab tensor
E_ba, the flip on V_i tensor V_i. Removing the scalar
matrix block subtracts half the identity. Consequently
the adjoint Casimir on V tensor V is a known nonzero
multiple of tau_i - (1/2) id, where tau_i interchanges
the V_i positions while leaving the other two labels
fixed. Thus each partial flip tau_i is algebraically
realized by these tensor operations.

For every even number of V slots start with a product
of standard tensor-pairing classes. In the three labels
this initially uses the same matching on the slots.
With the independent tau_i one may permute slots in
each label separately and realize any triple of
matchings. The SL_2 first fundamental theorem says
the pair matchings span the invariant tensors of a
two-dimensional standard representation. Taking the
three tensor products gives the whole Hodge-invariant
tensor space on the V slots. The exterior cohomology
on any A^s is obtained from those tensors by placing
each slot on a chosen one of the s factors and taking
cup product. This is actual pullback along repetition
maps A^s->A^r followed by the usual projectors.
Exterior projection is equivariant and surjective,
so it is surjective on invariants by reductivity.
The entire rational Hodge space on every A^s is
therefore algebraic, and the strict GST converse
gives the corresponding actual native fold orbit.

This is conditional on the two explicit original
geometric correspondences. Its tensor and cycle
operations no longer assume any further source on
any power of A.
