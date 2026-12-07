# H02/H08/H09: integral distribution lattice in arbitrary Fermat degree

Continuation of gst-fermat-distribution-source.md, not a replacement
of GSTHypothesis. The purpose is to isolate the actual initial
sources for the geometric concatenation/cancellation theorem in
every degree, including all primes at once.

## 1. Ordinary (unsigned) integral distribution and normal form

Write d=Π_i p_i^k_i, m_i=p_i^k_i, and identify (1/d)Z/Z with
the direct sum of (1/m_i)Z/Z by addition of fractions.
Let D_d be the free abelian group on ALL fractions x in this
group, modulo the relations

    [b] = Σ_(p_i a=b) [a]    for b ∈ p_i ((1/d)Z/Z).

Here include b=0. This is an unsigned distribution object used
only in the proof of the source lattice, not a new GST carrier.

In each coordinate i, if b_i has nonzero order less than m_i,
the relation expresses [b] as a sum over lifts whose order in
coordinate i is multiplied by p_i, while the other coordinates
are multiplied by p_i^(-1). All such expansions terminate and
commute. Indeed multiple lift steps enumerate exactly the same
set of preimages under the product of the chosen prime powers;
cross-coordinate inverse multiplications are permutations.
Thus eliminating all lower nonzero orders leaves only the
symbols with each coordinate either zero or of full order.
This is a genuine integral elimination: the commuting expansion
is identity on remaining symbols and annihilates each eliminated
relation, while expressing every deleted symbol by remaining
ones.

For a support S⊆{1,...,r} of full-order coordinates let
V_S=⊗_(i∈S) V_i, V_i=Z[U_(m_i)], and V_empty=Z.
Let N_i=Σ_(u∈U_(m_i))[u] in V_i. Denote by σ_i the automorphism
multiplying all coordinates except i by p_i, on any V_S with
i not in S. Its powers preserve the sums N_j, j≠i.
The remaining distribution relation in coordinate i not in S
is exactly

    N_i⊗v = D_i v,    D_i=σ_i^(k_i) − σ_i^(k_i−1),
    v∈V_S.

To see this, the original zero-coordinate equation is
[p_i y]−[y] = Σ_(ord(x_i)=p_i)[x_i,y].
Expanding x_i to full order m_i scales y by p_i^(-(k_i−1)).
Substitution gives the asserted relation. If some y coordinate
has lower nonzero order, its equation expands to a sum of
equations of the displayed form, by commuting lifts. Empty
support gives N_i=0, since D_i acts as zero on constants.
There are no remaining relations except these.

**Integral normal-form theorem.** Choose an arbitrary unit
u_i^0 and the free direct complement W_i spanned by the other
unit symbols in V_i. Then

    V_i = Z N_i ⊕ W_i,
    D_d ≅ ⊕_(S⊆{1,...,r}) ⊗_(i∈S) W_i

as free abelian groups (the latter is a normal form, not a
canonical equivariant splitting).

Proof: define normal form by induction on support size.
Decompose a tensor in V_S using the direct sum Z N_i ⊕ W_i
in each factor. A tensor with no N_i remains. If it contains
N_i, replace N_i⊗v by D_i v, and apply normal form on the
strictly smaller support. The choice of norm factor does not
matter: for two such factors N_i,N_j, multiplication by
p_i fixes N_j and multiplication by p_j fixes N_i, so the
two reductions give D_i D_j v and D_j D_i v on the
remaining support. They agree because the multiplicative
permutations commute. Induction on support verifies
independence of all choices and linearity. Hence normal form
annihilates each defining relation, even when v itself
contains norm factors. Conversely every replacement differs
from the original tensor by a defining relation, and normal
form is identity on the indicated direct summands. These
two maps are inverse. In particular D_d is torsion-free and

    rank D_d=Π_i (1+rank W_i)=Π_i φ(m_i)=φ(d).

## 2. The odd quotient has only 2-torsion

Negation of fractions induces an involution j on D_d; the
ordinary distribution equations are compatible with it.
Let E_d and R_d be the signed imbalance group and the
distribution subgroup from the preceding note. Then

    E_d/R_d ≅ D_d / ((1+j)D_d + Z[0] + Z[1/2]),

where the last summand occurs only for even d. Indeed the
unsigned relation at b=0 becomes trivial after negation
and killing self-opposite symbols: nonzero preimages
cancel in inverse pairs, with a possible self-opposite
element killed separately. All other distribution relations
are precisely those defining R_d.

If nx=(1+j)y in the free lattice D_d, applying 1−j shows
n(1−j)x=0, so jx=x. Thus 2x=(1+j)x. Conversely any
j-fixed x has twice its class zero in D_d/(1+j)D_d.
The torsion subgroup of this quotient is therefore exactly
the image of the fixed lattice D_d^j, with exponent at most
two. Classes of [0] and [1/2] are among this torsion; killing
them cannot create higher torsion. Consequently all torsion
of E_d/R_d is elementary 2-primary, and is obtained from
the explicit fixed-lattice calculation in the ordinary
normal form.

The involution respects the filtration of D_d by support
size. The associated graded in support S is the tensor
of the quotients V_i/Z N_i for i∈S. On V_i, j permutes the
unit symbols by u→−u; on the norm line j is identity.
If m_i>2, no unit symbol is fixed, so j on the quotient
has trace −1. If m_i=2, the quotient has rank zero and
trace zero. Hence the total trace on D_d is

    Π_i (1+Tr(j|V_i/Z N_i)).

It is zero for d>2. Since j has order two, its rational
minus-eigenspace has dimension φ(d)/2. Killing the self-
opposite symbols does not change that dimension. Therefore

    rank(E_d/R_d)=φ(d)/2.

By the primitive-conductor Fourier calculation in the earlier
notes, the centered-residue homomorphism F_d has this same
rank, and R_d⊆ker F_d. Thus the quotient of the exact Hodge
imbalance kernel by distributions is precisely the torsion:

    ker F_d / R_d = Tor(E_d/R_d),
    2 ker F_d ⊆ R_d.

This proves the all-degree rational distribution reduction
with its exact integral correction, rather than assuming
saturated distribution generation. It also recovers the
prime-power and mixed-degree observations.

## 3. A finite exact list of genuine source orbits

For each prime p dividing d and each c≥2 with pc|d, c≠2,
take at the conductor pc the distribution tuple
     
    (1, 1+c, ..., 1+(p−1)c, pc−p)

and append pc/2 if p=2. Its length is p+1 for odd p
and four for p=2. It is Hodge by the distribution identity.
Every nonzero distribution imbalance at degree d is Galois-
conjugate, up to coordinate reordering and sign, to a
scaled one from this list.

Indeed if b/d has exact denominator c, then the preimages
under p are the fractions (a+j c)/(pc) with a coprime to c.
There is a unit of Z/(pc) whose reduction mod c equals a,
and multiplication by that unit permutes the complete
preimage set for 1/c to the desired preimage set. This
holds whether or not p divides c, and reduction of units
from d to pc is surjective. If c=2 the original relation
is zero by the inverse symmetry, so it requires no source.
A conductor can be pulled to d on the actual coordinate-
power map of smooth Fermat hypersurfaces, carrying its
primitive eigenline nontrivially to the scaled one.

For the finite 2-torsion correction, use the explicit
normal basis in Section 1 and compute the integer fixed
lattice ker(j−I). Each of its chosen basis elements gives
a lift to the original symbols, then an odd imbalance
v in E_d by the quotient map. Such v is automatically
Hodge since 2v is a distribution combination and F_d
has torsion-free codomain. Every v has a concrete Hodge
tuple representation: use the signed multiplicities and
replace negative symbols by their opposite residues.
If d is even and the length is odd, append d/2; if d
is odd, odd length is impossible by the u=1 centered
equation. Omit zero imbalances. Every resulting nonzero
Hodge tuple has length at least four. These fixed-lattice
representatives together with the distribution list generate
ker F_d over Z, not only over Q.

By the actual source-assembly theorem, proving algebraicity
of every orbit in this explicitly finite list for a fixed d
suffices to construct every Hodge class on every-dimensional
F_d. Conversely, all-dimensional algebraicity implies
algebraicity of each listed orbit because each is a genuine
Hodge character of its specified smooth Fermat hypersurface.

This is a reduction of the required geometric sources. The
identity 2 ker F_d⊆R_d does NOT prove that a half-imbalance
is algebraic when its double is algebraic: that would require
taking square roots of tensor classes and is not justified
by push–pull. The prior degree-12 surface construction is
an example of actually supplying this extra source. General
torsion-source classes and prime p≥5 distribution orbits
still require geometric representatives. No restriction to
Fermat hypersurfaces is implied for the original universal
GST target.

## 4. Exact all-dimensional surface-source compiler

The file gst-fermat-surface-source-compiler.py constructs all
necessary surface generators in quadratic many residue pairs,
rather than enumerating all quadruples. For every unordered pair
(a,b), record its vector of residue sums

    K(a,b) = ([ua]_d + [ub]_d)_u

over one representative in each unit sign-pair. Two pairs have
identical signatures exactly when (a,b,−c,−e) is a Hodge
surface tuple; identity for the negative units follows from
the fact that all entries are nonzero. Any Hodge quadruple
can be expressed as such a pair difference, by negating its
last two residues. Within each signature group it suffices
to take differences with a fixed representative, since the
difference between any two pairs is the difference of their
differences with that representative. Therefore the returned
actual quadruples generate the complete integral surface
imbalance lattice.

Let S be its signed imbalance matrix. For each degree d>2,
verify exactly that rank(S)=floor((d−1)/2)−φ(d)/2 and
every nonzero Smith invariant is one. The previously proved
rank formula for F ensures full rational kernel coverage;
the unit Smith invariants ensure saturation. Combined,
these imply ker F_d = im_Z(S). Every tuple in that kernel
now has a genuine surface assembly by Section 1 of the
companion geometric theorem.

Exact checked examples (all Smith invariants nonzero are 1):

| d | catalog generators | kernel rank |
|---:|---:|---:|
| 28 | 34 | 7 |
| 30 | 102 | 10 |
| 36 | 74 | 11 |
| 42 | 176 | 14 |
| 48 | 98 | 15 |
| 60 | 326 | 21 |
| 66 | 112 | 22 |
| 72 | 154 | 23 |
| 84 | 304 | 29 |
| 96 | 158 | 31 |
| 108 | 164 | 35 |
| 144 | 262 | 47 |
| 216 | 334 | 71 |
| 432 | 622 | 143 |

These finite-degree certificates are independent of the
Fermat dimension, not bounded-dimension tests. In particular
the degrees 28, 30, 42, 60, 66 and 84 extend the prior
finite balanced-product list.

For an individual Hodge target b, the compiler additionally
computes integer Smith transformations P S Q = D. It
solves D y = P v(b) exactly with integer coordinates,
then returns the signed coefficients Q y and their actual
surface generators. Each nonzero coefficient is implemented
by sign conjugation, repeated concatenation, and inverse-pair
cancellation as before. It explicitly verifies S Q y=v(b).
If the equation has no solution, it returns None rather
than constructing unsupported cycles. This is a constructive
algorithm, not just a rank test.

The degree-48 example in the companion note is independently
compiled by the script. The degree-25 elementary fourfold
tuple is rejected by this surface compiler, as expected.
The normal-form script independently checked all unsigned
distribution relations, the involution j²=1, its trace,
and agreement of the two signed Smith presentations in
27 degrees through 330, including three-prime degrees.
These are reproducible integer checks on the algebraic
reduction, not a proof of geometric source classes for
arbitrary smooth projective X.
