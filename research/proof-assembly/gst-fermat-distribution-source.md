# H02 × H08 × H09: integral character assembly by actual correspondences

This execution extends the actual Fermat product-return construction
in gst-fermat-balanced-product-return.md. The target is still the
production of algebraic sources, not a change to GSTHypothesis.
No claim of historical priority for classical Hodge-conjecture cases
is made. All statements here concern Fermat hypersurfaces.

## 1. Addition and inverse cancellation are geometric operations

Let F_d^r be the smooth complex Fermat hypersurface of degree d and
dimension r. Use the primitive character convention of the preceding
note: a tuple b of length r+2, all entries nonzero modulo d, sum zero
modulo d. An even-length tuple is called Hodge if, for every unit u
modulo d, its least-positive residues sum to d times half its length.
Call it algebraic if its primitive eigenline is in the scalar extension
of the rational cycle-class image. Galois conjugation preserves this
property, so this definition is equivalent to algebraicity of the
entire rational Hodge orbit.

Recall the resolved product map from that note:
B=Bl_C(F_d^r × F_d^s) with blowdown π and actual morphism
f:B→F_d^(r+s), generically finite of degree d. A split into groups A,B
of lengths r+1,s+1, with nonzero c=−sum(A) mod d, identifies the
target line under π_* f^* with the tensor of appended lines (A,c)
and (B,−c). The exceptional summand is excluded by the two nontrivial
last-coordinate characters. Conversely f_* π^* returns that tensor
to the target line, with nonzero scalar since f_*f^*=d.

**Opposite-pair equivalence.** For a Hodge tuple b of even length at
least four, append (a,−a). Split the enlarged tuple into the triple
(a,−a,b_j) and the remaining entries. The two appended characters
are (a,−a,b_j,−b_j), a surface character, and b itself.
The surface line is algebraic by Lefschetz (1,1), or by the
maximal-plane construction. Therefore algebraicity of b implies
algebraicity of its padding by product and pushforward. Conversely
pull back an algebraic padded line by f and push by π; this gives
the nonzero tensor of the surface line and b. Multiply by the
dual inverse-character surface class and push along the surface
projection. Its pairing is nonzero by Poincare duality and
character orthogonality, and it is algebraic by the same surface
theorem. This gives an actual algebraic representative for b.
The two operations work even if a=−a modulo d.

**Concatenation.** For algebraic Hodge tuples b,b' each of even
length at least four, choose c among the entries of b'. Pad b by
(c,−c), and take the split of the desired concatenation into the
entries of b plus c, and b' with that occurrence of c deleted.
The first group has sum c modulo d, so its appended character is
the padded b; the second appended character is b'. Both factors
have even dimension at least two. Their actual algebraic cycle
product returns the concatenated character under f_*π^*.
This does not require a balanced triple in the concatenation.

**Integral imbalance assembly theorem.** Let E_d be the free
abelian group on nonzero residue symbols e_a subject to
e_(−a)=−e_a and e_(d/2)=0 when d is even. Put
v(b)=sum_i e_(b_i). If v(b) is an INTEGER combination of the
imbalances of known algebraic Hodge tuples, then b is algebraic.

Proof: negative coefficients are implemented by replacing every
entry of the corresponding generator tuple by its negative
(Galois conjugation). Repeat generators according to the absolute
integer coefficients; concatenate them by the operation above.
The resulting algebraic tuple has imbalance v(b). Two even-length
tuples of equal imbalance differ only in the number of opposite
pairs of each type. For the possible self-opposite symbol their
multiplicities agree modulo two, since both total lengths are even
and all other multiplicity parities are fixed by the imbalance.
Pad to the coordinatewise common multiset, then cancel pairs to
reach b; every intermediate length is at least four. If the
imbalance is zero, b is directly opposite-paired. This is covered
by maximal planes. Thus actual cycles are obtained in all cases.
No division in the imbalance lattice is allowed: rational-span
membership alone would not justify cancelling a tensor power.

## 1.1. Direct source beyond the old balanced-split criterion

For d=48, the fourfold tuple

    b = (3,19,22,30,33,37)

has no balanced triple for all units. Nevertheless take three
actual Hodge surface tuples

    s1=(37,13,22,24),  s2=(33,9,30,24),  s3=(35,19,3,39).

For each the centered residue sums vanish for every unit.
Concatenate s1,s2,s3 using the actual geometric operation
of Section 1. The resulting length-12 tuple has three
opposite pairs (13,35), (9,39), (24,24). Cancel them by
surface dual push–pull to obtain b. This gives the original
fourfold character an actual algebraic source even though
the original length-six tuple admits no first balanced even
split. It is a geometric witness recipe, not an inference
from the rank of a synthetic carrier. The accompanying
script verifies these exact residue statements.

## 2. Distribution relations supply initial algebraic sources

For a nonzero residue a, define the integer-valued function on the
unit group U_d by F_a(u)=2[ua]_d−d. This defines a homomorphism
F:E_d→Z^(U_d), since F_(−a)=−F_a and the central F is zero.
An even-length tuple b is Hodge exactly when F(v(b))=0.

Let ℓ divide d be prime, and let b be a nonzero multiple of ℓ.
For any solution ℓa=b mod d,

    F_b = Σ_(j=0)^(ℓ−1) F_(a+j d/ℓ).

Indeed for each unit u the transformed preimages, in some order,
are r+j d/ℓ, where 0<r<d/ℓ and [ub]_d=ℓr. Summation of these
residues gives ℓr+d(ℓ−1)/2, yielding the centered identity.
Every preimage is nonzero.

The corresponding integral relation vector
e_b−Σ_j e_(a+j d/ℓ) is, up to sign, the imbalance of a Hodge tuple:

* ℓ=2: (a,a+d/2,−b,d/2), length four;
* ℓ odd: (a,a+d/ℓ,...,a+(ℓ−1)d/ℓ,−b), length ℓ+1.

These tuples specify genuine primitive lines, with the correct
Hodge criterion for every unit, not just one complex eigenspace.
In particular all ℓ=2 and ℓ=3 relations have actual surface-cycle
sources. Write R_d for the integral subgroup generated by all
such distribution vectors (for every prime divisor).

## 3. Prime-power theorem

For d=ℓ^k, ker F=R_d integrally.

First eliminate nonunit residue coefficients in descending order
of ℓ-adic valuation. For noncentral b with valuation j>0,
the ℓ preimages all have valuation j−1, so subtraction of its
relation eliminates e_b without introducing any coefficient of
valuation j or higher. Central symbols are zero. After the
finite elimination only unit symbols remain.

The functions F_a for unit a modulo the opposite relation are
linearly independent over Q. Indeed the convolution matrix on
the odd character subspace of U_d has eigenvalues, up to
permutation or complex conjugation,

    Σ_(a∈U_d) χ(a)(2a−d)=2 Σ_(a∈U_d) aχ(a)

for odd multiplicative characters χ. If χ is induced from
conductor ℓ^j, every lift of each primitive residue is a unit,
and this sum is ℓ^(k−j) times the corresponding conductor sum,
because the constant correction is multiplied by Σχ=0.
For a primitive odd character the conductor sum is nonzero
by the Dirichlet functional equation and nonvanishing of
L(1,χ-bar) (equivalently B_(1,χ)≠0). Thus the remaining
unit coefficients are zero. The case d=2 has E_d=0.

Consequently for ℓ=2 or 3, every Hodge character in every
even dimension has an explicit integral assembly from surfaces.
Every middle rational Hodge class is a sum of the resulting
rational orbits and the ambient hyperplane power. In odd
dimension only the ambient even-degree classes occur; all
nonmiddle even-degree classes are likewise ambient by Lefschetz
and duality. Hence the Hodge conjecture holds on all F_(2^k)^r
and F_(3^k)^r by this construction.

For larger odd prime ℓ, the same integral proof reduces all
dimensions and degree ℓ^k to one specified orbit in dimension
ℓ−1 for each conductor ℓ^j, 2≤j≤k:
    
    (1,1+ℓ^(j−1),...,1+(ℓ−1)ℓ^(j−1),ℓ^j−ℓ).

Indeed a relation with b of valuation v≥1 scales from degree
ℓ^(k−v+1), its preimage a becoming a unit there. All choices
are unit conjugates of the displayed tuple, up to permutation.
The finite power morphism from F_(ℓ^k) to the lower-degree
F_(ℓ^(k−v+1)) (coordinate powers ℓ^(v−1)) pulls this line to
the scaled line, nontrivially by its generically finite degree.
Thus one algebraic source orbit at each specified conductor
would suffice, and every such orbit is itself Hodge.

## 4. Two-prime mixed-degree integral theorem for 2^a 3^b

We prove more than a rank calculation: for a,b>0, degree
d=2^a 3^b has its full integer Hodge imbalance kernel generated
by surface tuples. The potential torsion in the distribution
quotient requires a separate source.

Write m=2^a, n=3^b; identify fractions of denominator dividing d
with pairs (x,y) of fractions of denominator dividing m,n,
respectively, via addition x+y in Q/Z. The symbols [x,y] obey
[x,y]=−[−x,−y]; self-opposite symbols are zero and [0,0]=0.
The distribution relation for p=2 has the form

    [2x,2y] = Σ_(2x'=2x) [x',y],

where multiplication by 2 is invertible on the n-component.
There is the symmetric q=3 relation on y. We use additive
notation for these formal symbols, not for cycles.

Whenever x is nonzero of order less than m, the first relation
with left x expresses its symbol as a sum of symbols whose
x-components have twice that order, with the other component
scaled by 2^(-1). Similarly for y of nonzero order less than n.
These are integral eliminations. The two expansion procedures
commute: simultaneous lifts are exactly the set of pairs
(ξ,η) with 2^i 3^j ξ=x and 2^i 3^j η=y, where the
invertible cross-factor multiplications are understood,
and i,j are the required number of steps. Negation permutes
the lifts, so this also respects the odd-symbol quotient.
If a self-opposite symbol is expanded, its lifts are paired
with their negatives and sum to zero.

After eliminating all lower-order nonzero components, the
remaining free odd symbols are:
A(x)=[x,0] with x of exact order m;
B(y)=[0,y] with y of exact order n;
C(x,y)=[x,y] with both orders full.
All nonzero-component distribution relations disappear
because they define precisely these expansions.
The remaining relations, where the left component in the
distribution direction is zero, reduce to the following:

    R_A(x) = A(3^b x)−A(3^(b−1)x)−Σ_(ord(y)=n) C(x,y),
    R_B(y) = B(2^a y)−B(2^(a−1)y)−Σ_(ord(x)=m) C(x,y).

For example the original p=2 zero-component relation is
[0,2y]−[0,y]=Σ_(ord(x)=2)[x,y].
Expansion of each x to full order m gives
Σ_(ord(x)=m)[x,2^(-(a−1))y]; writing the last y as z gives
R_B(z). If y had lower nonzero order, expanding it gives
a sum of such full-order relations, and if y=0 its right
side vanishes by sign symmetry. The q=3 argument is
identical. Thus the reduced presentation is exact, not merely
a quotient of the original distribution presentation.

When m=2, the pure A-symbol is zero and C has one odd basis
symbol per pair ±y; the mixed part of R_B is minus this
basis. R_A is identically zero. Hence the quotient E_d/R_d
is free of rank |U_m||U_n|/2.

When m≥4, choose representatives x_i,y_j of sign-pairs
of full-order fractions. Write C^+_(ij)=[x_i,y_j],
C^-_(ij)=[x_i,−y_j]. The mixed coordinates of R_A(x_i)
are −1 on C^+ and C^- in the corresponding row;
those of R_B(y_j) are −1 on C^+ and +1 on C^− in
the corresponding column. Consequently a rational
linear combination of these relation generators with
coefficients s_i,t_j can be integral only if

    s_i+t_j ∈ Z and s_i−t_j ∈ Z for all i,j.

This implies that either all coefficients are integers or all
are half-integers with fractional part 1/2. The relations
are rationally independent by their mixed coordinates.
The half-sum of all R_A(x_i),R_B(y_j) is itself integral:
each pure-coordinate difference is a signed permutation
minus another signed permutation, so the difference of
the two all-ones vectors is even; the mixed coordinates
are visibly even before division by two. Therefore the
distribution quotient has exactly one Z/2 torsion summand
and free rank |U_m||U_n|/2.

For completeness, F has precisely that rational rank for any
d>2. Every odd character χ of U_d comes from a primitive
odd character of some conductor c|d. On the residue a=d/c,
the function F_a(u) depends on the image u mod c, and
its Fourier coefficient at χ is a nonzero multiple of
the primitive conductor sum Σ_(v∈U_c) vχ(v), as above.
The orbit of F_a under the unit action therefore contains
the χ-component in its span. All odd components occur as
χ varies. F has image in the odd function space, whose
dimension is |U_d|/2, so equality follows.
It follows in the exact reduced presentation that the
kernel modulo distributions is precisely the torsion just
computed: zero if a=1, order two if a≥2.

### 4.1. The missing torsion class is an actual degree-12 surface

In degree 12 use the Hodge tuple s=(1,4,9,10).
Its residue sums for u=1,5,7,11 are all 24.
For m=4,n=3 choose x=1/4 and y=1/3.
The four entries of s correspond to
(−x,y), (0,y), (−x,0), (1/2,y), respectively.
Expanding the last symbol gives C^-−C^+.
Hence its imbalance in the reduced presentation is

    v(s) = B−A−C^+
         = (R_A(x)+R_B(y))/2,

since R_A=−2A−C^+−C^- and
R_B=2B−C^++C^-.
It is the nontrivial torsion element, and s has an actual
surface-cycle source by Lefschetz (1,1).

### 4.2. This class survives in every degree with 12|d

Let a≥2,b≥1, and embed degree-12 fractions into those
of degree d (unchanged fractions, scaled residue labels).
Distribution relations of degree 12 are also distribution
relations at degree d: each prime preimage set already has
exactly that prime number of elements at degree 12, so
there are no additional preimages at the larger degree.
The exact expansion of the degree-12 relation R_A(x)
in the reduced degree-d presentation is

    Σ_(ord(w)=m, 2^(a−2)3^(b−1) w=x) R_A(w).

Indeed the pure degree-12 difference A(3x)−A(x) expands
to the corresponding difference of sums of A(3^b w) and
A(3^(b−1) w). The mixed sum over the two order-three
fractions expands over all full-order y and exactly these w,
because 2 is invertible on the n-component. The R_B(y)
relation expands symmetrically as

    Σ_(ord(z)=n, 3^(b−1)2^(a−2) z=y) R_B(z).

Each of the sets in these formulas contains exactly one
representative of each relevant full-order sign-pair:
the lower images are ±1/4 and ±1/3 respectively, never
self-opposite. Thus the embedded v(s), expressed as half
of the displayed sums, has coefficient 1/2 or −1/2
on every relation generator of the full presentation.
By independence it is not an integral relation vector.
It therefore generates the unique order-two kernel class.

On actual Fermat surfaces the finite coordinate-power map
F_d^2→F_12^2 pulls the rational Hodge orbit of s nontrivially
to its scaled orbit; equivalently the scaled tuple is itself
a rational Hodge surface character. This provides the
additional algebraic source, not a formal assumption of
saturation. The whole ker F is generated integrally
by R_d and v((d/12)s). All distribution relations are
surface imbalances (primes 2 and 3). By Section 1 every
Hodge tuple is therefore algebraic.

**Conclusion.** Every Fermat hypersurface of degree 2^a 3^b
(a,b≥0, degree≥2), in every dimension, has all its rational
Hodge classes algebraic by actual surface-cycle assembly,
with explicit padding, concatenation, and inverse-pair
push–pull. The two-prime torsion is handled by the single
scaled surface orbit (1,4,9,10), not by dividing a cycle.

## 5. Degree-doubling transport for any odd degree

Let n≥3 be odd and d=2n. Every odd residue a other than
the central residue n has 2a≠0 modulo d. The prime-two
relation is

    e_(2a) = e_a + e_(a+n).

Both 2a and a+n are even, so every odd symbol can be
eliminated by an integral surface relation, leaving an
imbalance consisting entirely of even residues. If the
original imbalance is Hodge, the remainder is Hodge,
and dividing all its residue labels by two identifies it
with an element of ker F_n: on the even symbols the
centered-residue function is twice the degree-n function,
with unit reduction U_(2n)→U_n surjective.

Every integral element of ker F_n is realized by a Hodge
tuple of even length: take its signed entries with
multiplicities, replacing negatives by opposite residues.
The odd degree n and the u=1 equation imply that this
length is even. If nonzero, it has length at least four
(a Hodge tuple of length two is opposite-paired). A zero
imbalance needs no generators. Thus if all middle Hodge
tuples of degree n are algebraic, the remaining imbalance
comes from such a tuple, whose scaled line is algebraic by
the finite coordinate-square map F_(2n)→F_n.
The integral assembly theorem supplies the original line.

This proves that all-dimensional Fermat Hodge-algebraicity
at ANY odd degree n implies it at degree 2n, using actual
finite maps and surface sources. In particular this yields
all degrees twice an odd prime, and transfers every
odd-degree all-dimensional result in the existing branch
without a new sign-cone enumeration. For odd prime powers
n it transfers exactly the elementary source orbit tests
of Section 3: no additional higher-dimensional sources
are required at degree 2n.

## 6. GST return and scope

For the Fermat actual-source sector, the diagonal group acts
by honest algebraic automorphisms. The primitive eigenspaces
are multiplicity-free. Once the rational Hodge orbits are
algebraic, choose a rational source vector nonzero on each
orbit (e.g. by finite rational linear combinations avoiding
the finitely many coordinate hyperplanes). Use the integral
diagonal-graph word with distinct eigenvalues in
gst-fermat-prime-degree-graph-closure.md. Its iterates of this
source span the full rational middle Hodge carrier by the
Vandermonde argument there; the algebraic source is provided
here. This is not an abstract matrix replacing an actual fold.

The geometric theorem does not assert that arbitrary smooth
projective varieties are Fermat varieties or are dominated by
ones with the degrees treated here. In particular it is not
the universal GST Hypothesis for arbitrary X. The specified
degree-25 fourfold orbit in Section 3 remains a test of
whether the same method can be extended beyond surface
generators, and general X has no supplied Fermat transfer.
