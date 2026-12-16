# GST recursive affine graph suspension of the primitive-open source

Base 0d87ea56ae9c023f48a99e31c06a0900bc5340e5.
Independent continuation of the original double projective graph
suspension, now using the **actual primitive-open chart** U=X\F
from the new grouped conic comparison. It eliminates the degree
correction and all lower-Chow ambiguity at every iteration.

## 1. A single affine exotic graph wave

Let V be any reduced complex affine algebraic variety of finite
type, embedded as a proper closed subvariety of A^N (increase
N freely). Choose polynomials f_1,...,f_r generating its ideal.
Take the two actual polynomial graphs of +f and -f in
A^N x A^r. Let D(V) be their reduced union. They are both
isomorphic to A^N and their scheme intersection is exactly V:
the difference of the two graph maps is 2f, and characteristic
zero makes this generate the same ideal. The involution
changing sign in A^r exchanges the sheets, with quotient A^N.
In local coordinates the ring is the double
C[x_1,...,x_N] x_(C[V]) C[x_1,...,x_N].
This is an actual singular affine exotic space, rather than an
abstract direct sum endowed with an assumed source.

Fix a dimension q. The dimension-indexed Bloch cycle complexes
satisfy the degreewise exact sequence

    0 -> z_q(V,*) -> z_q(A^N,*)^2 -> z_q(D(V),*) -> 0

with maps (+,-) and (+,+). Indeed an integral cycle in the union
with the required face conditions lies in at least one component,
and the common generators are exactly those in the intersection.
Face conditions and divisor multiplicities do not change under
these closed inclusions. Thus the connecting map is a literal
signed edge-boundary construction in actual cycles.

For j>=1, choose N>q+j. By homotopy invariance of the
dimension-indexed higher Chow complexes,

    CH_q(A^N,j)=CH^(N-q)(pt,j)=0,
    CH_q(A^N,j-1)=CH^(N-q)(pt,j-1)=0,

because the simplex dimension is too small for the indicated
codimension on a point. Therefore the actual edge boundary is
now an ISOMORPHISM:

    boundary_alg: CH_q(D(V),j) ~= CH_q(V,j-1).          (1)

Unlike the projective graph suspension, no degree line or
rational equivalence input is left. Swapping the sheets negates
the connecting map, so the entire group in (1) is anti-invariant.
For a cycle word z_++z_- on D(V) the returned word is d z_+
on V, with d z_+=-d z_- on V; changing the splitting changes it
only by a boundary. This derives (1) at the proper native chain
level, not from a formal Hodge vector.

Borel--Moore homology has the same closed-union Mayer--Vietoris
sequence. H_i^BM(A^N) vanishes except in degree 2N. For
i=2q+j with N>q+j, neither i nor i-1 equals 2N. Hence

    boundary_B: H_(2q+j)^BM(D(V),Q)
                   ~= H_(2q+j-1)^BM(V,Q).             (2)

It is an actual isomorphism of MHS (no Tate twist on the
connecting homological degree). The involution is again -id.
We use Borel--Moore, not ordinary homology for affine varieties.

## 2. Arbitrarily many recursive dimensional waves

Start V_0=U, q=n-p. At each step j choose a new affine embedding
V_(j-1) -> A^(N_j) with N_j>q+j and N_j>dim V_(j-1).
This is legal since the variety is affine and of finite type;
one can append zero coordinates. Define V_j=D(V_(j-1)).
All spaces and maps are actual geometric constructions,
including the sign swap and the affine-space quotient.

By (1),(2), recursively composing their boundary maps gives

    CH_q(V_s,s) ~= CH_q(U),
    H_(2q+s)^BM(V_s,Q) ~= H_(2q)^BM(U,Q).               (3)

In the first relation a higher chain of degree s is returned
by s successive signed graph-boundary operations. The target
rational Tate sector on V_s is the **weight -2q** Tate part
of that homology, not the weight -(2q+s) part. It is exactly
the lowest-weight Tate part of H_(2q)^BM(U) under (3).
The top swap acts by -1 at each step; no action of all earlier
swaps on the later embedding is assumed.

Define the returned class map using the two actual isomorphisms
in (3):

    cl_s := boundary_B^(-1) cl_U boundary_alg.

This inverse is of an explicit homological isomorphism, not of
any class map. It is NOT asserted to be an independent higher
regulator; it is the exact source receipt for the iterated
graph word. For any s, surjectivity of cl_s on the indicated
Tate sector is equivalent to the actual class surjectivity on
U. Genuine cycles in the s-th graph return to U by the algebraic
boundaries, and their closures on X represent the class modulo
the F seam; the graded source return supplies the lower direction.

Combined with (9),(10) of proof.md,

    coker cl_s ~= Pi_p(X),

with the indicated weight and native image, for arbitrary s.
The source defect does not change with the number of emergent
dimensions. This is the recursive affine GST version of the
exotic graph construction: all ambient sheets at each
stage are affine spaces, and there is no artificial substitution
of a cycle carrier. The generic iterated naturality and exact
source-return equivalence are kernel-checked in
GSTOwnerAffineGraphWave. Neither (3) nor the class receipt
assumes arbitrary source existence.

## 3. Test whether affine dimensional vanishing can close the route

It is tempting to choose N_s huge and apply affine lci homology
vanishing below the complex dimension. That would falsely erase
the authentic source channel. Here is an independent local
calculation of why this does not work.

For a smooth affine V of dimension n embedded in A^N with
codimension at least two, at a closed point of V the local
ring of the double fits in

    0 -> R -> A_local + A_local -> O_(V,point) -> 0.

The middle modules have depth N (R acts on each through a
surjection) and the last has depth n. The depth lemma
gives depth R=n+1 when n<N-1. Therefore the double is not
Cohen--Macaulay, and in particular is NOT a local complete
intersection of dimension N. More generally, at a deepest
seam in successive doubles, use the same short exact sequence,
with the previous local ring on the right. If the ambient
dimension is chosen at least two above its depth (as our
embeddings can be), the depth rises by one at each doubling.
The deepest local depth is n+s; it is not N_s if the latter
was padded more aggressively. One cannot use the large
ambient dimension as an lci bound.

There is also an exact numerical check for attempts to invoke
the usual finite-coefficient motivic--étale stable range just
by increasing the degree of the higher chain. For the absolute
codimension j_s=N_s-q in the top graph, the motivic degree
corresponding to CH_q(V_s,s) is 2j_s-s. The range inequality
2j_s-s<=j_s would require j_s<=s. But every double is embedded
properly into an affine space, so dimension increases at
least by one each step:

    N_s >= n+s, hence j_s-s >= p.

For original p>0 the inequality fails in every iteration.
This is only the arithmetic obstruction to that particular
degree argument (the comparison theorem has further geometric
hypotheses); it is not a claim of impossibility of other
finite-coefficient source constructions.

The affine suspension therefore provides an exact new
native source target and a direct iterative return, but does
not give a proof for arbitrary original X from ambient-space
vanishing alone. The canonical GSTHypothesis statement and
the genuine strict compiler remain unchanged.
