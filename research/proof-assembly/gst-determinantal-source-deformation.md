# W04/W05 — All-order arbitrary-rank determinantal source deformation

Starting head: adf8e9b5fd27bcc0b036d163d4abc693c46d036e.
Original target: GSTHodgeProofSpine.GSTHypothesis, unchanged.

This extends the rank-p comparison in gst-k0-deformation-source.md §7,
and the original-X arbitrary-rank source construction in
gst-smooth-degeneracy-source.md §2. It is an actual geometric
deformation theorem, not a new assumed source gate. In particular
it does not assert the existence of a first algebraic detector
for an arbitrary primitive Hodge class.

## 1. Setup and source period

Let X be a smooth connected projective complex variety of dimension
n=2p, p>=2. Let A and B be genuine algebraic bundles of ranks a>=1
and r=a+p-1. Choose an ample line H and replace B by B(mH) for
sufficiently large m. In what follows B means this twisted bundle.
Choose a general morphism s:A->B. For high m, Hom(A,B) is
globally generated and has no higher cohomology. The incidence
transversality argument gives a smooth rank-(a-1) locus Z of
codimension p, possibly empty; lower rank is absent since it has
codimension 2(p+1)>2p. Assume Z is nonempty.

Thom-Porteous gives [Z]=c_p(B-A). If alpha is middle primitive
for H, its period is unchanged by the high twist: every difference
between c_p(B(mH)-A) and c_p(B-A) contains a positive power of h.
In the original GST source lane one may take A=O^a; then
the prior arbitrary-Chow-class source compiler provides such a
B whenever any original-X cycle detects alpha. There is no need
to blow up X to compare its source deformation.

Write Y=P_X(A) for the **lines** projective bundle with projection
pi and tautological O_Y(-1). Set F=pi^*B tensor O_Y(1).
The induced section sigma of F has zero locus Ztilde. Since s
drops rank by exactly one on Z and nowhere by more, Ztilde
maps isomorphically onto Z (including scheme structures).
For the scheme assertion invert an (a-1)-minor, reduce to
identity plus a p-entry column, and solve the line coordinates
in terms of the invertible block. Also dim Y=2p+a-1, and
rk F=a+p-1, so the smooth Ztilde is a regular zero scheme.

In this note we identify Ztilde with Z. Let T=T_(Y/X).
The normal sequence of this embedding over X is

    0 -> T|Z -> F|Z -> N_(Z/X) -> 0.                 (1)

For example, at a point of Z the first map is ds evaluated
on the tangent directions of the kernel line K in A, and the
quotient is Hom(K,coker s). The first map is injective because
rank s=a-1. This also proves (1) scheme-locally.

## 2. Uniform low-degree cohomology comparison

All cohomology below is coherent sheaf cohomology over C.
Increasing m once suffices for all the finitely many bundles
and q in this calculation. This is independent of subsequently
chosen Artinian deformation bases.

### F|Z

The Koszul resolution of F tensor I_Z ends in

    F tensor wedge^1 F^* = pi^* End B.

For j>=2 its jth term is
pi^*(B tensor wedge^j B^*) tensor O_Y(1-j).
Its underlying X-bundle is a fixed bundle with twist -(j-1)mH.
If a>=2, the relative cohomology of O(1-j) vanishes except
possibly in degree a-1, in which case j>=a+1.
If a=1 the relative dimension is zero and the same total-degree
bound below applies directly. Relative direct images are fixed
locally free bundles up to the indicated twist. By Serre duality
and high-twist Serre vanishing, their X-cohomology is zero
in every degree below n.

Thus for each j>=2, any nonzero Y-cohomology of the term
has degree n+a-1 (for a=1, n). In the resolution of the
kernel of pi^*End B -> F tensor I_Z, the term with index j
is at degree -(j-2). Consequently its possible total degree
is at least

    n+a-1-r+2 = p+2.

The kernel has zero cohomology in degrees i<p+2. It follows

    H^i(X,End B) ~= H^i(Y,F tensor I_Z), i<=p.

Since H^i(Y,F)=H^i(X,Hom(A,B)) and this vanishes for i>0,
we get

    H^i(Z,F|Z) ~= H^(i+1)(X,End B), 1<=i<=p-1,    (2)

and the exact sequence

    0 -> H^0(End B) -> H^0(Hom(A,B))
      -> H^0(F|Z) -> H^1(End B) -> 0.              (3)

Here and below bundle cohomology without an indicated space
means over X.

### T|Z

For a=1 the relative tangent is zero; assume a>=2.
The terms resolving T tensor I_Z are

    pi^*(wedge^j B^*) tensor T tensor O_Y(-j),
      1<=j<=r, at degree -(j-1).

From the relative Euler sequence, the possible nonzero relative
cohomology degrees of T(-j) are:
- j=1: q=0;
- j=a: q=a-2;
- j>=a+1: q=a-1 (not every such term is nonzero).
There are no others for j>=1. This follows by the standard
cohomology of O(k) on projective space applied to
0->O(-j)->pi^*A tensor O(1-j)->T(-j)->0.
The relative direct images are locally free because the bundle
is locally a product with projective space.

The fixed X-bundles now have twist -jmH. Only their degree-n
cohomology can survive. In the Koszul resolution of T tensor I_Z,
the possible total degrees are respectively

    n, n-1, and n+a-j >= n+a-r=p+1.

For p>=2, n-1>=p+1. Thus H^i(T tensor I_Z)=0 for i<=p.
Since pi_*T=End_0(A) (trace-free matrices, in characteristic
zero), and higher direct images of T vanish, we obtain

    H^i(End_0 A) -> H^i(Z,T|Z)
       is an isomorphism if i<p, injective if i=p. (4)

The map H^i(T|Z)->H^i(F|Z) in (1), on the image of
H^i(End_0 A), is zero for i>0. Indeed the infinitesimal
matrix action by v in End_0 A is the global morphism
s v in Hom(A,B), followed by evaluation on the kernel line.
This identifies the map on coherent cohomology with a
factorization through H^i(Hom(A,B))=0. No infinitesimal
triviality of A is assumed.

For p>=3, (1),(2),(4) therefore yield the exact sequence

    0 -> H^2(End B) -> H^1(N_(Z/X))
      -> H^2(End_0 A) -> 0.                        (5)

For p=2 the first injection still holds and the map to
H^2(T|Z) has image containing the ambient H^2(End_0 A);
there may be an extra quotient. The containment is by the
same vanishing on that image, not by a dimension assumption.
The next section deals with actual obstruction classes also
in this boundary case.

## 3. The all-order matrix-source lifting law on ORIGINAL X

Fix a local Artin C-deformation of X and a deformation of det A
on it (for A=O^a, take the trivial determinant everywhere).
Fix a compatible existing matrix-source deformation over a
quotient of this base, with determinant identified with the
specified line. Across each small extension R'->R with kernel
J annihilated by the maximal ideal, the embedded source Z_R
extends to X_R' if and only if the pair of bundles and the
matrix (A_R,B_R,s_R), with determinant fixed as above, extend.
Moreover **each prescribed embedded lift** can be induced by
such a matrix lift. This assertion holds for every p>=2.

Proof: use the two-term complexes, in degrees 0 and 1,

    C = [ End_0 A direct_sum End B -> Hom(A,B) ],
          (u,v) |-> s u - v s,

    D = [ T|Z -> F|Z ].

The complex D maps quasi-isomorphically onto N_(Z/X)[-1]
by (1). There is a natural chain map from C on X to i_*D,
for i:Z->X: degree zero sends u to its projective
vector field on the kernel line, and kills v; degree one
evaluates the matrix on the kernel line. It commutes with
differentials since v s vanishes on the kernel line. The
sign convention agrees with (1), or both differentials
can be changed by the same sign.

We prove H^1(C)->H^1(D) is surjective (in fact an isomorphism),
and H^2(C)->H^2(D) is injective (an isomorphism if p>=3).
Here H denotes hypercohomology of the complexes.

For detail let C_B=[End B -> Hom(A,B)], with multiplication
by -s on the right, and let D_B=[0 -> F|Z]. They give
short exact sequences of complexes

    0 -> C_B -> C -> End_0 A[0] -> 0,
    0 -> D_B -> D -> T|Z[0] -> 0.

The induced map on H^k of C_B to H^(k-1)(F|Z) is the
Koszul comparison (up to sign) of (2),(3). To see this
without appealing to a dimension comparison, pull C_B back
to Y. Evaluation induces a morphism
[pi^*End B -> F] -> F|Z[-1].
Replace the image of the left differential by F tensor
I_Z, using the explicit resolved kernel from section 2.
The resulting complex [F tensor I_Z -> F] maps
quasi-isomorphically to F|Z[-1]. The kernel comparison
in degrees <=p proves the H^1 and H^2 isomorphisms, and
H^0(C_B)=H^0(D_B)=0. Pullback on End B cohomology is
an isomorphism; evaluation on derived Hom cohomology is
the projective bundle identification, so this is exactly
the comparison for the original C_B. Equivalently for k=2
a Cech 2-cocycle v in End B can be paired with a 1-cochain
t in Hom(A,B) such that delta t=-v s; restriction of t
to the kernel line gives the corresponding class in
H^1(F|Z).

Now compare the two hypercohomology long exact sequences.
For k=1, (4) identifies H^0 and H^1(End_0 A) with their
T counterparts, and the C_B to D_B map is an isomorphism
in degrees 1 and 2. Exactness gives the H^1 isomorphism.
For k=2, H^1(End_0 A) maps isomorphically to H^1(T|Z);
H^2(End_0 A)->H^2(T|Z) is injective. Along with the H^2
comparison for C_B, a direct diagram chase proves the
H^2 injection. When p>=3, H^2(End_0 A)->H^2(T|Z)
is an isomorphism, and its connecting map is zero by
the factorization in section 2. The analogous connecting
map for C is zero since H^2 and H^3(Hom(A,B)) vanish.
Thus H^2(C)->H^2(D) is an isomorphism in this range.

To identify these maps with ordinary small-extension
obstructions, take an affine trivializing cover and lift
the transition functions and matrix entries, locally.
Lift the A transitions with the specified determinant
(by multiplying one local column by the required unit).
The triple-overlap failures are 2-cocycles in End_0 A
and End B, tensored with J. The double-overlap matrix
mismatches are a 1-cochain in Hom(A,B) tensor J.
Their coboundary is the difference of the two endomorphism
actions on s. These data are a total degree-two Cech
cocycle of C tensor J. Its vanishing class is exactly the
condition that the transition functions and matrix can
be corrected to glue. Differences between glued lifts,
modulo changes of trivializations reducing to the identity,
are the total degree-one cocycles modulo coboundaries.

Locally the rank-(a-1) source is cut out by p entries
after eliminating an invertible minor. Thus its embedded
obstruction cocycle is the overlap matrix mismatch
evaluated on the kernel line and projected to Hom(K,coker s),
which is N by (1). This is exactly the hypercohomology
chain map above, followed by the quasi-isomorphism with
N[-1]; in particular transitions in the two bundles
contribute zero normal difference on the closed rank
stratum. A prescribed embedded lift forces this normal
obstruction to vanish. The injectivity in degree two
forces the matrix-pair obstruction itself to vanish.
Conversely a matrix-pair lift produces a flat determinantal
lift: locally the same invertible minor survives and the
remaining p regular parameters lift to a relative regular
sequence defining a flat subscheme.

When at least one lift exists, the differences of embedded
lifts form a torsor for H^0(N) tensor J, and the matrix-pair
lift differences form a torsor for H^1(C) tensor J.
The preceding normal mismatch calculation identifies the
map between them with the degree-one comparison, which
is surjective. Thus every chosen embedded lift is induced
by an appropriate pair lift. Induct on small extensions
to reach any fixed local Artinian ambient deformation.
No step changes the ambient X or uses a generically
defined topological source.

## 4. Relative consequence and the exact end of this theorem

At a fixed actual source, if H^2(End B)=H^2(End_0 A)=0,
then the matrix deformation problem has zero degree-two
obstruction for any prescribed ambient small extension,
since Hom(A,B) has no higher cohomology. Hence every
embedded lift extends across every such small extension.
This proves formal smoothness of the embedded Hilbert
functor over the ambient family at that source; by finite
presentation the relative Hilbert morphism is smooth
there. For p=2 this does NOT require vanishing of the
entire normal obstruction space H^1(N).

In particular for A=O^a, an actual arbitrary-rank B with
H^2(End B)=0, and H^2(O_X)=0 (or a=1), the resulting
general smooth determinantal source is a smooth point of
the relative Hilbert morphism. The earlier Quot-scheme
transfer proves dominance under merely H^2(End B)=0;
this stronger result is specifically about smoothness
at the source point and all its embedded infinitesimal
directions.

In p>=3 the full normal obstruction space is given by (5).
For p=2 the proof separates the actual determinantal
obstructions from any additional ambient normal
obstruction-space directions. This gives a precise
criterion for lifting a marked source across a varying
Hodge family, without treating the scalar period as a
sufficient deformation test. On a smooth irreducible
marked family, an actual nonzero seed at such a smooth
Hilbert point gives a dominating relative Hilbert
component, and its properness and flat-cycle period
constancy transport nonzero detection to every fiber
as in gst-relative-hilbert-trace-return.md.

This solves the all-order arbitrary-rank source-lifting
comparison, not the initial universal existence of B
with nonzero primitive period. The actual source required
in section 1 stays an algebraic bundle. It cannot be
replaced by a pure topological K class. No new axioms,
changes to GSTHypothesis, or Lean verification are claimed.

## 5. Trace-free obstruction criterion, including nonzero scalar H^2

One can fix det B as well as det A in the preceding Cech
construction. In that case the bundle-pair obstruction
is calculated with End_0 B in place of End B in C.
For high twist Hom(A,B) still has no higher cohomology.

The following separate relative source theorem needs only
an actual initial matrix-source bundle B with

    H^2(End_0 B)=0,                                  (6)

and a prescribed extension of its determinant line along
the marked polarized family. It does NOT require
H^2(End B)=0 or H^2(O_X)=0. Take A=O^a, keep A fixed
trivial across the family, and use the high-twist B.

Across any small extension, extend the determinant using
the given line, lift local transition matrices to have
exactly this determinant, and form their triple overlap
failure. It is a cocycle in End_0 B, hence can be corrected
by (6). The matrix sections lift since H^1(B)=0. The
result is a flat relative determinantal source. For an
algebraic parameter space proof, take a high twist B(k)
with a chosen surjection O^N->B(k) at the seed, use the
open locally free locus of the relative Quot scheme,
and fix its image under the determinant morphism to the
relative Picard functor to the prescribed determinant.
The same local lifting argument extends the bundle
with fixed determinant over any small extension; the
surjection lifts by H^1(B(k))=0 and stays surjective by
Nakayama. The determinant fiber is therefore formally
smooth over the base at the seed, hence smooth locally
by finite presentation. If needed this construction
can be performed on an etale neighborhood of the seed
where the prescribed determinant is represented by an
actual line bundle; the resulting image of the Hilbert
component still contains an open neighborhood in the
original base. Choose general section tuples over the
Quot neighborhood and use openness of the no-deeper-rank
and smooth-source conditions as in the earlier transfer.

Thus on any smooth irreducible marked projective family
with the stated determinant extension and primitive Hodge
mark, one actual nonzero period at a seed satisfying (6)
gives actual detection on every fiber. The conclusion
comes from properness of the relative Hilbert component
and nonzero constant marked period, not from algebraicity
of the Hodge locus alone.

The normal-space comparison (5) was for det A fixed and
det B allowed to vary. We do NOT claim an isomorphism of
all unconstrained Hilbert directions after fixing det B
too. The relative dominance assertion here uses only
the determinant-fixed bundle-source subfamily, which is
enough for the target pairing.

## 6. Direct nonzero primitive sources with pure scalar H^2, all p>=2

The weaker criterion is genuinely applicable to actual
nonzero primitive periods. Here is a uniform example.

Let S_1 be a smooth quartic K3 surface containing a line L,
e.g. a Fermat quartic with one of its standard lines.
Write h_1 for its hyperplane class, a_1=4[L]-h_1, and
M=O(4L-h_1). Then h_1 a_1=0 and integral a_1^2=-36:
L^2=-2 by adjunction, h_1 L=1 and h_1^2=4.

For i=2,...,p let S_i be the blowup of P^2 at one point.
Write l_i,e_i for the pullback line and exceptional curve.
The ample anticanonical class is h_i=3l_i-e_i. Put
a_i=l_i-3e_i, so h_i a_i=0, a_i^2=-8 and a_i l_i=1.
Let F_i be the pullback of T_(P^2)(-1), of rank two
and c_1(F_i)=l_i.

Each F_i is exceptional: on P^2 the Euler sequence gives
0->O(-1)->O^3->F->0, and its dual gives F^* acyclic.
Twisting the dual by O(-1) gives H^1(F^*(-1))=C and
all other cohomology zero. Tensoring the Euler sequence
with F^* therefore gives H^0(End F)=C and H^j(End F)=0
for all j>0. These statements persist under the smooth
point blowup since its derived pushforward of O is O.

Now take

    X = product S_i,    h = sum h_i,
    alpha = product a_i,
    B_0 = M external_tensor F_2 external_tensor ... F_p,
    r = rank B_0 = 2^(p-1) >= p.

The Kunneth theorem gives nonzero alpha, and h alpha=0
since h_i a_i=0 on each factor. Each a_i is algebraic,
so alpha is a rational Hodge class.

The endomorphism bundle is the external product of
O_(S_1) with the End F_i. By Kunneth, the inclusion
O_X -> End B_0 by scalar matrices is an isomorphism
on coherent cohomology in every degree: on each of the
rational factors it is the isomorphism C->H^0(End F_i),
and there is no higher cohomology. The trace splitting
then gives

    H^2(End B_0) = C != 0,
    H^2(End_0 B_0) = 0.

The primitive period can be computed exactly, not merely
inferred from the existence of A_i divisors. Under the
splitting principle the roots of B_0 are the r sums

    a_1 + x_(2,eps_2) + ... + x_(p,eps_p),
      eps_i in {0,1},

where x_(i,0)+x_(i,1)=l_i. The only terms of c_p(B_0)
that can pair with alpha contain degree one on every
factor. Their sum is

    ((r)_p / 2^(p-1)) a_1 l_2 ... l_p,

where (r)_p=r(r-1)...(r-p+1). Indeed an ordered assignment
of p distinct root slots to the p factors has (r)_p
possibilities. The choices for the epsilon value in each
of factors 2,...,p partition these assignments into
2^(p-1) equally sized groups by independent flips of
the two root labels; summing their root products yields
the formula. Therefore

    integral_X alpha c_p(B_0)
      = -36 (r)_p / 2^(p-1) != 0.                   (7)

Adjoining the trivial domain of rank a=r-p+1 and taking
a sufficiently high twist of B_0 yields an actual
smooth determinantal source on X with the same nonzero
period (7). Its trace-free bundle obstruction is zero
even though the previous vanishing of H^2(End B_0)
fails in EVERY dimension in this example.

On any marked family satisfying the determinant-extension
condition of section 5 through this seed (for example,
a varying smooth quartic with a marked line and the
other factors fixed), the same genuine source returns
over all fibers. No assumption asserting universal
availability of such a seed is introduced. In particular,
this family result cannot be extrapolated to every
smooth projective variety merely from the type of alpha.
