# The ample-cover trace barrier for primitive GST sources

Base: integration 33ae74a3; independent audit of owner Chow-square head
d2a2c391. The exact goal remains GSTHodgeProofSpine.GSTHypothesis for the
canonical data on every original X. This test addresses a different
possibility from the fixed-center hyperplane obstruction: could a smooth
cover generate new nontrivial-character classes and then use same-cover
products to transmit them back as a new primitive source?

## 1. A boundary criterion for concentrating the moving sector

Let Y be a connected smooth complex projective n-fold, D a reduced closed
subset with affine complement U, and G a finite group of algebraic
automorphisms preserving D. Suppose G acts trivially on H*(D,Q). It
suffices that G fixes D pointwise. Write e for the rational deck average
and T^k=(1-e)H^k(Y,Q). Then T^k=0 for all k != n.

Apply 1-e to the exact sequence
H^(k-1)(D) -> H_c^k(U) -> H^k(Y) -> H^k(D). Both outer
groups vanish after the projector, so T^k=(1-e)H_c^k(U). Affine
vanishing for the constant sheaf on smooth affine U, followed by
Poincare duality on U, gives H_c^k(U)=0 for k<n. For k>n use
Poincare duality on Y: e is self-adjoint for the complementary-degree
pairing (replace each g by g^-1), so the pairing is perfect separately
on the moving sectors in degrees k and 2n-k. The latter is zero.
Reference for the requisite affine vanishing: de Cataldo–Migliorini,
The Decomposition Theorem and the topology of algebraic maps, §5.3
(https://arxiv.org/abs/0712.0349).

In particular take a cyclic cover f:Y->X of degree d>=2 given in a line
bundle L by t^d=s, with L ample and s a section of L^d cutting out a
nonempty smooth divisor B. Y is smooth, and the reduced ramification D
is fixed pointwise by the deck group. X minus B is affine, so its finite
inverse image U is affine. The criterion applies. Smoothness or an
affine complement alone is not the hypothesis: for general covers
the deck action on ramification cohomology need not be trivial.

## 2. Exact source image, not just vanishing of individual traces

Write A^k for the algebraic cycle-class image in degree k (zero for k
odd) and Hdg^k for the rational Hodge classes. For this cover
f_*f^*=d and f^*f_*=d e, the latter from the reduced generic
components of Y x_X Y, namely the deck graphs with multiplicity one.
The fiber product is finite over either factor, so branch-supported
components cannot contribute dimension n; the pull-push identity is
the action of this correspondence. Algebraic cycles and Hodge classes
are stable under e. In particular f^* identifies A^k(X) with
eA^k(Y), not just a subspace: if c=e c is algebraic, then
c=f^*(f_*c/d) and f_*c/d is the class of a genuine rational cycle on X.
The identical argument applies to Hdg. Thus

    Hdg^k(Y)/A^k(Y) = f^*(Hdg^k(X)/A^k(X))
                      direct sum ((1-e)Hdg^k(Y)/(1-e)A^k(Y)).

In k != n the second term is zero. In middle degree the old defect is
still a direct summand, and this statement identifies it without
assuming any conjecture. For an original primitive alpha and any
candidate cycle on Y, its period against f^*alpha depends only on its
invariant part, by the projection formula. A moving class gives zero.

More strongly, consider any homogeneous cup monomial in invariant
classes and moving classes before trace. If there is exactly one
moving factor, its average is zero because invariant multiplication
commutes with e. If there are at least two moving factors, its degree
is at least 2n, since each moving factor lives in degree n. Thus in
EVERY degree <2n the trace of the monomial is zero unless all factors
are invariant. In degree 2n the trace is a rational multiple of the
point class, so this still cannot create a primitive middle source
for any positive n. If the homogeneous inputs are actual algebraic
classes, the trace of the all-invariant monomial is d times the
product of their actual descended classes. This distinguishes a new
cover direction from a new source on original X.

The argument rules out deck averaging, ordinary multiplication and
trace as a conversion mechanism for the new sector. It does NOT rule
out a new invariant algebraic class constructed by a method on Y, a
non-equivariant algebraic correspondence of suitable degree, or a
cover for which ramification cohomology carries moving classes. Such
a method must be checked independently. Likewise an independent proof
of Hodge algebraicity on Y would descend via f_*/d as usual.

## 3. Exact next test

A cover route that can go beyond this barrier must exhibit a
nontrivial deck sector in a low degree (look at the boundary term
H^(k-1)(D) in the exact sequence), or a non-equivariant kernel that
is constructed independently of the desired class. In either case
test its invariant primitive readout by a genuine pushforward
on original X. Do not count a cover-only middle class as an original
source. The nodal rank criterion from 33ae74a3 remains close to
that geometric question and does not follow from this obstruction.

Chow-square audit at d2a2c391: GSTClayClosureOfGST.clay_closed_of_gst
(127) explicitly takes the all-world NativeGSTSingleFoldOrbitLaw as
hX; clay_native_family and clay_finiteLine_family (153, 163) are
restricted families; clay_quadric_of_gates (192) and
clay_quadric_of_gates_word (295) are restricted quadric gate receipts.
The recovered green lanes verify these statements, not construction
of hX. No changes to the owner's branch.

## 4. Towers do not evade the degree barrier

The same result holds for a tower of such smooth cyclic covers of fixed
dimension n, with no requirement that the composite be Galois. At
each stage the normalized trace is a left inverse to pullback. Iterating
gives a split graded vector space decomposition of the top cohomology
into the image of the base and the pullbacks of the successive moving
sectors. Each added sector sits in degree n, and the composite trace
annihilates it: at its own stage trace is zero, and every higher stage
contributes only a degree factor. For products in degrees below 2n, the
same dichotomy holds: two added factors cannot occur, and a single
one is killed by projection formula against all base factors.
As one concrete family, take independent roots along smooth ample
branch divisors whose union is simple normal crossings on X. The
successive pullbacks of the remaining branch divisors stay smooth
with simple normal crossings, by the local independent root
coordinates, and stay ample by finiteness. Thus multiplying the
number of transverse root branches does not furnish a new GST
return from a moving sector.

The companion GSTAmpleCoverTraceBudget.lean formalizes the two-factor
degree bound, normalized trace descent and zero readout for operators
commuting with the deck projector. It does not formalize affine
vanishing or the geometric trace identities.
