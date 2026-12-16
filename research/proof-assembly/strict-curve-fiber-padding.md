# Strict GST finite-fiber padding and all powers of a full-symplectic curve
Base: 9c011dc097df8a211cea10e88baac8d13ee8fea4.
Status: mathematical proof in the original individually realized word
category; the Lean companion checks arithmetic and projector identities,
not the scheme or canonical Betti instantiation.

## The previous obstruction and the change

The original FiniteClosedCorrespondence counts each left-fiber scheme
point once and uses only its right residue degree. The ordinary flat
pullback counts Artinian lengths. The earlier determinantal construction
implemented the needed corrections as a signed sum of separately
non-realizable letters. That does not land in the strict Lean type.

Here a different repair gives ONE closed carrier that realizes on EVERY
point atom. In the curve direction all replacement point classes agree.
Add distinct auxiliary **target** points inside each deficient left fiber
until its reduced cardinality equals the generic degree. This is genuine
closed geometry, not an assigned coefficient or an aggregate exception
to the individual-letter rule.

## 1. Strict padded letter on the original C × Y

Let C be a smooth connected projective complex curve, Y a smooth
projective complex variety, X=C × Y, and f:C→P¹ any finite nonconstant
map, of degree D. Such an f is given by a nonconstant rational function,
extended across the points by properness/regularity of C. It is finite
flat and, off finitely many values, étale. Put K=C ×_(P¹) C in C × C.
Its left projection is finite flat of degree D. For each bad closed left
point x with fewer than D distinct reduced targets, add D−#K_x distinct
pairs (x,y), choosing the y away from the old fiber and each other.
This is possible over C. The union K⁺ is a closed subscheme of C×C:
the added finite reduced points are disjoint closed components of the
union. The left projection is finite; generically it is the same cover.
Use the actual closed left-finite carrier K⁺ × Δ_Y in X×X.

The Betti operator is the ordinary homological correspondence of
K × Δ_Y, NOT the assertion that the padded carrier is flat. Check the
pointwise Lean requirement on the generic point of every integral W⊂X.

* If W dominates C, its generic point is over the left étale locus.
  Base change to its residue field gives a reduced separable algebra.
  Every flat pullback length is 1 at these points. The padding points
  are absent. Right projection weights are exactly the residue degrees
  in proper pushforward; components with smaller target dimension
  contribute zero. Thus the strict native rule matches the unpadded
  flat-pull/proper-push cycle itself on this atom.
* If W does not dominate C, its image is a closed point x, so W is
  {x} × W′. The genuine flat rule gives a total length D, possibly
  spread unevenly over different right points. The strict padded rule
  instead gives D closed right points, each with right residue degree 1,
  paired with the same W′. All points of the connected curve C have the
  same H₀ class. Therefore both outputs have the SAME Betti class on
  X, even though the native cycles themselves can differ.

Canonical cycle classes commute with flat pullback and proper pushforward,
so this is exactly realizes_on_points, for the SAME X and canonical map.
There is no left-length correction in the native rule. The structural
operations used here are [Stacks, Push and pull](https://stacks.math.columbia.edu/tag/02RF)
and [Projection formula](https://stacks.math.columbia.edu/tag/0B0C).

On homology of C the unpadded action is f^! f_*: on H₀ and H₂ it is D
times the identity (push and transfer have degrees 1,D and D,1,
respectively), and on H₁ it is zero because H₁(P¹)=0. Thus, writing
K_op for this padded letter's action, I for the identity graph and P₀
for the graph of a constant curve map,

    P₁ = I − D⁻¹ K_op,       P₂ = D⁻¹ K_op − P₀

are exactly the H₁ and H₂ projectors. P₀ is the H₀ projector. Each is
a rational word of individually realized letters, independently of
whether C has any nontrivial automorphism.

## 2. Several factors at once, without assuming closure of words

For X=C^r, take any product of factor carriers from {K⁺, diagonal,
constant-map graph}, and optionally postcompose its right side with a
coordinate permutation. It is again an actual closed left-finite
carrier; permutation on the right is an ambient isomorphism.

The pointwise proof for a product does not just tensor the already
checked point equalities, since a general W⊂C^r is not a product.
Separate the coordinates whose projection from W is constant. Factor
them off as fixed points. At the generic point of W, the K factors in
all other coordinates have reduced finite étale fibers, jointly still
reduced finite étale by base change and tensor product. Their
right-residue multiplicities agree with proper pushforward, including
any dimension drop under a constant-map factor. In each fixed
coordinate, a K⁺ factor produces D point-class copies instead of the
same total length D distributed with multiplicities. The constants in
these coordinates are independent of the remaining outputs; replace
them using their equal point classes. Therefore every product letter
individually realizes the tensor-product canonical action on all native
atoms. Rational expansion of the products of the P_i and subsequent
permutation gives genuine word entries; no unproved composition closure
for arbitrary realized letters is invoked.

## 3. All weights of all powers under the exact full-symplectic hypothesis

Assume the rational Hodge group of H₁(C) is the full Sp(V) for its
polarization. Let r≥1 and m=r−p for a weight p with 0≤p≤r. Work by
Poincaré duality on H_{2m}(C^r,Q), using the Tate twist when taking
rational Hodge classes. The Hodge group acts diagonally. Sort the
Künneth patterns by assigned homology degrees 0,1,2 at the r slots.
Let b be the number of H₁ slots and a the number of H₂ slots, so
b+2a=2m. The invariant part of each pattern is

    U_b = (V^(⊗ b))^Sp,

times the one-dimensional even factors. The rational projector onto
any one pattern is the tensor product of the corresponding P_i, already
realized by strict words. Permutations of the factors transfer any
selected pattern to any other with the same counts. Permuting just the
b odd factors acts on U_b by the usual tensor permutation with a
Koszul sign.

Over C, Schur–Weyl and the classical symplectic branching rule give
one Specht module per partition of b with even columns and at most
2g rows, and each occurs once before the sign twist. The sign twist
transposes the partitions and preserves multiplicity-freeness. This is
the trivial-Sp-summand case of the same Schur branching used for
abelian powers elsewhere in the repo; see the trivial-submodule
criterion in [Drensky–Hristova](https://arxiv.org/abs/1707.05893).
It holds in finite rank, not just for g≫b. The symplectic invariant tensor theorem and its finite
rank relations are given in
[Lehrer–Zhang](https://ems.press/journals/jems/articles/12579) and
[Rubey–Westbury](https://arxiv.org/abs/1504.02586).

The finite group algebra of the permutations of the b odd slots acts
as the full product of endomorphism algebras of these pairwise
nonisomorphic complex irreducibles. By selecting one source pattern,
applying a permutation operator on its H₁ slots, and sending it to a
target pattern, the strict word span contains every matrix entry
between those patterns on each irreducible block. This combination is
exactly a pattern projector followed by permutations, as in §2.
Patterns with different counts can be selected independently as well.
Consequently the rational strict operator span complexifies to contain
the full endomorphism algebra of each block formed by one irreducible
across *all* patterns of its counts, separately for each block.

The symplectic first fundamental theorem spans U_b by pairings of
odd slots with the symplectic tensor. Those tensors are actual signed
native cycles: in each matched pair use the diagonal of C×C minus
the horizontal and vertical fibers, in H₂ slots the fundamental
curve, and in H₀ slots a fixed point. Their products span the rational
Hodge fiber; the pairing assertion is valid with relations in small
genus, so no independence of matchings is assumed.

Select a rational linear combination of those native cycles whose
class is nonzero in every complex operator block. This exists by
avoiding finitely many proper subspaces (one can choose outside
their intersections with the rational Hodge space). In each block
choose a complex eigenbasis in which this seed has all coordinates
nonzero, and choose distinct eigenvalues across all blocks. The
resulting operator is in the complexified strict span and has a
nonzero Krylov determinant. As a polynomial in coefficients of a
rational basis of that span this determinant is rational and nonzero.
Hence some rational coefficient tuple also makes it nonzero. The
result is one actual finite word in the original individually
realized letters and one actual native seed. Its native orbit has the
required spanning classes by the original commuting square. This is
precisely NativeGSTSingleFoldOrbitLaw on C^r; p>r is zero. Nothing is
changed in the universal statement about arbitrary X.

## 4. Why this is not a graph-only repackaging

Suppose g≥2, Aut(C) is trivial and Hg(H₁(C))=Sp(V). All endomorphisms
of C^r come from coordinate copies and constants. Indeed, for a map
C^r→C, restrict to any coordinate while fixing the rest. The degree is
constant in this connected family. If any degree is positive, it is
1 by Riemann–Hurwitz and all such slices are the identity by trivial
automorphism group. If all degrees are 0, each slice is constant.

On C^6, consider the full-support Künneth subspace of the degree-8
homology Hodge classes, so exactly two H₂ and four H₁ factors, no H₀
factor. It is invariant under all graph pushforwards: if some input
coordinate is ignored, the operator factors through projection
forgetting it, which kills that summand; otherwise six inputs and six
outputs force a permutation. This subspace as an S₆ representation
is induced from the trivial S₂ action and the geometric S₄ action on
U₄. In genus ≥2 the latter is [4] ⊕ [2,2]: ordinary symplectic
invariants are [1,1,1,1] ⊕ [2,2], then the Koszul sign transposes.
By the Pieri rule, [4,2] occurs both by adding a horizontal 2-strip
to [4] and to [2,2]. Thus one irreducible occurs at least twice.
A group-algebra element acts by the same matrix on both copies, so
no element acts cyclically there (the minimal polynomial degree
is at most that of one copy's dimension, not twice that dimension).
If an operator were cyclic on the whole weight, any invariant
subspace would be cyclic by the Q[t]-module description of a cyclic
linear operator. The obstruction applies to every graph word,
even though this weight is algebraic. Padded finite letters remove
the obstruction by selecting the distinct Künneth patterns rather
than trying to resolve repeated modules with more permutations.

## 5. Next strict test on general X

Padding succeeded because on every deficient stratum the missing
scheme lengths admit DISTINCT added right points whose output cycle
classes exactly equal the missing copies for all point atoms; in the
curve case a bad coordinate is constant and all curve points are
homologically equal. It cannot be transplanted to an arbitrary
finite determinantal letter by appending a zero-dimensional scheme.
Such a scheme cannot repair a generic input cycle lying in a
positive-dimensional branch stratum. The next geometry is to find
a closed replacement family over each actual deficient stratum,
with right classes verified on its whole contributing dimension
range. A successful repair would address the per-letter obstacle
independently of the still open arbitrary-X primitive-source problem.

Lean: GSTStrictFiberPadding checks the count balance and the two
spectral identities for P₁ under the pinned toolchain. It does not
formalize the geometric padding or the symplectic branching.
