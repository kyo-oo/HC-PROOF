# Strict GST realizes finite-flat multiplicities on homogeneous varieties
Base: 9c011dc097df8a211cea10e88baac8d13ee8fea4.
Status: mathematical construction in the ORIGINAL strict category.
The point-padding arithmetic is Lean checked; equivariant geometry and
canonical Betti realization are mathematical proofs, not Lean imports.

Let X be smooth, connected and projective over C, of dimension n, with
a transitive action of a connected algebraic group G. In particular X
may be an arbitrary complex abelian variety, using translations.

Let D be finite flat of constant degree N over X, with a map to X×X
whose first component is that finite flat map. Denote the second map
by q:D→X. There is a SINGLE closed left-finite carrier in X×X whose
unweighted-left-point / right-residue rule realizes the canonical Betti
action of q_* π^* in EVERY codimension. Its native image need not
equal that weighted cycle, but its Betti class is identical on each
individual atom. No signed aggregate of unrealized letters is used.

## 1. Count multiplicities by nested closed carriers

The map from D has finite scheme-theoretic image over X. Work on its
underlying reduced closed subset C⊂X×X. For a geometric point c∈C
above x let w(c) be the length of the part of D_x mapping to c.
On complex closed points this is the sum of Artinian lengths of those
points in D_x; for general scheme points use geometric fibers. Thus
w≥1, w≤N, and the sum over geometric points of C_x is N.

w is constructible. Stratify X by noetherian induction so that on each
stratum the reduction of its base-changed image is finite étale.
Indeed on the reduced stratum's generic point the reduced finite
algebra is separable in characteristic zero, and one shrinks to get
finite étaleness there. Étale-locally label those sheets. Their inverse
images in the base-changed D are clopen parts of the finite flat map;
their ranks are locally constant. This description also verifies the
generic geometric-point count, not just the complex-closed values.

Furthermore w is upper semicontinuous in the complex analytic topology.
Around each x, the finite map from D splits analytically into clopen
groups, one for each point over x, after shrinking the neighborhood.
Each group has constant degree by flatness. For c′ close to c, all
points of D mapping to c′ belong to the groups over c: this follows by
continuity and properness of the finite maps, separating the other
fiber points by disjoint neighborhoods. The sum of the ranks of the
groups over c equals w(c), so w(c′)≤w(c).

A constructible subset that is analytically closed in a complex
algebraic variety is Zariski closed: its Zariski closure is also its
analytic closure because a dense constructible subset contains a
dense open subset of each component. Hence the level sets

    C_j = {c : w(c)≥j},               j=1,…,N

are genuine reduced closed left-finite carriers. Over any generic
source atom the sum of their unit left contributions is the correct
weighted action before right translation: each c occurs w(c) times.
Equivalently over the residue field, w(c) is the sum of local fiber
length times [κ(d):κ(c)] over the points d above c. This is exactly
the conversion needed with the native right-residue degree.

## 2. Move the layers so they form a single reduced letter

Inductively choose g_j∈G_C and move C_j only in the RIGHT factor.
For a pair of levels, the pairs of carrier points over the same x
form a space of dimension ≤n (both projections to X are finite).
For each such pair, asking a new g to send its right point to the
already translated right point cuts the group to a stabilizer coset
of dimension dim G−n. The collision incidence therefore has
dimension ≤dim G. For general g the collision fiber has dimension
at most zero, or is empty if the incidence is nondominant. There
are only finitely many previous levels. We can choose g_j so that
the new level collides with them only over finitely many closed
left points. For fixed g each collision projects by a finite map
to X, so its zero-dimensional exceptional set is indeed finite.

Let K be the reduced union of the translated levels. A connected
complex algebraic group acts trivially on rational singular
homology (each of its points can be joined to the identity).
In particular moving a right cycle by g_j does not change its
canonical class or residue multiplicity.

At the generic point of any positive-dimensional integral W⊂X,
none of the finite exceptional left points intervenes. The translated
levels are disjoint in this fiber, so the reduced enumeration of K
is the sum of their genuine native right outputs. Their classes
coincide with those before translating the levels; those unshifted
contributions are exactly q_* π^*[W], including the right field
degrees and codimension filter. This proves pointwise realization
for all positive-dimensional atoms, not just general cycles of
each dimension.

## 3. Close the finitely many exceptional point fibers inside K

For closed left atoms, every right residue field is C. Outside
the exceptional set, K has precisely N target points over x.
At an exceptional x, collisions can only decrease the count
(since over x the sum of the individual level cardinalities is N).
Add distinct reduced pairs (x,y) outside the existing fiber to bring
its cardinality to N. If n>0 there are arbitrarily many closed right
points to choose; for n=0 the conclusion is simply the operator
N times the identity graph as a word, and the single-letter claim
is only for n>0. This finite addition is a closed subscheme union.
All right point classes agree on connected X, so the padded carrier
now also realizes the Betti action at EVERY closed atom. This is
the same degree-balancing step as the strict curve construction,
performed only after the finite-collision transversality test.

Thus in positive dimension the resulting K⁺ together with the
canonical cohomological action of q_* π^* has precisely the
fields of RealizedFiniteClosedCorrespondence. The *new* carrier
does not have to be flat, equidimensional, or equal to the
conventional cycle kernel cohomologically in every grading. The
Lean contract is its independently checked pointwise commuting
square. It holds here with the canonical cycle map for each weight.
Conventional proper push/flat pull and their Betti compatibility
are the ones of the ORIGINAL D, not hypothetical maps on K⁺.
For the standard cycle operations see
[Stacks, Push and pull](https://stacks.math.columbia.edu/tag/02RF)
and [Projection formula](https://stacks.math.columbia.edu/tag/0B0C).

## 4. Consequence for the original hypothesis on abelian varieties

The [finite determinantal replacement](classical-finite-determinantal-fold.md)
makes the rank-one operator α↦(∫_X α y) z, for any complementary
algebraic classes y,z, a rational sum of q_* π^* actions as above.
That argument gives actual finite flat D (via maximal minors and
expected codimension), not just a generic finite family. The
previous problem was that its correction terms were not individually
realized. We replace each whole q_* π^* action by one individually
realized strict letter, so the original word span now contains all
these matrix units without changing the operator type.

If rational Hodge algebraicity holds in a weight and its complementary
weight, polarization and Poincaré duality give algebraic dual bases.
Then these strict letters span all Hodge-fiber endomorphisms. The
existing GST word compiler, or the explicit successor on a basis,
gives one word and one native seed spanning that Hodge fiber.
The extremal and zero weights use the original singleton/zero seeds.

Consequently on each positive-dimensional complex abelian variety
the all-weight **original** GST law is equivalent to the ordinary
rational Hodge statement on that variety for the canonical data:
one direction is the unchanged GST implication, and the new
converse is the strict multiplicity realization just proved.
This applies unconditionally where independent Hodge algebraicity
is proved; in particular it removes the former spectral assumptions
for abelian fourfolds by [Markman, Corollary 1.6.1](https://arxiv.org/html/2502.03415#S1.SS6).
For an arbitrary abelian variety it does not assume or prove the
needed source classes. It does not imply GST on an arbitrary X.

## Exact boundary and next test

The dimension estimate is the key transfer, not an assumption that
finite flat fibers are reduced. The group moves right outputs through
an n-dimensional orbit without changing their cohomology. If the
available cohomology-trivial moves have orbit dimension < n, generic
collision loci can have positive dimension and the finite point
repair no longer covers their generic atoms. A proposed arbitrary-X
upgrade must either verify equivalent moving families on the actual
deficiency strata, or construct different strictly realized letters.
Primitive sources remain a separate obligation; the previous Siu
concentration test and original-X normal torsion route are not
automatically discharged by this action theorem.
