# The strict GST converse on arbitrary X
Base: 170fedbba737d96f28e3e19257d5dad47809a11d.
Status: mathematical derivation for canonical Betti and cycle data. It
does not prove the rational Hodge conjecture or make an unconditional
Lean term of GSTHypothesis. It proves that, for the original strict
definition, algebraic source existence is sufficient as well as necessary.
No homogeneous action, graph-spectrum assumption or change of the
native reduced-fiber rule is needed.

Let X be smooth connected complex projective of dimension n. For
0<p<n put m=n−p. Write W_p for the rational (p,p) Hodge space and A_p
for the image of actual rational algebraic cycles. We build the
individual strict word letters explicitly. For disconnected X, one
can also apply the component construction and rationally separate
the operators' spectra, as explained below.

## 1. Collision recycling on an auxiliary projective space

Let P=P^m, m>0. A carrier means a reduced closed subscheme L⊂X×P
finite over X. For an integral m-dimensional W⊂X with generic point
x, define a scalar on carriers by

    s_W(L) = Σ_[c∈L_x, pr_P(c)=η_P] [κ(c):κ(P)].

All degrees in the sum are finite: c is finite over x and any term
dominates P, with both transcendence degrees m. Components whose right
image has smaller dimension are ignored. The scalar is unchanged
under ANY automorphism of P in the right factor, simultaneously for
every W; this follows directly from the function field definition.
Do not identify s_W with the ordinary length-weighted cycle action
on a nonflat scheme.

**Claim.** For any finite list of carriers B₁,…,B_a (allow repetitions),
there is one reduced closed carrier L with s_W(L)=Σ_i s_W(B_i) for
every integral m-dimensional W, without any generic-W qualifier.

Start with L empty and the given list as a pending correction list.
Keep the invariant that the desired scalar is s_W(L) plus the sum
of the scores of the pending carriers. Let s be a bound on the absolute
dimension of all pending carriers. Leave the current L fixed and move
the pending carriers one by one by general elements of PGL_{m+1}(C)
in the right factor. Collisions of a moved carrier with L or any
earlier moved carrier have dimension at most s−m, interpreted as no
collision when s<m. Indeed pairs above a common x form a fiber product
finite over the pending carrier and thus have dimension ≤s. For each
pair the group elements making their right points coincide form a
stabilizer coset of codimension m in PGL. The incidence dimension is
at most dim(PGL)+s−m, so a general group element has collision fibers
of dimension ≤s−m, or none when this number is negative. There are
only finitely many earlier carriers at any step. Neither collision
estimate nor movement requires any automorphism of X or Z.

Set the new L to the reduced union of the old L and the moved list.
For each j=2,…,1+a let the new pending carrier be the reduced closed
set of points that belong to at least j of that list INCLUDING the
one old L. It is a finite union of intersections of closed carriers,
so is again left-finite. Pointwise, if exactly t members contain a
scheme point, the reduced union counts it once and these overlap
levels count it t−1 times. Residue fields do not change on replacing
a closed scheme by its reduction or a closed level containing the
point. This proves the invariant at every W, even on a collision
stratum. Every new pending carrier has dimension ≤s−m. Repeat.
The integer dimension drops by the positive m at every nonempty
round; hence the list becomes empty after finitely many rounds.
Starting with s≤n gives at most floor(n/m)+1 rounds. This is the
required single L. For a concrete collision check, on X=P¹×P¹
take the two projection graphs into P¹. Their union alone counts
one output over the generic point of the diagonal W where the
desired score is two. The first correction is that diagonal's
graph, moved by a nonidentity right automorphism; further
collisions are at its finitely many fixed points and can be
moved apart. The final union has score two on W, and still has
both original degrees on every other integral curve.
Intermediate levels need not be individually realized; only the
FINAL carrier is used as a letter, and its full realization is
proved next.

## 2. Starting weights and transfer to an actual target Z⊂X

Let D be finite flat of degree N over X, with a map to P (so that
D→X×P is finite onto its scheme-theoretic image). On the reduced
image define w(c) as the length of the portion of the geometric
fiber D_x mapping to c. The positive-integer weight levels {w≥j}
are closed and left-finite, by the constructibility and analytic
upper-semicontinuity proof in the preceding
[homogeneous padding theorem](strict-homogeneous-multiplicity-realization.md),
§1. That argument in fact only requires the finite flat map and
finite image, not equal dimensions of X and the right factor,
nor an action on X. Explicitly, over a reduced stratum with
reduced finite étale image the weights are ranks of clopen parts
after splitting the étale sheets; on small analytic neighborhoods
each clopen group has constant rank, and nearby fibers can only
split such a group. Those two properties make upper-level sets
Zariski closed. Counting geometric lengths and then right
degrees gives, for each W, exactly the coefficient of [P] in
the proper push of the flat pull of [W] to D. Thus the single L
from §1 applied to those levels preserves this number for all W.

Now choose any integral Z⊂X of dimension m, and a finite
surjective map g:Z→P^m, obtained by a linear projection from
a projective embedding with disjoint center. Its pullback O(1)
is ample, so a fiber cannot contain a curve; projectivity and
quasi-finiteness yield finiteness. The carrier

    K = L ×_P Z ⊂ X×Z ⊂ X×X

is genuinely closed and left-finite. Over a point c∈L_x that
does not dominate P, the right images on Z are all smaller
dimensional, so not counted in the native codimension-p rule.
If c dominates P, set k=κ(P), M=κ(c), F=κ(Z).
The generic fiber above c is Spec(M⊗_k F), a product of fields
since characteristic is zero. Every term maps to the generic
point of Z, and the sum of right-residue degrees over F is
dim_F(M⊗_k F)=[M:k]. There is no left length missing. Projection
to L identifies the contributions from the different points c
as disjoint points in the fiber of K. The exact native output
on [W] is therefore s_W(L)[Z].

This deliberately uses an AUXILIARY P, not motion in Z or X.
Branch-locus outputs cannot contribute if they fail to dominate P;
on the generic branch contributing to [Z], separability is enough.
The map g need not be flat over the whole P. For the cycle
conventions see [Stacks, Push and pull](https://stacks.math.columbia.edu/tag/02RF)
and [Projection formula](https://stacks.math.columbia.edu/tag/0B0C).

## 3. Realize every algebraic matrix coefficient as a strict letter

For a globally generated bundle E on X of rank r≥m, take
r−m+1 general sections of

    F = pr_X^* E ⊗ pr_P^* O(k)

on X×P and let D be their rank-drop locus. The usual maximal-minor
construction makes D finite flat over X for sufficiently large k.
Here is the all-fiber check, since generic finiteness is insufficient.
Fix `ell>n` and `ell*m` general hyperplanes in P such that no point
lies on more than m of them. A positive-dimensional projective fiber
meets all hyperplanes. Greedily choose `ell` distinct points of that
fiber, on distinct chosen hyperplanes, avoiding the hyperplanes
already containing an earlier point. For k≥ell−1, interpolation
on distinct points and global generation of E make evaluations of
section tuples at those points surjective and independent. Each
rank-drop condition imposes m parameter codimensions. The x and
marked points have total dimension at most n+ell(m−1). The
incidence has codimension at least ell−n>0 in the tuple space.
There are finitely many choices of hyperplanes, so a general tuple
has no positive-dimensional fiber anywhere. Finiteness follows.
The maximal-minor height bound and finiteness give expected
codimension m on all components. The top Chern test on a P-fiber
is binom(r,m) k^m times the point class, so no fiber is empty.
Eagon–Northcott gives Cohen–Macaulayness, and miracle flatness
over regular X makes the finite map flat ([Stacks 00R4](https://stacks.math.columbia.edu/tag/00R4)). These are the same
determinantal checks as in the earlier
[finite-flat construction](classical-finite-determinantal-fold.md),
now with the auxiliary P itself instead of a resolution of Z.

Thom–Porteous gives [D]=c_m(F)∩[X×P]. For any native [W] of
dimension m, the coefficient of [P] in the proper push of the
flat pull of [W] to D is ∫_X cl(W)c_m(E). Here D and W×P
intersect properly because D is finite over X, and the higher Tor
terms vanish since D is flat over X and W×P is the pullback of W.
Thus ordinary intersection really does compute the same weighted
fiber cycle, including at exceptional W. In the projection formula
only the pr_X^*c_m(E) term of c_m(F) contributes: multiply by the
top power from P to read the degree, so every positive P-degree
term vanishes. The FINAL carrier K of §2 thus individually realizes

    R_(E,Z)(α) = (∫_X α c_m(E)) cl(Z)

on all point atoms for the canonical Betti map. In particular
it supplies exactly RealizedFiniteClosedCorrespondence, rather
than a list of defective corrections with an aggregate-only equality.

As checked in the earlier determinantal note, the c_m(E) for
globally generated E span A_m over Q: use locally free resolutions
of structure sheaves (leading Chern character term), polynomial
interpolation in large ample twists to isolate ch_m, then interpolation
in the number of bundle summands to extract ch_m from c_m. Hence
every rank-one operator defined using an algebraic complementary
probe and an algebraic source is in the rational strict word span.
Signed combinations here combine only already-realized letters.
No assumed algebraicity enters the correspondence construction.

## 4. Exact consequence, and what is still missing

If A_p=W_p and A_(n−p)=W_(n−p), the restricted Poincaré pairing
between rational Hodge classes is perfect by polarizability and
semisimplicity. Choose algebraic bases and dual probes. Section 3
gives all matrix units as strict words. Take the successor in
that basis (last vector sent to zero) and start at a native
representative of the first vector. This is one rational word
and one native seed, and its orbit spans by the exact
cycle-class square. Use the zero word with the fundamental,
point, or zero seed at the extremal or vanishing weights.
For disconnected smooth projective schemes there are finitely
many disjoint connected components; use the construction on
each component in the prescribed grading. Add separate rational
scalars to the component operators with their component identity
letters and use the sum of the component seeds. The resulting
block spectra are disjoint, so the Chinese remainder theorem
extracts each component orbit from the single global orbit.
(Equivalently state the original all-variety equivalence on
connected smooth projective varieties, where no gluing is needed.)

Therefore, for the actual canonical data, the original
all-weight GST law and rational Hodge algebraicity are equivalent
on arbitrary smooth projective X. GST⇒Hodge is the already
kernel-checked original implication; this note gives the reverse
direction by constructing the strict correspondences on the
same X. It does NOT assume an abstract Hodge datum has a canonical
cycle map, and it does not assert that this direction is formalized
in Lean. The previous graph, ramification, homogeneous-motion and
single-orbit concerns are not extra mathematical conjectures in
this direction. The open mathematical step is now exactly to
construct source cycles for arbitrary rational Hodge classes,
including the missing primitive directions; neither this compiler
nor a completed Lean formalization of it proves their existence.

The [Lean collision compiler](../../GSTStrictCollisionRecursion.lean)
checks strong-induction termination and simultaneous preservation of
every score from the decreasing-rank recurrence. The algebraic
geometry proving that recurrence and the Betti comparison is the
mathematical proof above, not a formalized Lean theorem.
