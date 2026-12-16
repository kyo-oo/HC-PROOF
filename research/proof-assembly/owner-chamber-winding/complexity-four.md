# Complexity-four navigation: grounded opposite-cone graph

This is a further actual geometric source criterion, beyond the
previous fixed-component dimension <=3 cutoff. No additional
classical source theorem in dimension four is assumed.

Let Y be connected smooth projective with an effective torus
of rank r>=1, dim Y=r+4. For a torus-fixed connected component F
the normal characters span the rational character space of the
torus: a subtorus acting trivially on the tangent representation
at a fixed point acts trivially on a neighborhood (local
linearization of the compact torus), hence on connected Y.
Every fixed component thus has dimension <=4. At every
four-dimensional component there are exactly r independent
normal characters. Its nonempty open positive cone C_F in the
real one-parameter space consists of those directions pairing
strictly positively with all of them.

For a generic integral direction lambda, fixed components of its
one-parameter action are precisely the torus-fixed components.
By the actual BB decomposition there is exactly one fixed
component with attracting codimension zero: its attracting cell
is dense open. (At least one cell has full dimension; two
disjoint open sets cannot occur in irreducible Y.) Call it
S(lambda). The opposite S(-lambda) is the corresponding
repelling extreme. All components of dimension <=3 have
zero defect. Every four-dimensional component F has possible
defect only in codimension two, so write D_F(t)=d_F t^2.
The coefficient of t^2 in the two-chamber equality is exactly
```
                 d_{S(lambda)} = d_{S(-lambda)}
```
with the convention d_S=0 when dim S<=3.

Build a finite undirected graph: one vertex for each fourfold
fixed component and one ground vertex *, with zero charge. Join
two vertices when a generic rational direction has one as
S(lambda) and the other as S(-lambda), substituting * for any
lower-dimensional extreme. The integral direction follows from
clearing denominators. Equivalently, for high F,G, an edge exists
if C_F intersects -C_G in a nonempty open set of directions;
the ground edges are detected by intersections with the open
sink cones of the lower-dimensional components. These are
actual finite character inequalities on Y, not hypothetical
cycle sources.

Every edge equates the nonnegative integer defect charges at
its endpoints. Thus EVERY fourfold component connected to
ground has d_F=0, and if all are connected to ground then
all fixed-source defects vanish. The existing actual BB
correspondences produce all original Y cycles in all codimensions.
This proves the unrestricted source statement for this explicitly
defined class of complexity-four torus varieties, even though
the individual fourfold fixed-component source theorem was
not supplied as input.

For rank r=1 (smooth projective fivefold with nontrivial G_m
action), every four-dimensional fixed component is a fixed
divisor and necessarily one of the two extremes, since its
normal has a single nonzero weight. If there is at most one
fixed divisor, its opposite extreme has dimension <=3, so
Y is source-complete in every codimension. If there are two,
the relation gives equality of their defects, which alone
does not prove vanishing. This includes the known invariant
projective-line bundle example over a fourfold: its two
copies are joined to each other but not to ground.

For higher rank, ground connectivity is stronger than merely
counting high fixed strata. It is directly testable from
chamber sign data; the general signed certificate of the
main module allows additional non-extreme equations if the
opposite graph alone does not ground all components.

## General grounded-grade induction (no complexity bound)

In fact the graph test has an all-degree form. Let Y be any smooth
connected projective torus variety. Mark any set of fixed components
whose actual defects already vanish as ground. The other components
are unknown, with no assumed dimension bound. Use exactly the same
extreme graph, with all marked components identified with ground.
An unknown vertex need not itself have a nonempty extreme cone in
general; in that case this graph condition cannot connect it.

**Theorem.** If every unknown component is connected to ground in
the extreme graph, then all actual fixed defects, and therefore
D_Y, vanish. Proof: induct on codimension p, treating out-of-range
coefficients as zero. Assume d_q(F)=0 for every unknown F and
all q<p, true vacuously at p=0. In the coefficient of t^p of
the two opposing actual chamber decompositions, every term with
a_i>0 (respectively b_i>0) comes from a previously zero coefficient
d_(p-a_i) (respectively d_(p-b_i)), while marked components contribute
zero in all degrees. Only the two extreme components remain:
d_p(S(lambda))=d_p(S(-lambda)). This equates the p-th charge along
every edge. Ground connectivity gives d_p(F)=0 for every unknown F.
Induction over the finite maximum fixed dimension proves the claim.
The actual BB correspondence decomposition then supplies cycles on Y.

The complexity-four result is the case when only the p=2 stage
might be nonzero. This stronger certificate can be used for any
number of emergent grades without requiring algebraic cycles as
input on the unknown fixed components. It still requires actual
grounded geometric chambers for the variety in question.
