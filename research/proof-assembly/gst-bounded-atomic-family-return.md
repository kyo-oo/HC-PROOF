# D-fold geometric family return with bounded individual atoms

The strict target remains the original G1/G2 contract. This is a new
sufficient source-return mechanism, not an assumed universal supply.

## Closed-family return

Let f:T->S be a closed map and label:T->L continuous into a discrete
space. At s in S let E_s be the labels of f^{-1}(s). Remove the image
of label^{-1}(L\E_s). That image is closed and does not contain s.
Its complement U is an open neighborhood of s with E_t⊂E_s for all
t in U. If the fiber is compact, E_s is finite. These are kernel-checked
in GSTHilbertFamilyReturn.closedFamily_nearby_labels and
compactFiber_labels_finite.

When L is a discrete rational vector space of finite rank, all finite
signed rational sums of labels over t lie in the central rational
span once t lies in U. Thus the bounded-family span's rank cannot
increase near s. If the central vector x is rational and a net of such
rational combinations converges to x in the real Hilbert chart, the
closed rational return theorem gives x in span_Q(E_s). No bound on the
number of summands, denominators, or signed total degree is needed.
The Lean result closedFamily_hilbert_return uses an arbitrary nontrivial
filter, so applies to sequences and directed cardinal wave stages.

## Actual smooth projective fibers

Take a smooth projective family with relative polarization on a
simply connected analytic coordinate ball S about s. Trivialize the
torsion-free integral cohomology local system in degree 2p, and use
its rationalization as the discrete label space. For D fixed, take
the finite disjoint union of relative Chow parameter spaces for
effective codimension-p cycles of degree 0 through D. Each is
projective over S (obtain by analytification and restriction from the
relative algebraic Chow construction). The total map is proper, hence
closed, with compact fibers. Labels are the fundamental cohomology
classes; they are locally constant by specialization of cycle class
in the smooth proper family. This is the geometric input, also used
in gst-relative-hilbert-trace-return.md. It is not yet modeled by a
concrete relative Chow type in Lean.

Write E_D(s) for these actual effective-cycle labels, and
A_D(s)=span_Q(E_D(s)). Closed-family return proves:

  (i) E_D(t)⊂E_D(s) on some neighborhood of s;
  (ii) A_D(t)⊂A_D(s) there;
  (iii) any rational Hilbert limit of classes a_i in A_D(t_i), t_i→s,
        belongs to A_D(s).

All members of A_D(s) are represented by finite native Chow cycles on
the original X_s. The actual permanent Sigma encoding and finite
wave theorem in GSTPermanentGeometryReserve then gives a finite
D-fold source packet for the limit. For a primitive target, this
is an actual primitive-class representative; the established
rank-one primitive frame synthesis builds the strict word if the
targets form a basis of the primitive fiber.

The only geometric complexity control is an upper bound D on the
degree of each individual effective atom along the approximating
wave family. The entire rational combination may have arbitrarily
large positive and negative legs, and need not match the target
exactly at any stage. Different stages may use entirely different
integral source subvarieties.

## Effective mass controls atom complexity

If effective atoms have degrees d_j≥0 and weights c_j≥δ>0, the total
degree bound sum_j c_j d_j ≤ M gives d_j≤M/δ. This follows by retaining
one nonnegative summand. In particular for effective integral
representatives δ=1. A convergent sequence of integral effective
cycle classes has bounded polarized degree by continuity of the
degree functional, so needs no separate bounded-degree assumption.
For a bounded signed family, carry this argument out on both effective
legs independently, or use the owner module GSTNativeEffectiveChowBudget
to bound one from the other and the exact trace.

There is no valid inference from a bounded normalized trace to bounded
atom degree without such a lower weight bound. For example degree n
with coefficient 1/n has trace 1 for all n. The Lean theorem
small_coeff_unbounded_degree explicitly verifies this obstruction.

## Research consequence

It suffices to construct for every target rational primitive Hodge
class a convergent wave of actual varying-fiber source combinations
with uniformly bounded individual integral-atom degrees. This removes
the prior global bound on signed degree, denominator, exact matching,
and number of source atoms. It does not manufacture those approximating
atoms for an arbitrary Hodge target. The full original universal
claim is therefore not inferred merely from compactness or from the
permanent Sigma definition.

## Aleph-one upgrade: remove even the individual-degree bound on a curve

Let S be a connected analytic disk in a smooth algebraic curve that
parametrizes a smooth projective family, with the integral local
system trivialized as above. Fix a rational cohomology label a, and
consider the locus L_a of fibers where a is represented by some actual
rational algebraic cycle.

This is a countable union of closed analytic loci: choose a finite list
of relative Chow degrees and a finite list of rational coefficients,
form the corresponding fiber product of the proper relative Chow
spaces, and keep the open-and-closed subset where the class of the
specified rational combination is a. The class is locally constant.
The restricted parameter map is proper and holomorphic; its image is
a closed analytic subset of S by the proper mapping theorem. There are
countably many finite degree/coefficient profiles. A proper closed
analytic subset of a connected disk is discrete, hence countable.
Consequently

    L_a uncountable  =>  L_a = S.                         (4)

This is the analytic-disk version of the owner's actual aleph-one
Chow descent and does not require global flat marking or a uniform
degree bound. It uses the geometric proper mapping theorem.

Now let alpha be rational, and suppose for each Hilbert neighborhood U
of j(alpha), uncountably many DISTINCT fibers s carry some actual
rational source y_s with j(y_s) in U. The finite-dimensional rational
coordinate space is countable. By the owner's aleph-one argument there
is one y in that neighborhood occurring on uncountably many distinct
fibers. Equation (4) returns y to the original fiber, independently for
each U. Thus j(alpha) is in the Hilbert closure of actual native
classes of the original X; the rational return law gives an exact
finite native cycle of class alpha. No bounds on individual degrees,
denominators, number of atoms, or signed total degree are required.

The generic kernel-checked implication is
GSTHilbertFamilyReturn.uncountable_hilbert_return. Its input hdesc is
exactly (4), not universal source existence. Its approximation premise
does not follow merely from the infinitude of the ambient GST space:
the uncountable set must contain distinct actual fibers with actual
native sources at each tolerance. This is stronger than mere
countable sequential density but weaker than exact target matching on
uncountably many fibers.

## The actual owner-mathematics fusion: one ternary digit per channel

The real Hilbert return can now be replaced by the owner's
GSTNativeWorldtraceSourceReturn.actual_source_of_unit_digit_sources.
Let b_1,...,b_d be the fixed rational basis of the original primitive
target chart. For each j, it is enough to construct (possibly in a
DIFFERENT marked one-dimensional family through the same X) actual
cycle classes in the marked rational target fiber of the form

    b_j + 3 decode_b(e_s),    e_s in Z^d,

on an uncountable set of distinct fibers. No smallness of e_s, no
Euclidean approximation, no bound on the support/degree/denominator,
and no agreement between the different parameter curves are required.

The finite-dimensional integral carry lattice is countable. Thus one
fixed carry e occurs on uncountably many fibers. The analytic curve
return (4) yields that precise carry-shifted class on X. Applying the
owner's original unit-digit theorem then gives surjectivity of the
native class map onto the primitive chart. Applying the permanent
Sigma encoding, strict successor synthesis and primitive-middle
reduction gives the original GST conclusion if this construction is
done on every required chart.

The new Lean theorem uncountable_unit_digits_surjective proves this
composition directly with the original native Worldtrace theorem.
There are precisely d geometric unit-channel requests rather than
3^d, infinitely many precision windows, or every target class.

This theorem supplies the fusion and actual return from the stated
witnesses. It does not assert the uncountable unit-channel premise
for arbitrary X. In particular, repeated copies of a single source
fiber, parameter relabelings in the infinite ambient GST graph,
or an abstract integral address in N-cohomology cannot substitute
for the actual geometric fibers and genuine Chow classes.

## Dimension-independent version of the cardinal return

For an arbitrary finite-dimensional connected marked analytic ball S,
each fixed profile locus in the proof of (4) is still closed analytic.
A proper closed analytic subset now need not be countable, but it has
empty interior and is nowhere dense. Thus the locus of a fixed rational
label is meagre unless at least one of its geometric profiles occurs
over the entire ball. In particular a nonmeagre label locus descends
to the original fiber. This same reasoning works in a connected
irreducible smooth analytic parameter manifold in any emergent
dimension. One can use positive measure instead of nonmeagreness
when a smooth volume measure has been fixed.

The generic Lean structure NegligibleWorlds abstracts exactly the two
set-theoretic facts needed: closure under subsets and closure under
countable unions. Its countableWorlds instance is the owner's aleph-one
case; meagreWorlds is the arbitrary-dimensional analytic extension.
The profile theorem proves hdesc directly from a countable union of
geometric profile loci, each of which reaches the central fiber when
it is non-negligible. The unit-digit theorem consumes this hdesc.

Therefore the exact new sufficient geometric target is:
for each fixed basis unit b_j, a nonmeagre set of distinct actual
fibers in a marked analytic family through X supplies a genuine class
b_j+3 decode(e). Families can differ for different j and all degrees
are unrestricted.

Caution: directions that are Hodge only on a proper locus of the
full deformation space cannot be indiscriminately sought on a
nonmeagre subset of the full space. Restrict to a suitable marked
family (for example a component of a Hodge locus) and use its own
relative topology. Neither merely uncountably many points in a
higher-dimensional proper subvariety nor mere density implies the
nonmeagreness condition. This is not a universal source construction.

## The unchanged universal landing

The current Lean module connects the general cardinal digit law to the
actual original-X Hodge submodule:
originalX_algebraic_of_cardinal_digits uses the established
smoothProjective_cycleClass_range_eq_atomic_span theorem, rather than
declaring a new cycle class map. originalX_cyclic_of_cardinal_digits
takes the genuine rank-one successor realization and constructs one
strict certificate using strictNativeFrame. The zero fiber uses
GSTTriangularAt.native. Finally GSTHypothesis_of_cardinal_digit_folds
targets exactly GSTHodgeProofSpine.GSTHypothesis data, without changing
its definition. This is the exact integration path for the new route;
its chart-level geometric supply and canonical interpretation must
still be justified independently.

## Stronger single-predicate return for the three-channel Weil fixture

The cardinal theorem is not restricted to exact unit congruences.
For any predicate P on the marked rational Hodge fiber, a
non-negligible set of fibers containing actual native classes
satisfying P supplies one such class on the original X. To prove it,
enumerate ALL rational coordinate vectors satisfying P, a countable
index set. If every one had negligible support in the family, the
union would be negligible. Thus one exact label satisfies P and
descends. This is negligibleWorlds_coordinate_predicate_return.

For the actual earlier three-channel Weil block (ambient, e, T e),
choose P(x) to mean that x=a ambient+b e+c T e, with a nonzero and
(b,c) not (0,0). The exact forward-graph compiler
forwardGraph_weight_discharge_mixed_seed then handles the entire
three-dimensional fiber from that one returned class. This is
originalX_Weil_cyclic_of_cardinal_mixed_sources.

In this concrete block, it is enough to find one nonzero exceptional
component on each of the required distinct source fibers: if the
ambient component vanishes, add the algebraic polarization square,
assuming its nonzero ambient class is fixed in the same marking.
The numerical determinant discriminator is the existing
1600 a ((b-7c)^2+576c^2), nonzero under precisely these two
conditions. The analytic class profile descent uses the true
family of fourfolds, not a family of synthetic rank-three matrices.
The source population itself is not asserted on a very-general
simple Weil fourfold.
