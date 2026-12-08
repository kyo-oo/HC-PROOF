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
