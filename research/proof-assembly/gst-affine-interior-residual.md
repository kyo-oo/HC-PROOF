# A single affine interior cohomology space realizes the genuine primitive residual

Base 9cff3b3c6613cd7a3b404192db9c005d0f2b9731.
This is an exact arbitrary-X reduction to an affine geometric
object, with a counterexample to replacing its construction
by a generic smooth ample cut.

Let X be smooth connected projective of even dimension n=2p.
For a proper closed Z write r_Z for H^n(X,Q)->H^n(Z,Q).
Set B(X)=intersection_Z ker r_Z, as in
gst-rational-cover-residual-transfer.md.

## 1. Compact support and ordinary restriction use the same polarization

Let D be the support of any effective ample Cartier divisor
on X, allowing reducible or singular support. Put U=X minus D,
a smooth affine variety, and define its interior cohomology

    I^n(U)=image(H_c^n(U,Q) -> H^n(U,Q)).

The localization sequence of U,D identifies the image of
H_c^n(U) in H^n(X) with K=ker r_D. The other support sequence
identifies the kernel of H^n(X)->H^n(U) with the image of
H^n_D(X). By Poincare--Alexander duality the latter is
the Poincare dual of the image of H_n(D)->H_n(X).
Universal coefficients and the projection formula show it
is exactly the cup-product orthogonal K^perp.

The class h of the ample Cartier divisor annihilates K:
cup with its class factors through restriction to its
support followed by cap with its fundamental divisor
cycle and proper push. This holds for every integral
component with its Cartier multiplicity, without
smoothness of D. Hence K is a rational Hodge
substructure of the primitive middle cohomology
(kernel of a morphism to mixed Hodge cohomology).
Hodge--Riemann makes the cup form nondegenerate on K:
the Weil operator preserves this Hodge substructure
and its polarized Hermitian form is definite.
Consequently K intersection K^perp=0, and restriction
identifies K isomorphically with I^n(U).
This is an isomorphism of pure rational Hodge structures.

The interior form is intrinsic: for a,b in I^n(U)
lift a to compact-support cohomology and pair it with b
by integration on U. A change of lift lies in the kernel
of H_c^n(U)->H^n(U), and its pairing against any element
coming from compact supports is zero by graded
commutativity and compatibility of cup with supports.
Therefore the form is well-defined and corresponds
under K->I^n(U) to the cup pairing on X.

## 2. One actual affine open attains the intersection of all restriction kernels

The vector space H^n(X,Q) is finite dimensional.
There are finitely many proper closed Z_1,...,Z_t
whose kernels intersect in B(X): if a finite
intersection is strictly bigger, choose one further
Z whose kernel drops its dimension. This terminates
in at most dim H^n(X,Q) strict drops.

Choose a sufficiently high ample divisor containing
their union. For example embed X projectively and
take a nonzero homogeneous section of its ideal in
a sufficiently high degree, using that the union
is proper in irreducible X. The zero scheme on
smooth X is an effective Cartier divisor and its
support D contains all Z_i. Then ker r_D=B(X):
one inclusion is the definition of B(X), the other
follows by factoring through restriction to each
Z_i. Section 1 gives a single geometric affine open
U with I^n(U)=B(X), including the form and Hodge type.

Under the lower-dimensional Hodge theorem, the rational
Tate part of B(X) is precisely the orthogonal residual of
actual middle algebraic cycles. One direction follows by
restriction to every cycle support. The reverse direction
uses the resolved-support argument on a smooth resolution
of each proper closed subset, the projection formula
and the top weight injection. This is the argument in
gst-linkage-middle-specialization.md and
gst-tate-fiber-source-descent.md.

Thus in the least possible counterexample dimension there
is a single smooth affine open with exactly the unresolved
Tate directions as its interior middle Hodge classes.
Every nonzero such direction maps nontrivially into every
dense ample-complement interior cohomology, since it
belongs to every K. Vanishing of the interior Tate part
for one such affine open forces the original source span
to be full under the same dimension hypothesis.

## 3. Why a generic smooth ample divisor does not force this vanishing

For a smooth ample divisor, weak Lefschetz implies that
Gysin H^n(D)->H^(n+2)(X) is injective (by the dual
of the degree-(n-2) restriction isomorphism).
Thus ker r_D is exactly the primitive middle
cohomology. It includes primitive algebraic Hodge
classes whenever X has them. A sextic Fermat
fourfold with its primitive plane class
[P]-h^2/6 gives an explicit nonzero case, regardless
of how general the smooth ample divisor is.

The existence proof of the special affine open
uses the finite-dimensional cohomological support
information. It gives no method for certifying
that its interior Tate part vanishes for every
X. Its purpose is to separate the universal
affine source problem from the false assertion
about a general smooth ample complement.

## 4. Dependency check for universal GST

At the current branch the exact formal statement is
GSTHodgeProofSpine.GSTHypothesis data, namely one realized
cyclic native correspondence word in every weight of
every smooth projective complex V. The canonical
data condition belongs to the interpretation of that
interface. GSTHodgeProofSpine.stage2G_of_GST and
closeFamily implement the conditional implication.
Their arguments contain an actual GSTHypothesis
witness as a premise. Green CI for those declarations
does not itself furnish this witness.

For the canonical mathematical data the strict converse
runs in the other direction once actual algebraic sources
span the Hodge spaces. Dimension descent reduces the
needed proof to the following original-X assertion:
for every smooth projective 2p-fold and nonzero
primitive rational (p,p) class alpha, some actual
p-dimensional cycle Z has integral_Z alpha != 0.
The primitive Poincare form on rational Hodge classes
is definite up to sign, so a nonzero primitive
orthogonal residual is exactly the failure mode.
Together with sections 1--2, under dimension induction
this is equivalently the vanishing of the rational
Tate part of B(X), or of the interior cohomology
of one appropriate ample complement in X.

This round establishes actual sources on mixed
Fermat/Delsarte/elliptic/Kummer families, the exact
rational-cover trace modulo proper support, the
Tate-fiber and lower-degree pencil return, and a
finite arithmetic source-budget criterion. The precise
limits of the executed mechanisms are:
* A universal CM rational cover is impossible, as the
  simply connected non-CM Kummer products show.
* An arbitrary Tate parabolic class need not come from
  a geometric curve subvariation, as the sextic pencil
  with its plane class shows.
* Pointwise Tate algebraicity does not give a uniform
  effective degree, even over the reductions of a
  fixed elliptic square. A bound for the actual
  fixed marking has not been constructed.
* The adjoint and mirror constructions still require
  the specified algebraic correspondence or graded
  geometric source, respectively.

The next mathematical input must annihilate the
interior Tate residual for arbitrary X or produce
a cycle with its nonzero period on X. A new orbit
matrix, formal Tate projector, or further trace of
existing algebraic classes cannot meet that
obligation on its own.
