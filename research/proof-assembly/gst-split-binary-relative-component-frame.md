# GST full relative source frame on genuinely varying split-binary fibers

Base: 152d86a976264b93c13828ba31daf78e5ce0a534.
Uses the actual geometric join and full very-general Hodge source theorem
from gst-split-binary-monodromy-join.md. The universal GST target remains
unchanged. This note implements the owner's third requirement (actual
independent sources on varying fibers) on a specific smooth family.

## 1. One fixed polynomial and d^(p+1) actual components

Let U_ord be the configuration space of d ordered distinct finite complex
roots. Take the smooth projective family f:X->B over B=U_ord^(p+1),
whose equation in each fiber is sum_j product_a(y_j-lambda_(j,a)x_j)=0.
Assume p>=2. For all d>=2 and every root tuple a, the equations

    y_j=lambda_(j,a_j) x_j  (j=0,...,p)

cut out a relative linear P^p in X. Its projection to B is a projective
bundle, indeed trivial after using the x_j coordinates. Its relative
Hilbert polynomial is P(s)=binom(s+p,p), independent of a. Thus these
are d^(p+1) actual sections of one projective relative Hilbert scheme
Hilb_P(X/B), not abstract topological paths.

The primitive cycle class xi_a=cl(Z_a)-h^p/d is a global flat section
of the rational primitive Betti local system. This follows from the
fundamental class of a relative flat cycle in a smooth proper family:
locally trivialize the smooth family differentiably and use the
family of fundamental cycles / their homology class; the class is
locally constant. Here the relative planes are themselves smooth
projective bundles, so ordinary smooth-family homological transport
is sufficient. All plane classes have exact constant Gram matrix

    Q(xi_a,xi_b)=- (1-d)^k/d,

k the number of equal coordinates, by the geometric join law.
Distinct a,b give distinct xi_a: their signed norm difference is
positive because |1-d|^(p+1)>|1-d|^k when d>=3 and k<p+1.
We henceforth use d>=3 for the component count. (For d=2 the rank
is still one, but some distinct plane tuples have equal classes.)

Any irreducible component C of this relative Hilbert scheme has
locally constant cycle class as a section of the pullback local
system to C. More precisely, the universal flat subscheme gives
its top-dimensional fundamental cycle in every fiber, with the
multiplicity convention of Chow; the corresponding Betti class
is compatible with specialization and hence with parallel transport
in the smooth projective X/B. This standard cycle class property
is the relative version of the geometric input `class_constant`
in GSTCardinalHilbertComponentSource.lean. It also follows by
pullback to algebraic curves inside C and constancy of the class
of a flat family over a curve. Complex irreducible varieties are
path connected, and the local system is defined on B, including
all parameter values under discussion.

If one C contains the images of the two sections a,b (or even a
point of each), take a path connecting those Hilbert points, and
project it to a path in B. The section xi_a is globally flat, so
transport along that path carries xi_a at the first base point to
xi_a at the second base point. Constancy of the universal cycle
class on the path instead carries it to xi_b there, contradiction.
Consequently every pair of plane sections lies in distinct
irreducible components; each section is contained in one component
because its domain B is irreducible. Its component dominates B
because the section is defined everywhere. There are therefore at
least d^(p+1) distinct dominating Hilbert components of this one
polynomial. Their primitive frame has rank (d-1)^(p+1) on EVERY
fiber, and the smaller tensor box of root indices 1,...,d-1 is
one explicit actual independent frame.

For d not in {3,4,6}, this frame exhausts the whole primitive
rational Hodge space on every very-general parameter, as proved
in the base note. It consists of globally defined algebraic
sources on the original family. There is no need to choose an
inverse image of a prescribed unknown Hodge class.

## 2. Genuine nonisotriviality for d>=4

The smooth family is not merely a parameterized copy of a fixed
polarized Hodge structure. For any d>=4 choose character vector
(k_0,k_1,k_2,...,k_p)=(2,d-2,0,...,0). The diagonal character is
zero, so this sector exists in primitive middle cohomology.
All factors have positive dimensions d-2 or d-1. The monodromy of
the first independent binary block on its k=2 sector is irreducible
and infinite by the explicit braid calculation in the base note,
since the Hermitian signature has both signs. The action remains
infinite when tensored with a nonzero space on which it acts as
identity. Restricting from unordered to ordered roots is passage
to a finite-index subgroup, which cannot make an infinite group
image finite. Thus the actual polarized primitive local system
has infinite monodromy over B.

An isotrivial polarized rational Hodge structure with integral
lattice would have monodromy preserving its Hodge decomposition
and polarization. The Hodge metric is positive definite, making
this integral monodromy finite (the intersection of a compact
orthogonal group with the integral lattice automorphisms is finite).
Therefore this X/B genuinely varies in Hodge structure. The
argument distinguishes the invariant source frame from the rest
of the cohomology which truly varies. Degree three is excluded
from this assertion: a binary cubic has only three projective
roots, and independently changing their coordinates can trivialize
this particular family in moduli. It is not a fake moving-fiber
witness for degree three.

In particular for EVERY d>=5 except 6 and EVERY p>=2 this family
has all three of the owner's source requirements at once:

  1. actual original-fiber cycles defining the Gram fold compiler;
  2. the entire rational primitive Hodge fiber spanned by the
     explicitly independent grid on very-general parameters;
  3. actual dominating Hilbert components in a genuinely varying
     family, with a common polynomial and constant exact readout.

## 3. Full relative frame in the exceptional degrees 4 and 6

For d=4,6 the grid alone is not the full Hodge fiber. In the base
note the extra stable sectors are balanced patterns consisting
of pairs of characters (+1,-1) together with zero characters.
For every chosen pair of indices j,l consider the smooth surface
family S_(jl)={P_j+P_l=0}. The sum of its two character sectors
(1,-1),(-1,1) forms a rational polarizable sub-local system:
the projection is rational because the character orbit under
Gal(Q(zeta_d)/Q) consists of exactly these two characters.
Every fiber is pure (1,1), by the Jacobian-ring calculation.

This Tate local system has finite monodromy even though the
whole surface family genuinely varies. After intersection with
the integral lattice its negative primitive intersection form
is positive definite, and integral isometries are finite.
Passing to the finite etale cover of a nonempty open parameter
space that kills the monodromy makes it constant. This finite
cover is algebraic by the comparison of finite etale covers and
finite topological covers over C. Intersect finitely many such
covers for every pair of indices. Choose an integral basis after
clearing rational denominators. At every fiber each such flat
class is a divisor class by the Lefschetz (1,1) theorem.

For precision, an actual relative divisor cycle after a further
generically finite base change exists for EACH basis direction.
Twisting the representing line bundle on a fiber by a sufficiently
large ample power makes it effective. On the connected base with
flat class beta, look at every relative projective Hilbert scheme
of divisors and the strata where their Betti class minus an ample
power equals beta. The class condition is constant on connected
components because beta is global flat. There are countably many
components/polynomials/powers, and their images are closed
(alternatively close them in the proper Hilbert schemes). Their
union covers the complex base by fiberwise Lefschetz (1,1).
An irreducible complex variety cannot be covered by countably
many proper closed algebraic subsets (intersect a small analytic
open and apply Baire). Hence one component with this fixed
power and class dominates. A closed point of its generic fiber
has finite residue field extension of the function field of the
base. Its closure and normalization gives a generically finite
parameter cover and the pulled-back universal actual divisor.
Shrink to an open on which that cover is finite etale and the
relevant divisorial cycle family is flat. Subtract the ample
power as an actual relative class. The construction is finite
across all selected basis vectors, so use a common dominating
base change for all of them. No global Brauer trivialization is
assumed, and no variational Hodge conjecture is invoked: the
sources exist fiberwise by the ordinary divisor theorem.

On that common cover the surface classes in the paired factors
and the global zero-dimensional root differences can be joined
using the incidence projective bundles of the base note. This
relative geometric incidence yields actual relative algebraic
cycles. One may shrink once more for flatness of their finitely
many integral components. After rational scalar descent from
Q(zeta_d), the products cover precisely the finite rational
stable balanced sectors. On the generic Hodge fiber their
independent class rank is exactly

   sum_(r=0..floor((p+1)/2)) binom(p+1,2r) binom(2r,r)
      (d-1)^(p+1-2r) (d-2)^(2r).

Choose a rational independent basis of these actual cycle-class
combinations (all Gram entries are constant). The geometric join
produces this full frame, and the exact strict native fold from
the branch operates on each original fiber individually. The
common base change is generically finite, not a replacement of
the original X by a higher-dimensional source carrier. A
relative cycle on the cover still restricts to a cycle on the
same original fiber X_b for any complex point over b. A
normalized trace to the original parameter base preserves only
monodromy-invariant combinations; no such descent of the entire
noninvariant frame is claimed.

For these two exceptional degrees the entire newly identified
primitive Hodge space has therefore been supplied by independent
actual cycles in a genuinely varying family, too. It is not
claimed that all the extra sources lie in the SAME Hilbert
polynomial without balancing. The grid's common-polynomial result
in Section 1 remains exact; if needed, the branch's virtual K0
balancing method gives equal lower Hilbert coefficients for
signed differences, subject to its own precise hypotheses.

## 4. What transfers to arbitrary X and what does not

For any family with a globally known flat algebraic source frame,
the relative component argument in Section 1 distinguishes
different original-fiber classes. For a fixed arbitrary smooth
hypersurface A, the base note's join extension by very-general
binary forms supplies a new genuinely varying family in higher
dimension with exact original-A adjoint return. For d not in
{3,4,6}, its entire generic primitive Hodge frame is the tensor
of the unknown A-frame with the explicit grid; if the tensor
frame is algebraic then the A-frame is algebraic by the actual
adjoint. In particular varying that auxiliary family cannot
hide a missing source on A. The proof on fully split binary
families does not establish algebraicity of the unknown A-factor.

This is an execution of the owner's relative component-source
route on a nontrivial full-rank class of examples, not a proof of
universal component birth on arbitrary smooth projective X.
