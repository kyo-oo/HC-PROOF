# W02/W03/H06 + W01 — closed marked detector loci and actual degree descent

Checkpoint: 959d65fb50b64be9a213de86cf461e8fdb6383fd.
This executes the original atlas W02/W03 localization step and W01
base-support readout; it does not change the atlas or GSTHypothesis.
The universal source target remains detection of each nonzero rational
primitive Hodge class on one actual member. The following conclusions
are about the actual universal divisor families, not formal monodromy
packets.

## 1. Closedness of the marked detector locus, for every degree

Let X be smooth connected projective complex of dimension n=2p and
let H be very ample. Let P be the rational primitive middle Hodge
subspace (or any rational subspace of H^n(X,Q)). For m>=1 write

    B_m = P(H^0(X,O(mH))),     N_m=dim B_m,
    I_m = {(x,D): x in D} ⊂ X×B_m,
    π_m:I_m->B_m.

Give every fiber the reduced analytic support for rational cohomology.
Projectivity gives proper base change for the algebraic constructible
complex Rπ_(m)*Q. The projection to X defines a morphism of sheaves

    ρ_m: constant sheaf P -> R^n π_(m)*Q,

whose stalk at D is exactly i_D^* restricted to P. Indeed pullback
of a fixed cohomology class on X to π_m^(-1)(U) for open U gives a
section after sheafification, and the proper-base-change stalk is
the restriction to the actual fiber.

For a fixed rational class α, set

    Z_m(α) = {D in B_m: ρ_m,D(α) != 0}.

This is Zariski closed, including all singular and nonreduced divisors.
Proof: if the stalk of the section ρ_m(α) is zero at D, by the
definition of stalk the section vanishes on an analytic neighborhood
of D. Thus Z_m(α) is analytically closed. The sheaf and its map are
algebraically constructible: on a finite algebraic stratification
the target is a local system and the morphism from the constant
source has locally constant rank; refine to connected smooth strata.
Hence the zero and nonzero loci are algebraically constructible.
An analytically closed algebraically constructible subset of a complex
variety is Zariski closed: each irreducible component of its Zariski
closure contains a dense Zariski open part of the subset, analytically
dense in that component.

In fact, for every rational subspace P and every integer a,

    Z_m(P,a)={D: rank_Q ρ_m,D|P >= a}

is Zariski closed. At a point of rank <a, choose a rational basis of
its kernel and take a common neighborhood where all basis sections
vanish. There the rank cannot increase above its rank at the point.
Constructibility completes the same proof. This is the precise
upper semicontinuity of restriction rank, not an assertion that the
Betti numbers of arbitrary proper fibers are semicontinuous.

For primitive P and p>=2 the smooth-divisor locus is disjoint from
Z_m(P,1). Indeed for a smooth ample D, weak Lefschetz in degree
n-2 and Poincare duality on D make cup[D] kill exactly these
middle restrictions. This proof works for any positive m.

Consequences: fixed-degree detection is preserved by specialization,
and a limit of detected divisors cannot be a nondetecting divisor.
Conversely, nondetection at a singular divisor holds in an entire
analytic neighborhood in the complete linear system, not merely
along a chosen smoothing.

## 2. Exact product/factorization rule, using the Hodge weight filtration

Let D_1,...,D_t be any effective divisors, not necessarily ample or
smooth. For a pure weight-n class from H^n(X,Q),

    ker(i_(union D_j)^*) = intersect_j ker(i_Dj^*)          (1)

on H^n(X,Q). To prove this for two supports use the proper
Mayer-Vietoris exact sequence of mixed Hodge structures

    H^(n-1)(D_1∩D_2) -> H^n(D_1∪D_2)
                     -> H^n(D_1) ⊕ H^n(D_2).

The intersection is proper, so the first term has weights <=n-1.
The image of the weight-n pure H^n(X) in the union is pure by
strictness and intersects this lower-weight image trivially.
Induct on the number of components. The same conclusion applies
to any proper closed subsets and is unchanged by nonreduced
multiplicities, since Betti cohomology is of the reduced support.

In particular for a fixed α and nonzero sections s in degree k,
t in degree m-k,

    D(st) detects α iff D(s) detects α OR D(t) detects α.

A product of smooth ample divisors never detects α. By section 1,
it has an entire neighborhood of nondetection even in the complete
higher-degree parameter space. Thus concatenating arbitrary smooth
members into reducible limits and smoothing them cannot itself
produce the desired local marked packet. This is a Hodge-weight
obstruction at the geometric parameter level; it is not just the
previous affine-group fixed point test.

Fix a smooth A in |(m-k)H|, with 1<=k<m. Multiplication by its
section is a linear embedding ι_A:B_k -> B_m. For primitive P,

    ι_A^(-1) Z_m(α) = Z_k(α),
    ι_A^(-1) Z_m(P,a) = Z_k(P,a).

The rank assertion follows because the component A has zero
restriction on P and (1) identifies kernels on P. This gives
an exact recursively compatible algebraic detector locus, without
asserting any of its positive-rank strata is nonempty.

## 3. A genuine degree-descent theorem from one detected nodal member

Suppose D in |mH| is integral with s ordinary nodes and no other
singularities, and rank(ρ_m,D|P)>=a>=1. In a small analytic
neighborhood of D, the s nodes have disjoint Milnor balls.
The implicit function theorem for their nondegenerate Hessians
allows their critical points to move holomorphically. The critical
values are s holomorphic smoothing functions of the divisor
coefficients. Their common zero locus is the local locus of
exactly those s ordinary nodes; outside the balls smoothness
persists by compactness. Consequently each local irreducible
component of this germ has dimension at least N_m-s
(Krull principal ideal theorem for complex analytic germs).
No independence of its node conditions is assumed.

On the equinodal locus the family is locally topologically trivial
after stratifying it, and its marked restriction ranks are locally
constant on the germ. One way to verify the latter without assuming
equisingular smoothness is to trivialize the Milnor-ball neighborhoods
of the nodes by the parameter-dependent holomorphic Morse lemma,
and use the smooth proper family of complements with transverse
boundaries, trivialized over a small ball in coefficient space.
The local trivializations agree up to isotopy on the links and
assemble over the equinodal germ; the marking from X is constant
under this isotopy. Equivalently use Whitney equisingularity of the
ordinary quadratic local normal form and the proper isotopy lemma.
There are no other singularities in this small neighborhood.
Thus some germ of dimension at least N_m-s is contained in the
closed algebraic rank-a detector locus. Its algebraic closure
Z inside that locus has dimension at least N_m-s.

For any k<m with N_k>=s, choose ANY smooth factor A as in section 2.
The projective dimension theorem gives

    dim Z + dim ι_A(B_k) >= (N_m-s)+N_k >= N_m,

so the intersection is nonempty. At a point in the intersection
the divisor has form A+D' with D'∈|kH|. By (1),

    rank(ρ_k,D'|P) >= a.

This constructs an ACTUAL lower-degree detecting divisor from
the original nodal one, with no need that the resulting lower-degree
divisor be integral or nodal. For a single α, take P=Qα and a=1.
For a full primitive frame take a=dim P; the full rank is retained.
A lower-degree detector can be resolved and returned by the already
proved singular-cut method componentwise (lower codimension input).
This does not assume existence of any detector on X at the start
other than the specified high-degree nodal member.

In particular if m is the least positive degree detecting a fixed
α among ALL effective divisors in |mH|, every integral nodal detector
at that degree must have

    s > N_(m-1)   (m>=2).

Thus minimal-degree nodal detection would force a much larger node
count than the earlier linear lower bound. This bound does not
apply to a minimal degree among only integral/nodal members, since
the descent output may be reducible. It also does not rule out
the minimal degree being non-nodal.

For a high-degree fixed-center construction with s=O(m^p),
Hilbert polynomial asymptotics N_k~deg_H(X) k^(2p)/(2p)! show that
one can descend to degree k=O(s^(1/(2p)))=O(sqrt(m)), preserving
the same marked target (or simultaneous rank). This is a true
construction on the original X, rather than an arbitrary global
transport. It does not give a universal initial detector or a
uniform degree bound independent of its center complexity.

## 4. Exact W01 readout of a source-bearing linear subsystem

Let A⊂H^0(X,mH) be a nonzero vector subspace, Z the reduced
base locus of the corresponding projective linear system, and
α∈H^n(X,Q) rational primitive. Then

    generic D∈P(A) detects α iff α|_Z != 0
    iff every D∈P(A) detects α.                           (2)

The last-to-first implication is immediate and the first-to-last
also follows from closedness. The substantive point is the
first-to-base implication. Resolve the actual base ideal by a
projective birational map μ:Y->X from smooth projective Y so
that the transformed linear system is base-free with line
bundle M=μ^*(mH)-F, F an effective SNC exceptional/fixed divisor
whose support maps into Z. Suppose α|Z=0. Then μ^*α vanishes on
all components of F, so cup F annihilates μ^*α by Gysin.
Also cup μ^*(mH) annihilates it by primitivity. Hence
c1(M) μ^*α=0.

Apply the free-divisor kernel theorem from
gst-stable-base-locus-localization.md, with the base-free
SUBSYSTEM A rather than the complete linear system of M.
Its proof applies verbatim to the map to P(A^*) defined by
that subsystem, the decomposition theorem, and a transverse
general hyperplane. Thus μ^*α restricts to zero on the
smooth general moving divisor T of the transformed system.
It vanishes on every component of F by assumption.
The total support of the pullback divisor maps properly
and surjectively to the original D. The top weight of
H^n(D,Q) injects into the direct sum of the H^n of smooth
projective resolutions of any finite proper covering of D
by its components (the usual proper hyperresolution/
cohomological descent argument). In this case the strict
transform of every D-component not in the base, and a fixed
component over any D-component in the base, suffice.
Alternatively apply the exact union rule (1) and purity
to each component; the class on any component in Z is
already zero. Pullback to T kills the class on every
other component, by resolution/weight injectivity.
The image of α on D is pure weight n, so it vanishes.
Thus the general D does not detect, giving (2).

Consequently every actual linear subsystem wholly contained in
a positive-rank detector locus has a base support of dimension
at least p: a proper variety of dimension less than p has
H^(2p)=0. The theorem is stronger than "has many nodes" and
is exactly the W02→W01 implication for a source-bearing
linear family. In particular the full linear subsystem of
equations vanishing to order two on an actual point set S
can have nonzero generic primitive restriction only if its
true base locus contains a target-detecting subset.

For a finite-dimensional primitive rational space P, one
can state the kernel version: the generic kernel equals
ker(P->H^n(Z)). Indeed apply (2) to a finite rational basis
of that kernel to get a common general member, whereas
restriction to Z factors through every member. This
provides simultaneous rank control. It does not assert
that a source-bearing subsystem exists for every target.

## 5. W05: finite actual Chow profile over the entire fixed-degree detector locus

Assume lower-codimension rational Hodge algebraicity in codimension
p-1 on smooth projective varieties. Fix X,H,m and an integral
rational primitive Hodge target α (clear denominators if necessary).
Then there is one finite bound B(X,H,m,α) with the following
property:

    every D∈Z_m(α) contains an effective integral
    p-dimensional cycle W with deg_H W <= B and
    integral_W α != 0.                                   (3)

Here "integral cycle" means a cycle with integer coefficients,
not necessarily irreducible. At least one irreducible component
of it has nonzero α-period and no greater degree.

Proof: For any D in the detector locus, apply (1) to its
irreducible components. Some component has nonzero pure
Hodge restriction. A projective resolution of that component
of dimension 2p-1 has nonzero pullback by the top-weight
comparison. Perfect rational Hodge pairing and the stipulated
lower-codimension algebraicity on the resolution produce
a rational algebraic codimension-(p-1) cycle with nonzero
period. At least one constituent has nonzero period and
its proper push to X is nonzero of dimension p and supported
in D. Thus D contains a p-dimensional integral subvariety
with nonzero period.

For d>=1 take the projective Chow scheme of effective
p-cycles of H-degree d on X. It has finitely many irreducible
components and the Betti homology class is constant on
connected components (via specialization of cycles and
families over curves). In particular the subset with nonzero
α-period is a finite union of whole connected components,
hence projective. On its product with B_m, the condition
support(W)⊂D is a closed algebraic incidence condition.
For example use the universal closed support of the Chow
family, or the condition that the divisor section vanishes
on every point of that support; its failure is open because
the support family of cycles with positive multiplicities
has open projection locally in the Chow topology, and the
condition is algebraically constructible. Equivalently use
the closed incidence of a Chow cycle whose support is
contained in the universal projective divisor. This is the
standard relative Chow scheme for cycles on the fibers of
a projective family.

Projectivity makes the image C_d in B_m closed. It is
contained in Z_m(α) by restriction and projection formula.
Conversely, by the first paragraph,

    Z_m(α) = union_(d>=1) C_d.

The left side is Zariski closed by section 1. For each
irreducible component T of it, the countable closed cover
T=union_d(T∩C_d) has one member equal to T: an irreducible
complex algebraic variety is not a countable union of proper
closed algebraic subsets (apply Baire on a small analytic
open of its smooth locus). There are finitely many T.
Choose one such d for each; their maximum B works. In fact
one projective Chow component carrying a nonzero marked period
dominates each irreducible T, by the same finite-component
argument. This proves (3) and the actual dominant-component
return in W05 for the fixed-degree detector locus.

The bound is existential and does not depend on a separate
choice of an algebraic cycle on each individual D. It may
depend on m and the target. It does NOT establish a
universal m with Z_m(α) nonempty. That is the exact W02
existence obstruction, now cleanly separated from W05
boundedness once m is fixed.

## 6. A sharp actual fixture at the FIRST degree

Take X=P^p×P^p, p>=2, H=O(1,1),
α=Σ_(j=0)^p (-1)^j a^j b^(p-j). Its primitive middle
Hodge space is one-dimensional. A degree-one divisor
is defined by x^t A y=0 for a nonzero (p+1)x(p+1) matrix A.
If A is invertible the divisor is smooth, hence α dies.
If A is singular, choose a nonzero x in the left kernel:
the entire p-dimensional fiber {x}×P^p lies in D, and
its α-period is 1. Therefore the exact detector locus is

    Z_1(α) = {det A=0} ⊂ P^((p+1)^2-1).

Its generic point has matrix rank p and defines an
integral hypersurface (a bilinear form of rank>=2 cannot
factor into two linear forms) with exactly one node.
Indeed the singular equations are A y=0 and A^t x=0,
so the pair of projectivized kernel lines is unique.
In affine coordinates at that pair the quadratic local
equation is Σ_(i=1)^p u_i v_i (after invertible changes
of basis), an ordinary node. Thus the codimension
bound N_m-s in section 3 is sharp, and the detector
locus is irreducible and of codimension one. Its
degree-(1,1) incidence center gives B=1 in section 5.

The lower degree zero is not part of this construction.
The surface p=1 is not an integral nodal fixture: rank
one bilinear equations factor, as required by the user's
surface correction.

## 7. Uniform fixed-degree frame, independent of the marked vector

The conclusion of section 5 can be strengthened from one target α
to ALL primitive directions on every divisor of the fixed degree m.
Assume lower-codimension algebraicity as in that section. Let P be
the entire finite-dimensional rational primitive Hodge subspace.
There is B(X,H,m) such that for every D∈B_m, one can choose
at most dim_Q P genuine effective p-cycles W_j supported on D,
each of H-degree <=B, with

    ker(P -> H^(2p)(D,Q))
      = {α∈P: integral_(W_j) α=0 for every j}.             (4)

Proof: Fix D. Let K_D be the restriction kernel and let F_D be
the span in P^* of the marked period functionals of all actual
p-dimensional integral subvarieties on D. Certainly F_D vanishes
on K_D. By the resolved-cut return (section 5), for every α
outside K_D there is such an actual period nonzero on α.
Consequently the annihilator of F_D is exactly K_D and, by
finite dimension, F_D=K_D^ann. Choose a basis of at most dim P
of these actual functionals. They are a detecting frame on D.

Now choose one finite algebraic stratification of B_m on
which the marked restriction kernel is constant (section 1),
refining to irreducible smooth connected strata. Fix a stratum
S with rank r>0 and kernel K. For any r-tuple of positive
integer degrees d_j, consider the products of connected
components of the corresponding Chow schemes, keeping just
those r-tuples of components whose period functionals form
a basis of K^ann. Homology classes are constant on each
component, so this is a finite union of projective component
products. Impose all support-containment incidences on D,
and take the proper image in B_m. The resulting closed
algebraic locus contains precisely the divisors supplied
with such a frame from those fixed components.

The countably many choices of degree tuples and finite
component products cover S by the first paragraph.
By irreducibility and Baire, one such closed locus contains
all of S (also its closure, although the rank on the boundary
may be higher). Choose that tuple for S and take the maximum
degree over the finitely many strata; rank-zero strata
require no cycles. This proves (4).

This is a genuine finite-profile result for the W05 source
family, not just bounded-denominator linear algebra. For fixed
m it gives a uniformly bounded actual source-frame certificate
for every *already detected* direction on every divisor.
It cannot replace the required nonempty positive-rank
localization for arbitrary primitive α.

## 8. Degree lower bounds for a minimal actual detector

Suppose m is the least positive degree with Z_m(α) nonempty
and m>=2. Let W be any integral p-dimensional subvariety in a
degree-m detector whose α-period is nonzero. Then for k<m
the restriction

    H^0(X,kH) -> H^0(W,kH|W)

is injective: a nonzero section in its kernel would give
a degree-k divisor containing W, hence detecting α.
If d=deg_H W, the elementary Hilbert-function bound

    h^0(W,kH|W) <= d binomial(k+p,p)       (k>=0)

holds for an integral or reduced pure p-dimensional
projective subvariety. To verify it use general hyperplane
sections, which are reduced and equidimensional until reaching
dimension zero, and the restriction exact sequence
0->O_W((k-1)H)->O_W(kH)->O_(W∩H)(kH)->0.
At k=0 the number of connected components is at most d,
and the zero-dimensional bound is d at all k.
Induct on k and dimension with Pascal's identity.

It follows that every such W in a minimal detector obeys

    deg_H W >= h^0(X,(m-1)H)/binomial(m-1+p,p).

As m→∞ this bound is asymptotic to
deg_H(X) p!/(2p)! times m^p. Conversely if an arbitrary
detector W has degree d, any k with
h^0(X,kH)>d binomial(k+p,p) gives an actual nonzero
section vanishing on W, hence a detector. This leads to a
bound O(d^(1/p)) on the first possible detector degree
for an already available actual source.

These comparisons combine Hilbert-component source control
and the W02 fixed-degree locus. They do not lead to a
degree bound independent of actual cycle complexity, and
cannot be read in reverse as existence of an arbitrary W.

## 9. Isolated singularity descent beyond ordinary nodes

The degree-descent proof works more generally for an actual
divisor whose singularities are isolated hypersurface
singularities, using the sum τ of their Tjurina numbers
in place of s. In a small analytic neighborhood of each
singularity, a semiuniversal deformation of its hypersurface
germ has base dimension τ (the quotient by the equation and
its partial derivatives). The global linear-system family
maps locally to these semiuniversal bases by the usual
versal-deformation property. The preimage of their origins
is the simultaneous analytically locally trivial singularity
germ, defined by at most the sum τ of holomorphic equations.
Its dimension is at least N_m-τ. The marked cohomology
restriction is constant along this germ, by local triviality
of the singular germs and the smooth complement isotopy
argument of section 3. The projective dimension theorem
therefore gives a lower-degree actual detector whenever
N_k>=τ. Ordinary nodes have τ=1 each, recovering section 3.

This extension uses the classical local hypersurface
semiuniversal deformation theorem in its analytic category.
It is not a claim that an arbitrary equisingular stratum
has expected dimension or that arbitrary isolated
singularities can be smoothed into a detecting nodal divisor.

## 10. Self-review

The closedness argument uses the actual proper-base-change stalk
map, not semicontinuity of general Betti numbers. The product rule
requires purity of the original class and the lower-weight
Mayer-Vietoris kernel; it does not apply with arbitrary finite
coefficients. Descent preserves rank on P but may produce reducible
or non-nodal divisors. The equinodal dimension estimate is a lower
bound from analytic equations and does not assume independent
node positions. The bounded-profile theorem uses the lower
codimension Hodge input precisely for extracting actual cycles
on the resolved singular component. It then uses countable
proper Chow incidence, not a presumed cycle component for
the whole universal parameter.

The degree-one rank-p bilinear example exhausts its actual
degree-one detector locus, including reducible factors, and does
not assert an integral nodal cut in the excluded surface case.
These conclusions discharge real W02/W01/W05 reductions once
detection occurs; there is no deduction of initial universal
existence from their combination. See the finite-cover continuation
gst-affine-cover-ramification-localization.md for the attempted
direct localization criterion.
