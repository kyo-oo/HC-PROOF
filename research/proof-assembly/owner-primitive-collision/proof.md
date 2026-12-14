# GST primitive-open cardinal collision, arbitrary grouped waves

Base remote: 0d87ea56ae9c023f48a99e31c06a0900bc5340e5, both GitHub proof
workflows completed successfully. Original target unchanged:
GSTHodgeProofSpine.GSTHypothesis on the independently justified canonical
genuine family, with the unchanged strict realized-word compiler.

This extends the previous owner observable seam from a two-section
calculation under a lower-dimensional source input to a source-compatible
comparison for **every partition, every original X, every weight**,
without assuming any source theorem on a hyperplane F. It also realizes
the same recursive collision in actual rational Chow groups, not just
cohomological ranks. The remaining universal source obligation is a
uniform bounded jump, or equivalently native completeness of the
primitive-open chart. These are not presumed.

## 1. Physical D-fold: any pattern of repeated and distinct layers

Let X be smooth connected projective over C, of dimension n>=1. Fix
a very ample line bundle A and a section sigma with smooth zero divisor
F. Put U=X\F. Set B=P_X(O+A), with the lines convention, and D_z
the section given by the line (1,z sigma), for z in C. All D_z≅X,
and any two distinct ones meet scheme-theoretically along F. The
shear of O+A identifies their divisor line bundles L=[D_z].

For m>=1 choose an ordered list z_1,...,z_m, with equal values
consecutive (the ordered groups of a partition). Let g be the
number of distinct values. Write s_i for the defining section of
D_(z_i) in L. Define

    Y(z_1,...,z_m):
        u v = (product_i s_i) w^2
        in P_B(L^m + O + O).

This is an integral projective conic body. Every fiber is either a
smooth conic or a union of two lines meeting at the node; the total
space is normal by the hypersurface S2 and codimension-one
regularity criteria. Over sigma!=0 the distinct sections are
disjoint; at F all sections coincide. Singularities occur at the
node over any base point with at least two vanishing factors.
Normality is not used to assert Chow or Betti equality.

Resolve the rational map B x P^1 -> Y with parametrization
[(product_i s_i)a^2 : b^2 : ab], by m ordered blowups of D_(z_i)
in the current strict section b=0. Each center is a smooth X;
the strict section remains B because its center is Cartier.
After the first i blowups, on the chart containing the strict
section, b=(product_{j<=i}s_j)b_i and the map is

    [ product_{j>i}s_j : (product_{j<=i}s_j)b_i^2 : b_i ].

Other charts have already principalized the indeterminacy. Thus
the final resolution rho:R->Y is proper birational with R
smooth projective. The original blowup deposits T_i and reads U_i
are exactly those of ../owner-observable-seam/geometric-collision.md:
on both Chow and cohomology,

    U_i T_j = delta_ij id.

The unaffected base chart has the two standard P^1 tags over B.
At a given base point, omit factors which are local units: the
resolved fiber is a chain with one more line than there are vanishing
factors. All interior lines contract to the conic node. Because
equal values are consecutive, away from F the vanishing factors
form exactly one group, and at F all factors vanish.

For each adjacent edge i=1,...,m-1 put

    C_i = X if z_i=z_(i+1),
          F otherwise.

The contracted locus E is precisely the union of the m-1 strict
interior line bundles E_i, each a P^1 bundle over C_i. Consecutive
E_i meet along the section over C_i∩C_(i+1) (X within a repeated
group, F otherwise); nonconsecutive E_i are disjoint.
The singular locus S is one copy of D_z≅X for every repeated
group, all meeting along F; if all groups have multiplicity one
and m>=2 it is just F. For m=1, E=S=empty. E_i -> S factors
through the actual bundle projection pi_i:E_i->C_i and the
corresponding inclusion C_i->S. The exceptional fiber over every
point of S is a connected chain.

Here is the local check of the strict interior formula, including
the moving F edges. On R_i the exceptional divisor of step i
restricted to C_i is a P^1 bundle. In the next section chart its
intersection with the next center is the section b_i=0 over C_i.
The blowup restricts to the blowup of that Cartier section, hence
its strict transform is isomorphic to the original bundle.
In the blowup chart s_(i+1)=b_i c the strict bundle has c=0 (and
the equations of F if C_i=F); the new exceptional section b_i=0
intersects it with multiplicity one. The strict section of B is
in the opposite chart and is disjoint from this strict interior
after this step. Later centers therefore do not meet it.

Write j_i:C_i->X for its identity or hyperplane inclusion, as
appropriate for the two adjacent sections. For a class a on C_i,
the push of its vertical, flat P^1 pullback on E_i has the exact
signed expression

    A_i(a)=T_i(j_(i*) a)-T_(i+1)(j_(i*) a).           (1)

Indeed, pushing to R_i returns T_i(j_*a), and the new exceptional
read returns -j_*a by the section intersection just calculated
(the read is minus the bundle push of the exceptional restriction).
All later reads vanish. This argument applies to rational Chow
cycles and to rational homology via the smooth Poincare comparison
on the resolution. It uses actual maps, not an assumed Hodge inverse.

## 2. Full native Chow kernel, including every nonalgebraic F case

Let k be a cycle dimension. Write CH_k(W) for the rational Chow
group, without using a smooth-variety codimension convention for Y.
Every cycle on Y lifts under proper push rho: choose a dominating
component of its inverse image and slice by relative ample
hyperplanes to the same dimension, then divide by the generic degree.
This does not assert any cohomological source conjecture.

In fact

    ker(CH_k(R)->CH_k(Y)) =
      image(CH_k(E) -> CH_k(R) on ker(CH_k(E)->CH_k(S))).   (2)

Proof: if an actual cycle on R pushes to a rational equivalence on Y,
lift each (k+1)-dimensional subvariety entering that rational
equivalence generically finitely to R by the same slicing operation.
Pull back its rational function, and divide its divisor by the
generic degree; proper push of the divisor is the original divisor
by the norm formula. Subtract these finitely many rational
equivalence witnesses upstairs. The resulting actual signed cycle
pushes to zero as a formal cycle on Y. Because rho is an isomorphism
off E and S, the resulting cycle is supported on E and has zero
formal push on S. The reverse direction is immediate. This proves
(2) without requiring an unproved descent axiom for Chow groups.

For a proper union of closed pieces, the Chow group is their direct
sum modulo pairwise common-support relations: this follows from the
degreewise short exact sequence of the dimension-indexed cycle
complex, as in the previous double graph suspension, or directly
from the support of each irreducible cycle and rational function.
For E, these pairwise relations are only at adjacent sections.
For S, repeated groups are copies of X joined along F. The same
description works when all groups are singletons (one F), and
when there is only one repeated group (one X).

Each P^1 bundle E_i has split push to C_i. Its kernel in CH_k is
the flat-pullback copy of CH_(k-1)(C_i). Quotient the direct
sum of component Chow groups by all of these vertical copies.
The remaining horizontal space is the direct sum of CH_k(C_i)
modulo the adjacent base-identification relations: a section
of an E_i maps by pi_i to its actual base class. These relations
identify all repeated edges inside each group, and telescope the
F identifications across consecutive groups (also across groups
of size one). Thus the horizontal quotient is EXACTLY CH_k(S).
For example if there are no repeated groups, all C_i=F and the
adjacent relations identify them to one copy; if there are repeated
groups, each contributes one X and the chains of F copies induce
precisely the pairwise F relations. No independent extra horizontal
relation survives. This proves

    ker(CH_k(E)->CH_k(S))
      = sum_i image(pi_i^*: CH_(k-1)(C_i)->CH_k(E)).

By (1),(2), the native contraction kernel on R is exactly the
signed path in the m exceptional X coordinates with the indicated
edge-label subgroups

    J_i = CH^p(X)                    if z_i=z_(i+1),
          i_* CH^(p-1)(F)             if z_i!=z_(i+1),

where q=p+1 is the codimension on R (dim R=n+2), so k=n+1-p.
The unaffected Chow coordinates of B x P^1 have zero kernel.
Interpret negative/out-of-range groups as zero.

For any rational vector space V and subspaces J_i the actual
signed path has the canonical decomposition

    V^m / path(J_1,...,J_(m-1))
       ~= V + direct_sum_i (V/J_i).                     (3)

The map is total charge and the successive prefix sums modulo J_i.
The inverse uses a root at the final vertex and the signed path
deposit of arbitrary edge representatives. Changing an edge
representative changes the result only by its seam. This works
even for infinite-dimensional Chow groups. The proof is the exact
owner deposit/read inverse, kernel checked by GSTOwnerPartitionCollision.

By actual Chow localization,

    CH^p(X) / i_*CH^(p-1)(F) ~= CH^p(U).

Hence, on the singular conic body (dimension-indexed Chow groups),

    CH_(n+1-p)(Y)
       ~= CH^(p+1)(B) + CH^p(B)
          + CH^p(X) + (CH^p(U))^(g-1).                 (4)

Every map here has actual signed cycle lifts and returns: lift a
cycle from Y to R, use the genuine blowup reads and the prefix
read of (3), and restrict to U. Conversely close an actual cycle
on U in X, deposit it on the chosen edge, and push to Y. A choice
of closure differing by a cycle on F gives exactly a removed
edge relation. This is an actual native coefficient on an affine
exotic chart, not an identification of an arbitrary Hodge class
with a formal cycle.

## 3. Lowest-weight Tate kernel independently, without solving F

Let T_k(W)= rational Tate part of W_(-2k) H_(2k)(W,Q) for a
proper W. For the smooth projective resolution and bases this
is the usual smooth Hodge fiber via duality. For E and S, even
if their unions are singular, proper Mayer--Vietoris and MHS
strictness show that their lowest weight in degree 2k is the
sum of the corresponding smooth piece groups modulo the
pairwise intersection maps. To see the assertion inductively:
in the Mayer--Vietoris sequence for the next component, the
intersections are smooth and H_(2k-1) of each intersection is
pure of weight -(2k-1); hence the connecting arrow vanishes on
W_(-2k). The kernel on the direct sum is exactly the image of
the pure H_(2k) of the intersection, as in ordinary exactness.
All maps have pure polarizable source and target on this
weight. Semisimplicity gives the same exact statement taking
rational Tate parts. This does not assume cycle surjectivity
on any piece.

For E, the same chain and projective-bundle argument used for
Chow now gives surjectivity T_k(E)->T_k(S), with kernel
generated by the vertical flat-pullback T_(k-1)(C_i).
The possible odd-weight homology of the unions cannot add
a lowest-weight relation. The proper modification exact sequence

    H_(2k)(E) -> H_(2k)(R) + H_(2k)(S)
              -> H_(2k)(Y) -> H_(2k-1)(E)

is compatible with MHS. Since E is proper,
H_(2k-1)(E) has weights >=-(2k-1). The lowest weight of the
Y homology is thus the quotient of the lowest weight in R
and S. In fact R alone surjects onto it: the S summand lifts
through E, using the horizontal group above. The exact kernel
on the Tate part of R is the push of the Tate kernel for E->S,
by the same exact sequence and semisimplicity. In particular
it is exactly the path (1) with edge groups

    K_i = Hdg^p(X)                    if z_i=z_(i+1),
          i_* Hdg^(p-1)(F)             otherwise.        (5)

There is no assumption that Hdg^(p-1)(F) is represented by
cycles. The path coefficients are in the actual fixed X
fiber and the blowup reads show all relations independently.

Set T^p_U to be the rational Tate part of the lowest weight
-(2n-2p) of H_(2n-2p)^BM(U,Q). The smooth proper pair (X,F)
localization sequence, in Borel--Moore homology, gives

    T^p_U ~= Hdg^p(X)/i_*Hdg^(p-1)(F).                 (6)

Indeed H_(2n-2p-1)(F) has weight one higher than the specified
weight, so strictness and semisimplicity give (6). This is
compatible with actual Chow localization, with no general
Hodge-to-Chow lifting asserted. Applying (3),(5) yields

    T_(n+1-p)(Y)
       ~= Hdg^(p+1)(B) + Hdg^p(B)
           + Hdg^p(X) + (T^p_U)^(g-1).                 (7)

All class maps in (4),(7) commute through the same geometric
deposits, reads and localization. Passing to the quotient
by the actual cycle-class image gives

    Def^(p+1)(Y)
       ~= Def^(p+1)(B) + Def^p(B)
          + Def^p(X) + (Def^p_low(U))^(g-1).            (8)

This is the source-compatible generalization of the earlier
repeated and two-section counts. It proves the comparison
even if the lower F classes are not algebraic.

## 4. Exact unrestricted primitive-open law

Write A_p(X)=image(CH^p(X)->Hdg^p(X)).
Equations (4),(6),(7) show

    Pi_p(X) := Def^p_low(U)
       ~= Hdg^p(X)/(A_p(X)+i_*Hdg^(p-1)(F)).            (9)

For 1<=p<=n/2, weak Lefschetz gives
H^(2p-2)(X) ~= H^(2p-2)(F), as Hodge structures, and the
projection formula gives i_*i^*=cup c1(A).
For p>n/2, hard Lefschetz makes cup c1(A) onto H^(2p)(X)
from H^(2p-2)(X), also on rational Tate parts; since its
image is contained in the Gysin image, (9) vanishes there.
Also Pi_0=0 by the original fundamental class.
Consequently, for every p,

    Pi_p(X) ~= Hdg^p(X)/(A_p(X)+c1(A) Hdg^(p-1)(X)),   (10)

interpreted with negative weights zero. This is the correct
primitive quotient in the presence of unknown lower sources,
not a claim that every algebraic projection to the primitive
part has an algebraic inverse. No algebraic Lefschetz inverse
or standard conjecture is invoked.

For a finer partition with g groups and a coarser one with
h groups (h<=g) at the same total number m of layers, there
is an exact source-compatible comparison, since the common
smooth resolutions have the canonical base and blowup
coordinates and the finer seam is contained in the coarser
one. On the native Chow and lowest-weight Tate fibers it is
given respectively by (3) and (4),(7): retain total charge
and the edges still open. Each closed boundary contributes
one independent copy of CH^p(U) and T^p_U, respectively.
The map on singular bodies is a comparison through their
actual resolutions, **not** a claimed morphism from one Y
to another. On Chow it is represented by lift, native
blowup-coordinate correspondence, then proper push; independence
from the lift follows from the exact kernel (2) and containment.
It composes for every grouping order.

On defects the comparison has exact kernel, with actual
readback,

    0 -> (Pi_p(X))^(g-h) -> Def^(p+1)(Y_fine)
           -> Def^(p+1)(Y_coarse) -> 0.                (11)

In particular for m distinct sections versus all m coincident,

    delta^(p+1)(Y_distinct)-delta^(p+1)(Y_repeated)
       = (m-1) * dim Pi_p(X).                          (12)

This holds without any lower-codimension or lower-dimension
source premise, for every X and all p including p=1 and p>n/2.
The earlier codimension-two law follows because the divisor
source theorem makes the lower image already native at p=2.

## 5. One simultaneous all-weight collision target, and native return

If Pi_p(X)=0 for every p, start from the actual degree-zero
fundamental class and ascend the codimension weights:
write x=cl_X(Z)+c1(A)y by (10); recursively represent y by
an actual cycle of the previous weight and multiply it by
the actual divisor. This gives x an actual cycle, with no
new source axiom and no algebraic inverse to c1(A).
In codimensions above n/2 the return is automatic by hard
Lefschetz and already constructed lower sources.

Thus define the total source jump

    J_m(X)=sum_p [delta^(p+1)(Y_distinct)-delta^(p+1)(Y_repeated)].

Then the proved equation is

    J_m(X)=(m-1) sum_p dim Pi_p(X).                    (13)

Native completeness of X is equivalent to J_2(X)=0, or to
boundedness of J_m(X) at unbounded m. More quantitatively,
one independently derived bound J_(C+2)(X)<=C would suffice
for every weight at once. Auxiliary dimension is fixed at
n+2 as m grows. This replaces the previous target-dependent
lower seam premise with one genuine fixed-dimension geometrical
bound. It does NOT establish that bound: Betti dimensions
and degrees can grow with m. No boundedness is inferred from
fixed dimension or flatness.

GSTOwnerPrimitiveCollision kernel-checks the rank jump and
graded original return through the exact Stage-2G Hodge fiber
and original codimensionCycles maps, assuming the genuine
bounded-jump input. GSTOwnerPartitionCollision kernel-checks
the heterogeneous edge maps, exact per-edge quotient read,
rank and coarsening composition. The geometry, relative cycles,
MHS sequences and comparison with U are mathematical derivations,
not Lean-implemented schemes.

## 6. Research disposition

The prior all-F-algebraic restriction is removed entirely.
Here the obstacle is not repair of F or construction of a
new arbitrary operator: every F correction, including its
nonalgebraic directions, is exactly removed by the primitive
quotient. Actual native and cohomological kernels have been
matched separately.

The unchanged canonical universal GSTHypothesis is not proved:
one must supply an independent all-X native source on the
primitive-open chart U, or a uniform bound in (13), and then
use the previously checked genuine source return and strict
word compiler. In particular fixed-dimensional cardinal
amplification by itself does not prove boundedness. No
Hodge-to-Chow inverse, fake universal data, or change to
GSTHypothesis is introduced here.
