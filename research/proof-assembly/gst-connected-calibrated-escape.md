# W06/H07 — test of the actual mass-minimizer source lane

Checkpoint 959d65fb50b64be9a213de86cf461e8fdb6383fd.
This is a stress test of the ORIGINAL atlas W06, not a different GST target.
The existing equidistributed-fiber fixture had many disconnected
components and ambient period. Here even connected smooth irreducible
calibrated mass minimizers, in a fixed normalized class with a NONZERO
primitive marked period, can lose all concentrated source mass.

## The construction

Fix p>=2, X=(P^1)^(2p), with h_i the coordinate hyperplane classes,
h=sum h_i and α=prod_(j=1)^p(h_(2j-1)-h_(2j)).
As h_i^2=0, hα=0 and α is a nonzero rational primitive Hodge class.
Take positive integer c_i with c_(2j-1)=1, c_(2j)=2, and
L=⊗ pr_i^*O(c_i), ℓ=c_1(L). The nonzero period identity is

    integral_X α ℓ^p = p! prod_j(c_(2j)-c_(2j-1)) = p!.

Thus the normalized class β=PD(ℓ^p) carries a fixed nonzero
marked period, not just an ample-power direction invisible to α.

For each integer m>=1 and each family a=1,...,p, choose sets
S_(i,a,m) of mc_i distinct points on the i-th P^1, pairwise
disjoint for different a at fixed i. Choose them such that their
normalized counting measures converge to the smooth normalized
Fubini-Study area measure ω_i. This is possible by Riemann sums on
P^1 and arbitrarily small perturbations to avoid the finite overlaps.

Let D_(a,m)^0 be the divisor of a product section of L^m, namely
the sum over i and x∈S_(i,a,m) of the coordinate fibers {x_i=x}.
The common intersection Z_m^0 of the p divisors is a proper
complete intersection of pure codimension p:

* a point belongs to at most one family's zero set along any
  fixed coordinate, by disjointness of the S;
* to satisfy all p divisor equations, at least p different
  coordinates must be fixed, one contributing to each family;
* for every injective assignment f:{1,...,p}-> {1,...,2p}
  and tuple x_a∈S_(f(a),a,m), the resulting coordinate p-fold
  is a component of the common zero scheme;
* at its generic point there are precisely p distinct coordinate
  equations, each with multiplicity one, so its cycle multiplicity
  is one. No other top-dimensional components exist.

The product sections are genuine algebraic sections, and any
nearby general p-tuple of sections of L^m cuts a smooth irreducible
complete intersection Z_m. Smoothness and irreducibility follow
by repeated Bertini for the very ample restriction of L^m,
choosing the sections successively; the intermediate dimension
is always >=p+1 before the last cut. The resulting Z_m is a
compact connected complex p-fold of exact class

    [Z_m] = m^p β.

For each fixed m choose the perturbation small enough that the
normalized integration current [Z_m]/m^p differs from
[Z_m^0]/m^p by less than 1/m on the first m members of a fixed
countable dense family of smooth test 2p-forms. Such choices
exist because proper complete intersections of the fixed
expected dimension specialize as cycles: the nearby general
section tuple can approach the original tuple via an algebraic
curve, and the total intersections are flat complete
intersections locally over that curve. Flat specialization of
complex cycles gives weak convergence of integration currents.
This is the same ordinary proper-intersection specialization
used in W01, now with exact fixed normalized class.

The normalized masses are all equal and bounded because the
cycles are calibrated, including Z_m^0. The dense test condition
thus implies weak convergence whenever the unperturbed sequence
has a weak limit.

## Exact diffuse limit and indecomposability

For an injective assignment f, the corresponding part of the
normalized current [Z_m^0]/m^p is the sum of coordinate p-folds
averaged over the product of the chosen finite point sets.
Fubini and convergence of product counting measures give its
current limit as the smooth form

    prod_(a=1)^p c_(f(a)) pr_(f(a))^*ω_(f(a)).

Summing over injections (ordered choices of distinct coordinates)
gives precisely

    [Z_m]/m^p  ->  (sum_i c_i pr_i^*ω_i)^p

as positive closed currents of bidegree (p,p). Denote the smooth
form on the right by T. It is strictly positive and diffuse,
with no p-dimensional analytic integration component and
zero Lelong numbers at every point.

Fix the product Kähler form ω=sum_i pr_i^*ω_i and the complex
p-dimensional calibration φ=ω^p/p!. Every integration current
[Z_m] is an integral, closed, calibrated current, hence globally
mass minimizing among integral homologous currents. Indeed
M(S)>=S(φ)=[Z_m](φ)=M([Z_m]) for every such S. Its calibration
defect is exactly zero, not merely small. Furthermore [Z_m]
is indecomposable as an integral cycle with additive mass:
any such decomposition is supported on the same smooth
connected p-fold, with consistent oriented tangent planes
and integer multiplicity, and the constancy theorem forces
each summand to have constant integer multiplicity. Multiplicity
one leaves only the trivial decomposition.

The normalized periods are EXACTLY

    (1/m^p) integral_(Z_m) α = p! != 0

for every m. Nevertheless the norm/trace measures converge to
the smooth volume density T∧φ. In the notation of the earlier
gst-siu-concentration-return.md, this limit has

    lim_(r->0) Q_r(C; μ_T)=0      for every fixed C.

Indeed every ball has μ_T mass <=K r^(4p) uniformly on the compact
manifold, so a union of at most C r^(-2p) balls has mass
<=KC r^(2p)→0. The whole marked period survives in the diffuse
current, with no Siu integration component from which to extract
the detector.

This refutes the proposed universal implication that exact integral
minimization, zero normalized or absolute calibration defect,
indecomposability, and a nonzero fixed normalized primitive period
force concentration on some actual codimension-p integration
component of the normalized limit. It does NOT refute GST or Hodge;
indeed the individual cycles in this example already detect α.
It shows why the W06 constructive route cannot obtain its missing
concentration solely from these generic minimizer properties.
One must independently choose a sequence with genuine
concentration, or prove exact attainment of the calibrated mass
at a fixed integral multiple of the desired class.

All construction steps use actual polynomial sections on the
specified original-X family, and the owner calibration defect
and concentration metrics. No hypothetical nonalgebraic Hodge
class is needed to falsify the too-strong analytic inference.
