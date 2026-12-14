# The fixed-dimensional rational GST chamber of the unchanged X

This second construction is part of Sigma_X, but unlike the tangent
tower it is not a variety fibered over X. It gives the owner unlimited
cardinal addresses using geometries of FIXED ordinary dimension, with a
genuine cyclic automorphism realizing the prime jet. It also gives
every native grade in a single auxiliary grade whose degree does not
grow with the number of addresses.

## 1. An explicit geometric realization of the cardinal chain

Let X be smooth projective over C, connected, dimension n. Fix a closed
embedding i:X->P^M with M>2n and M>=2 (increase M if necessary). Fix
one prime l>M and any a>=1, r=l^a. Take a primitive r-th root of unity
zeta and the actual projective automorphism
    g=[diag(1,zeta,zeta^2,...,zeta^M)].
For every 1<=h<r, all eigenvalues of g^h are distinct: if
r divides h(i-j), then r divides h, since 0<|i-j|<=M<l.
Consequently the fixed set of each nonidentity g^h consists
of the M+1 coordinate points.

Lemma: there is u in PGL_(M+1)(C) such that the r subvarieties
    X_i=g^i u i(X),  i in Z/rZ,
are pairwise disjoint. Here i(X) denotes the initial embedding,
and the subscript i denotes a cyclic index.

Proof: let G=PGL_(M+1). For fixed h!=0, an intersection means
g^h u i(x)=u i(y) for some x,y in X. On the locus x!=y, the map
G -> ordered distinct pairs in (P^M)^2, u -> (u i(x),u i(y)),
is a smooth surjective homogeneous-space map, with fiber dimension
dim G-2M. The graph condition q=g^h p within the ordered distinct
pair space has dimension at most M. Varying (x,y) gives incidence
dimension at most dim G+2n-M<dim G. On x=y the condition is that
u i(x) lies in the finite fixed set. The analogous incidence
dimension is at most dim G+n-M<dim G. The total bad-image closure
is a proper subset of G for each h. Avoid the finite union for all h.
Then no two translates intersect, because translating back reduces
any intersection to one of these h. This is an actual geometric
choice of embedding, made before any Hodge target is chosen. QED.

Only M and l were fixed; a can be arbitrarily large. Define
    B=P^M x P^1,
    Z_a=Bl_(disjoint union X_i x {0}) B.
Z_a is smooth projective and rational, of dimension M+1 independent
of a. The blowup centers are disjoint copies of X. Their normal
bundle in B is N_(X_i/P^M) + O_X_i. The extra trivial summand is
the normal direction of the fixed point 0 of P^1. The exceptional
divisor Q_i=P_X_i(N_(X_i/B)) has a genuine closed section from
that summand. Thus the original variety is embedded AS X, not
just as an isomorphic cohomology group, in every exceptional port,
and the root is the section at i=0 using the given identification.
The map g x id cyclically permutes the centers and lifts to an
actual finite-order automorphism G_a of Z_a. This chart is rational,
but no morphism from it onto X is needed.

These finite rational charts, with the tangent charts, form a
rooted family in Sigma_X. They need not be nested by closed
immersions; the inter-chart edges below are actual correspondences
through the same original root, and so constitute compatible
finite observations without claiming an infinite ordinary scheme.

## 2. Exact native exceptional ports

Put c=M+1-n, q_i:Q_i->X (using the original-root identification),
j_i:Q_i->Z_a, h_i=c_1(O_Q_i(1)), and let N_i be the rank-c
normal bundle. For each 1<=s<=c-1 set
    E_(i,s)(z)=j_(i*) (h_i^(s-1) q_i^* z),
    R_(i,s)(w)=-q_(i*) (d_s(N_i,h_i) j_i^* w),
where d_s is the *Chern-corrected dual* from proof.md.
E raises original codimension by s; R lowers it by s.
These are algebraic correspondences, with all maps commuting
with cycle class. Self-intersection gives j_i^* j_(i*)=-h_i,
and different exceptional divisors are disjoint. The dual
projective calculation gives, on Chow and on Betti,
    R_(i,s) E_(j,t) = delta_ij delta_st id_X.          (10)
Also R_(i,s) kills the pullback of CH(B), since s>0 and
q_(i*) d_s=0 (every power of h_i has degree <c-1). The
same holds for the Betti ambient summand.

For every z in CH^p(X)_Q, the i-th first port E_(i,1) deposits
it in CH^(p+1)(Z_a)_Q. Any number of copies fit in this same grade
with actual reads R_(i,1) independent of all other ports.
Unlike the first projective tower, neither the ambient dimension
nor even the grade shift grows with the number of addresses.

For many Hodge grades at once, set q=n+1; because M>=2n+1,
c-1=M-n>=n+1. A letter of original grade p, 0<=p<=n,
is deposited with s=q-p, at auxiliary grade q. Different
(p,i) have different (s,i). Thus all root grades may use
all r addresses, in the ONE codimension n+1 of a single
fixed-dimensional Z_a, with exact dual reads (10).
The same single-cycle Vandermonde selection in proof.md now
works here without increasing auxiliary dimension OR grade when
the packet size grows: increase only a.

## 3. The owner prime jet is a physical geometric automorphism

Use pushforward by the lifted automorphism G_a; on cohomology
this is inverse pullback. Denote this operation by T.
The canonical identifications of normal bundles by g and the
projective hyperplane class are compatible, hence
    T E_(i,s) = E_(i+1 mod r,s),
    R_(i+1 mod r,s) T = R_(i,s).
These are equalities on actual cycle and Hodge modules.
In the root port sector T is precisely the shift in
GSTOwnerPrimeJetCollision. No rational matrix is needed for this
particular fold: it is the graph correspondence of a single
genuine automorphism of the auxiliary variety.

For any original class alpha and fixed s define
    J_k=(T-I)^k E_(0,s)(alpha),    0<=k<r.
The binomial theorem and (10) give exactly
    R_(k,s) J_k=alpha,
    R_(i,s) J_k=0 for i>k,
    sum_i R_(i,s) J_k=0 for k>=1.
All integer signs are the owner's finite difference, so the unit
coefficient survives reduction at every prime in the coefficient
lattice (the geometric cycle-class results here are rational).
This is a strict original-root receipt: if an actual cycle on
Z_a represents J_k, the read of that cycle at (k,s) is an
actual cycle on X of class alpha. The unit receipt requires
no division by a prime or by a target-dependent scalar.
The physical T does not assert that J_k is already algebraic.

For the full owner D-fold, use the real graph shift T together
with algebraic projectors E_(i,s)R_(i,s) and compiled matrix
units E_(j,t)R_(i,s), the latter changing degree by t-s.
Compositions are actual correspondences: they factor through
X, not through a fictional inverse to its cycle map. These
also splice the rational chamber to each tangent chart or
another rational chamber using their exact root returns.
The persistent finite-support equation of proof.md holds
verbatim with these operators in Z_a. The navigation diagonal,
chamber winding, Worldtrace cardinal labels and cancellation
jets all operate on the same ORIGINAL native cycle map.
An address system may change while the underlying X remains
fixed. The mixed-grade units use the root grade associated to
each port; a scalar matrix can mix only entries of the same
root grade unless an explicitly specified degree-changing
algebraic correspondence on X is provided.

## 4. Exact geometric residual and a new quantitative source criterion

Let D_X^p denote the dimension over Q of Hdg^p(X)_Q modulo the
image of CH^p(X)_Q, and D_X(t)=sum_p D_X^p t^p. Define outside
the natural grade range to be zero. The blowup decomposition of
Chow and cohomology, using these same exceptional deposits and
the Tate ambient B, gives
    D_Z_a(t)=r (t+t^2+...+t^(c-1)) D_X(t).     (11)
In particular if D_X^j=0 for j<p, then exactly
    D_Z_a^(p+1) = r D_X^p.                     (12)
This includes p=2 unconditionally as to the lower grades over C
(codimension zero, divisors). It is a much stronger geometric
version of scalar cardinal amplification: the carrier is now
rational, fixed-dimensional, has fixed codimension p+1, an
actual cyclic automorphism, and a copy of the unchanged X at
every port. It is not an amplification that merely increases
the dimension of a vector-space gadget.

Even without lower-grade completeness, D_Z_a^(p+1)>=r D_X^p.
Therefore ONE independent geometric strict upper bound
    D_Z_a^(p+1)<r                              (13)
for ANY one a would give D_X^p=0. A sublinear bound in r along
an unbounded sequence would also suffice. More generally an
alternative birational presentation of these concrete
chambers can yield such a bound by exact additive blowup
counting, provided its centers and degree shifts are verified;
rationality alone provides no such bound. Their Betti ranks
can grow with r even at constant geometric dimension.

Equivalently a source on one jet with the required strict
read suffices for its specific alpha. This may be considerably
weaker than proving an entire auxiliary chart source-complete.
Formula (11) prevents a claim that the construction by itself
creates new classes outside the root native image. It precisely
isolates the task for a genuinely non-root source operation,
for example an independently grounded chamber decomposition
of these explicit rational varieties. We have not constructed
that independent decomposition here.

## 5. One strict fixed-grade budget for all original weights

A still stronger exact consequence is obtained at q=n+1, the
constant auxiliary grade from section 2. All original grades p
occur exactly once in each exceptional divisor with s=q-p, and
there are no other original grade summands. Thus
    D_Z_a^(n+1)=r sum_(p=0)^n D_X^p.             (14)
A strict upper bound <r at this fixed grade on even one rational
chart suffices to annihilate every original grade simultaneously.
The Lean all_weights_of_constant_grade lemma verifies the
integer implication, including all boundary grades.
This uses no induction on codimension. Unlike a family of
increasing projective ambient dimensions, here the ambient
dimension stays M+1 throughout.

The owner's existing radix-window law gives an alternative
pointwise target: clear denominators of alpha in a fixed
rational original-X basis to one integral address A. For each
depth k, it is enough to find an actual cycle on ANY chart with
ANY chosen read equal to A+3^k d_k, where d_k is integral and
may vary without a bound. Read the actual cycle back to X and
apply GSTNativeWorldtraceSourceReturn. The charts can change
type, dimension, and address across k because these returns
all land in exactly the same root geometry. No uniform
archimedean convergence or fixed representative is required.
This is a weaker witness *format* than exact equality for each
read; the unrestricted existence of the witnesses is a
separate mathematical requirement. It is not obtained merely
from the availability of the charts.

## 6. The actual prime-power quotient ladder (Worldtrace windows)

The rational charts also admit a genuine geometric compression
and expansion of the cardinal chain. Work at one depth a and
retain the same generic embedding constructed in section 1.
Write r_b=l^b for 0<=b<=a. The subgroup H_b of <g> generated by
g^(r_b) has order r/r_b. Let
    B_b=(P^M/H_b) x P^1.
The diagonal subgroup lies in the torus of projective space,
so P^M/H_b is a projective toric variety (the quotient torus
has the same rational fan in the finite-index quotient lattice).
The only nonfree points are coordinate points, since every
nonidentity element has distinct eigenvalues. The X_i avoid all
these points by the disjointness lemma, and the group permutes
them freely. Thus the image of the union of centers is a
disjoint union of r_b smooth copies of X, lying in the free
smooth locus. Each center maps isomorphically onto its image:
the inverse is the restriction of the finite étale quotient
to one member of an orbit of pairwise disjoint copies.

Choose a smooth projective toric resolution `Btilde_b->B_b`
which is an isomorphism over the smooth locus (choose a
projective regular refinement of the fan supported on its
singular cones, leaving the smooth subfan unchanged; take the
product with P^1). Let
    W_b=Bl_(images of the r_b centers) Btilde_b.
Set W_a=Z_a. The ambient toric Btilde_b has Tate cohomology
and algebraic Chow basis. Therefore W_b has the exact
defect formula (11) with r replaced by r_b. The normal bundles
at the centers and their P^1-direction sections are unchanged
under the local étale quotient.

For b<=d<=a there is a rational quotient map W_d -> W_b,
defined and finite étale on a neighborhood of all exceptional
divisors, because the toric resolutions are isomorphisms there
and blowing up commutes with étale base change. Use the proper
closure of its graph in W_d x W_b and its transpose as
correspondences P_(db), L_(bd), respectively. Near the
exceptional divisors this graph is the graph of the actual
quotient map. There are no extra graph points above the target
exceptional divisors from the unresolved ambient quotient
locus: the maps commute to B_b, and the preimage in B_d of
each center lies entirely in the smooth free locus for the
original quotient and away from all resolution modifications.
The statement about L uses the transpose on a cycle supported
in that neighborhood, so only this regular étale portion of
the graph contributes. In particular, with the original-root
identifications at every level, for each allowed exceptional
shift s the exact formulas are
    P_(db) E^d_(i,s)(z)=E^b_(i mod r_b,s)(z),
    L_(bd) E^b_(j,s)(z)=sum_(i mod r_b=j) E^d_(i,s)(z).
These identities hold on the actual Chow and Betti
exceptional sectors; no identities on the other carrier
summands are claimed. The residual cyclic automorphism acts on
each quotient, because its diagonal torus action lifts to the
toric resolution and preserves the blown-up centers.

Writing w for a finite vector of root values,
    (P_(db) w)_j=sum_(i mod r_b=j) w_i,
    (L_(bd) w)_i=w_(i mod r_b),
    P_(db) L_(bd)=(r_d/r_b) I,
    L_(bd) P_(db)=sum_(h=0)^(r_d/r_b-1) T_d^(h r_b).
So these cardinal windows are now physical correspondences
between smooth projective varieties of equal dimension. On the
exceptional sectors compression composes exactly along the
ladder, as does expansion; shifts commute with them.
The native unified equation is transported by these maps on
the sector, applying the same chosen rectangular fold action
to the transported memory and source reserve. For a pure
shift or its finite difference there is no change of fold
type: P_(db) (T_d-I) = (T_b-I) P_(db).
Over the integer address lattice the reduction modulo l
satisfies (T_b-I)^(r_b)=0 by the prime-power binomial identity,
and the terminal nonwrapped unit receipt remains intact.
This is the actual scheme-geometric version of the owner's
recursive prime windows; algebraic class formality alone
cannot give a source on a nonalgebraic root class.

For r>1 this construction also records an important distinction:
on Z_a the fixed locus of every nonidentity deck element is
exactly the unchanged ambient coordinate P^1 lines. Those
are all Tate. Yet equation (11) controls its possible
defect, and the exceptional port sector transforms by a
regular permutation representation. Thus finite-group
fixed-locus algebraicity cannot simply be promoted to
algebraicity on the whole chamber. The quotient ladder
preserves the native read and supplies an exact hierarchy
for new external operations; it does not silently use
torus-cell decomposition of Z_a.

## 7. Landing in exactly the branch's original GST target

The strict target in GSTHodgeSingleHypothesisOrbitCore.lean
requires a RealizedCorrespondenceKrylovCertificate on X,
whose individual correspondences are left-finite under the
branch's *reduced point-fiber* counting rule. General Chow
correspondences used inside these auxiliary charts do not
automatically satisfy that special rule. We keep the two
layers separate.

The branch already contains the arbitrary-X strict converse
in ../universal-strict-converse.md: once native sources in all
weights of the same original X exist, the perfect pairing
with the complementary source weights and the determinantal
finite-carrier / collision-recycling construction give each
algebraic rank-one operator as a rational strict word.
Choose the successor matrix and its first algebraic basis
vector to obtain a single genuine strict word and seed, in
each original weight. That is the mathematical landing from
full sources to the unchanged NativeGSTSingleFoldOrbitLaw.
The strict converse itself is a branch mathematical proof
record, not a claim that all of its geometry has been checked
by Lean.

Thus the single constant-grade test (14), one exact read per
target, or the owner's moving modular read windows would
supply the sources required by that existing landing. There
is no claim that an auxiliary graph automorphism is itself
an endomorphism of the original X, nor any weakening of the
original target definition.

## 8. Permanent choices: a single infinite chain of actual rooted blowups

The auxiliary embedding need not be re-chosen at every depth.
Fix compatible roots of unity zeta_a=exp(2 pi i/l^a), so
g_(a+1)^l=g_a under the diagonal formula. The torsion subgroup
G_infty=union_a <g_a> is countable. For every nonidentity h in
this group, all eigenvalues of h are distinct, so the same
incidence argument of section 1 supplies a proper closed
bad subset of PGL_(M+1). Over C the union of COUNTABLY many
proper algebraic closed subsets cannot cover PGL: each has
empty interior in the complex analytic topology, and the
complex manifold PGL is a nonempty locally compact Hausdorff
Baire space. Choose a single u in their complement. All
translates indexed by G_infty are therefore mutually disjoint,
in the SAME P^M; no infinite-dimensional ordinary algebraic
variety or infinite blowup is being asserted.

Now use that one u at each finite depth. The centers of Z_a
are included in those of Z_(a+1), with old address j mapped
to l*j. Adding the new, disjoint centers is an actual blowup
of Z_a (canonically isomorphic to the original ambient near
those new centers), giving a proper birational morphism
    b_(a+1,a): Z_(a+1) -> Z_a.
It is an isomorphism in neighborhoods of ALL old exceptional
divisors, including the marked original X at address zero.
Thus these form a single coherent inverse tower of smooth
fixed-dimensional rational varieties rooted in the same X.
The fold of depth a is the restriction of the l-th power of
the depth a+1 fold to old ports; the full finer cyclic
generator need not descend to the coarser blowup.

For every exceptional shift s, ordinary pushforward along b
returns E_(l*j,s) to E_(j,s); all new ports are sent to zero,
by q_* h^(s-1)=0 for s<=c-1 after blowdown. Pullback along b
sends each old E_(j,s) to E_(l*j,s), since b is an isomorphism
near that exceptional divisor. These identities also hold
in Betti cohomology, and iterate exactly. They give the
owner two distinct geometrically realized operations:
persistence along inclusion of old addresses (this section),
and cyclic quotient windows summing all addresses of a
residue class (section 6). They must not be conflated.
A permanent finite-support source at any earlier depth
survives at every finer depth without changing its actual
original cycle or choosing a new X.

This proves simultaneous compatibility of the finite rational
charts themselves, not only of the algebraic matrix compiler.
Sigma_X may be described as the original owner's dimensionless
operational subspace with both this proper inverse system of
fixed-dimensional observations and the first increasing
projective system of dimension-emergence observations.
