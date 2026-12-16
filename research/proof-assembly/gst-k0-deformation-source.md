# W04/W05 — Exact high-twist normal obstruction and stable K0 source return

Base: 9f73421ff667736e6907053bcc4c36f5f2890efc.
Original target: GSTHodgeProofSpine.GSTHypothesis with canonical Hodge data.
This gives a positive source-family transfer theorem, an explicit varied
family with nonzero primitive periods in every middle dimension, and a
precise limitation of the pure topological K0-to-polystable route.
No universal initial-source existence is inferred from these results.

## 1. The high-twist normal cohomology isomorphism

Let X be smooth connected projective over C of dimension n=2p, p>=2,
H very ample, E an actual algebraic rank-p vector bundle. Put E_m=E(mH).
For all sufficiently large m, choose a general regular section s of E_m
whose zero scheme Z is smooth of codimension p (nonempty if c_p(E_m)
has nonzero degree against H^p). Its normal bundle is N=E_m|Z.

The Koszul resolution of E_m⊗I_Z has terms

    C_j = E_m⊗wedge^j E_m^*,   j=1,...,p,

ending in C_1=End E. The map C_1 -> E_m⊗I_Z is contraction
with s. Let K be its kernel. The remaining terms C_p,...,C_2
resolve K, with C_j in degree -(j-2). Each is a fixed bundle
E⊗wedge^j E^* with twist -(j-1)mH. Serre duality and Serre
vanishing give H^q(X,C_j)=0 for q<n and j>=2, simultaneously
at sufficiently large m. Consequently

    H^i(X,K)=0 for i<n-p+2.

Indeed any possibly nonzero entry in the resolution's
hypercohomology has total degree n-(j-2)>=n-p+2. The short exact
sequence 0->K->End E->E_m⊗I_Z->0 therefore identifies

    H^i(End E) ~= H^i(E_m⊗I_Z),   0<=i<=n-p.

Now apply 0->E_m⊗I_Z->E_m->N->0, noting that H^i(E_m)=0
for all i>0 at high m. It follows, canonically via these exact
sequences, that

    H^j(Z,N) ~= H^(j+1)(X,End E),   1<=j<=p-1,           (1)

and

    0 -> H^0(End E) -> H^0(E_m) -> H^0(N)
      -> H^1(End E) -> 0.

In particular H^1(N) ~= H^2(End E) for EVERY p>=2.
The isomorphism holds for any regular section in the indicated
high-twist range. It is not a claim that a nonzero obstruction
space always contains a nonzero actual obstruction.

The primitive period of this smooth zero scheme is exactly
the original bundle period. By the Chern-root identity,

    c_p(E_m) = Σ_(i=0)^p (m h)^(p-i) c_i(E),

where h=c_1(H). Therefore for primitive middle alpha with h alpha=0,

    integral_Z alpha = integral_X alpha c_p(E_m)
                     = integral_X alpha c_p(E).          (2)

Thus increasing twist preserves the desired period, but (1) shows
that it does not automatically eliminate the deformation-obstruction
space. This is the specific failed inference in a naive high-degree
Hilbert-component birth argument.

## 2. A single UNOBSTRUCTED source at any marked fiber suffices

Let f:Xfamily->S be smooth projective with smooth irreducible base,
relatively ample H, connected fibers of dimension 2p. Suppose alpha
is a global flat rational middle primitive Hodge class along S
(in particular it may be defined on an actual chosen marked Hodge locus).
Assume that at one fiber s0 there is an algebraic rank-p bundle E
such that

    integral_(X_s0) alpha_s0 c_p(E) != 0,
    H^2(X_s0,End E)=0.                                    (3)

Choose high m and a general regular section as in Section 1. Its
zero locus Z has the nonzero period (2) and H^1(N)=0. For an
embedded local complete intersection in a smooth family, the
obstruction to lifting a Hilbert point across a small extension
over the base lies in H^1(N) tensored with the extension ideal.
This follows by patching local lifts of a regular sequence, with
differences in the normal sheaf. Thus the relative Hilbert scheme
is smooth over S at [Z]. It contains a component dominant over S,
since the image of a smooth neighborhood contains an open
neighborhood of s0. The relative Hilbert scheme with the fixed
Hilbert polynomial of Z is projective over S; the dominating
component therefore surjects onto S.

The top-dimensional fundamental subscheme class in its universal
flat family is locally constant in the pulled-back cohomology
local system, and its pairing with the globally marked alpha is
locally constant, hence constant on the connected component.
It remains nonzero at every fiber of that component. Therefore
every fiber X_s carries an actual rational algebraic detector
for alpha_s, with the fixed Hilbert polynomial.

The earlier relative Gram / field-generic cycle theorem required
a generic-point detector (or a source-bearing dominant component).
Condition (3) is a concrete sufficient replacement: ONE arbitrary
marked fiber with an unobstructed bundle detector gives a dominant
relative component by the normal obstruction calculation.

This argument assumes an initial detector. If alpha_s0 is a
genuinely unknown algebraic residual, no E as in (3) is constructed
by these identities. Conversely if alpha has a flat transport
which stops being Hodge on nearby fibers, a detector whose marked
cycle class does so cannot be represented by an unobstructed
embedded source (its actual cycle class would extend on an open
set). This distinction matters on proper Hodge loci.

## 3. Positive varying family, in every p>=2

Take S_i a smooth del Pezzo surface obtained by blowing up P^2 at
six distinct points in general position. In a family vary the
ordered point configurations in their nonempty open parameter
space, blowing up the disjoint universal sections. The relative
anticanonical polarization is ample (indeed very ample for degree 3).
Let A_i=O(E_(i,1)-E_(i,2)), where E_(i,j) are marked exceptional curves.
Write a_i=c_1(A_i), h_i=c_1(-K_(S_i)). The intersection rules give

    a_i h_i=0,   a_i^2=-2,   h_i^2=3.

Both A_i and A_i^-1 are acyclic. Their H^0 vanish because
a nonzero effective divisor has positive ample degree while
these nonzero classes have degree zero. Their H^2 vanish
by Serre duality: K_(S_i)∓a_i has negative ample degree.
Riemann-Roch on the rational surface gives
χ(A_i^(±1))=1+((±a_i)^2-(±a_i)K)/2=0,
so H^1 also vanishes.

Set X=product_(i=1)^p S_i, H=sum h_i, E=direct_sum_(i=1)^p pr_i^* A_i,
alpha=product_i a_i (all pulled back). Then alpha is rational Hodge,
nonzero by Kunneth, and H alpha=0. Its bundle period is

    integral_X alpha c_p(E) = integral_X alpha^2 = (-2)^p != 0.

Furthermore End E splits into p copies of O_X and the off-diagonal
line bundles pr_i^*A_i^-1⊗pr_j^*A_j. Every off-diagonal is acyclic by
Kunneth; H^2(O_X)=0 since each factor is rational. Hence H^2(End E)=0.
These are genuinely variable projective families (ordered blowup
point configurations), not merely a rigid projective space.
Sections 1–2 therefore give actual smooth source centers with
unobstructed Hilbert transport in every middle dimension. Pair
these with the sharp adjoint packet theorem to get one exact
node dependency for a smooth connected center (or one per
connected component if the chosen zero locus is disconnected).

## 4. Topological K0 realization, and the pure-polystable obstruction

For any nonzero rational primitive middle Hodge alpha on any smooth
projective X, rational complex topological K-theory gives a class
with Chern character exactly alpha in degree 2p and zero elsewhere,
using the rational Chern character isomorphism for a finite CW
complex. Clear denominators to obtain an integral virtual topological
K class with ch_p=q alpha for a nonzero integer q and other positive
degree characters zero. Write it as [V]-[W], add a complementary
topological bundle W' with W⊕W' trivial, and obtain an actual smooth
complex vector bundle F (after trivial summand adjustments) with

    ch(F)=rank(F)+q alpha.                               (4)

This is unconditional topological existence, NOT a holomorphic
structure. One tempting next step is to solve for a slope-polystable
holomorphic structure on F, perhaps after a large ample twist.
That step is impossible for this pure target.

Indeed if such a holomorphic F were slope-polystable for H,
the Hermite–Einstein theorem gives an HE metric. Its trace-free
curvature satisfies the Chern–Weil discriminant identity

    integral_X (2r c_2(F)-(r-1)c_1(F)^2) h^(n-2)
       = positive constant times ||F_curvature^perp||^2,

where r is rank; the normalization factor is irrelevant to
the vanishing. Under (4), c_1=0 in rational cohomology and
ch_2 has zero h^(n-2) period: for p>2 it is zero, and for
p=2 it is a multiple of alpha and primitive. Thus the integral
on the left is zero. The connection is projectively flat.
Its Chern character is r exp(c_1/r)=r in rational cohomology,
contradicting nonzero q alpha. For rank one the same conclusion
follows directly from ch=exp(c_1).

Twisting by a line bundle preserves slope-polystability in
both directions (all slopes shift equally), so arbitrarily high
ample twists cannot evade this obstruction. This refutes only
the *pure topological charge plus polystable realization* shortcut.
It says nothing negative about the existence of virtual differences
of algebraic sheaves, or non-polystable holomorphic realizations.

## 5. Complete stable-sheaf search, without the pure-charge constraint

There is a different exact and nonexclusive formulation. For a primitive
middle alpha, existence of an algebraic codimension-p source detector
is equivalent to existence of a slope-stable torsion-free algebraic
sheaf G on X such that

    integral_X alpha ch_p(G) != 0.

To prove the nontrivial implication, a detecting cycle is a rational
linear combination of integral subvarieties. For an integral such W
of codimension p the leading Chern character of O_W is [W] in degree p
and zero in lower degrees. A finite locally free resolution on smooth
projective X expresses its K class as a signed sum of actual
algebraic vector bundles. At least one bundle has nonzero ch_p
period. Its Harder–Narasimhan filtration by saturated subsheaves,
and Jordan–Hölder refinements of its slope-semistable factors,
give slope-stable torsion-free factors in K0 (choose saturated
refinements, with torsion-free quotients). Additivity of ch then
shows at least one such factor has nonzero target period.
The reverse implication is immediate from the algebraic Chern
character in rational Chow groups on smooth X.

For any integer m,

    ch_p(G(mH)) = Σ_(j=0)^p m^(p-j) h^(p-j) ch_j(G)/(p-j)!,

so its primitive target period is unchanged, and slope stability
is unchanged. This proves that stable-source moduli can be searched
at arbitrarily high twists without imposing the impossible condition
(4) on each individual sheaf. Their lower Chern classes may be
essential. The missing universal step is actual nonemptiness of a
stable-sheaf moduli component with the prescribed nonzero period,
not constructing a pure target topological vector bundle.

## 6. First-order Hodge compatibility is not all-order source birth

For a family of X with infinitesimal deformation κ∈H^1(T_X), the
obstruction to extending a holomorphic vector bundle E to this
first-order family is κ contracted with the Atiyah class At(E),
in H^2(End E). Contraction of the trace powers of At(E) shows
that the first-order variation of ch_j(E) out of its Hodge
filtration is (up to coherent sign/normalization convention)

    tr((κ contraction At(E)) At(E)^(j-1))/(j-1)!.

This follows from the Atiyah-class Chern-character formula and
the derivation rule for contraction, with the j cyclic trace
terms equal. Thus, if every ch_j remains Hodge to first order,
and the total map H^2(End E)->⊕_j H^(j+1)(Ω^(j-1)) defined
by these traces is injective, the first-order bundle obstruction
vanishes. The Hodge condition on only ch_p need not suffice.
No all-order lifting theorem is claimed from this first-order
calculation; that would require an actual all-order semiregularity
argument or a stronger hypothesis such as (3).

Conclusion: the route gives an exact obstruction comparison,
a positive relative source theorem, a counter to one specific
pure-charge stability mechanism, and a complete alternative
stable-sheaf target. It has not proved that an arbitrary residual
alpha has an initial algebraic source. No axioms added to the
GST proof spine.

## 7. All-order high-twist source deformation comparison

The high-twist cohomology calculation gives more than a comparison of
dimensions. Fix one high m, and use local Artinian complex bases with
a deformation of the polarized ambient X and line H. Consider an
actual pair (E_m,s) with smooth regular zero scheme Z. Across a small
extension A' -> A with kernel J annihilated by the maximal ideal,
suppose the pair already extends over A. Then the following are
equivalent:

* the embedded Z_A extends flatly inside the given X_A';
* the bundle E_m,A extends on X_A' (with no initially prescribed
  lifting of its section).

Moreover any prescribed embedded lift of Z_A can be induced by
a suitable lift of the pair. Here the vanishing and comparison
statements from section 1 are applied on the closed fiber, tensored
with J; no Serre bound on an unknown Artinian family is required.

Proof of necessity: choose an affine trivializing cover, lift
bundle transition matrices to A', and lift the local sections.
The failure of the matrices to satisfy the triple overlap identity
is a Cech 2-cocycle o in End(E_m)⊗J representing the bundle
obstruction. The local section mismatches on double overlaps
are a Cech 1-cochain t in E_m⊗J, with differential o(s)
(up to a common Cech sign convention). Restricting t to Z gives
a 1-cocycle in N⊗J. It is precisely the obstruction to gluing
the locally lifted zero schemes: two lifts of a regular sequence
differ by a normal vector on the original zero locus. Thus via
the connecting homomorphism of

    0 -> E_m⊗I_Z -> E_m -> N -> 0

the embedded obstruction maps to [o(s)] in
H^2(E_m⊗I_Z)⊗J. The map End(E_m)->E_m⊗I_Z is contraction
with s, and section 1 proves that it is an isomorphism on H^2.
The connecting homomorphism from H^1(N) is also an isomorphism.
So the two actual obstruction classes correspond, not just
their ambient vector spaces. An embedded lift forces o=0.

Proof of sufficiency: if o=0, choose a bundle lift; since
H^1(E_m)=0, its section lifts. The lifted regular section cuts
a flat relative lci subscheme, by the local flatness criterion
for lifting a regular sequence from the closed fiber. It
therefore supplies some embedded lift.

For the prescribed-lift assertion, embedded lifts (when
nonempty) are a torsor for H^0(N)⊗J. Bundle lifts are a
torsor for H^1(End E)⊗J, and the choice of section lift
for a fixed bundle lift is a torsor for H^0(E_m)⊗J.
By the same local mismatch computation, changing the bundle
lift by a 1-cocycle u changes the normal difference by an
element mapping under the connecting homomorphism to [u]
via contraction with s (possibly the negative according to
the fixed convention). The exact sequence from section 1,

    H^0(E_m) -> H^0(N) -> H^1(End E) -> 0,

now allows one first to adjust the bundle lift to match the
image of any prescribed normal difference, then to adjust the
section lift to match the remaining difference. Hence every
prescribed embedded lift is realized. Since any local Artin
deformation is built by successive small extensions, this is
an all-order comparison over any prescribed ambient
infinitesimal deformation (with the initial pair fixed).

This theorem applies without assuming unobstructedness of E.
It clarifies the high-twist route: the source bundle zero
scheme cannot pass through an infinitesimal ambient direction
which the bundle itself cannot pass through. Conversely, any
all-order procedure extending the bundle yields an embedded
source with the same primitive period. It does not assert that
an arbitrary topological bundle has a holomorphic structure.

## 8. Simultaneous-twist Hodge test for the first-order bundle obstruction

Fix a first-order polarized ambient deformation κ. Write δ for
the infinitesimal variation of Hodge type on an algebraic Chern
class, i.e. the contraction with κ into H^(i+1)(Ω^(i-1))
for c_i. Since H extends, δh=0. For the rank-p E, choose p
distinct sufficiently large integers m_1,...,m_p. From the
Chern-root identity and derivation property,

    δ c_p(E(m_l H)) =
        Σ_(i=1)^p m_l^(p-i) h^(p-i) δ c_i(E).

If these p top Chern classes all remain Hodge to first order,
the Vandermonde matrix of the distinct m_l is invertible over Q.
Hence h^(p-i) δ c_i(E)=0 for every 1<=i<=p. Hard Lefschetz
makes multiplication by h^(p-i) injective on degree 2i
cohomology (2i<=2p=n and p-i<=n-2i). Therefore δ c_i(E)=0
for every i. The reverse implication is immediate. In
particular simultaneous top Chern type of p high twists
is equivalent to simultaneous Chern type of the original bundle.

Equivalently the variations of ch_i(E), i<=p, vanish, by
Newton identities. Together with section 6, if the actual
total Atiyah trace map

    H^2(End E) -> ⊕_(i=1)^p H^(i+1)(Ω^(i-1)),
    o -> (tr(o At(E)^(i-1)))_i

is injective, the first-order obstruction class vanishes and
every high-twist source center extends in that ambient
direction. No all-order injectivity of this trace map has been
assumed or deduced. The all-order comparison in section 7 is
unconditional but tests actual bundle obstructions; one cannot
replace them by first-order Hodge compatibility alone.

## 9. Arbitrary-rank algebraic source => exact rank-p bundle after a small-center modification

The rank-p hypothesis is not an essential restriction for detecting an
already algebraic primitive direction, provided one permits a controlled
original-X modification and proper return. The following reduction
connects the smooth-determinantal source theorem to sections 1 and 7.

Let X^(2p), alpha, h be as above, and assume some actual algebraic
cycle has nonzero alpha-period. By locally free resolution, leading
Chern character and the kernel construction in
smooth-determinantal-nodal-completion.md, there is a globally generated
algebraic bundle V of rank R>=p with

    integral_X alpha c_p(V) != 0.

If R=p no modification is needed. If R>p choose R-p general
global sections of V, giving a bundle map q:O^(R-p)->V.
By global generation, the parameter evaluation into each matrix
fiber is smooth and surjective. The rank-drop-by-one stratum
has codimension p+1, and the next rank-drop stratum has
codimension 2(p+2)>2p. Generic transversality and incidence
dimension therefore give a smooth rank-defect locus B_0 of
pure dimension p-1 (or the empty locus), with corank exactly
one at every point of B_0.

Blow up B_0, writing pi:Y->X, E_exc for its exceptional divisor.
On the complement, im q is a rank-(R-p) subbundle of V.
It extends to an actual subbundle U of pi^*V on Y. To see
this locally at B_0, invert a maximal nonzero minor of
size R-p-1 and perform invertible row/column operations.
The map decomposes into the identity block and one column
(a_1,...,a_(p+1)); the a_i are normal parameters for B_0.
On the blowup the ideal (a_i) becomes invertible and the
divided column generates a nonvanishing line subbundle of
the remaining rank-(p+1) trivial bundle. Together with the
identity block it gives the required subbundle. These local
extended subspaces agree on the dense complement, hence
glue by separatedness of the Grassmann bundle. In other
words the blowup resolves the actual Grassmann-valued map.

The quotient F=pi^*V/U is an algebraic rank-p vector bundle
on the smooth projective Y. Off E_exc we have U≅O^(R-p),
so c_p(F)=pi^*c_p(V) there. Their cohomological difference
lies in the image of the cohomological Gysin map from E_exc
(the exceptional divisor of a smooth-center blowup).

Set alpha'=pi^*alpha, a nonzero rational Hodge class. The
restriction alpha|B_0 is zero by degree: dim_C B_0=p-1 < p.
Thus alpha'|E_exc=0 and the Gysin difference pairs trivially
with alpha'. The exact period return is

    integral_Y alpha' c_p(F) = integral_X alpha c_p(V) != 0.

Moreover alpha' is primitive for a genuine ample polarization
H'=a pi^*H-E_exc for sufficiently large integer a. Indeed
alpha' pi^*h=0 by original primitivity, and alpha' E_exc=0
by the Gysin formula and alpha'|E_exc=0. Consequently section 1
applies to F(m H') for high m. It gives an actual smooth
rank-p zero-scheme detector Z' on Y, and its proper pushforward
pi_*[Z'] on the ORIGINAL X has exactly the same nonzero
alpha-period. No exceptional contribution can masquerade as
an original-X direction.

The converse is immediate: an actual detecting rank-p bundle
on such a modification, or any smooth projective modification
with the same period, returns an algebraic cycle to X by proper
pushforward. This proves a precise rank reduction for the
source search independently of the Hodge conjecture:

    original-X algebraic detector
      iff rank-p bundle detector on a controlled smooth
          codimension-(p+1) center blowup of X.

This is an equivalent construction target, not unconditional
existence. In particular the Grassmann modification requires
an actual algebraic bundle V; replacing it with the pure
topological construction of section 4 would be circular.

## 10. Relative transfer for arbitrary-rank unobstructed source bundles

The rank-p hypothesis in section 2 can also be removed without a
modification if an unobstructed actual bundle V of rank R>=p exists
on a single marked fiber, with nonzero alpha c_p(V) period and
H^2(End V)=0. Here is a relative Quot-scheme proof.

For a high twist V(k), choose a surjection O^N -> V(k) on
the seed fiber and call its locally free kernel K. Choose k
so that H^1(V(k))=0 and V(k) is generated. The exact Ext
sequence for 0->K->O^N->V(k)->0 gives

    Ext^1(O^N,V(k)) -> Ext^1(K,V(k)) -> Ext^2(V(k),V(k)).

Both outer groups vanish, by H^1(V(k))=0 and the End
hypothesis. Thus the middle group vanishes. The relative
Quot scheme of O^N on the given smooth projective family
is smooth over S at this point: on small extensions, locally
lifting the quotient and gluing the lifts is obstructed in
Ext^1(K,V(k)), the usual embedded quotient obstruction.
The locally free quotient locus is open here; the universal
quotient gives a family of bundles over a neighborhood with
dominant image in S. One may take k high enough for all
the preceding fiber cohomology vanishings; by semicontinuity
and cohomology-and-base-change, after shrinking around the
seed, the bundle of global sections is locally free and
surjects in evaluation.

Over this Quot neighborhood, take the parameter bundle of
R-p+1 section tuples. The seed has a nonempty open set
of smooth expected-codimension degeneracy loci, with no
deeper rank drop, by the determinantal construction.
These remain open conditions in the relative parameter
space (rank strata, smoothness and properness of the
degeneracy locus). On a neighborhood of such a tuple,
the maximal-minor loci form a relative smooth, hence flat,
family, with Chern class c_p(V(k)) on each fiber. Their
primitive periods are nonzero by the marked local system
and the twist formula. The induced map to the relative Hilbert
scheme therefore has a source-bearing component dominant
over S. As in section 2, properness extends detection to
every fiber of S, allowing singular limiting subschemes.

This argument uses no rank-p assumption or semiregularity
claim. It isolates a concrete sufficient condition for the
arbitrary-rank relative source lane: one actual algebraic
bundle with the desired nonzero Chern period and vanishing
H^2(End V). It does not prove that such a seed exists on
every marked Hodge locus.
