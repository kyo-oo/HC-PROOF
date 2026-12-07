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
