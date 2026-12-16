# Construct primitive middle sources from low Chow support
Base: 63583d0d86337674e570a97e0ea929dc5b945167.
This is a source construction under a low-dimensional Chow support
test, with an eigenspace variant and unconditional benchmark cases.
It does not assume middle algebraicity in order to construct a
correspondence. It does not establish its Chow test on arbitrary X.

## 1. A two-sided support criterion, not a middle cycle hypothesis

Let X be smooth connected projective over C of dimension n=2p, p≥2.
Suppose that for 0≤j≤p−2 there is a closed V_j⊂X of dimension at most
p+1 for which CH_j(V_j)_Q→CH_j(X)_Q is surjective. Then every
rational middle (p,p) class has an actual rational algebraic
representative. V_j need not be smooth; these are conditions on
cycles of dimension at most p−2, not on middle cycles.

Here is the full construction. Use the generalized Bloch–Srinivas
localization argument, oriented with the residual support in the
SECOND factor. Say the residual after j stages is supported on
X×T_j, dim T_j≤n−j. Begin with T₀=X and the diagonal. For each
top-dimensional component of T_j, restrict a residual cycle to
its generic point. Its class is in CH_j(X_K)_Q, K the component's
function field over C. Lower-dimensional components are already
allowed at the next stage. By the assumed support property
after base change, the generic class comes from V_j. Spread
that cycle over a nonempty open of the component, take its
closure in V_j×T_j, and subtract it. The difference is supported
on X times a proper closed subset of that component, by Chow
localization. Shrink simultaneously away from component
intersections. After p−1 steps this gives an equality of rational
Chow classes on X×X,

    Δ_X = Σ_(j=0)^(p−2) A_j + R,
    supp A_j ⊂ V_j×T_j,
    supp R ⊂ X×T,            dim T≤p+1.

For the base change here, choose a countable field of definition
for X, the fixed supports V_j, and any finite collection of fixed
correspondences in use. Both C and the algebraic closure of a
finitely generated extension of C have the same transcendence
degree over this countable field, and are isomorphic over it.
Consequently the support surjection is valid after the algebraic
closure of K. Each cycle and rational equivalence descends to
a finite extension K′/K; proper pushforward from K′ and division
by its degree gives surjectivity over K with rational coefficients.
Generic Chow classes and their equalities spread because the
groups over the function field are the filtered colimit over
nonempty opens. Refer also to the generalized diagonal procedure
in [Laterveer](https://arxiv.org/abs/1507.04484).

## 2. Turn this equality into native cycles on the original X

Let α∈H^{2p}(X,Q) be of type (p,p). The diagonal fixes α, so it
suffices to realize each contribution in the displayed equality.

* First-factor terms A_j: for each irreducible correspondence
  component, resolve its actual first image V of dimension d≤p+1.
  Since the component dominates V it has a proper transform on
  the resolution; its pushforward gives the original component.
  Thus its action on α factors through pullback to H^{2p}(Ṽ,Q).
  If d<p this group is zero. If d=p its top class is algebraic.
  If d=p+1 then hard Lefschetz writes any rational (p,p) class
  as an ample power of a rational (1,1) class; that class is a
  rational divisor by Lefschetz (1,1). This uses a cohomological
  inverse only to identify the divisor's class, not an assumed
  algebraic inverse correspondence. Applying the lifted A_j to
  the resulting algebraic cycle gives an actual native cycle on X.

* Second-factor residual R: resolve the actual second image T_i
  of each irreducible component, dimension d≤p+1. Its proper
  transform has dimension n in X×T̃_i and codimension d there.
  Its action takes α to degree 2p+2d−2n=2(d−p) on T̃_i.
  If d<p this is zero, if d=p it is a rational multiple of the
  fundamental class, and if d=p+1 it is a rational divisor class
  by Lefschetz (1,1). Proper push that actual representative along
  T̃_i→X. Summing returns exactly α by the original diagonal
  equality and the canonical cycle-class pushforward. There is
  no replacement of X by a resolved model in the conclusion.

In the smaller-support case dim V_j<p, the first-factor terms
vanish outright. Under CH_j(X)_Q=Q for j≤p−2 one can instead
choose V_j as the support of a pure ample j-fold cut, with dim j,
so the whole middle source comes from explicit divisor and
fundamental-class recipes on the resolved second supports.

For smooth complete intersections in projective space, all
nonmiddle rational Hodge classes are ample powers by weak/hard
Lefschetz; hence the middle construction suffices in every
weight. The [strict GST converse](universal-strict-converse.md)
then assembles the original, individually realized word on X.

## 3. Benchmark: smooth cubic sixfolds and eightfolds

For a smooth cubic sixfold take p=3 and use Paranjape–Kollár's
rational Chow triviality for j=0,1. For a smooth cubic eightfold
take p=4 and use Otwinowska's bound for j=0,1,2.
[Vial, §4.4.3](https://arxiv.org/pdf/0907.3535#page=30) records
these cases and the Otwinowska hypothesis. The all-smooth
character and validity over algebraically closed characteristic
zero are also discussed by
[Hirschowitz–Iyer, §§1.7–1.8](https://arxiv.org/pdf/0903.5018#page=5).
For the eightfold, the bound comes from embedding it as a smooth
hyperplane section of a cubic ninefold covered by 3-planes.
The embedding is explicit: add the cube of a new coordinate to
the smooth eightfold equation. The resulting cubic ninefold
is smooth because a singular point would have new coordinate
zero and be singular on the original eightfold. At any point
of this ninefold, write the cubic as x₀²l+x₀q+c, with the point
the x₀-axis. A 3-plane through it is obtained from a plane in
P(ker l)=P⁸ on which both q and c vanish. This holds uniformly:
on Gr(3,9), with tautological dual roots x,y,z, the bundle
Sym² S* ⊕ Sym³ S* has rank 16. Its top Chern class multiplied
by (x+y+z)² has degree 71280, so every section of it has a
zero. Indeed the Schur coefficient of the rectangle (6,6,6)
is the coefficient of x⁸y⁷z⁶ after multiplication by the
Vandermonde (x−y)(x−z)(y−z). The weights of Sym^d S* are
ax+by+cz for a+b+c=d. Wolfram and an independent exact
polynomial check give the indicated nonzero coefficient; see
[cubic-ninefold-plane-coverage.wl](cubic-ninefold-plane-coverage.wl).
This establishes the actual covering input, not a claim that the
eightfold itself is covered by 3-planes. The sixfold and eightfold
are known Hodge cases; the conclusion here is a source recipe
and the exact original GST orbit on each of these varieties.
Likewise the same middle-source argument applies to the (2,3)
complete-intersection sixfolds and two-quadric eightfolds listed
by Vial with the necessary low rational Chow groups trivial.
The natural next cubic case already breaks this coverage test:
at a fixed smooth point of a general cubic elevenfold the
analogous directions would require P³ in a quadric and cubic
in P¹⁰. The Grassmannian Gr(4,11) has dimension 28, less than the
30 independent vanishing conditions (10 quadratic and 20 cubic)
for general equations. The incidence is therefore nondominant.
That rules out extending this generic covering argument to
cubic tenfolds, not every possible source there.

## 4. Stronger test on a selected symmetry sector

The whole-X hypothesis in §1 cannot work universally: if CH₀
is supported on a proper-dimensional V₀, the first diagonal
step implies H^{n,0}(X)=0. Its first-factor contribution vanishes
by dimension and its residual, through a proper right support,
lowers the second Hodge index below zero. Thus for n≥4 the
bound dim V₀≤p+1 already excludes varieties with a holomorphic
top form, irrespective of whether their Hodge classes are algebraic.

One can instead run the construction on a known algebraic
symmetry idempotent e. Suppose e is a rational linear
combination of graphs of a finite group G of automorphisms of X,
is a self-transpose idempotent in CH^n(X×X)_Q, and the IMAGE
e_* CH_j(X)_Q is supported on V_j with dim V_j≤p+1 for
0≤j≤p−2. Replace V_j by its finite G-saturation. Then every
rational middle Hodge class α with e_*α=α has an actual cycle
representative, without any support assumption for the other
symmetry sectors of CH_j.

Indeed start the induction on the cycle e instead of Δ_X. It
is fixed by applying e on the first factor: this action
corresponds to precomposition with the transpose, and
e∘e=e. At each stage choose a residual representative on
X×T_j and apply e on its first factor before restricting to the
generic points. The ambient class is unchanged, and restriction
now belongs to the e-image in the generic Chow group. Lift
a supporting cycle on V_j, apply e there as well (which still
leaves it supported on V_j by G-stability), and subtract.
The localization remainder at the next stage can be projected
in exactly the same way. Countable-field base change includes
the finite group graphs, so the e-image support assumption
passes to those generic fields. This gives a two-sided support
decomposition of e; §2 constructs the algebraic representative
of e_*α=α. For an involution one can use (Δ±Γ_g)/2. The
low-Chow support of the selected eigenspace must be verified
independently, not obtained from an assumed middle-cycle basis.

## 5. First geometric rejection test and next task

A smooth ample complete intersection Z⊂X of codimension p−1
cannot be the new primitive support when p≥2. Its dimension is
p+1≥3, so H²(Z,Q) restricts from H²(X,Q) by weak Lefschetz.
Pushing divisors from Z only gives h^(p−1) H²(X,Q) (up to the
product of the complete-intersection degrees). Such classes
have zero primitive middle pairing. This follows directly
from hα=0 for a middle primitive α. In particular positive
degree, smooth cut purity, or simply extending a local split
to one such smooth global cut will not create a missing channel.

To go beyond the benchmark, construct a special support with
new divisors on its resolution, or verify low Chow support in
a genuinely independent symmetry sector as above. Neither
condition is known in complete generality. The Lean companion
GSTMiddleChowSupportBudget checks the degree cutoff and
exact finite assembly once those native cycles are supplied;
the Chow localization, Gysin and lifting arguments are
mathematical proofs, not formal Lean geometry.
