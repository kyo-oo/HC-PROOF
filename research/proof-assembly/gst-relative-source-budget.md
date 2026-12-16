# H02 × H10: uniform relative source-degree and integral-lattice return

Companion to gst-relative-gram-source-specialization.md.
Mathematical proof, with the same smooth projective family hypotheses.

## 1. Uniform bound for actual integral detectors on every fiber

Suppose W is a rational sub-local-system of H=R^{2p}f_*Q, and its
generic detection rank is r. A dominant irreducible component T
of a fixed tuple of relative Hilbert schemes carries a rank-r
tuple of actual cycle classes z_1,...,z_r. Their period functionals
span the image of A_gen→W^* at every t∈T, because they are flat;
this follows from the relative Gram theorem. T→S is surjective.

For each i the degree d_i of the dimension-p fundamental cycle
is the fixed positive leading Hilbert coefficient multiplied by p!.
At every s choose t over s. Write the actual effective fiber cycle

    Z_i(t)=Σ_j m_ij(s) Z_ij(s),

with distinct integral support components Z_ij, integer
m_ij≥1, and dim Z_ij=p. Then

    Σ_j m_ij deg_H Z_ij = d_i.

This is an equality of actual projective degrees. In particular
all integral components have degree ≤D=max_i d_i, and the number
of dimension-p components of the entire tuple is ≤Σ_i d_i.
If a target α∈W_s is not in the kernel of the generic detector
subsystem, at least one of the tuple periods is nonzero. At least
one integral component therefore has nonzero period. It follows
that a SINGLE uniform integer D works on every fiber and every
detectable α, without requiring the target α itself to vary flatly.

If full detection rank dim W occurs at one k-generic fiber,
D thus works for every nonzero α in every W_s. Nothing in the
argument assumes a uniform degree bound before dominance is proven.
The r=0 case has no detectable α, so the result is vacuous there.

## 2. Uniform class denominator on the actual generic algebraic lattice

Trivialize A_gen by the finite étale marking of the Gram theorem.
Choose integral relative frame classes z_1,...,z_r spanning
A_gen over Q, supplied by the finite fixed Hilbert profiles.
They preserve their integral cohomological classes modulo torsion.
Let Λ be the intersection of A_gen with the torsion-free
integral Betti lattice and Λ_0=Σ_i Z z_i. This is a full-rank
sublattice of finite index N in Λ. The number N is constant under
parallel transport. For every a∈Λ, Na∈Λ_0; for every s, Na
is the class of a signed integral cycle supported on the r
effective fiber cycles supplied by T.

More explicitly, choose an integral basis e_j of Λ, and let
M be the integral matrix of columns z_i in that basis. Then
N=|det M|, and M^-1a is given by adj(M)a/det M. Each coefficient
of Na in the z-frame is bounded by

    |c_i| ≤ Σ_j |adj(M)_ij| |a_j|.

If a has coordinates |a_j|≤B, the signed effective positive and
negative legs both have total degree bounded above by

    B Σ_(i,j) d_i |adj(M)_ij|.

This is a uniform degree-minus-denominator return on a moving
ACTUAL algebraic frame. It concretely combines the owner's
finite-window, cardinal profile, and signed Chow budget laws.
It does not apply to classes outside A_gen.

For a general rational a, choose its integral clearing
denominator q. The construction gives qN a as an integral signed
Chow class, with the corresponding coordinate bound on qa.
It is not an assertion of denominator one.

## 3. Uniform Gram spectral gap, with exact lower bound

Let W be a rational flat Hodge subsystem. Mark it after a further
finite étale cover; the finite-monodromy proof applies independently.
Choose a fixed lattice basis of W and the rank-r tuple of actual
integral classes above. Let M be its integral period matrix with
one column per tuple class and one row per W-basis vector.
The entries are constant after choosing a connected dominant
component of the pullback parameter space with the chosen frame.
The Gram matrix G=MM^T is positive semidefinite and
ker G=ker M^T, as follows by the positive sum-of-squares identity.

If detection is full and d=rank W>0, det G is a positive integer
and hence ≥1. Let T=tr G>0. All eigenvalues of G are positive,
each ≤T. Consequently

    λ_min(G) = det G / (product of other eigenvalues) ≥ T^(-(d−1)).

For d=1 this reads λ_min≥1. A uniform operator-norm perturbation
of size strictly smaller than this lower bound cannot destroy
positive definiteness, by the Rayleigh quotient inequality.
This is a quantitative GST rank-stability certificate using
only actual integral periods. With merely formal coordinate
approximations, the hypothesis that M is an actual period matrix
is not satisfied.

For partial detection, the same argument applies to the product
of the r nonzero eigenvalues: their product is an integer
(the corresponding coefficient of the characteristic polynomial)
and is ≥1. The resulting gap controls the detected quotient only,
and says nothing about the zero eigenspace.

Important scope distinction: a period matrix detecting a specified
subspace W perfectly does not by itself show W⊂A_gen. For example,
a line can pair nontrivially with a different algebraic line.
The source criterion for GST is full detection on the entire
primitive rational Hodge space at the required fiber (with the
lower-codimension induction and Hodge–Riemann), or actual
containment of the target in the algebraic frame. The two are
not interchangeable for arbitrary W.

## 4. What becomes finite and what does not

The rank, coefficients, denominators, support counts, source
degrees, and conditioning constants above are uniform on a
source-bearing family. In particular the source-bearing generic
fiber need not be repeated at uncountably many points, and the
subsequent specialization never requires an uncontrolled
denominator sequence. The independent task is to obtain a suitable
family with a generic detector for the original primitive α,
or a fixed-X effective base-excess period. No degree estimate
or spectral gap can create a detector when the actual period
matrix is zero.

## 5. Upgrade: one moving-system degree works on every fiber

The Hilbert tuple of Section 1 in fact yields a uniform moving-system
degree, even when its special fibers split or become nonreduced.
Here is a bounded-family proof that does not equate scheme length
with Samuel multiplicity at a nonreduced specialization.

For any one universal flat subscheme over the finite-type base T,
on each irreducible component of T consider the geometric generic
fiber. It has finitely many reduced irreducible components. These
are defined over a finite extension of the function field (choose
equations for each of the finitely many closed subschemes).
After shrinking to a smooth dense open of the reduced component,
take the normalization in that finite extension and shrink again
so that it is a finite étale cover; characteristic zero is used.
Close the generic reduced components in the pulled-back projective
family. By generic flatness and openness of geometric integrality,
shrink to a further nonempty open on which these closures are flat
with geometrically integral fibers of their generic dimensions.

They exhaust the reduced fiber support on a still smaller open:
the locus of points of the original family not contained in the
union of the closures is constructible, and its image in the
cover is constructible by Chevalley. That image misses the generic
point, hence misses a nonempty open. Likewise distinct components
remain distinct (shrink to where their intersections have smaller
dimension). Remove the image of the exceptional complement from
the original base, using the finite map. All points of the resulting
open lift to the cover. Repeat on the proper closed complement.
By Noetherian induction and the finite number of irreducible
components at each stage, this gives finitely many finite-type
parameter families of geometrically integral subvarieties that
include every dimension-p integral component of every fiber
cycle of the original tuple. Only dimension-p components are
needed; lower-dimensional components can be discarded.

On each of these families, the ideal of the integral subscheme
in the ambient smooth projective relative variety is flat over the
parameter base (kernel of the surjection between two flat sheaves).
Relative Serre generation and vanishing, with the fixed
relative very ample power of H, give a uniform m_0 such that for
m≥m_0 the ideal twisted by mH is globally generated on *every*
fiber. In detail, relative Serre generation gives surjectivity
of the evaluation from the relative pushforward; higher-direct-
image vanishing and base change for the flat sheaf ensure that
the fiber sections generate the fiber ideal. The fiber ideal
is indeed the restriction of the universal ideal by flatness
of the quotient. Use one maximum over the finitely many families,
and add one further very ample power to guarantee generic
dominance of the corresponding rational maps.

For each s and each nonzero period detector among the integral
components Z from Section 1, construct p+1 general sections
of I_Z(mH) for this single common m. Outside Z the incidence
bound gives no additional codimension-p base components.
At the generic point of Z the ideal is the regular maximal
ideal, so the local Samuel multiplicity of general reductions
is one. The resulting actual moving fiber F on X_s satisfies

    cl(F) = m^p h_s^p − cl(Z),
    ∫α cl(F) = −∫α cl(Z) ≠ 0

for a primitive α detected by Z. In particular both Z and F
have uniformly bounded degree, with deg_H F≤m^p deg_H X_s
and deg_H X_s constant along S.

Thus the H01 moving-fiber construction does not need an
unbounded search in the degeneration fibers once H02 supplies
a dominant component. This is a uniform original-fiber
certificate, not merely spreading the moving map on a dense
open and hoping its moving part survives specialization.
