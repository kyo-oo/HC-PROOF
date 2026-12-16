# Source descent through a fibration with geometrically algebraic fiber cohomology

Base 0be5b98612709cfe9fba03590ee3f9c53c0a01fb.
Original target: GSTHodgeProofSpine.GSTHypothesis for canonical Hodge data.
This gives an actual original-X source theorem covering varying
fibrations under dimension induction. It is not based on an
algebraic inverse to hard Lefschetz.

## 1. Proper supports have actual sources under dimension induction

Let X be smooth connected complex projective of dimension n.
Assume the rational Hodge conjecture on smooth projective
varieties of dimension <n. For a proper closed reduced Z in X,
every rational Hodge class in the image

    H^k_Z(X,Q) -> H^k(X,Q)

is algebraic. Only even k=2p is in question.

By cohomology with supports and Poincare--Alexander duality,
the image is Poincare dual to the image of
H_(2n-k)(Z,Q) -> H_(2n-k)(X,Q). This identification carries the
usual Tate twist when read as a morphism of mixed Hodge
structures. The target homology is pure. By strictness only
the lowest homology weight - (2n-k) on Z contributes.
Its dual top-weight cohomology injects into the degree
(2n-k) cohomology of smooth projective resolutions of the
irreducible components of Z. This follows from a proper
smooth hyperresolution: positive simplicial degrees
contributing to that total degree have strictly lower weight.
Dualizing, the resolved homology surjects onto the relevant
lowest weight on Z. Thus the support image is the sum of the
actual resolved proper pushforward images.

Equivalently, if Y_j is such a resolution of dimension e_j,
in even degree the terms are Gysin images of
H^(2e_j-2n+2p)(Y_j,Q), with its shift by 2(n-e_j).
Terms of negative degree are zero. In the category of
polarizable rational pure Hodge structures the resulting
surjection onto the image splits. The prescribed rational
Hodge class therefore lifts to rational Hodge classes in
the indicated lower-dimensional degrees. They are algebraic
by the dimension hypothesis; proper pushforward gives the
actual source on X.

This is the complementary form of the proper-restriction
vanishing in gst-linkage-middle-specialization.md. It also
applies to the kernel of restriction to X minus Z by the
support exact sequence.

## 2. Relative algebraic basis over a finite cover of an open

Suppose there is a dominant rational map from X to an
irreducible projective B with 0<dim B<n, and, over a
nonempty smooth dense open U of B, a smooth projective
model of its fibers. Suppose the geometric generic fiber
has a basis of rational cohomology given by actual algebraic
cycle classes in even degrees, with zero odd cohomology.
More explicitly the needed input consists of finitely many
cycles after a finite extension of C(B), whose cohomology
classes in a smooth spread give a basis on a fiber in the
open. This formulation makes clear that Tate Hodge type
alone does not establish the hypothesis.

Normalize a projective model of B in that finite extension
and resolve it to a smooth projective B', with a finite
étale cover U' of a smaller dense U. Resolve the main
component of the corresponding fibered graph to obtain a
smooth projective X' with proper generically finite g:X'->X
and projective f':X'->B'. Here one may resolve the
rational-map graph and base change before resolving the
main component. On a possibly smaller U' the family is
smooth with the given generic fiber, and all the finite
cycle representatives spread by taking closures and
shrinking. Their classes are locally constant in the
relative rational cohomology, by compatibility of cycle
classes with flat restrictions. They are a basis throughout
U' after taking the connected component of the cover.

One may also use a very-general-fiber input instead:
if an actual basis is available on a very-general fiber
of a smooth projective family, the relative Hilbert tuple
argument in gst-relative-gram-source-specialization.md
produces a dominant component with constant basis rank.
A finite multisection and restriction to a dense étale open
give the same relative basis. In that version one must
choose the fiber outside the countably many proper images
from the Hilbert tuple schemes, not merely a dense set
of special fibers.

## 3. Actual all-weight return

Let alpha be a rational (p,p) class on X. Pull it back to
X', and restrict to X'_U'. Let z_i be the relative actual
cycles in the basis, of codimensions q_i. The Leray--Hirsch
map is an isomorphism, with Tate twists,

    direct_sum_i H^(2p-2q_i)(U',Q)(-q_i)
        -> H^(2p)(X'_U',Q),
    (beta_i) -> sum_i f'^* beta_i cup cl(z_i).

Indeed the global classes cl(z_i) restrict to a rational
basis on every fiber, so the ordinary topological
Leray--Hirsch theorem applies. Each map in the sum is a
mixed Hodge morphism since it uses actual algebraic
pullback and cup with an actual cycle. The resulting
isomorphism is an isomorphism of mixed Hodge structures.

The restriction of g^*alpha is of pure weight 2p and
Tate type. Its coordinates therefore belong to the
weight-(2p-2q_i) part of H^(2p-2q_i)(U') in the
corresponding type (p-q_i,p-q_i). For a smooth quasi-
projective U', this lowest weight is precisely the
image of the smooth projective compactification B'
in that degree. This holds for any smooth projective
compactification, by the mixed Hodge structure of
the complement (or by resolving its boundary and
using the weight spectral sequence). Polarizable
semisimplicity now lifts the beta_i to rational
Hodge classes on B'. By dim B'<n they are algebraic.

Choose an actual codimension-(p-q_i) cycle for each
lift, pull its Chow class to X', and multiply by the
closure of z_i in X'. Chow pullback is the ordinary
pullback of the operational Chow ring on smooth
varieties. Sum these products to form an actual
cycle W' on X' whose class restricts to g^*alpha
on X'_U'.

The difference is supported on the inverse image
of B' minus U', a proper closed subset of X'.
Pushing by g sends that support to a proper
closed D in X: dim X'=dim X, so a proper subset
has strictly smaller image dimension.
Since g_*g^*=(deg g) id, the class

    alpha - cl(g_*W')/(deg g)

is supported on D. Section 1 gives an actual
algebraic representative for the difference
using only the lower-dimensional Hodge theorem.
This gives a rational Chow representative for
alpha on the original X. The argument works
for every p and needs no normality of the
boundary, no finite map over its points and
no assumption that the entire family is isotrivial.

## 4. Consequences and limitations

In the smallest dimension of a possible failure
of universal GST source existence, no X admits
a fibration satisfying the relative-algebraic
basis hypothesis of section 2. In particular a
smallest-dimension failure cannot be uniruled.
By the definition of uniruledness there is a
dominant generically finite rational map from
P^1 x Y with dim Y=n-1 (one may restrict a
dominating family of rational curves to a
generically finite parameter space and resolve
its projective compactification).
All Hodge classes on P^1 x Y are algebraic by
the lower-dimensional hypothesis and the
projective bundle formula, so the graph trace
in gst-rational-cover-residual-transfer.md
applies to the primitive residual.

The same argument rules out a least failure
among any fibration with a verified algebraic
basis on its geometric generic fiber, including
projective-space, smooth quadric and cellular
fibers where the cycles are supplied by their
standard strata after finite extension. A
fibration of an arbitrary X by unrestricted
higher-genus or higher-dimensional fibers
does not satisfy that premise merely from
lower-dimensional Hodge algebraicity: the
fiber cohomology can have non-Tate or odd parts.
In that case the Leray--Hirsch argument above
leaves mixed base-fiber Hodge terms. That is
a separate source obligation.

A useful check is holomorphic top degree:
if r>0 and a generic fiber has algebraic
cohomology then its H^(r,0) is zero. A
holomorphic n-form on the smooth total space
would give a fiberwise holomorphic r-form
times top base forms on a trivializing
coordinate open. It vanishes there and
hence everywhere. Thus this fibration
condition cannot be imposed on arbitrary X.

This proof uses actual Chow and mixed Hodge
operations corresponding to the geometric
source-transfer interfaces in
GSTUniversalChowRetractToTarget.lean. No
claim is made that the fibration,
hyperresolution or Leray--Hirsch geometry
is already formalized there.

## 5. A smaller hypothesis suffices in a fixed codimension

The proof of section 1 uses only algebraicity in codimension
p-(n-e_j) on each resolved component, which is strictly less
than p for a proper support. Section 3 uses only source
existence on B' in the finitely many codimensions p-q_i.
Consequently in codimension two the entire boundary correction
is unconditional by Lefschetz (1,1) and degree zero. If B'
has the codimension-two source theorem, then X has it as well,
regardless of unresolved higher-weight Hodge conjectures
on lower-dimensional varieties.

The graph trace theorem also has this fixed-codimension
version. Its Chow identity acts, with the same degree
normalization, on H^(2p)(X) for any p. For a rational
Hodge alpha, the transposed graph produces a Hodge class
beta of the same degree on Y. If beta is algebraic, then
G_*(h^r beta) is an actual cycle. The error between its
class and d alpha is supported on a proper closed D by
the localization identity of that theorem. The present
support lemma makes that error algebraic whenever the
required lower codimensions on resolutions of D are known.
In particular codimension-two algebraicity descends from
any smooth projective dominant rational cover, in any source
dimension, by an explicit cycle on the original variety
and a divisor correction on resolved support. No Hodge
statement about the centers resolving the rational map
has to be assumed.
