# H02 × H01: relative Gram source descent and field-generic cardinal compression

Status: mathematical derivation (not a Lean formalization of relative Hilbert
schemes). The unconditional universal source-birth assertion is not a premise
of these results. The existing GST proof spine is unchanged.

## 1. Setup and rank theorem

Let f:X→S be smooth projective, with S smooth irreducible over C, connected
fibers of dimension 2p, and a relatively ample line bundle. Write
H=R^{2p}f_*Q, A_s=span_Q{cl(Z): Z integral codimension p in X_s}.
Optionally let W⊂H be a rational sub-local-system; define detection rank as
the rank of A_s→W_s^*, z↦(w↦∫wz). This statement does not need W to
consist of Hodge classes.

For each tuple of Hilbert polynomials of dimension p, take the fiber product
of the corresponding relative Hilbert schemes. It is projective over S
and has finitely many connected components. Each universal flat family of
subschemes supplies a locally constant top-dimensional fundamental cycle
class in the pulled-back H (compatibility of flat cycle classes with
specialization in a smooth proper family). Multiple or embedded lower
dimensional components cause no problem: take the dimension-p fundamental
cycle with its scheme multiplicities.

On a connected component, rank of the tuple of classes, and rank of their
period functionals on W, are constant, since these are maps of pulled-back
local systems. Thus the set where either rank is at least r is a countable
union of closed algebraic images of proper components. This uses no
bounded-degree assumption. Integral cycles suffice to witness ranks;
conversely arbitrary subscheme fundamental cycles belong to A_s.

Define r_gen as largest r for which one of the tuple components of rank r
has image S. This is finite (bounded by rank H or rank W). A dominant
component is surjective by properness. Thus rank(s)≥r_gen for *every* s;
outside the countable union of proper closed images witnessing rank >r_gen
the rank equals r_gen. This complement is nonempty by the Baire theorem
on a complex analytic coordinate ball. For r_gen=0 use the empty tuple.

This upgrades the scalar cardinal argument of
GSTCardinalHilbertComponentSource and GSTCardinalAlephOneChowDescent:
simultaneous rank, arbitrary base dimension, and no common degree bound.
For a curve an uncountable set of rank-r points forces dominance, since
proper closed subsets are finite. For a base of dimension ≥2 this is false
as a principle of cardinality: one proper divisor can contain uncountably
many points. The correct hypothesis is a set not contained in a countable
union of proper closed subsets.

## 2. One field-generic point replaces the cardinal input

Suppose f, S and the relative polarization are defined over a countable
algebraically closed k⊂C. Let s be k-generic, meaning it lies in no proper
k-defined closed subset (equivalently Spec C→S_k has generic image).

Relative Hilbert schemes for each polynomial tuple are defined over k.
Every geometric connected component is defined over k: k is algebraically
closed, so connected components of these finite-type schemes are preserved
by algebraically closed extension. Selecting components by their rank over
C therefore still selects whole k-defined components, even if W itself
was defined analytically. Proper images are k-defined closed subsets.

Consequently rank(s)=r_gen at every k-generic point. If one such fiber has
full detection rank dim W, every fiber does. This requires neither
uncountably many test fibers nor a bounded-complexity subsequence.

The field-generic requirement is essential. Neither analytic density
alone nor a single special reference fiber proves dominance. Moreover,
a deformation used for a particular target class must carry that class
as a flat Hodge class; an arbitrary family need not do so.

## 3. Relative Gram correspondence, with no cancellation

Use the rank of A, not W, and set r=r_gen. Choose a dominant connected
component of a tuple space carrying r independent classes. Some reduced
irreducible component T dominates S; it is projective, surjective, and
the tuple rank is r everywhere on T. Choose an integral multisection
M⊂T projective generically finite dominant over S. Such a multisection is
obtained by taking a closed point of the generic fiber and its closure.
Over a nonempty Zariski open U⊂S the map M_U→U is finite étale
(characteristic zero). Pull the universal subschemes to X_M.

For each i form the relative external product of its dimension-p
fundamental cycle with itself over M_U. Equivalently take the top
relative fundamental cycle of the fiber product of the two flat
subschemes, then sum over i. Push along the finite map onto X_U×_U X_U.
The resulting actual codimension-2p cycle Γ_U has fiber class

    Γ_s = Σ_{t∈M_s} Σ_i z_it ⊗ z_it.

Here z_it is the actual cycle class on X_s of the ith subscheme.
As a map H_s^*→H_s this sends λ to Σ λ(z_it) z_it.
If its output vanishes, contraction again with λ gives
Σ λ(z_it)^2=0 in Q, so each λ(z_it)=0. It follows that its image is the
span of the z_it. In particular its rank is at least r, and at any
very-general point of U it is at most r by Section 1. Its rank is
constant on U by flatness, hence exactly r.

Take the codimension-2p closure cycle Γ on X×_S X. The total space is
smooth (S smooth), and refined restriction along each fiber is a cycle
whose cohomology is the restriction of cl(Γ). Thus its cohomology is
flat on all S, with only the middle-middle Künneth component: all other
components vanish on U and hence everywhere. Its image defines a global
r-dimensional rational sub-local-system A_gen⊂H.

**Do not infer algebraicity of the image solely from the fact that Γ is
algebraic**: contraction with a general cohomology class is not an
algebraic operation on cycles. Instead use T independently. The r flat
classes on T are contained in the pullback of A_gen at a point lying
over a very-general s∈U, where A_s=A_gen,s. Their images in the quotient
local system H/A_gen vanish there, hence on connected T. The r classes
are independent on every fiber, and T→S is surjective. Therefore

    A_gen,s ⊂ A_s for every s,
    A_gen,s = A_s at very-general s.

This is an actual cycle-frame theorem, not only a cohomological projector.
It is independent of the Hodge conjecture. It constructs the maximal
generic subsystem of algebraic classes, not a proof that this equals
all Hodge classes.

## 4. Finite marking and global source frame

A_gen consists of rational (p,p) classes. The Lefschetz decomposition in
middle degree, x=Σ_{j=0}^p h^j x_j, defines the flat rational symmetric
form

    Q_plus(x,y) = Σ_j (-1)^(p-j) ∫ x_j y_j h^(2j).

On the real span of (p,p) classes this is positive definite by the Hodge-
Riemann bilinear relations. The decomposition and form are preserved by
monodromy because h and cup product are flat. The lattice
A_gen,s ∩ (H^{2p}(X_s,Z)/torsion) is full and monodromy stable. Its
positive-definite integral-lattice isometry group is finite (images of a
basis have bounded norm and finitely many possibilities). Consequently
A_gen has finite monodromy, and a finite étale cover S'→S trivializes it
by the comparison between finite topological and algebraic covers.

Take a dominant irreducible component of T×_S S'. Its r classes are
constant in the trivialized A_gen; call their common frame z_i.
Take a multisection, finite étale of degree d over an open, as above.
Trace each universal family separately and divide by d. Close the
resulting rational codimension-p cycles in X_{S'}. Their refined fiber
restrictions have precisely the flat frame z_i on every fiber, by
flatness and compatibility of cycle class with restriction.

This gives an algebraic marked frame over a single finite étale base
change. The same finite-monodromy argument applies to any rational
sub-local-system W of Hodge classes (in particular primitive W).
It does not say that arbitrary pointwise Hodge classes form such W.

## 5. Weighted trace for a target, without a choice of basis downstairs

If α is a global flat rational section of H and is detected by one of
the classes on a connected multisection M, let c_i=∫α z_i. These are
constant rational numbers. Instead of an unweighted sum (which can
cancel), take the trace of Σ_i c_i Z_i. Its period on U is

    ∫ α cl(trace(Σ_i c_i Z_i)) = d Σ_i c_i² > 0.

Closure and refined restriction preserve the identity on all S.
This uses actual cycles on M before trace. Nontrivial monodromy in α
is handled by finite marking when α belongs to a flat Hodge subsystem.
It is a GST signed-sheet to positive-Gram upgrade; it never replaces
a missing source with a formal coordinate.

## 6. Connection to the birational moving-fiber source

At a very-general fiber choose independent integral cycle classes
(they suffice to generate A). Their Hilbert tuple lies in a dominant
component; integrality is an open condition on the flat proper family.
After multisection and shrink, the integral centers Z_i are available
simultaneously. Over the generic field, take one sufficiently large m
so all I_{Z_i}(mH) are generated, and choose p+1 general sections for
each. The base-ideal construction in gst-birational-moving-fiber-source
then gives actual moving cycles with cohomology m^p h^p - [Z_i].
The same construction spreads over a nonempty open. For primitive α
the h^p term contributes zero, so detection rank is unchanged. The
relative marked Chow frame extends across bad fibers even when the
rational map itself degenerates.

## 7. Exact new sufficient input for GST

For every pointed (X,α), α nonzero rational primitive middle Hodge,
it suffices to construct a smooth irreducible projective-family base
through X carrying α in a flat Hodge subsystem W, such that one
k-generic fiber supplies a nonzero detector for the transported α
(after marking) or full W detection rank. A constant family satisfies
the transport conditions but supplies no new detector. In particular an
isolated Hodge locus need not offer a nontrivial deformation route.

Section 5 then gives an actual codimension-p cycle on X with nonzero
period. The source-coverage, strict-correspondence and Krylov landing
in the existing GST spine may then be applied subject to its exact
realization contracts. The family/source existence in this paragraph
is not derived by Sections 1–6.


## 8. H02 × H08: one-source orbit law in a simple marked Hodge subsystem

Let W be a flat rational Hodge subsystem as above. Its monodromy group
G is finite by the lattice proof in Section 4. The detection map
A_gen→W^* is flat, by the cup-product pairing. Let B be its image.
It is a rational G-submodule at every fiber and equals the whole
period image of actual algebraic cycles at a k-generic fiber.

If W is irreducible as a rational G-module, so is W^*. In this case
a single nonzero period functional of a genuine algebraic source at
one k-generic fiber implies B=W^*. In particular every nonzero target
in W on every fiber has a detector. This uses actual monodromy of the
smooth family, not an arbitrary matrix declared geometrically realized.
The relative frame theorem realizes the resulting period space by
actual cycles on each original fiber, even though individual
monodromy elements need not be algebraic self-maps of that fiber.

More generally take actual classes z_1,...,z_l at a k-generic fiber
and let d_i in W^* be their period functionals. Their rational G-orbit
span is contained in B. Because G is finite, Maschke's averaging
gives semisimplicity over Q. Decompose

    W^* = ⊕_j S_j^(m_j),
    D_j = End_G(S_j),

where S_j are pairwise nonisomorphic rational simple modules and D_j
are division rings. Put H_j=Hom_G(W^*,S_j), a left D_j-vector space
of dimension m_j. Form the evaluation map

    ev_j:H_j → S_j^l,   F ↦ (F(d_1),...,F(d_l)).

It is D_j-linear. The G-orbit span equals W^* iff ev_j is injective
for all j. Proof: a nonzero F killing every d_i kills their orbit span
by equivariance. Conversely, if that span is proper, the nonzero
semisimple quotient has a simple summand S_j; projection to it gives
a nonzero F in the corresponding kernel.

Thus the dimension inequality

    m_j ≤ l dim_(D_j) S_j

is necessary, and the exact evaluation matrices provide the complete
multiplicity-sensitive orbit discriminator. In a multiplicity-free
module it is enough for the sources jointly to project nontrivially
to each simple block. For one simple W, just one nonzero detector
suffices. This is an actual-family counterpart to the branch's
finite Krylov/mixed-seed compiler, with monodromy and native cycle
realizability separated. It does not say a generic source exists
on a family whose entire period image is zero.

## 9. Primitive projector after lower-codimension induction

For the middle-dimensional induction step assume that rational Hodge
classes of codimension <p are algebraic on smooth projective
varieties. Write H=H_prim⊕L H^{2p-2}, by hard Lefschetz, and let
P_prim be the cohomological primitive projection. For any algebraic
cycle class z of codimension p, its nonprimitive term Lβ has β a
rational (p−1,p−1) Hodge class (L is an injective Hodge morphism).
By the induction assumption β is algebraic, so P_prim z is an
actual rational cycle class. This uses no algebraicity assertion
about the primitive projector on arbitrary cohomology.

The flat generic algebraic subsystem A_gen is stable under this
projection as a sub-local-system in H: at very-general s its image
is algebraic, hence belongs to A_gen,s, and membership of the flat
map descends to all s. Its primitive summand P_gen is positive or
negative definite for the middle cup pairing, by Hodge–Riemann.

After the finite marking in Section 4, choose a flat rational basis
u_1,...,u_r of P_gen. These can be realized by relative cycles:
on the marked family choose a k-generic fiber for a countable
field of definition, apply the preceding lower-codimension argument
there, and take dominant Hilbert components for the finitely many
integral constituents of each u_i. Tracing on multisections and
taking rational combinations gives a relative cycle U_i with class
u_i on all fibers. For the trace, the individual constituent
classes lie in A_gen on the dominant components and hence are
constant after marking. Coefficients stay unchanged.

Let C_ij=∫u_i u_j. It is a constant invertible rational matrix
on the marked base. Then the actual relative correspondence

    Π = Σ_(i,j) (C^(-1))_ij U_i ×_(S') U_j

has cohomological action on each middle group equal to the
orthogonal projection onto P_gen. Products may be formed as the
intersection of the two pullbacks to the smooth relative square;
the statement uses their ordinary cycle classes. Therefore
Π²=Π as cohomological operators (not asserted in rational Chow),
and Δ−Π kills every primitive algebraic class on very-general fibers.
This realizes the branch's GSTPrimitiveAlgebraicMotiveProjector in
a single relative marked construction. A putative missing Hodge
class remains fixed by this complement, rather than disappearing.

## 10. Failure tests and exact scope

* A dense countable set is not a dominant fixed Hilbert component.
  For an actual rank-jump example, fix a complex elliptic curve E
  and vary an elliptic curve E_t along a modular curve with fine
  level structure. The surfaces E×E_t have two obvious divisor
  classes; the cross term of H^(1,1)_Q is identified with
  Hom(E,E_t)⊗Q via the polarizations. This term vanishes at a
  nonisogenous parameter and is nonzero at isogenous parameters
  (graphs of isogenies). The isogenous parameters are countable
  and analytically dense: the rational positive-determinant
  Möbius group is dense in the real positive-determinant group
  acting transitively on the upper half-plane. Thus algebraic
  rank can jump on a dense countable set. The extra classes do
  not form a globally flat Hodge subsystem on the whole base.
* Positive trace, degree or cardinality of an actual cycle family
  is not a substitute for a nonzero primitive period. Base excess
  can be purely inherited.
* Finite monodromy of W can act trivially. In that case the
  one-source simplification applies only in rank one, and cannot
  be used to manufacture high-rank coverage.
* The exact original GST hypothesis still quantifies over all
  smooth projective complex schemes and weights. These theorems
  supply transport, rank compression, and actual-cycle return if
  the indicated independent geometric source condition is met.

## 11. Actual finite-monodromy family in every middle dimension

For p≥1 let X_0=(P¹)^(2p), with coordinate hyperplane classes h_i
and H=Σ_i h_i. Let G=S_(2p) act by permuting factors. Choose a
connected finite étale G-torsor C'→C of a smooth connected complex
algebraic curve. Existence follows by choosing a punctured projective
line with fundamental group free on at least two generators, mapping
those generators onto a transposition and a full cycle in G, and
using the equivalence of finite topological and algebraic covers.

Set X=(C'×X_0)/G with diagonal action. Because the action on C' is
free, finite étale descent makes X→C smooth projective, with relative
polarization given by the G-linearized O(1,...,1). This is a genuine
isotrivial algebraic family with the stated monodromy.

For every p-subset I⊂{1,...,2p}, z_I=∏_(i∈I) h_i is the class of
the integral coordinate subproduct with coordinate points fixed at a
common chosen point of P¹. The z_I form a basis of H^(2p). Starting
with just one source z_I0 upstairs, trace it over C'→C. The ordinary
trace class is

    (p!)² Σ_I z_I = (p!) H^p,

because the stabilizer of I has size (p!)² and H^p=p!Σ_I z_I.
This ordinary trace has zero period against every primitive α:
Hα=0 implies ∫α H^p=0. It wholly loses the primitive detection.

The relative Gram trace of the external square of the very same
source has fiber class

    Γ=(p!)² Σ_I z_I ⊗ z_I.

It has full middle-middle rank binomial(2p,p) by the Gram argument
in Section 3. Its action via the cup pairing sends z_J to
(p!)² z_(J^c), because the middle pairing is the complement matrix.
It is invertible; its square is (p!)^4 times the identity on the
middle degree. Unlike ordinary trace it detects the entire primitive
Hodge subsystem. All cycles in the trace construction are actual
relative subproducts, no assumed abstract native realization.

For an explicit primitive target put
α=∏_(j=1)^p (h_(2j−1)−h_(2j)). Multiplication by H kills it, since
each pair contributes (h_(2j−1)+h_(2j))(h_(2j−1)−h_(2j))=0.
Its coefficient expansion has 2^p terms of sign ±1, and
∫α²=(−2)^p. Thus

    Σ_I (∫α z_I)^2 = 2^p,
    ∫α ordinary_trace = 0,
    (α⊗α)(Γ) = (p!)² 2^p

where the last notation means pair each factor with α.
The calculation exhibits actual all-p monodromy cancellation and
a strict positive return from the second moment. The product fibers
are entirely algebraic by the Künneth basis, so this is a fixture
rather than an all-variety breakthrough.
