# Smooth determinantal sources and a simultaneous sharp nodal cut
Checkpoint: 1ef5059623263e8f8d89c2ee53eb71ae88052498.
Original target: GSTHodgeProofSpine.GSTHypothesis on independently canonical
Hodge data. This is an exact source reduction and construction for the
already algebraic subspace, not universal algebraicity.

## 1. One smooth effective center for a prescribed algebraic direction

Let X be smooth projective connected of dimension n, h very ample, and
2<=p<=n. Let z be an arbitrary rational algebraic class of degree 2p.
Choose a finite signed rational cycle representing z and clear coefficients.
By finite locally free resolutions of structure sheaves and the leading
support-filtration Chern character identity ch_p(O_Z)=[Z],
ch_i(O_Z)=0 for i<p, construct an ACTUAL algebraic rational K0 class
xi such that ch_i(xi)=0 for i<p and ch_p(xi)=z.
The sign can be chosen so that the coefficient in the following
construction is positive. Clear the K0 denominator and write the class
as [E]-[F]. For a sufficiently positive twist t, F(t) is generated.
Take the kernel K of a surjection O^N -> F(t). The bundle
B=E(t) direct sum K satisfies [B]=([E]-[F])(t)+N[O].
Hence ch_i(B)=0 for 0<i<p and ch_p(B)=M z for some nonzero
signed integer M. Add trivial summands to obtain rank R>=p.
For a sufficiently large twist k, B(k) is globally generated.

Apply the existing GSTUniversalResolvedSupportHodge.lean theorem
one_center_class_from_pure_character, based on
chernFromCharacter_pure_leading and chernFromCharacter_below_pure.
Its splitting-principle geometric interpretation gives

    c_p(B(k)) = lambda z + binom(R,p) k^p h^p,
    lambda=(-1)^(p-1)(p-1)! M != 0.

Choose R-p+1 general global sections of B(k). Their maximal-minor
degeneracy locus Z has expected codimension p; the next rank stratum
has expected codimension 2(p+1), since for an R by (R-p+1) matrix,
corank at least s in the source has codimension s(p-1+s).
Evaluation from the section parameter space into the bundle of matrices
is smooth and surjective (global generation). The rank strata are
smooth, hence generic smoothness and dimensional incidence bounds
give transversality and no deeper stratum if n<2(p+1).
For large k the Chern class is nonzero by its leading positive
ample term, so Z is nonempty. Thom-Porteous gives [Z]=c_p(B(k)).
Thus for n<=2p+1 Z is a genuine smooth pure codimension-p center
(possibly disconnected) with the displayed class, on X itself.

For an arbitrary complementary primitive alpha with h alpha=0,
the actual period satisfies

    integral_X alpha[Z] = lambda integral_X alpha z.

In particular if alpha has nonzero pairing with *any* existing
algebraic class, there is a smooth effective determinantal center
detecting it. No assumption that the original algebraic cycle
has a smooth representative is needed. The stronger statement
here is one smooth representative of an affine line lambda z+Q h^p,
not an assertion that every individual Chow class is smoothly
representable. Existence of xi is used only for already algebraic z.

## 2. One sharp nodal hyperplane detecting an entire middle basis

Now n=2p. Write P for the rational primitive Hodge subspace (degree 2p)
and A for the total rational algebraic middle image. Let z_1,...,z_s
be a finite basis of A modulo its intersection with the inherited
Lefschetz subspace, retaining any classes needed so that vanishing
against the z_i and the inherited subspace implies vanishing against A.
Use section 1 to construct smooth centers Z_i with
[Z_i]=lambda_i z_i+q_i h^p, lambda_i nonzero.

Crucially the general section tuples for these Z_i can be chosen
simultaneously and independently. Pointwise evaluation for the
product of their tuple spaces is surjective. Intersections of any
collection of their rank-drop strata are transverse for a general
tuple, by generic smoothness. Two Z_i then meet transversely in a
finite reduced set; three have expected codimension 3p>2p and are
disjoint. No Z_i shares a component with another.

Let B be their reduced union and choose a sufficiently high degree
m so that I_B(m h) and the necessary evaluations at the finite set
of pairwise crossings are generated (Serre generation applied to
the ideals and their finite jet quotients). Choose a general
D in this linear system. Off B, D is smooth by Bertini. Along
the smooth locus of B, its first normal derivative is a section
of N^*_(Z_i/X)(m h); evaluation is generated there since
I_B(m h) is generated. The section is transverse to zero for
a general D by generic smoothness of the incidence of zeros.
Its singularities there are isolated ordinary double points:
in local coordinates u_1,...,u_p defining Z_i, write the
equation sum_i u_i a_i; the derivatives of the a_i along
Z_i at a zero are independent. The u_i,a_i give a local system
of 2p coordinates, so the equation is sum_i u_i a_i.

At any pairwise crossing choose transverse ideal coordinates x,y
of the two centers, each of length p. Their intersection ideal
equals their product and any equation in it has quadratic part
sum_{i,j} M_ij x_i y_j. The map from global sections to the
quadratic coefficient space is surjective by sufficiently high
twist of I_B and generation of its fiber at the crossing.
Invertible M is a nonempty open condition; impose it simultaneously
at the finitely many crossings. The nondegenerate Hessian makes
each crossing an ordinary double point. There are no other
singularities. The smooth-locus singular set is finite: it has
dimension zero by incidence genericity, and is constructible
of finite type. An open in the tuple space satisfies all these
conditions concurrently.

For high m the system gives a map separating points off B
(use a nonvanishing section of I_B((m-1)h) times sections of h).
Its image has dimension >=2. Irreducibility Bertini gives an
integral general D; R1 and S2 give normality because isolated
singularities have codimension >=3 in the hypersurface.
If s=0 no centers are needed and a smooth hyperplane suffices
for the rank-zero target below.

For every alpha in P with i_D^*alpha=0, the inclusion Z_i->D
implies integral_X alpha[Z_i]=0 for all i, hence
integral_X alpha z_i=0. Also h alpha=0 implies inherited
periods vanish. Consequently

    ker(i_D^*|P) subset P intersect A^ann.

Conversely, assuming only Hodge algebraicity in codimension p-1
on every smooth projective variety, ANY normal hyperplane
restriction vanishes on P intersect A^ann, by the resolved-cut
return in singular-hyperplane-universal-source.md: a nonzero
restriction has a nonzero pullback to a smooth projective
resolution (purity/weight comparison), and duality plus the
lower codimension algebraicity gives an actual detecting cycle.
Therefore for this SINGLE high-degree nodal D,

    ker(i_D^*|P) = P intersect A^ann.

Its rank is the dimension of the primitive projection of A
(the primitive pairing is nondegenerate by Hodge-Riemann).
With lower-codimension algebraicity, all primitive Hodge
directions on X are algebraic iff one ordinary-nodal
hypersurface has injective restriction on P. This strengthens
the previous integral-normal hyperplane criterion to simultaneous
sharp isolated nodal cuts in middle degree. It is not circular:
the construction of D uses only a finite actual basis of A,
not a purported basis of the target P. Maximal possible rank
exists but need not be the full Hodge dimension.

## 3. All dimensions: a controlled modification is sufficient

For 2p<=n put r=n-2p and let alpha=h^r gamma with gamma
primitive. Suppose an actual integral codimension-p subvariety
W has nonzero alpha-period; W need not be smooth. Embedded
resolution of W in X gives a succession of smooth-center
blowups pi:X'->X with smooth strict transform W' and isomorphism
over X minus W_sing. Resolve only the bad locus of the reduced
subvariety; the centers map into W_sing. Their dimensions in
the modified spaces need not be small, but their ORIGINAL images
have dimension <=n-p-1. For alpha of degree 2(n-p), restriction
to W_sing is zero by the real cohomological dimension bound.
Thus at each step the pullback of alpha restricts to zero on
the center, even if that center has a large exceptional fiber.

If b:B->Y is one blowup, E its exceptional divisor, beta the
current pullback of alpha and H a current ample class, then
b^*beta E=j_*(q^*(beta|center))=0. Hence, for suitable positive
integers a and b0 such that H'=a b^*H-b0 E is ample,

    b^*beta H'=a b^*(beta H)-b0 b^*beta E=0.

Starting with alpha h=0, the final pullback alpha'=pi^*alpha
remains complementary primitive for a genuine ample polarization
on X'. It is nonzero by projection formula and birational degree
one. The strict transform has
integral_(W') alpha'=integral_W alpha !=0.
Choose a very ample power H' and take a general high-multiple
hyperplane D' through W'. The normal derivative is a section
of the rank-p conormal twist on W', transverse to zero. Its
zero locus S is smooth of dimension n-2p, nonempty (otherwise
D' smooth cannot detect alpha'); locally the equation is
sum_i u_i v_i=0 transverse to S. The split isotropic subbundle
given by W' implies trivial ruling orientation on each component.
Bertini gives smoothness away from W', integrality, and normality.
The restriction of alpha' to D' is nonzero because it has
nonzero period on W'. This is the minimal possible singular
dimension from the previous global defect budget.

Conversely if such a controlled modification and detecting D'
exist, the same resolved-cut return on X', under the all-variety
codimension-(p-1) algebraicity hypothesis, provides a genuine
codimension-p cycle on X' with nonzero alpha'-period. Its proper
pushforward to ORIGINAL X has nonzero alpha-period. No algebraic
inverse Lefschetz correspondence is used. Thus codimension
induction now has a sharp nodal criterion on controlled
modifications for all n>=2p. For p>n/2 the existing smooth
hyperplane return suffices. This equivalence does not construct
the detecting D' for an alpha annihilating the whole algebraic image.

## 4. Node-count audit and what it cannot certify

For one smooth middle center Z, the number N_Z(m) of nodes of
a general degree m hyperplane through Z is
integral_Z c_p(N^*_(Z/X) tensor O(mh)), exactly

    N_Z(m)=sum_(j=0)^p (-1)^j m^(p-j)
                       integral_Z h^(p-j)c_j(N_(Z/X)).

The leading coefficient is deg_h Z>0 and its constant
coefficient is (-1)^p integral_X [Z]^2 by self-intersection.
For [Z]=lambda z+q h^p with z primitive, this equals
(-1)^p (lambda^2 integral_X z^2 + q^2 integral_X h^(2p)).
The latter yields an exact interpolation check of the primitive
self-pairing of a known smooth center. With several transverse
centers in middle degree, each pairwise crossing is included as
one node, but is counted in both centers' normal derivative zero
sets; there are no triple crossings. Hence
N_D(m)=sum_i N_Zi(m)-sum_(i<j) integral_X [Z_i][Z_j].
For high m the polynomial formula gives the actual count.
This count is not the rank of the global defect: the connecting
map may discard local invariants, as the prior split-node
non-detection example proves.

## 5. Status / routes

Executed: purified K0 -> same-X smooth centers (in dimensions
n<=2p+1); simultaneous section transversality -> one sharp nodal
detector for all existing primitive algebraic directions (n=2p);
resolution transport -> sharp nodal test in arbitrary allowed
dimension. They use the native Newton/twist theorem, GST
period annihilator, minimal global defect, and already checked
strict correspondence compiler; the new Lean checks certify
the rank-stratum and primitive-polarization arithmetic only.
The classical algebraic geometry is a separate derivation.
The still unproved implication is producing an actual K0/
cycle center or detecting cut for a primitive alpha with zero
period on every actual algebraic cycle. No new axiom or target
definition is introduced.

Exact Wolfram check: on P^p x P^p the two transverse opposite fibers
Z_1,Z_2 have trivial normal bundles and intersection number one.
A general high-degree (m,m) cut containing their union has
N_D(m)=2 m^p-1. For p=2,3,4 and m=3 this is 17,53,161 respectively.
Polynomial interpolation from p+1 consecutive evaluations recovers
2 x^p-1 for p=2,...,10. See smooth-determinantal-nodal-check.wl.
The check is numerical/symbolic, not a universal source construction.

## 6. A single controlled modification detects the entire available primitive image in all n

This unifies sections 2 and 3, with no bound n<=2p+1.
Fix a finite basis of A modulo inherited classes in codimension p and
let W be the reduced union of all irreducible supports of its
representatives (discard repeated supports). Thus W is pure of
dimension n-p. Its singular locus, including pairwise intersections,
has dimension at most n-p-1. Resolve the embedded reduced W by a
single sequence of smooth blowups over W_sing, obtaining X' and a
smooth strict transform W' which is a disjoint union of the smooth
strict transforms of the irreducible components. The same map pi
and ample H' in section 3 work for EVERY alpha in the original
complementary primitive space, not only a selected target; this is
because the dimension vanishing on W_sing holds uniformly in that
whole degree. In particular pi^* identifies the original space
with a subspace of the complementary primitive space for H'.

Take one general high-multiple D' containing the disjoint W'.
At each component the normal derivative evaluation is surjective
and generic transverse; thus its zeros give disjoint smooth
transverse nodal strata of dimension r. If the available primitive
image has positive rank, at least one stratum is nonempty: otherwise
the smooth hyperplane would annihilate the entire transported
primitive space. If a component has no derivative zeros it supplies
no primitive detection under this polarization. The same Bertini
conditions of section 3 ensure D' integral normal.

The restrictions to the W' components yield every original basis
period by proper pushforward. Consequently the map

    P -> H^(2n-2p)(D',Q), alpha |-> i'^* pi^* alpha

has kernel contained in P intersect A^ann, for the ORIGINAL A.
Assuming codimension-(p-1) Hodge algebraicity on all smooth projective
varieties, the opposite containment follows by the resolved-cut
return on X' and proper push to X. Hence its rank is exactly the
dimension of the original primitive projection of A. This is an
all-n simultaneous sharp nodal criterion for original algebraicity:
under the lower-codimension assumption, existence of a single such
modification and cut with injective restriction on P is equivalent
to full primitive algebraicity on original X. Every actual detected
direction is returned by proper pushforward; no substitute carrier
is accepted by the GST word compiler.

Note on scopes: GSTUniversalResolvedSupportHodge.lean houses the
existing Newton theorem in namespace
GSTUniversalResolvedSupportHodge.GSTNativeSmoothIncidenceCenter.
The new geometry above uses that native arithmetic, not a formal
Mathlib implementation of embedded resolution or the conormal
Bertini argument.
