# Weak universal GST, actual residual amplification, and odd-tensor majority

The original public GSTHypothesis is not redefined. Three different
statements are separated:

1. A genuinely weaker universal numerical-sector fold, proved.
2. A coarse rank-defect condition on an auxiliary connected chart which
   is enough to force the original source condition.
3. A finite odd-tensor majority condition which is also enough to force
   original primitive source existence, without matching ANY individual
   primitive target on the original variety.

The owner matching-wave, permanent reserve, finite strict compiler,
and tensor D-fold results are used with their existing geometric
comparison hypotheses. No new universal source axiom is introduced.

## 1. Unconditional weakened universal: GST on the numerical sector

For a smooth projective complex X of dimension n, let A=CH^p(X)_Q
and B=CH^(n-p)(X)_Q (equivalently use the rational native cycle
modules). Define the actual bilinear intersection pairing
    P(z,w)=deg(z·w).
Define the numerical signature space V=im(P:A→B*).
It is A modulo the radical of this pairing. This is finite dimensional:
P factors through the finite-dimensional canonical Betti space H^(2p).
This conclusion does NOT need equality of homological and numerical
equivalence.

On V the pairing with actual complementary cycles is nondegenerate
on the V side by its definition as a subspace of B*. Every linear
functional on finite dimensional V is evaluation at some w∈B:
the injection V→B* has a surjective transpose B→V*.
Thus for a basis e_0,...,e_(d-1) of V choose actual source cycles
z_i with signature e_i, and actual complementary probes w_i giving
the dual coordinate functionals.

The native rank-one fold is
    R_(z,w)(a)=deg(a·w) z.
It has the exact numerical commuting square. Define the actual single
word and seed
    T=Σ_(i=0)^(d-2) R_(z_(i+1),w_i),  seed=z_0.
Its successive numerical signatures are e_0,e_1,...,e_(d-1).
For the zero numerical chart take the zero word and seed.
This proves one native cyclic fold on EVERY numerical sector.

The original strict geometry is also available here: the strict
rank-one compiler in universal-strict-converse.md constructs each
R_(z,w) by a rational sum of individually realized finite closed
correspondences, using globally generated Chern-class probes and
collision recycling. It requires the actual z,w, not a Hodge-inverse,
and they are actual cycles by the numerical basis selection. Therefore
the geometric mathematical theorem has exactly one strict word,
with full cyclic orbit on the numerical quotient. The Lean module
GSTOwnerNumericalVisibleFold proves the underlying algebra and full
quantification, not the scheme-level instantiation of the compiler.

**This is a weakened universal theorem, not the original GSTHypothesis.**
The quotient forgets numerical radicals and Hodge directions outside
the algebraic source image.

### Exact upgrade criterion

Let W be the entire rational Hodge space of weight p. The readout
P factors as read.comp cl, through the actual cycle-class map
cl:A→W. Hence
    dim V ≤ dim im(cl) ≤ dim W.
If a lower bound dim V ≥ dim W is proved, then the two inequalities
are equalities and the actual class map is surjective on the original
X. No other source assumption is needed. The Lean theorem
numerical_rank_forces_full_source proves this implication for any
finite Hodge space. At all weights the existing strict compiler then
gives the original GST hypothesis mathematically. The numerical
rank lower bound is not known universally.

## 2. Connected primitive padding: amplify every unknown original defect

Fix any smooth projective connected even-dimensional X, dim X=2p,
and ample h. Let W_X be its rational primitive middle Hodge space
and A_X the subspace of actual primitive algebraic middle classes.
Write δ(X)=dim(W_X/A_X). The signed primitive intersection form on
W_X is positive definite, so the rank of the intersection pairing on
A_X is exactly dim A_X; it can be computed from algebraic probes
without any standard-conjecture assumption.

The owner's prior rank-two matching-wave construction gives explicit
primitive cycles on S=(P^1)^4. Write x_i for the four divisor
coordinates, x_i^2=0, and set
    u=(x_1-x_2)(x_3-x_4),
    v=(x_1-x_3)(x_2-x_4),
    d_0=(2u-v)/6,
    d_1=(2v-u)/6.
Both u,v are primitive for H=x_1+x_2+x_3+x_4 by the owner
square-zero matching-wave identities. The intersection computation
is Gram [[4,2],[2,4]], so d_0,d_1 are their actual algebraic duals.

For r≥0 form S^r and the 2^r actual primitive middle tags
    t_ε=⊠_{j=1}^r (u if ε_j=0 else v),
    d_ε=⊠_{j=1}^r d_(ε_j),
where ε is a binary cardinal address. Each is primitive because
the product polarization acts as a sum of slot polarizations.
The exact tag pairing is ∫ t_ε d_η=δ_(ε,η).
The original X remains unchanged as a factor of the connected
smooth projective Y=X×S^r.

Define actual geometric embedding and readout
    E_ε(α)=α⊠t_ε,
    R_η(β)=pr_X*(β·pr_S^*d_η).
If α is primitive then E_ε α is primitive on Y. If β is primitive
on Y, then
    h R_η(β) = pr_X*[(h_X+h_S)β d_η - β h_S d_η]=0,
so R_η β is primitive on X. Both maps preserve actual algebraic
sources by exterior products, multiplication and proper push.
The exact comparison gives
    R_η E_ε = δ_(ε,η) id.
On the quotient residual spaces we therefore have an injection
    ⊕_(ε∈{0,1}^r) (W_X/A_X) → W_Y/A_Y,
since reading each coordinate of a vanishing combination recovers
the original coordinate modulo actual sources. In particular
    δ(X×(P^1)^(4r)) ≥ 2^r δ(X).
No geometric source for any missing original class was assumed to
prove this amplification.

**Coarse-defect forcing theorem:** it suffices, for every connected
even-dimensional X, to find JUST ONE r with
    δ(X×(P^1)^(4r)) < 2^r.
Then δ(X)=0 by integrality. Thus a universal finite bound (even a
bound depending on X but not r), a polynomial bound in r, or any
sub-2^r growth bound along this connected padding tower, would prove
the original primitive source theorem; the branch primitive-middle
reduction and strict compiler then give universal GST. In particular
a universal bound δ≤1, allowing a missing direction on EVERY chart,
would force all charts to be fully sourced after the first padding.

The proof of the injection and the coarse-defect theorem is in
GSTOwnerDefectAmplification. The new forcing condition is an
algebraic-rank estimate, not a demand to match a particular α,
but the estimate has NOT been proved for all X. It cannot be
inferred from finite rank at each level separately.

Using all of the owner's noncrossing matching tags instead of the
two-slot blocks improves the growth factor to the Catalan number
C_r on (P^1)^(2r). The binary construction above is already
sufficient and gives its exact duals without a basis theorem.

## 3. Odd tensor majority: one finite counting test for an original source

Fix W=W_X, d=dim W, and any positive odd integer k. Let L_k be the
subspace of W^(⊗k) whose **entire** class on X^k is a native
rational algebraic cycle of codimension kp. No arbitrary Künneth
projection is used. It is enough to independently construct ANY
finite family spanning a subspace L⊂L_k of rank

    2 dim L > d^k + (d-2)^k,                  (★)

for d≥2. The required family has no prescribed target tensors
and no desired coordinate basis. (For d=1, a single nonzero odd
pure tensor suffices by repeated nondegenerate contractions.)

Here is the proof. Pick an actual basis of L. Its joint slot
support U⊂W, as defined in the owner's native tensor D-fold note,
cannot be proper: otherwise dim L≤(d-1)^k, and
2(d-1)^k ≤ d^k+(d-2)^k by convexity of the integer power.
Thus U=W. The owner's self-generated Gram fold makes the inverse
metric tensor C_W an actual algebraic tensor, without assuming
an algebraic Hodge projector. The owner's tensor-network fixed
space theorem identifies the space of native one-leg outputs
with the fixed subspace of the compact real orthogonal stabilizer
G of the chosen actual tensor basis. We prove that G is trivial.

Take g∈G. Its complexification is diagonalizable because g is
real orthogonal for the positive primitive pairing. Its eigenvalues,
counted with multiplicities, are λ_1,...,λ_d. If g is scalar it is
+I or -I; -I fixes no nonzero odd tensor, impossible since L≠0.
If g is nonscalar choose two distinct eigenvalue labels a,b.
The eigenspace of g^(⊗k) for eigenvalue 1 is counted by length-k
eigenvalue words with product 1, counting label multiplicities.

There are (d-2)^k words using neither a nor b. On all other
words, swap a↔b at the first occurrence of either. This involution
has no fixed words and changes the product by λ_a/λ_b or its
inverse. Thus at most one word from each pair can have product 1.
The fixed eigenspace therefore has dimension at most

    (d^k+(d-2)^k)/2.

But L⊗C is contained in that eigenspace and violates this bound.
Thus no nonidentity orthogonal transformation can fix L.
By the prior finite tensor-network theorem all W has actual
native one-leg representatives. Finite rational rank extracts
a finite source frame. This is genuine original-X source birth
from a single higher-power counting witness; not a linear
orbit assuming a seed in each primitive direction.

For k=1 the threshold is d-1, hence the original source demand.
For k=3 the threshold is only (d³+(d-2)³)/2, and for large odd k
the required fraction tends to 1/2. The loss of half is sharp:
a reflection in one unknown direction fixes exactly
(d^k+(d-2)^k)/2 words at odd k. Therefore one cannot replace
the strict > sign by ≥ in this criterion.

The original source problem is now also equivalent to proving
(★) on every actual primitive middle Hodge chart, with ANY
odd k chosen separately on each chart. We do not assert such
a tensor rank lower bound universally. The cardinal majority
bound is formalized in GSTOwnerOddTensorMajority; the geometry
and orthogonal interpretation use the previously established
mathematical tensor-network construction.

## 4. Even weaker: no pure-tensor selection required

Let H be the full rational Hodge space in codimension kp on X^k,
let A be the actual algebraic source span, and let U=W_X^(⊗k)
be the pure primitive tensor subspace. We do NOT assume an actual
algebraic projector onto U. The elementary intersection-rank inequality
    dim(A∩U) ≥ dim U - (dim H - dim A)
is enough. Therefore define the whole-chart defect D=dim H-dim A.
If for any positive odd k and d≥2 we can prove merely
    2D < d^k - (d-2)^k,
then A∩U satisfies the strict majority inequality in §3. Its elements
have actual algebraic cycle representatives and their entire classes
are pure because they belong to the intersection. This supplies the
input without choosing or projecting a single target pure tensor.
An upper bound on D can use the numerical signature rank of ordinary
algebraic cycles on X^k, since that rank is at most dim A.
The intersection-rank implication is kernel-checked as
pure_majority_from_ambient_defect.

This is an alternative whole-chart criterion with an explicit allowed
defect that may be large, not a demand for complete source production
on the auxiliary variety. It is not known universally.

## 5. Complete ordinary tag charts and the primitive algebraic orbit

For the total graded rational Hodge space of X×(P^1)^N, the
squarefree coordinate monomials h_J give a complete Künneth basis
for the padding factor. Their complementary monomials are exact
dual tags. The embed/read maps split all coordinates and satisfy
Σ E_J R_J=id. They preserve actual cycles in both directions, with
the appropriate codimension shifts. Thus the entire total graded
source defect on the product is EXACTLY 2^N times the total
graded source defect on X, by the quotient direct sum. At a single
weight q the more precise formula is
    D_q(X×(P^1)^N)=Σ_(j=0)^N binom(N,j) D_(q-j)(X),
where out-of-range weights have zero defect. This follows from
the projective-factor Künneth decomposition and the actual
complementary-tag source return; it does not presume any Hodge
class on X is algebraic.
The exact same-space direct-sum rank formula is kernel-checked
as exact_defect_rank_of_complete_tags.

For the primitive middle algebraic sector A_X itself, the positive
signed primitive pairing has no radical. Hence §1's numerical fold
is a genuine cyclic orbit of the complete primitive algebraic
cohomology sector (not just a numerical quotient), using actual
primitive source cycles and actual primitive dual probes. This holds
for every original connected even-dimensional X. Its strict letters
on all Betti classes follow from the existing original-X compiler.
It need not span unknown primitive Hodge directions outside A_X.

## 6. Full visible operator supply and original Stage-2G bridge

In fact the numerical result supplies every endomorphism, not just
the successor. Given F:V→V and a basis e_i, choose z_i with signature
F(e_i), and choose actual complementary probes w_i dual to e_i.
Then the single finite signed word
    T_F = Σ_i R_(z_i,w_i)
satisfies signature(T_F(a))=F(signature(a)) for every native a.
This is kernel-checked as every_visible_operator_has_native_word.
It gives the whole operator algebra without assuming additional
geometric or source inputs beyond the actual finite pairing.

GSTOwnerNumericalStage2G applies the construction directly to the
existing HodgeBigradedBettiData.cycleClass on actual codimensionCycles.
The class map is restricted to the existing rationalHodgeSubspace,
using its ordinary Hodge compatibility; no new cycle carrier is
introduced. The numerical rank criterion yields the exact unchanged
BigradedBettiHodgeStatement. Its universal chartwise form requires rank
receipts on every weight and finite-dimensional genuine Hodge fibers.
The branch's geometric strict compiler supplies the subsequent
mathematical GST conclusion on actual canonical data. The abstract
Lean data do not automatically carry the geometric intersection
pairing or the actual strict comparison, so those are not silently
inserted into the Stage-2G record.

Extremal weights on connected varieties need only the fundamental or
point seed and zero word. If disconnected, componentwise words and
rational spectral shifts give the single global word, using the same
separate-spectrum argument as in the strict converse.

## 7. Optional two-chart tensor fusion

The cardinal majority bound also applies to an even positive arity
k. If a pure algebraic subspace in W^(⊗k) satisfies the strict majority
bound, it has full joint support and its orthogonal stabilizer is
contained in {+I,-I}; the central sign survives even arity. Any one
nonzero actual pure tensor of ANY odd arity, independent of the
majority family and without a specified target direction, eliminates
-I. The combined finite tensor network then has trivial stabilizer
and creates every original one-leg source. The same whole-chart
defect estimate as §4 can supply the even majority family.
This is a sufficient criterion, not a claim that the even majority
or odd tensor exists on every chart.

For example at d=3 the k=2 condition is rank ≥6 of 9 pure two-slot
directions, plus any nonzero odd tensor; or the single k=3 condition
is rank ≥15 of 27 pure three-slot directions. More generally a
primitive chart with even one missing source must, for every odd
k, have a missing pure-tensor fraction at least
    (1-(1-2/d)^k)/2.
This follows by contraposition and tends to 1/2 with increasing
odd k. These are explicit coarse thresholds for source creation.

## 8. Strongest single-chart reduction: all weights simultaneously

For any smooth projective X of complex dimension n (including odd n),
write D_p(X)=dim Hdg^p(X)-dim A_p(X) for all 0≤p≤n.
For any r≥0 create N=n+2r projective square-zero slots and the connected
auxiliary chart Y=X×(P^1)^N. Read its middle codimension q=n+r.
The complete independent squarefree tags and complementary readouts
in §5 give the exact graded-cardinal formula
    D_q(Y) = Σ_(p=0)^n binom(n+2r,n+r-p) D_p(X).
Every coefficient is at least binom(n+2r,r), by symmetry and
increase towards the middle of the cardinal row.
Consequently a *single* whole middle-space deficit estimate
    D_(n+r)(X×(P^1)^(n+2r)) < binom(n+2r,r)
forces D_p(X)=0 at every weight p, all at once.
It does not require a primitive projector, primitive detection
or identification of an original missing direction. One may use
an upper bound on D_q(Y) from numerical signature rank instead:

    rank_numerical(Y,q) > dim Hdg^q(Y) - binom(n+2r,r).

By the already-proved mathematical strict compiler this implies
the original GST hypothesis on X, not just its numerical version.
The bound permits a growing number of missing auxiliary directions.
For fixed n it grows exponentially with r; proving subexponential
middle deficit along this padding tower suffices. The rank estimate
itself is not known for arbitrary X. The exact heterogeneous grade
quotient splitting and balanced-binomial forcing arithmetic are
formalized in GSTOwnerGradedDefectAmplification.

The threshold can be increased when outer weights are already known.
If D_p(X)=0 for p<s or p>n-s, the same exact sum has only interior
terms. Each remaining coefficient is at least binom(n+2r,r+s).
Thus one may allow any auxiliary defect strictly smaller than
binom(n+2r,r+s), as formalized by all_weights_of_inner_shell_defect.
For genuine smooth projective X the extreme weights are already
source-complete, and the standard divisor theorem plus cup powers
of the polarization give codimensions 1 and n-1 as well. Hence s=2
is available for n≥4 (the lower dimensions are already covered).
This uses the ordinary known low-weight source theorems, not a
new assumption on unknown interior sources.

## 9. The permanent source constant Σ and its actual cohomology

Write E for the native word obtained from §6 by taking F=identity.
Every rank-one source/probe letter annihilates the numerical
radical, so every finite signed word of such letters does too.
Since signature(Ea)=signature(a), the difference Ea-a has zero
signature and E(Ea-a)=0. Therefore E²=E.
Define the permanent native reserve Σ=range(E).
Every native cycle decomposes as a=Ea+(a-Ea), with the first part
in Σ and the second numerically invisible. The restriction of
signature to Σ is bijective: surjective since signature E=signature,
and injective since E fixes Σ but annihilates invisible directions.
This is an actual subspace of native cycles, not an asserted
source subspace of arbitrary Hodge directions. Choice of a native
basis and dual probes fixes E; it is not asserted to be canonical
or independent of all geometric choices.

GSTOwnerNumericalVisibleFold.permanent_native_source_reserve
kernel-checks this entire idempotent construction. The exact
Stage-2G class map also admits the stronger algebraic-sector orbit
provided the readout is injective on its image alone, not the full
Hodge fiber. GSTOwnerVisibleAlgebraicOrbit identifies that image with
the numerical quotient and transports the cyclic word through
the same class map. GSTOwnerNumericalStage2G.stage2G_algebraic_sector_orbit
states the resulting exact equality with range(H.cycleClass p).
In primitive middle degree the genuine positive intersection
pairing makes the readout faithful on this algebraic image:
if a∈A_X has zero read against all primitive algebraic probes,
then it pairs to zero against itself and a=0. Thus the full
primitive algebraic-sector orbit is mathematically unconditional
on every original even-dimensional X.

There is also a polarized interpretation of the primitive tags.
The geometric readback against each tag is the adjoint of its
embedding under the signed primitive intersection pairings.
Since readback preserves actual sources, a vector in the
orthogonal residual of A_X maps into the orthogonal residual of
A_Y. Replacing v by v-u/2 gives orthogonal tags of norms 4 and 3;
their products have norms at least 3^r. For nonzero residual x,
the 2^r embedded residual vectors are orthogonal and each has
energy at least 3^r Q_X(x,x). This agrees with the existing
GSTPolarizedHodgeResidualEnergy Pythagorean decomposition.
It does not give a uniform energy bound on auxiliary charts:
the auxiliary polarization energy is allowed to grow. The exact
rank amplification above avoids that extra unproved physical
energy-budget comparison entirely.

The polarized inequality in §9 is also kernel-checked as
polarized_tag_energy_amplification. With the stated product
Gram and genuine adjoint comparisons the total energy of all tags
is at least 6^r Q_X(x,x).

## 10. Numerical defect gap on a single middle chart

Let Ndef(Y)=dim Hdg^q(Y)-rank_numerical(Y,q) for balanced Y in §8.
The algebraic deficit is at most Ndef(Y). If Ndef(Y) is below
the inner-shell threshold, all D_p(X) vanish by §8, hence the exact
convolution makes every middle Hodge class on Y algebraic. The
Poincare pairing restricted to the middle rational Hodge space is
perfect (use its polarized Lefschetz decomposition), so numerical
rank then equals full Hodge rank. In particular there is a gap:
    Ndef(Y)=0 OR Ndef(Y) ≥ binom(n+2r,r+s).
The Lean balanced_numerical_defect_gap theorem checks the
forcing arithmetic, with the final full-rank pairing implication
as an explicit premise. The mathematical genuine-data
instantiation is as above. There is still no universal upper bound
forcing the first alternative. The new criterion is a one-chart
numerical rank inequality instead of infinitely many individually
targeted algebraic-source requests.

## 11. The direct source-birth equation, not just a rank contradiction

For any original target x and m independent actual geometric tags
E_i, form the GST cardinal wave
    G_x(c)=Σ_i c_i E_i(x),  c∈Q^m.
It is defined on the Hodge chart before x is known to have a source.
Compose with the quotient map q_Y onto the auxiliary residual.
If dim residual(Y)<m, the linear map q_Y G_x cannot be injective.
Subtracting two colliding inputs gives c≠0 with G_x(c) in A_Y.
Take any coordinate i with c_i≠0. The actual dual-tag readout gives

    x = c_i^(-1) R_i(G_x(c)).

Choose an actual native representative Z of G_x(c), which exists
by its proved membership in A_Y. The same geometric readout on Z
gives the desired original cycle c_i^(-1) R_i(Z). This is the
explicit permanent-residual source-birth equation: the input is
a coarse source rank bound, not a target-specific auxiliary source.
It is formalized by direct_source_birth_of_tag_collision in
GSTOwnerDefectAmplification and uses no prior source on X.

For the balanced projective padding, apply this directly to the
binomial number of tags of degree n+r-p for a target at weight p.
The source recovery is defined by intersections with actual
complementary squarefree monomials and proper pushforward.
The shell bound is smaller than every such coefficient on the
unsolved weights, so it supplies the direct recovery operation
for every original target there. Universal validity of that
one auxiliary rank bound remains the precise unproved input.
