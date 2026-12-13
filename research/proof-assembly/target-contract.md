# GST hypothesis: one acceptance contract

Base integration commit: acebccbff47f3ec639e2a35e9d8a821614728439.
Only existing GST mathematics and deductions from it are admitted.
No twelve-cell seed, no surrogate carrier, no new geometric axioms.

**Current execution:** [owner-native source return](gst-owner-native-execution.md). The sections below recording classical-first trials are preserved as historical research, not authorization to substitute a different proof route.

**Current direct-source checkpoint (Dec 13):** the same owner radix
return now has three independently written actual geometric constructions.
[genuine component compression and overlap return](gst-codimension-compression-native-return.md)
proves codimension-two source algebraicity on quadratically embedded X of
geometric codimension <=4, even with an arbitrarily larger generator list,
and further rank-dependent cases. [Multi-equation D-fold](gst-multi-equation-dfold-native-return.md)
has adjustable auxiliary dimension n+2s, with an explicit integral
nonzero normal coefficient which can always be made a ternary unit.
[Ample pencil unit return](gst-ample-pencil-unit-return.md) improves the
s=1 construction to exact R T = -id. Under lower-codimension induction,
every hypothetical nonzero primitive residual survives in the single
H^1(U,R^(2p+1) f_* Q) channel of a specific projective pencil with known
algebraic even-degree smooth-fiber classes and algebraic nodal supports
in the needed degree. For p=2 the fiber and nodal laws require no
unresolved lower-codimension premise. Attack the actual marked
curve-variation cycle source there; the unit return and existing strict
compiler then return it to the unchanged original X. This is not a
universal source theorem or a closed GSTHypothesis term.

**Current marked source criterion:** [canonical variable normal function
and cardinal descent](gst-variable-normal-function-cardinal-source.md).
The constant-invariant contribution is excluded by weights on the
punctured projective line, so the actual class determines an independent
variable normal-function mark. Matching actual homologically trivial
fiber cycles (allowing integer scale and torsion) at uncountably many
parameters promotes them via relative Hilbert schemes, algebraic zero
loci and finite trace to one actual original-X cycle. The exact
one-charge precision alternative is k>v_3(A)+v_3(e)+v_3(t), for a
genuine family on a finite cover of degree e, scale A and the fixed
nonzero primitive charge t. Its two arithmetic lemmas are in the
existing GSTNativeWorldtraceSourceReturn.lean. Neither criterion
constructs the universal matching family; arbitrary finite-cover
torsion killing and continuous curve-level sources do not supply it.

## Exact implications, never interchangeable

| Gate | Exact declaration / required witness | Scope |
|---|---|---|
| G0 | Independently justified canonical `HodgeBigradedBettiData V` family | The Stage-2G structure alone permits arbitrary cycle-class maps. |
| G1 | `GSTHodgeSingleHypothesisConditional.NativeGSTSingleFoldOrbitLaw V H` | Every codimension p, one realized word and native seed whose orbit is cyclic. |
| G2 | `GSTHodgeProofSpine.GSTHypothesis data` | G1 for **every** smooth projective complex scheme V, same canonical family. |
| Landing | `GSTHodgeProofSpine.stage2G_of_GST data` | Proven implication G2 → Stage-2G. |
| Exact wording | `GSTHodgeProofSpine.closeFamily data` | Same G2 implies both elementwise rational algebraicity and finite rational combinations. |

Modus ponens is mandatory: once G2 is actually proved for G0, apply the
existing landing immediately. A theorem proving G2 for one model, or a
theorem with G2 as a premise, is not a proof of G2. No new definition of
GSTHypothesis is permitted in the active proof.

## Route tree

* Zero Hodge fiber: `GSTTriangularAt.native` supplies the zero-word case.
* Nonzero fiber: obtain a genuine same-X native seed and realized word.
  - Triangular route: nonzero successive pivots and coverage.
  - Readout route: same target, intertwining, surjectivity, source spanning.
  - Forward graph route: actual geometric graph, canonical degree comparison,
    actual native seed; spectral arithmetic then gives conditional cyclicity.
* Source birth: effective Chow return / controlled excess / integrable
  bundle. These are independent construction attempts, not assumptions
  that may be silently fed to the landing.

## New exact discriminator

For a realized word C, let O be the span of its actual orbit.
O is invariant and contains the seed. Conversely every invariant channel U
containing the seed contains O by induction and linear span closure.
Thus O = top iff no proper invariant seed channel exists. Use
`GSTHodgeOrbitFrontier.lean` to reject candidate words independent of finite rank.

For the existing three-channel [2+i] discriminator, the fold matrix in
the branch's ordered basis (ambient b, exceptional e, T e) is
`{{25,0,0},{0,0,-625},{0,1,-14}}`. Wolfram's exact determinant of the
three orbit columns of a general seed (a,b,c) is
`1600 a (b² - 14bc + 625c²) = 1600 a ((b-7c)² + 576c²)`.
Consequently a nonzero determinant over Q is equivalent to a ≠ 0 and
(b ≠ 0 or c ≠ 0). The explicit coordinate seeds (1,0,0), (0,1,0) and
(1,1,0) have ranks 1, 2 and 3. The arithmetic companion is
`GSTWeilSeedDiscriminator.lean`; this computation does not construct
an algebraic cycle realizing the mixed seed.

The pinned Lean toolchain has now checked `exceptional_pair_spans`,
`mixed_channel_cover`, and `span_of_arbitrary_mixed_weil_seed`.
For x=b e+c Te, the exact two-channel inversion is
```
d = b²−14bc+625c²
d e  = (b−14c)x − c Tx
d Te = b Tx + 625c x
```
When (b,c) ≠ (0,0), d is nonzero, so no particular exceptional basis
vector must be realized as a native seed. The original-X forward graph
adapter `forwardGraph_weight_discharge_mixed_seed` takes any such actual
mixed seed, with the existing canonical degree comparison; it is in CI.
This narrows the required geometric construction to finding any
nonzero exceptional component in an actual source on this fourfold.
It does not supply the source or extend the three-channel block to all X.

The graph has two disconnected invariant blocks. No number of iterations
of the same block-diagonal fold creates an exceptional component from
an ambient seed. Attack the source birth directly rather than repeating
rank computations.

## Verification

One active import cone; diagnostic library checked separately. Historical
files are retained with stable import paths and classified by the generated
inventory. Green CI for the conditional spine or diagnostics is not an
unconditional theorem certificate. For completion require a closed Lean
term of exactly `GSTHypothesis data` for the justified canonical family,
plus the landing and its axiom receipt.

## Finite period-error return

`GSTHodgeOrbitFrontier.lean` also contains the finite error-budget route.
For a genuine Hodge basis of n directions, actual source classes spanning
a subspace U need only have coordinate errors bounded by epsilon with
n*epsilon < 1; the existing GST separator then proves U = top.
Taking U to be the orbit span gives precisely IsKrylovCyclic; taking it
to be the full native image gives native Hodge representatives without
the extra single-word conclusion. See [the derivation](finite-period-error-return.md).
The actual-X source/orbit family must still be constructed; arithmetic
approximation on a synthetic carrier is not accepted.

The quotient upgrade only tests the missing residual dimension r after
removing an already reached subspace W. With actual sources in U,
coordinate error epsilon and r*epsilon < 1 in the quotient, the entire
original fiber is U: lift the quotient cover and add W. This is not a
change to the acceptance contract.

## Owner-authorized classical–GST phase

Historical phase: classical mathematics was authorized alongside GST.
As of the owner correction on 2026-12-08, the active route returns to
owner GST definitions and deductions first; classical mathematics is
allowed only in direct support of a native geometric step. The historical
classical notes remain preserved but are not the active proof program.
The exact original individually realized word type and GST target declarations are unchanged. See
[classical finite determinantal fold](classical-finite-determinantal-fold.md)
and [classical Weil graph closure](classical-weil-graph.md).
The corrected aggregate category is NOT substituted for the original
strict target, and scoped classical algebraicity is NOT universal source birth.

## Classical graph representation and strict fibration phase

The prior classical-Weil assembly is Lean-green (run 47580014014).
[classical-graph-representation-fold.md](classical-graph-representation-fold.md)
proves original strict-word mathematics for all powers of full-symplectic
abelian varieties and all CM elliptic powers, and gives the special-unitary
extension with independently supplied Weil source. It uses genuine
isogeny graphs, the classical invariant decomposition, and one cyclic
GST fold with native seed. The abstract Lean word compiler is in
GSTHodgeOrbitFrontier.lean. [strict-fibration-readout.md](strict-fibration-readout.md)
gives an independent exact reduced-fiber rank-one correspondence for
actual morphisms X -> P^(n-p), with no multiplicity correction. Neither
asserts a universal primitive source on arbitrary X.

[CM Hilbert-basis source reduction](cm-hilbert-basis-source-reduction.md)
further proves a finite characterization of all powers of a fixed
simple CM abelian variety: only the indecomposable nonnegative
relations of its actual Hodge-group characters require primitive
geometric sources. The finite source test is equivalent to the
original strict GST law on those powers, with a bounded rational
graph-word search once those sources exist.


## Corank-one probe compilation in the original graph category

[The strict plane-blowup pencil fold](strict-plane-blowup-pencil-fold.md)
closes every weight of the original GST law on the blowup of P² at any
finite set of distinct points. A last channel in the common kernel of
the probes needs no own readout. Every letter is the graph of an actual
morphism factoring through its resolved pencil, including the signed
last-channel combination. The Lean companion checks the successor and
span implications, not the geometric instantiation. The common-kernel
rank bound rules out the same pencil-plus-scalar lane at corank ≥ 2;
the all-variety primitive source and strict realization remain open.

## Same-X GST calibration concentration return

[The Siu concentration return](gst-siu-concentration-return.md)
identifies exactly which mass of a calibrated limit is captured by
O(r^(-2m)) metric balls of radius r, for m=dim X−p. This permits
unbounded normalizing denominators if the concentrated mass suffices
to retain a missing primitive period; no integrality of the limit
is assumed. The equidistributed P¹×P¹ fibers show zero defect and
exact normalized class do not force concentration. The next source
test is a uniform lower normalized mass density on controlled
same-X residual branches at arbitrarily small fixed scales.


## Strict realization of deficient fibers

[The homogeneous padding theorem](strict-homogeneous-multiplicity-realization.md)
replaces a whole finite-flat weighted push/pull action by one original
individually realized left-finite letter. Weight layers are closed,
right translations make collisions finite, and actual added points
repair the remaining exceptional fibers. With the earlier determinantal
construction this proves the strict GST converse to rational Hodge
algebraicity for each abelian variety, and unconditional strict GST
for all abelian fourfolds using Markman. This does not supply unknown
sources on arbitrary X. In a separate nonhomogeneous test,
[curve padding](strict-curve-fiber-padding.md) gives every power of a
curve with full symplectic Hodge group and a genuine graph-only
multiplicity obstruction in weight 2 on C^6. The Lean companion verifies
the arithmetic and projector equations, not the classical geometry.


## Arbitrary-X strict converse

[Projective collision recycling](universal-strict-converse.md) closes
the per-letter obstruction for algebraic rank-one operators on ANY
smooth projective X. Work over an auxiliary P^(dim X−p), recycle
reduced overlaps as closed carriers of strictly decreasing dimension,
and base change the final carrier to the actual target subvariety.
This is a mathematical proof of the converse to the original GST
implication for canonical data: within the exact original geometric
word category all-weight GST is equivalent to rational Hodge
algebraicity. The compiler recurrence is Lean checked; the
classical geometry is not yet formalized. Treat the universal primitive
source construction as the central open mathematical step, not
ramification or the inability to find a cyclic graph.

[The primitive-middle reduction](primitive-middle-source-reduction.md)
specifies an alternating Lefschetz lift on X×P^(n−2p): the sum is
middle-primitive, and proper projection returns the original class.
Thus the remaining universal source theorem need only be attacked
in primitive middle degree of even-dimensional varieties; its
solution yields actual sources back on X before GST word assembly.

## Actual middle sources from supported low Chow groups

[The small-Chow support construction](small-chow-middle-source.md)
gives actual original-X primitive sources via a two-sided diagonal
decomposition, and yields the strict GST law for every smooth cubic
sixfold and eightfold using established low Chow results. The
eightfold covering input is independently checked by an exact
Grassmannian degree calculation. The new test also works for a
verified self-transpose symmetry idempotent with supported low Chow
image, without requiring small Chow groups on the complementary
sector. Smooth ample complete-intersection support cannot detect
a primitive middle class. Next: a special support with new divisors
on its resolution, or an independently supported symmetry sector.

## Special-cut source rejection test

[The special-cut defect audit](gst-special-cut-defect.md) proves that a
general high-degree cut through known smooth centers adds only those
imposed classes, besides the inherited classes. In codimension p−1,
isolated nodes cannot contribute Weil-divisor defects when p≥3; the
relevant local model is a transverse threefold node along a
(p−2)-dimensional stratum. Even that local defect does not force a
new global primitive period. The cubic fourfold plane gives a positive
controlled benchmark (four nodes, square 8/3). The next independent
geometric input is a genuinely new global divisor, not more
generic cuts through already known ambient centers.

## Orthogonal K3 primitive determinant source
[The K3 single-channel theorem](k3-orthogonal-determinant-source.md)
reduces all powers of a K3 surface with transcendental Hodge group
SO(T,q) to one genuine primitive middle determinant class on S^dim T.
An actual cycle with nonzero determinant period suffices: the algebraic
transcendental and alternating projectors extract the source. Pairing
tensors generate every O-invariant channel, but reflection sign proves
they cannot generate the exceptional SO channel. All powers below dim T
are settled under the explicit group hypothesis, and an actual finite
Kummer quotient transfers all-power algebraicity from the solved abelian
families. The remaining determinant period on arbitrary such K3 is not
constructed and is not a substitute for the general source problem.

The same K3 determinant note §10 upgrades the October Hilbert-incidence
source theorem from lengths n<d to the sharp triangular range
n<d(d+1)/2, d=rank T: symmetrization of equal-sized partition blocks
kills every determinant tensor until d distinct sizes are available.
For Picard rank one with the specified SO Hodge group this gives
every length n<=230 rather than n<=20, in all codimensions. At and
above length 231 the all-weight GST law on each Hilbert scheme is
equivalent to the one determinant source, via the distinct-parts
incidence summand. This is a strict scope improvement, not universal
primitive source existence.

The product extension uses the sum of independent partition-block
budgets floor((sqrt(8n_i+1)-1)/2) across factors. Below d, all
weights are algebraic; at or above d, each selected distinct-size
incidence summand extracts the same determinant source.
Proof-spine repair a685332 was CI-green (run 47598253867), including
the seven newly registered Dot diagnostic modules. The next commit
adds the rational sign separation, line extraction and triangular
budget lemmas to that diagnostic lane; their own CI must be checked
separately. The full classical K3 geometry remains mathematical
rather than formally implemented in Lean.


## Sharp nodal completion through purified K0

[smooth-determinantal-nodal-completion.md](smooth-determinantal-nodal-completion.md) proves smooth effective source replacement in middle and near-middle degrees for an existing algebraic direction, simultaneous sharp isolated nodal cuts on middle-degree X, and one controlled modification with a sharp nodal cut detecting the entire available original primitive image in arbitrary dimension. The exact final universal source-existence implication is unchanged. Lean run 47611153472 verifies the five GSTSharpNodalCompletion diagnostics and original landing; the classical geometry is documented separately.

## Ample cyclic cover audit

[The ample-cover trace barrier](ample-cover-source-barrier.md) shows why
moving middle-degree classes from smooth cyclic covers, or towers of
such covers, cannot give a new original primitive class by multiplication
and trace. Base defect is a direct summand of cover defect. The owner
Chow-square head d2a2c391 was also checked: its green universal Clay
bridge explicitly takes the full GST orbit law as an input. The next
cover test would need genuine low-degree moving ramification or an
independently constructed non-equivariant correspondence.


## Actual incidence sources at quadric discriminant strata

[The discriminant source theorem](quadric-discriminant-source.md) proves
an exact algebraic-map-induced cohomology decomposition for smooth
quadric total spaces with ordinary diagonal simple-normal-crossing
degenerations of every allowed corank. A maximal plane over a codimension-k
stratum has normal top Chern period (-1)^l 2^(k-1), l=(r+k)/2; every
extra stalk is hit, and the anti-invariant resolved ruling cover has
zero stalk at its deeper boundary by the connected torus action.
This proves all-weight strict GST mathematically for these fibrations
when dim B<=3, and extracts unconditional deep-stratum sources when
k>=dim B-3. The algebraic adjoint plus finite Cayley-Hamilton return
also proves the exact converse to the coefficient criterion. Rational
source existence on an arbitrary base remains the original question.
Wolfram checked 42 exact coefficient/determinant pairs. Classical
geometry is not Lean-formalized; the existing implication is unchanged.


## Universal relative monodromy and noncircular middle-to-all source spread

[The all-X relative thimble control](universal-affine-thimble-control.md)
proves compact-pair thimbles span the whole primitive extension,
full affine symplectic monodromy modulo every sufficiently large prime,
and the exact relative rational GST word algebra Q Id + Hom(V,E), with
rank-one endpoint words of length at most one plus the graph diameter.
The same-X local affine fixed-point obstruction detects a singular
hyperplane; fixed-degree integral constructibility permits modular
localization tests to return a rational detector. A non-Hodge primitive
counterexample rejects a purely topological global-to-local inference;
nonzero pure translations also fail the fixed-smooth-pair MHS type check.
Section 10 proves genuine middle-to-all source spread through linear
projection and exact exceptional cancellation. Therefore middle
localization for rational Hodge classes in every even dimension would
suffice by NONCIRCULAR codimension induction, without any algebraic inverse
to hard Lefschetz or larger-dimensional projective carry. The unresolved
mathematical step is Hodge-aware localization of global relative control
on a singular member, not rank or arbitrary-dimensional source transport.
Wolfram computed exact affine group orders in three fixtures. Four new
Lean diagnostics in GSTSpecialCutDefectBudget (GSTRelativeThimbleControl)
check path normalization and exceptional-power cancellation; verify CI
on the matching revision, rather than interpreting them as geometric proof.


## Nodal local variation rank and long modular packets

[The local rank continuation](gst-nodal-localization-rank.md) proves
that the invariant-lift obstruction is the restriction to P intersect
sum im(g-I), exactly the detector image for ordinary-nodal fibers.
It gives a simultaneous finite-field fixed-point count for every
primitive Hodge coefficient. For any degree-m nodal divisor in a
very ample embedding, every set of fewer than m/2 vanishing cycles
is independent, by perturbing to a cut with only those nodes and
using ample strict-transform Lefschetz. Hence all nonzero local
relations have support >= ceil(m/2). The full global modular affine
monodromy realizes transported meridians with long circuits of
any required Hodge rank, meeting that bound and with identity
primitive evaluation matrix. This is not simultaneous localization
on one singular member. A detector must also have a nonample strict
transform and a high-multiplicity incidence center. The new geometry
is mathematical; the previous green Lean proof spine is unchanged.


## Quadratic spectral anchor and coniveau-one detector

[The quadratic anchor continuation](gst-quadratic-spectral-anchor.md)
proves an exact nonsplit scalar-square certificate equivalent to actual
prescribed-class Chow realization on arbitrary X. The external P^n
anchor recovers alpha from the nonlinear finite double-cover trace,
without selecting an analytic sheet as an algebraic cycle. Coupled
polynomial spectral factors give the same certificate by CRT; automatic
companion/dilation constructions have trivial eigenspace and fail.
The one-function quadratic world's anti-cohomology image is exactly the
support kernel of the chosen (possibly singular) divisor. Via pure
Hodge dimension descent, even an arbitrary topological anti-class
with nonzero polarization coupling to a missing Hodge residual suffices
inductively; codimension two requires only Lefschetz (1,1). The universal
existence of such a divisor detector or the algebraic scalar-square
certificate is not proved. The actual-GST target and implication are
unchanged. Lean arithmetic `quadratic_anchor_exact` and
`quadratic_anchor_normalized` in `GSTNativeEffectiveChowBudget.lean`
were verified at 220e7d34a8c8087d71970a8bddae29e333965602, workflow
47668166936, with only standard axioms; this checks the trace readout,
not the geometric existence. Wolfram verifies the two symbolic matrix
fixtures and exact anchor coefficient.


## Stable base locus localization and polynomial detector complexity

[The stable-base continuation](gst-stable-base-locus-localization.md)
establishes a free-divisor restriction kernel for all globally generated
line bundles, then identifies the restriction kernel of a smooth divisor
on classes killed by its Chern class with the restriction kernel of every
power's base locus. Applied to nodal special cuts, the actual center is
the image of the stable base of the double-point system. It gives direct
cycle extraction in minimal support dimension, a target-bearing null
center in the nef-and-big case, asymptotic recovery of any prescribed
smooth middle-dimensional center, and polynomial lower bounds for
target-bearing packets via tangent spans and powers of simpler sections.
Arbitrary singularities admit a joint kernel formula with the singular
locus and the resolution valuation ideal. No universal existence of these
detectors is claimed. The original GST hypothesis and implication remain
unchanged. Companion Wolfram checks validate exact finite formulas;
three new Lean diagnostics check rank capacity and density arithmetic,
not the geometric theorems.



## Corrected middle detector and smooth degeneracy-source construction

[The corrected continuation](gst-smooth-degeneracy-source.md) records
the P^1 x P^1 counterexample to an unrestricted integral nodal target.
Require p>=2 for integral middle-dimensional cuts; for p=1, reducible
cuts give every primitive Hodge target, with an explicit all-power
stable base recovery, and Lefschetz (1,1) already covers the case.
For n<=2p+1 the rational codimension-p Chow group is spanned by smooth
integral degeneracy loci of globally generated bundles, proved using
virtual Chern interpolation and avoidance of the next rank stratum.
Thus on original X of dimension 2p, p>=2, nonzero algebraic pairing
with a primitive target is equivalent to a nonzero period on an
integral nodal cut's exactly p-dimensional stable base image. This
removes the prior smooth-center restriction on known algebraic source
classes and provides detectors for all primitive algebraic directions.
It does not produce an algebraic bundle for every unknown primitive
Hodge residual. The actual GST target and original implication are
unchanged; the universal existence question is now restricted correctly.


The same continuation proves a uniform diagonal tensor detector on
X x X, and the stronger simultaneous recovery theorem on original X:
one integral nodal cut in every sufficiently high degree recovers a
transversely intersecting union of smooth degeneracy-source centers
whose classes span the whole algebraic middle cohomology. Its exact
kernel on the primitive space is the algebraic annihilator. Thus
the maximal minimal-center detector rank equals the actual algebraic
pairing rank. The diagonal tensor norm alone cannot remove this
annihilator by factorwise algebraic contractions.


## Signed local word compression, higher singularities, and moving-fiber sources

[Signed local words](gst-signed-local-word.md) show every vector in the
actual nodal relation space is replayed by one signed integer local
monodromy word, whereas each positive holomorphic smoothing arc has
an invariant lift over Q for every target. The exact diagonal-radical
criterion governs all-target rank of an individual word; a long-circuit
countermodel rules out automatic simultaneous compression. Lean checks
signed coefficient replay and positive weighted kernel, both green at
0702c7ae (run 47700128244), with only standard axioms.

[Ordinary multiple points](gst-ordinary-multiple-point-source.md) extend
the exact period kernel to primitive tangent-cone extension spaces.
An explicit curve-fibration construction on every X gives unbounded
rational Tate rank of the actual globally extending space but zero
original primitive period rank. The positive general fibration theorem
returns a genuine Chow cycle whenever the lower-dimensional Gysin
pushforward of alpha is nonzero, using only lower codimension Hodge
algebraicity. It does not infer nonzero pushforward from extension rank.

[Birational moving fibers](gst-birational-moving-fiber-source.md) give
an exact alternative source contract: an actual algebraic primitive
period is equivalent to one dominant rational map X to P^p whose
general moving fiber has nonzero period. Every globally generated
Chern probe reduces to rank <=2p and is the exact Chow push of a
rank-p kernel incidence on a smooth birational modification. The
cofactor determinants define a direct map on original X, with smooth
general fiber closure of class c_p(E). The base-ideal formula is
(-1)^p <alpha,mu_* E^p>; blowing up any existing integral codimension-p
source returns an ample-shifted moving fiber with its negative
primitive period. These are positive geometric constructions for
existing sources, not universal existence on the residual annihilator.
The new classical geometry is not kernel formalized; exact Wolfram
coefficient and matrix fixtures test the arithmetic only. The original
GSTHypothesis, target quantifiers, and proved implication are unchanged.

## Atlas execution: relative Gram and effective base-excess

The H01/H02/H08 execution round has derived three geometric upgrades and
one rational diagnostic, without altering G0/G1/G2:

* [Relative Gram and field-generic source descent](gst-relative-gram-source-specialization.md):
  one k-generic source-bearing fiber replaces the former uncountable
  profile assumption. A finite marked cover realizes the generic algebraic
  frame by actual relative cycles. The Gram trace avoids signed monodromy
  cancellation; simple monodromy blocks require only one nonzero generic
  detector. The exact multiplicity test is in §8.
* [Effective base-excess specialization](gst-base-excess-specialization.md):
  the difference between limiting and special moving cycles is an actual
  effective captured base cycle, with local Samuel multiplicities and an
  exact primitive period identity. Vandermonde systems realize the period
  jump uniformly on P^p × P^p in every middle dimension.
* GSTRelativeGramTrace.lean: finite rational weighted-trace readout,
  Gram kernel and native source combination. Independent diagnostic;
  it does not assert construction of relative Hilbert schemes or
  a source on a fiber with no known detector.

The source-existence test in an arbitrary family is now a generic
nonzero period or the indicated monodromy-block seed test. On a fixed X
it is a nonzero primitive period of the effective captured cycle.
Neither a positive degree nor a nonzero generic algebraic rank is
sufficient unless the rank sees the prescribed residual. No universal
source existence or new geometric axiom is asserted in this round.

Further atlas execution:
[uniform family source budget](gst-relative-source-budget.md) derives
bounded integral detector degree, fixed moving-system degree, and
lattice-denominator return from a dominant Hilbert profile.
[Prime-degree Fermat graph closure](gst-fermat-prime-degree-graph-closure.md)
extends the owner's cubic plane Fourier source to all prime degrees
and degree four using classical Dirichlet nonvanishing and actual
diagonal graphs. It supplies a mathematical canonical-data original
GST word on that explicitly scoped family. Composite-degree maximal
plane deficiency is measured by an exact Galois imbalance matrix;
it is not a failure of Hodge algebraicity.

[Balanced product return](gst-fermat-balanced-product-return.md)
and [exact conformal cone certificate](gst-fermat-conformal-cone-certificate.md)
give all-dimensional Hodge-source construction and the strict
native diagonal graph word on Fermat hypersurfaces of degrees
4,6,8,9,10,12,14,15,16,18,20,21,22,27 and every prime degree.
Degree 25 is a proved obstruction to the balanced-triple
criterion, not a Hodge counterexample.

[Universal symmetric-cover return](gst-universal-symmetric-cover-return.md)
constructs, for every smooth connected projective X of even
dimension, an auxiliary actual S_N Galois closure resolution
with a primitive Std ⊗ P_X block. Exact graph matrix units,
pull–push coefficients, and Gram-weighted original-X transfer
are proved mathematically. The geometry is not yet formalized
in Lean. The graph algebra does not fill the independent
multiplicity space; the original universal GST source gate is open.
Section 7 of that note additionally constructs an actual
target-independent graph-minus-ambient correspondence whose
middle Betti action is the orthogonal projector onto the
entire trace-zero standard block, with no inverse Lefschetz
or standard conjecture assumption.

## Adjoint evaluation and sharp simultaneous local packets (new execution)

[Evaluation-matroid bound](gst-nodal-evaluation-matroid.md) proves
uniform independent local vanishing lines for node subsets with
independent low-degree section evaluations, and a Hodge readout
bound by their evaluation defect.

[Adjoint defect theorem](gst-nodal-adjoint-defect.md) improves this
to rank(i_D^*|P_X)<=h^1(I_S(K_X+pD)) for every actual integral
ample nodal D on every smooth projective 2p-fold, p>=2.
For all sufficiently high m, the adjoint defect is exactly the
rational global primitive quadric extension dimension; the
target-sensitive obstruction Θ_D(alpha) in the adjoint evaluation
cokernel vanishes iff alpha|D=0. It is computable by the dual
exterior conormal cochain lifts. Nonzero cokernel by itself
does not guarantee nonzero Θ_D.

[Sharp multi-source adjoint certificates](gst-sharp-multisource-adjoint.md)
prove exactly one adjoint dependency per disjoint smooth center,
with no unaccounted rank when the center periods are independent.
On (P^1)^(2p) a Catalan-size noncrossing matching basis gives
an explicit unimodular period matrix and one simultaneous genuine
full-rank nodal cut. Disjoint padding of any already-realized
source frame and local Jacobian residue weights are also derived.
These classical geometric statements are not yet Lean-formalized.
The universal source-existence gate remains exactly the
construction of a nodal equation with Θ_D(alpha)≠0 (p>=2),
with the existing codimension induction and original GST return.

## Actual source bundles and the nodal source-energy return

[High-twist bundle deformation and stable-sheaf target](gst-k0-deformation-source.md)
identifies the normal obstruction H^1(N_Z/X) with H^2(End E)
for high-twist rank-p regular zero loci on X^(2p). It proves the
relative source continuation from one unobstructed actual seed,
with genuine variable del Pezzo product fixtures; a pure-target
topological K class cannot be realized by a slope-polystable
bundle, even after twists. The alternative stable torsion-free
sheaf source criterion allows lower Chern charges and is exact.

[The nodal source-energy law](gst-nodal-source-energy.md)
proves, on the actual resolved node packet, the canonical
primitive original-X return Gram identity C_D=2L-mM with L,M
positive definite and C_D positive semidefinite. Its rank is
exactly the original primitive readout rank, not just node or
adjoint defect dimension. The strict eigenvalues of L^-1 M
below 2/m and the fixed-X quantized lattice periods distinguish
true returns from null dependencies. The sharp coordinate-center
construction on (P^1)^(2p) has an exact two-eigenvalue operator
and a full-rank primitive tight frame, with explicitly counted
null directions and a single actual nodal cut for high m.
The arithmetic companion verifies finite instances, not the
universal geometric existence. These new geometry proofs are
not Lean-formalized. The remaining original-X gate requires a
packet with nonzero period against each prescribed residual.

The bundle comparison additionally identifies the actual obstruction
classes over arbitrary small Artinian extensions, and every embedded
lift comes from a lift of the bundle and section (rank-p regular zero
scheme, high twist). This is stronger than the H^1(N) dimension
calculation. Distinct p high twists recover all first-order Chern
variations by Vandermonde and Hard Lefschetz; an injective total Atiyah
trace map then removes the first-order obstruction. Neither automatic
trace injectivity nor universal initial bundle existence is inferred.

For any already existing algebraic residual detector, the same
bundle note proves rank reduction to an actual rank-p bundle by
blowing up the smooth codimension-(p+1) rank-failure center of
general sections. The pullback alpha is primitive for the modified
ample polarization and its period returns unchanged to the
original X. In the relative direction, the Quot obstruction
Ext^1(K,V(k)) vanishes for an arbitrary-rank seed V satisfying
H^2(End V)=0, yielding a dominant source-bearing Hilbert
component. These are concrete construction and transfer laws
conditional only on an initial actual algebraic detector of the
specified form, not a construction of the unknown initial source.

## 2026-12-07: split-binary source and local deformation closure

[Geometric join](gst-split-binary-monodromy-join.md) constructs actual
primitive-source joins with exact intersection pairing multiplied by
-d. It supplies a complete algebraic frame for every very-general
smooth split-binary degree-d hypersurface in every even dimension,
d>=2. It also proves an exact adjoint return to an arbitrary fixed
hypersurface A in a larger split equation; for d not in {3,4,6}, the
very-general added binary blocks preserve precisely the Hodge space
of A tensored with the explicit root grid. This does not assert that
A itself has algebraic Hodge sources.

[Local first-derivative source test](gst-split-binary-infinitesimal-source.md)
proves the same full generic source rank without needing Sebastiani-Thom:
use the actual binary Jacobian ring, its socle pairing, rational
character projectors, and Hodge-Riemann. On EVERY such split-binary
fiber the common kernel of independent binary-block Hodge derivatives
on rational primitive (p,p) classes is exactly the algebraic stable
source sector. Additional Hodge classes at special fibers need new
sources. The common-kernel rank and actual non-Fermat quotient checks
are independently reproducible in the Python companion.

[Relative component frame](gst-split-binary-relative-component-frame.md)
constructs d^(p+1) distinct dominating Hilbert components of one
polynomial for d>=3 on the ordered-root family, the full-rank frame
on very-general fibers, and genuine varying Hodge structure for d>=4.
The balanced extra source sectors in degree 4 or 6 are joined from
relative surface divisors after a finite base change. This explicitly
addresses the owner's varying-fiber requirement in this family.
Using the established smooth-degeneracy-source theorem, all these
very-general fibers for p>=2 admit a single actual integral nodal cut
with injective restriction on the rational primitive Hodge space. In
the grid sectors a pointwise cut degree m>=4p(d-1) suffices, with exact
node count and stable-base-image recovery.

[Auxiliary torsion lift](gst-fermat-torsion-auxiliary-lift.md) reconciles
Dot's saved Fermat pass with the live distribution lattice. Assuming
its cited Aoki standard-source theorem, exact parity membership plus
2 K_d<=R_d reduces the two doubled-level torsion sources (33,39) to
one surface each plus standard distributions. The finite search on
41 prime pairs found no further covered pair within its explicit
auxiliary-conductor menu. It does not exclude other constructions.

These mathematical notes do NOT alter the active Lean definition or
claim a new Lean proof of geometric source existence. The original
arbitrary-X source gate remains the same Theta_D(alpha)!=0 / actual
native residual source target. No transfer from the split-binary
family to all X has been assumed.

### Quadratic incidence and original-X nodal detectors

- [Arbitrary quadratic presentations](gst-quadratic-incidence-return.md).
  A primitive class on any smooth projective X maps to a cylinder that is
  algebraic exactly when the original class is. The rank-stratum test in
  section 6 specifies the remaining degrees on orientation covers. It
  settles the rational Hodge source for base loci of up to four quadrics
  and reduces the middle problem for smooth intersections of five or six
  quadrics to surface classes on specific fourfolds.
- [Every smooth intersection of two quadrics](gst-two-quadric-fold-and-nodal-detectors.md).
  One native graph word and one plane give the full middle Krylov orbit.
  For p>=2, the constructed degree-one cuts have exactly two ordinary
  nodes and their actual stable-base images detect every primitive direction.
  Section 7 computes the exact rank for every hyperplane and constructs
  two integral hyperplanes whose combined primitive restriction is injective.
- [Arbitrarily many Vandermonde quadrics](gst-vandermonde-quadric-source.md).
  A finite product-of-curves map gives an all-fiber character calculation.
  One plane supplies all the very-general Hodge sectors; special fibers
  with additional Hodge tensors are outside this last conclusion.
- [Exact arithmetic checks](gst-quadric-incidence-check.py).
  Run with Python and SymPy. These calculations and the classical
  derivations leave universal geometric source existence unproved.

### Universal conic involution return

[Explicit split-conic anti-invariant source](gst-conic-involution-return.md)
constructs a smooth rational conic bundle with disjoint smooth branch,
actual involution, and algebraic maps in both directions on its ruling
coefficient spaces. It identifies the anti-invariant Chow and Hodge defect
with the direct sum of the shifted defects on the smooth discriminant
components. The sign-corrected middle Gram pairing is preserved, as is
primitive multiplication for the specified polarization.

For every original smooth projective X, a blowup of projective space and
one further smooth blowup put its projective normal bundle among these
discriminant components. The explicit extraction returns any transferred
class to X. Applying the existing primitive telescoping on products with
projective spaces narrows the universal source test to anti-invariant
primitive middle classes on this rational conic family without a
lower-dimensional hypothesis. The exact original GST hypothesis remains
the target. The elementary component-product algebra does not yet
supply every such class, as the quadric-discriminant test exhibits.

[Exact arithmetic check](gst-conic-involution-check.py).
Astra's named branch head bde5a237 carries older matrix-unit elaboration
repairs. Those linear algebra repairs do not produce a source on an
arbitrary original X. The existing realized graph and Krylov interfaces
are the relevant conditional landing for these actual geometry results.

### Connected ample primitive signed-copy route

[Connected ample primitive return](gst-connected-ample-primitive-return.md)
proves an explicit two-blowup normalization of the normal line of a smooth
divisor Z in a rational ambient. Two (or many) disjoint copies of Z in a
codimension-three blowup cancel the ambient Gysin error, producing a true
primitive class after restriction to ONE connected, smooth, ample branch
D. The conic ruling map puts it in anti-invariant primitive middle degree
of a smooth rational conic Y. The return is algebraic and is the identity
on every transferred coefficient, uniformly on the full smooth open.

Birational hypersurface presentation and primitive product padding INSIDE
the divisor-in-rational-ambient category prove that this restricted family
is universal for the original GST source problem, even when only very
general members of each full branch system are tested. The primitive Gram
form is transported with positive factor 2r. Actual cyclic graph orbits
span k-1 copy directions for a single known coefficient; the original
strict-word compiler spans the full augmentation tensor of any actual
algebraic primitive coefficient space. This does not assume the missing
coefficients are algebraic.

Picard-Lefschetz gives no rational vanishing Hodge directions on the very
general high-degree branch (the vanishing local system is irreducible and
has non-Tate Hodge type). If the base has algebraic Hodge classes, every
such very-general conic satisfies the original native single-fold law in
all degrees. For the universal signed-copy family the transferred defect
is in the constant inherited summand, so genericity alone does not close it.
[Exact arithmetic check](gst-connected-ample-primitive-check.py) and Wolfram
agree on the return identity and copy-rank tests. No active Lean contract
has been altered and no new universal Lean closure is claimed.

[Relative Hilbert trace return](gst-relative-hilbert-trace-return.md)
proves that an inherited class algebraic on a very-general smooth
fiber of ANY basepoint-free hyperplane subsystem descends to an
actual Chow cycle on the base (in the restriction-injective range).
It spreads only independently supplied Hilbert points, traces a
finite multisection, and uses the projective-bundle formula on the
complete universal incidence. For high full systems it identifies
the entire algebraic cohomology image with restriction from the
base and the exact Hodge-source quotient in degrees up to middle.
This also applies to the cyclic norm-section subsystem for the
inherited signed-copy classes; its proof does not invoke generic
vanishing monodromy for that subsystem. No universal source
existence is inferred from the trace.
The same trace provably lifts low-degree Hodge classes from the
lower-dimensional hyperplane under dimension induction, without
an algebraic inverse to ample multiplication. Ordinary hard
Lefschetz then handles the upper degrees and nonprimitive middle.
Hence the minimal-dimensional source gate is only even primitive
middle degree 2p with p>=2, as required by the integral nodal-cut
route; odd-dimensional minimal failure is excluded.

[Linear-system base-source trace](gst-linear-system-base-source-trace.md)
upgrades the preceding Hilbert return to possibly singular cut families
with a fixed base locus Z: the entire ambient p-cycle cohomology image
on a very-general member of |V| is exactly c1(L) times ambient
(p+1)-dimensional cycles plus pushed p-dimensional cycles on Z.
For primitive middle alpha and L a power of the polarization, the
first term pairs to zero. Under the existing lower-dimensional
resolution hypothesis this is an exact nonzero restriction criterion
for very-general integral nodal members, with detecting cycles on Z.
It does not rule out independent special-fiber sources or nonlinear
families and does not assume universal base-cycle existence.
For k prescribed distinct nodes and m>=2k+1 in a very ample H,
the system I_S^2(mH) has base support exactly the finite set S,
with genuine ordinary-node integral general members. The trace
proves that no very-general member carries an ambient primitive
detecting cycle, even jointly with very-general moving nodes.
Under lower-dimensional resolution algebraicity (unconditional
for p=2) the primitive restriction itself is zero. This explicit
sufficient bound is not asserted sharp or universal for special
systems where extra stable base components occur.

### Direct Fermat residue source and three-prime integral assembly

[Distribution residue and three-prime source](gst-fermat-distribution-residue-and-three-prime-source.md)
executes H08/H09 with an actual complete-intersection anchor: its
primitive residue determinant has the exact nonzero coefficient
+/- gamma c^p p^((p+1)/2) on the standard distribution tuple,
by the Newton identity and Vandermonde. This independently derives
the Aoki distribution period from the classical complete-intersection
residue class formula, rather than requiring the quoted Aoki period
theorem as a separate source. The integral support-filtration argument
proves that at most three nontrivial prime-power factors have all
torsion generated by pair atoms. Known pair sources thus close all
Fermat dimensions and arbitrary degree exponents in {2,3,5} or
{2,3,7}, in addition to the previously covered one/two-prime families.
The actual diagonal graph word and one actual seed give the original
GST orbit on these varieties; their relative joins also give full
very-general varying binary-block families. Exact Python and Wolfram
checks accompany the proof. The general arbitrary-X source remains
unproved, and the original definition and landing are unchanged.

[Complete-intersection Hodge locus source](gst-complete-intersection-hodge-locus-source.md)
proves the exact Jacobian colon identity for a genuine complete
intersection source by Koszul Ext injection. Its infinitesimal
Hodge-locus tangent equals the differential image of the actual
pair decomposition F=sum f_i g_i; an analytic slice proves the
all-order local geometric lift. Thus each actual distribution
cycle from the new residue theorem deforms along its entire
marked local Hodge locus in genuinely varying non-Fermat equations.
Independent diagonal translates also supply simultaneous marked
source frames on their common loci with explicit dimension bounds.
This is a direct source-existence theorem in H02/W04 with the stated
initial complete-intersection class, not general variational Hodge.

### Mixed-source all-order lift and full very-general native orbit

[Mixed residue source](gst-mixed-residue-source.md) proves that if
both stacked and concatenated Jacobian multiplication ranks equal
the sum of individual CI source ranks, the Hodge locus of *any*
nonzero-coefficient rational sum is exactly the common marked locus,
with actual all-order independent cycles. Exact mod-101 certificates
realize frames of 25 (one distribution plus 24 planes) and 20 (two
different distribution anchors plus 18 planes) primitive classes on
genuinely varying decic fourfolds. The degree-(d-1) surjectivity/Tor
argument proves the intersection ideal is generated by degree d;
Gorenstein duality then rules out every extra rational Hodge direction
on a very-general member of the common locus of the certified
15-class subframe. Its middle Hodge rank is exactly 16 including h^2,
all weights have actual sources, and the existing strict matrix-unit
compiler gives a single actual cyclic orbit per weight. This closes
the original mathematical native law on that varying family (moduli
dimension at least 1292), not the arbitrary-X law. No Lean assumptions
or original landing were altered. Exact checks are in
[gst-mixed-frame-check.py](gst-mixed-frame-check.py).

### Intrinsic CI source reconstruction and eventual-ideal mixed coverage

[Intrinsic residue source criterion](gst-intrinsic-residue-source-criterion.md)
proves on an arbitrary smooth even-dimensional hypersurface that a
rational primitive Hodge line is represented by a single complete-
intersection cycle exactly when its Jacobian annihilator is a complete
intersection and the hypersurface equation lies in the square of that
annihilator. Hodge-Riemann makes the graded quadratic form nondegenerate;
complementary generator degrees and an actual pair decomposition follow,
without a supplied algebraic cycle. A cubic rational plane-sum fixture
shows the square condition cannot be inferred simply from CI annihilator.
Every certified line also has an actual source-preserving path to Fermat.

[Eventual ideal generation](gst-mixed-eventual-ideal-source.md) extends
full generic GST coverage from the 15-class subframe to BOTH maximal
previously certified frames (25 and 20 primitive directions). A new
Koszul criterion proves generation through degree ten for ONE; TWO
instead has exact full degree-12 ideal generation from degree ten,
which propagates to the socle pairing in degree 24. Exact mod-101
certificates prove the two varying families have entire middle rational
Hodge ranks 26 and 21 respectively; the original strict orbit compiler
applies to their actual cycle bases in all weights. This uses the same
unchanged GST contract, not a universal arbitrary-X result. No new Lean
kernel closure is asserted.

### All-degree even-support integral source transfer

[All even-support transfer](gst-fermat-all-even-support-transfer.md)
constructs an exact equivariant Koszul-style resolution of the
ordinary distribution lattice. Its positive-support Tate complex is
acyclic; the empty-support quotient counts exactly one bit per even
nonempty prime subset. Explicit integral descent gives actual Hodge
tuples, and a chain-map calculation proves every bit transfers from
its minimal conductor to every higher exponent. The exact all-degree
correction rank is 2^(r-1)-1 for r nontrivial prime powers, including
all larger supports; six-prime degree 60060 gives 31 checked atoms.
This completes the arithmetic transfer theorem, not the geometric
source construction for those atoms. The first four-prime degree 420
has a new length-16 top-bit tuple, verified outside all lower atoms
and distributions; no length <=6 top-bit tuple exists at d=35 or
420 by exhaustive exact signature tests. The uncovered prime-subset
atoms and unrestricted arbitrary-X geometric source remain separate.


### Connected and degree-balanced native sources on arbitrary original X

[Connected balanced native sources](gst-connected-balanced-native-source.md)
uses Eagon--Northcott and negative-twist cohomology vanishing to make
each high-twist one-center determinantal source integral rather than
possibly disconnected (p<n<=2p+1). The purified K0 return, applied
simultaneously with opposite signs and common rank and twist, yields
two integral p-folds on arbitrary smooth projective X of dimension 2p
with classes A H^p +/- lambda z for any independently algebraic
primitive z. The exact difference is 2 lambda z and the degrees are
identical. Finite such pairs can share one high-degree integral nodal
cut, with every center contained in the stable-base image by the
all-power conormal-node inequality. This is equal-degree balancing of
actual native sources, not existence of a source for every Hodge class.

### Exact arbitrary-X incidence, same-dimension linkage and finite graph geometry

[Universal Cayley incidence](gst-universal-cayley-incidence-source.md)
embeds every smooth projective X as the jumping projective-fiber base
of one actual bidegree-(d,1) rational singular hypersurface. Refined
Cartier intersection and localization prove a split ordinary
homology formula and exact Chow-image formula; the entire
ambient-null homology is the shifted kernel of X's ambient push.
For excess generator count r>c, no such nonzero middle primitive
lift is even a topological specialization from a smooth hypersurface.

[Same-dimension linkage](gst-linkage-middle-specialization.md) improves
that failure: under minimal-dimension induction, every residual
primitive alpha vanishes on all proper algebraic subsets of X.
A reduced complete intersection X union R made from c general
ideal generators yields a marked class restricting to (alpha,0).
Its specialization to actual smooth complete intersections in the
SAME dimension is primitive, has the identical nonzero square,
and has nonzero weight-n Tate limit component. Any genuine relative
cycle with a nonzero marked period specializes to an original-X
detector. The additional Hodge persistence or relative source is not
automatic: the explicit Fermat quartic plane deformation x_1^2 x_3^2
has nonzero first-order Hodge obstruction in every p>=1, despite
trivial monodromy and an initially algebraic primitive class.

[Universal multiplication quiver](gst-universal-multiplication-quiver.md)
identifies arbitrary X scheme-theoretically with the actual
finite quiver Grassmannian of its truncated homogeneous coordinate
ring. Its pairwise Hom map has kernel rank one off the diagonal
and dim(X) on it, with exact generic-rank minors ideal
I_Delta^(dim(X)-1), proved by local Koszul syzygies and rooted
tree minors. The canonical graph blowup is Bl_Delta(X x X);
the cokernel K class is tautological despite its Tor jump.
A distinct, positive graph criterion (vanishing cross-Ext^1,
or rigidity of the representation) gives the diagonal as a
tautological top Chern class and thereby full actual sources
on those quiver varieties. A proper-boundary version works by
lower-dimension induction. The universal multiplication graph
does not satisfy that criterion: its generic unrestricted arrow
family is even empty for sufficiently large truncation. Exact
Segre rank and symbolic arrow tests in dimensions 2-4 and all
tree-minor monomials through dimension 7 accompany the derivation.

These are source geometry and precise failure-boundary results,
not universal source birth. The exact GSTHypothesis and original
landing are untouched. No new Lean kernel closure is asserted.

For the Cayley incidence a uniform choice of exactly N+1 generators
of I_X(d) in P^N suffices (value and conormal rank incidence).
At n=2p, q=p+N the homological specialization from a smooth
bidegree-(d,1) hypersurface has image exactly the p+c ambient
base lines, and its cokernel is the ENTIRE shifted H_(2p)(X)(N).
This sharpens the earlier nonspecialization test with an exact
dimension and source quotient.

The graph proper-boundary criterion is equivalently absence of a
two-sided dominant component of the Ext-failure locus. A spectral
extension returns all Hodge directions in invariant blocks where
I-T is invertible if the expected-dimension graph model's bad
locus is supported on known automorphism graphs and proper-factor
correspondences. This is a genuine conditional graph source formula;
the unrestricted multiplication model fails the expected-dimension
gate. Wolfram independently checked all 56 incidence rank cases
in gst-cayley-incidence-check.wl.
