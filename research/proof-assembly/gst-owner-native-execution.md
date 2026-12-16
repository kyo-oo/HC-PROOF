# Owner-native GST execution

Target: the unchanged GSTHodgeProofSpine.GSTHypothesis on canonical data.
No new classical geometry theorem is introduced in this pass. Existing
bridge definitions and elementary mathematics already in the branch can
be used only with their original hypotheses.

## Single proof line

1. Original GST: Worldtrace finite windows, complete cosmos, N-hole
   readout and curvature path.
2. Actual source on the original X: return a native codimension-p cycle
   in each missing primitive direction. No replacement carrier.
3. Strict native fold and one seed: use the existing exact cycle-class
   square, native pivot fusion and curvature recurrence.
4. GSTHypothesis, then stage2G_of_GST and closeFamily without modifying
   either statement.

The hundreds of classical-first cut, family, transfer and externalization
trials in target-contract.md are a historical record, not the active
source construction. They are not to be deleted or silently imported.

## Owner-law fusion: exact Worldtrace source return

The original finite windows use the radix 3 and identify integer
addresses modulo powers of 3. The original complete cosmos sets the
finite observation discipline. The branch's integral live-support and
atomic annihilator laws allow the SAME window method to act on actual
finite Hodge coordinates, rather than on an invented source matrix.

Let B be a rational basis of the actual cohomology space on X, and
write dec(a)=sum_i a_i B_i for an integral address. Let U be the rational
subspace which is the image of the actual native cycle-class map.

Suppose for every k there is a native class in U with address
a+3^k d_k, for some integer vector d_k. The d_k may be arbitrarily
large and different at every depth. Then dec(a) belongs to U.

Proof: If not, the branch's atomic separator provides ell killing U
but not dec(a). Clear the finitely many values ell(B_i) with one
positive integer D, and put c_i=D ell(B_i) in Z. The fixed charge
t=sum_i c_i a_i is a nonzero integer. Each actual source witness gives

    0 = t + 3^k sum_i c_i d_(k,i).

Consequently 3^k divides t at all depths. But 3^|t|>|t|, contradiction.
The calculation never bounds d_k or the degrees of the cycles.
For a rational Hodge target alpha, clear its address once: find M>0
and a with M alpha=dec(a). If native witnesses as above are obtained,
dec(a)=cl(Z) for a genuine Z and alpha=cl(Z/M).

This is a precise residue-window source-return theorem, distinct from
the previous absolute-error or bounded-denominator return laws. In
particular the vectors can go to infinity in the ordinary topology.
It is proved by native integral readout, not by classical
deformation, Hodge loci, family descent or analytic calibration.

Lean: GSTNativeWorldtraceSourceReturn.lean.
The exact kernel target is actual_source_of_native_worldtrace_windows.

## Actual source requirement

Use the window condition on genuine codimension-p cycles of the
unchanged X, with the canonical cycle-class map, not on an arbitrary
compact information packet. The original compact-world theorem alone
only constructs a finite-support integer signal. Its output cannot
be typed as a genuine cycle without a proved geometric realization.

The new law proves the return from all native congruent witnesses;
it does not assert such witnesses exist for arbitrary X. Therefore
the universal GST hypothesis is not discharged by this module alone.
This explicit distinction protects the original modus ponens.

## Finite digit construction on the native residual

A stronger deduction uses only one ternary digit. If the native
cycle-class map returns an integral address a modulo 3, write its
actual class as dec(a+3r), and choose a native return for r modulo
3^k, say cl(Y)=dec(r+3^k e). Then the ACTUAL cycle Z-3Y has class

    dec(a+3r)-3 dec(r+3^k e) = dec(a-3^(k+1)e).

Starting with the zero cycle at depth zero, this constructs the
arbitrarily deep returns by induction. A base-three request need
only be made for an address with digits 0,1,2: subtract the integer
quotient of each input address by 3 to express the same actual
cycle in the original coordinates.

In fact, only the n unit digit sources are required in a rank-n
residual. Given actual cycles Z_j whose residual readings are
B_j+3 dec(d_j), the integer combination sum a_j Z_j has residual
address a+3 sum a_j d_j. Thus all digit packets are constructed
from these n source cycles. The same result works modulo the
old genuine algebraic subspace W, and then a cycle from W corrects
the final error. No assumption of an exact representative of any
basis target is made; each input may contain unbounded errors in
the usual absolute-value topology.

These are algebraic source-construction operations on already
genuine native witnesses. The remaining geometric input is the
existence of the n unit-digit witnesses on every actual original-X
primitive residual. As an equivalent criterion, it is not itself
a new proof of their unrestricted existence.

## Direct original GST landing and finite cycle formula

The adapter GSTHodgeNativeWorldtraceOrbit uses the exact strict,
realized correspondence certificate C. Its orbit span U is a rational
subspace containing only actual cycle classes. The owner radix result
can be applied directly to U, or to the quotient by known orbit
channels W. If the unit witnesses are obtained from this SAME orbit,
the unchanged IsKrylovCyclic holds; GST_of_native_worldtrace_iterates
then produces the exact GSTHypothesis for the unchanged family.

One can compute the final source coefficients without any search after
the unit-digit witnesses are constructed. Place the integer residual
coordinate columns d_j in E. The actual witness classes have matrix

    F = I + 3 E.

The determinant is 1 modulo 3 by its permutation expansion; hence it
is a nonzero rational integer. For any rational coordinate vector v,
the explicit native packet is

    Z(v) = sum_j (adj(F) v)_j / det(F) * Z_j.

Its residual class is exactly v by the adjugate identity. If this is
a quotient, the remaining difference lies in the old native sector W
and is removed by an actual old cycle. If the witnesses were finite
linear combinations of the orbit, the entire construction remains in
the SAME orbit, and no further strict correspondence is required.

Wolfram exact check (script gst-native-worldtrace-check.wl):
E={{2,-3,5},{4,0,-7},{1,5,2}}, v={11,-19,25}, det(F)=6232,
det(F) mod 3=1, exact coefficients
{605/1558,3241/3116,3665/3116}. All seven residue depths returned
zero errors modulo their respective powers of 3, while ordinary
errors grew. This is a numeric check of the arithmetic, not a new
original-X geometric witness.

## Native curvature plus radix carry

For consecutive owner spectral addresses the original gap is 10,
which is 1 modulo 3. Use the already defined two-state native carry
with unit gap: (prev,current) goes to (current,T current+prev).
If the same realized fold preserves integral address carries and
its seed and local curvature equations agree with the target
channels modulo three, induction gives a ternary unit source in
its SAME orbit for every channel. Arbitrarily large carry errors
are allowed at every step. There is no need for exact pivot values,
a different correspondence at every channel, or an auxiliary
variety. The exact old curvature law is stronger than these
residue equations; the residue law is a new possible geometric
landing test for the original owner's fold, not evidence that the
required original-X geometry already exists.

The stress script gst-native-worldtrace-curvature-check.wl was executed
exactly in Wolfram at ranks 1, 2, 3, 4, 8, 14, 24, 32. Every determinant
was 1 modulo 3; every frame equaled the identity modulo 3. The largest
coordinate carry error had 65 decimal digits at rank 32. This confirms
the arithmetic even far from the target in the ordinary topology.

## Owner fold-pair scale normalization (mathematical consequence)

A unit residue need not arrive with coefficient one. Suppose a true
residual class satisfies

    cl(Z_j) = s_j B_j + 3^k dec(d_j),

with integer s_j nonzero and its ternary valuation v strictly less
than k. Write s_j=3^v u with u not divisible by 3. Then the actual
rational native cycle 3^(-v) Z_j has residual class

    u B_j + 3^(k-v) dec(d_j).

Choose t=1 or 2 such that tu=1 mod 3, so tu=1+3c for an integer c.
Multiplication of that actual native cycle by t has class

    B_j + 3 (c B_j + t 3^(k-v-1) dec(d_j)).

Everything in parentheses is an integral decoded address. Thus the
same exact source-return law accepts differently scaled owner-native
fold-pair witnesses, provided the first live ternary digit is not
contaminated by its higher carry. This calculation does not assert
the universal geometric birth of those witnesses.

## Verification receipt

At commit 7ea497f27237ba9f4ba7c9136ae49f5a786fe267,
GST Proof Spine run 48053158674 completed successfully (8930 jobs).
In particular GSTHodgeNativeWorldtraceOrbit and its actual original
GST landing were kernel checked. The new theorems have only the
standard foundational axioms propext, Classical.choice, Quot.sound
in their receipts; no sorryAx or new source axiom.

## Owner graph matching, mixed source birth and independent N-hole fold (Dec 13)

See [full derivation](owner-matching-wave/proof.md) and `GSTOwnerMatchingWaveBirth.lean`.
This extends the owner's earlier middle Catalan Koszul theorem to all weights,
all emergent slot-block sizes by an exact rational return, and mixed source
birth on actual products of the owner's independently constructed native
primitive graph and divisor sectors. The key improvement is to freeze any
chosen genuine graph primitive block, then globally rematch all other slots,
not merely choose P/D locally on each original pair.
For m positive-genus curve pairs with r_j genuine independent graph primitives,
the constructed middle primitive rank is sum_T C_(m-|T|) prod_{j in T} r_j.
For six CM pairs with two graph channels each the lower bound rises from
860 to 3012 independent original-product sources. The native complementary
readouts encode the actual V3 NShape, and a single distinct-readout cyclic
fold traverses the full resulting frame. Lean checks the cardinal commutator,
recursive wave cancellation and split, concrete raising/clone return,
symmetric multiplicity, triangular/integer frame argument, N-hole readout
and the exact one-fold orbit compiler. The 7059 finite matching checks and
mixed-sector checks over three primes, and Wolfram count check through
eight blocks, are independent audits rather than proofs of universal sources.
The formal geometry interfaces and unrestricted source gate are unchanged.

## Affine quotient extension of the owner matching wave

[Affine quotient return](owner-matching-wave/quotient-return.md) combines the
same native frame with the actual finite-dominant return law. On a cyclic
product of m elliptic pairs, shift the blocks and translate the wrapped
block by a point of order m. The action has order m² and is free: the
owner affine chain gcd law excludes every premature return. Its smooth
projective quotient has b₁=4 and dimension 2m, so is not abelian for m>1.
Averaging the true mixed source packets and pushing gives actual primitive
sources on the original quotient in every weight, with exact invariant
rank from cyclic orbits of the graph-address labels. Moreover the full
existing CM pairing generation on elliptic powers supplies the whole
quotient Hodge fiber for CM E. The congruence-preserving block-circulant
CM endomorphism of the cover descends to one finite self-map of the
quotient. Polynomial avoidance on the independent CM eigenvalue parameters
and native seed gives simple spectrum and one graph orbit, in the exact
strict forward-graph category. This is a mathematical all-weight GST
family result on these nonabelian quotients; the Lean module checks the
affine-chain and native average/return arithmetic, not full actual scheme
instantiation or the arbitrary-X universal source gate.

The graph-only quotient result generalizes to every free finite affine
quotient of a CM elliptic power whose linear holonomy is abelian. Recenter
the affine marks by an actual |G|-division point of their sum; every mark
then becomes |G|-torsion. The CM centralizer of the commuting finite-order
linear matrices has independent diagonal entries after complexification;
its integer congruence lattice yields a single equivariant simple-spectrum
isogeny via the checked spectral avoidance theorem. It descends to one
strict forward graph on the original quotient. The cyclic case with one
elliptic factor per block gives nonabelian examples in every dimension
N>=2. The unrestricted arbitrary-X source theorem is not inferred.


## Noncommuting reserve and colored D-fold return

The next continuation [nonabelian reserve](owner-nonabelian-reserve/proof.md)
and `GSTOwnerNonabelianReserve.lean` construct a free affine coset-charge
action for every finite group from exact-order elliptic marks, without
assuming commuting transformations. Actual coordinate tag cycles preserve
even noninvariant original-X classes through a free diagonal quotient:
the root dual readout returns precisely the original class and yields an
exact equivalence of actual source existence. Distinct binary or mixed
radix addresses compress the tag chart to N ceil(log2 N) dimensions for
a faithful N-slot permutation action, rather than N! for the regular S_N
tags (excluding the separate free padding). The quotient defect is exactly
the invariant defect, whereas tagged return preserves all original defects.
The explicit five-slot S3 CM quotient has simple invariant spectrum by
ternary occupation labels, hence a mathematical original strict single
forward graph, and the family extends to extra fixed factors and products
of independent S3 blocks. The double S3 standard channel gives a
two-dimensional repeated eigenspace for every equivariant isogeny,
so this stricter graph-only method cannot work everywhere; the original
strict word compiler on known native frames is unchanged. These results
do not establish unrestricted source existence on arbitrary original X.
The algebraic action, tag and defect laws are kernel-checked; canonical
scheme/Betti instantiation is a separate mathematical derivation.

The [marked strict return](owner-tagged-strict/proof.md) and
`GSTOwnerTaggedStrictReturn.lean` remove the commuting-graph
restriction on the affine CM reserve with an invariant elliptic
line: finite collision levels are separated by actual algebraic
translations; signed CM shear returns build independent directions;
split compression builds the full invariant block operator span.
The resulting rational strict word is assembled from individually
realized carriers. Arbitrary-chart strict transfer is available
after elliptic padding, without asserting new arbitrary-chart sources.

[Proper-subgroup wave fusion and infinitesimal cardinal levels](owner-subgroup-wave/proof.md)
gives explicit signed native source reconstruction from proper quotient
sources, with the all-prime slope partition kernel-checked. It also
extends marked carrier compression to nongraph left-finite carriers,
and constructs actual strict ramified finite-flat letters on any
elliptic-padded chart by the closed relative-diagonal multiplicity levels.
The mixed full-symplectic curve and CM product source frames combine
independently and descend through actual finite-dominant maps.
The proper-subquotient source and mixed-domination hypotheses are
not claimed on arbitrary X.

[Weighted subgroup Worldtrace fusion](owner-worldtrace-subgroup/proof.md)
allows overlapping subgroup carriers with constant weighted nonroot
membership, giving a raw root-charge return. The owner ternary
windows are preserved by actual signed integer sums and Bezout
navigation. For two distinct noncommuting involutions only three
proper cyclic quotient raw norms are needed; explicit deck-graph
recursion returns the original class modulo any precision with
the stated divisibility loss, or exactly from exact witnesses.

## Weakened numerical GST and forced residual rank tests

[Weak universal GST and forced residual rank](owner-weak-forced/proof.md)
proves a complete one-word cyclic orbit on every finite numerical
signature sector, plus full endomorphism lifts. The original cycle
carrier is used directly in the Stage-2G bridge. Dual primitive
matching tags on connected products amplify the original algebraic
defect by 2^r, with exact quotient splitting for complete tag charts.
Odd tensor majority gives a distinct finite rank forcing condition:
a sufficiently large algebraic pure-tensor family, or the stated
coarse bound on total auxiliary chart defect, forces every primitive
original source by the owner's tensor D-fold. The exact counting
and quotient-rank laws are kernel-checked. Neither rank estimate
is asserted universally; the original GST hypothesis is unchanged.

## Exotic-space interface transfer

[GST exotic-space gluing](owner-exotic-gluing/proof.md) combines the
owner's permanent source packets, cardinal tags, finite jet error return,
and Vandermonde source interpolation with the independent detector and
comparison-count ideas of the December 4 exotic-four-sphere manuscripts.
The boundary width can replace the whole-chart deficiency estimate,
even when the error terminates only modulo actual native sources.
A narrow interface gives an explicit signed native packet readback.
Two different residual-complete tag counts on the same chart would force
zero original residual. All new linear laws are kernel-checked. Neither
a small geometric interface nor the unequal-count geometry is asserted
on arbitrary smooth projective X. The original GSTHypothesis is unchanged.

The direct exotic-wave integration now imports the original D-fold and
seven-axis graph definitions from their exact extracted cores. The mixed
receipt law permits singular navigation matrices and nonnilpotent but
natively repairable terminal jet errors; the active navigation rank is
computed exactly. The rank-free paired-seam law instead needs two equal
boundary profiles and distinct native receipts, and handles a second
terminal interface. The actual P¹×P¹ swap geometry supplies the two
different readback identities, but its anti-invariant repair remains
equivalent to original source existence and is not presumed. The new
Stage-2G bridge accepts either geometric certificate on genuine original
cycle-class maps, while the strict cyclic-orbit target is unchanged.

## Observable seams and nonproduct geometric collision

[Owner observable-interface return](owner-observable-seam/proof.md)
weakens the mixed jet to a read-specific quotient of its actual
initial and terminal seam profiles. The exact joint-rank surplus,
rather than ambient width, suffices to return an original native
cycle from two reached nodes of the original seven-axis graph and
one lower seam correction. This is a stronger source compiler,
with a sharp exact kernel test for hypothetical residuals.

A new [geometric collision](owner-observable-seam/geometric-collision.md)
constructs a twisted projective-bundle conic on arbitrary X, with a
repeated physical discriminant seam, finite cyclic quotient, and
smooth ordered resolution. Their distinct source counts are exact:
the m-1 contracted line bundles have precisely m-1 copies of the
original defect. Moving two sections before collision reduces the
contracted seam to their proper intersection F; its correction is
unconditional in original codimension two. The diagonal, signed
path and native return arithmetic are kernel-checked. The unknown
source defect is now exactly the jump (8) in that specific geometric
family, not a general ambient-width guess.

Independently the [double graph suspension](owner-observable-seam/graph-suspension.md)
constructs two actual projective-space graphs meeting scheme-theoretically
along arbitrary X, with a geometric swap and Tate quotient. The
entire anti-invariant odd seam is exactly the degree-zero original
Hodge problem; a finite signed higher Chow edge chain has an actual
cycle boundary on X. The exact anti-average, original degree correction,
and unchanged chart return are kernel-checked. This provides a
different genuine native source mechanism without assuming original
representatives. No universal equality of the singular-body defects
or universal odd-edge source existence has been established, and the
original GSTHypothesis remains unchanged.

## Primitive-open grouped collision and recursive cyclic source waves

[Arbitrary grouped geometric collision](owner-primitive-collision/proof.md)
removes the earlier F-algebraicity premise completely. The contracted
interiors are actual P^1 bundles over the original X on closed group
edges and over the reduced common hyperplane F on open group edges.
Their exact signed path computes both the native Chow kernel and the
lowest-weight Tate kernel, with a separate proof of Chow descent by
lifting rational equivalences. Each group merger removes precisely one
copy of the Chow/Tate affine-open chart U=X\F, with natural prefix
return even on infinite-dimensional Chow spaces. In the defect the
removed quotient is Pi_p(X)=Hdg^p/(actual native + L Hdg^(p-1)) for
all weights, with no lower algebraicity input. For m distinct vs
m coincident layers the total all-weight jump is (m-1) sum_p dim Pi_p(X).
A bound smaller than the number of open edges would force every
weight via the actual graded divisor multiplication return.

[Cyclic quotient tower](owner-primitive-collision/cyclotomic-wave.md)
realizes the power maps of the actual ruled bundle for every divisor
of m. It includes the nonreduced sigma^k intersection check and
native finite-flat norm. The exact invariant counts force every
nontrivial rational cyclotomic sector to have defect phi(d) dim Pi_p(X).
One nontrivial character with defect strictly below phi(d) suffices,
and the native signed subgroup wave and divisor-lattice arithmetic
are kernel-checked. The actual Stage-2G class-map compiler accepts
that geometric bound without changing the target.

[Recursive affine exotic graph suspension](owner-primitive-collision/affine-graph-wave.md)
uses affine graphs instead of projective graphs, and vanishing of
the ambient higher Chow groups in the specified grades. At arbitrary
height s, the signed cycle-chain boundary returns CH_q(V_s,s)
isomorphically to CH_q(U), with the same Betti boundary and fixed
weight -2q. The exact original class-map return and residual
equivalence are kernel-checked. It also checks the actual local
depth and degree-range obstruction to claiming that exotic
dimension padding by itself makes all sources.

The new geometric comparisons use the original finite signed
path, graph navigation, N-cohomological receipts and weighted
worldtrace group norms. They remove all unknown lower seam
corrections and isolate the remaining primitive-open source.
Neither a universal small-character defect bound nor a general
iterated affine graph native source theorem has been established;
the original canonical GSTHypothesis strict-word target is unchanged.

## Prime-power cyclic jets, actual modular read and permanent residual reserve

[Prime jets and the infinite residual D-fold](owner-prime-jet/proof.md)
uses the actual open conic product and its integral exceptional
reads. Saturate the original native image inside its Tate lattice
before reduction; then the moving residual is literally a cyclic
zero-charge lattice. Signed differences produce unit terminal
receipts in every characteristic. At m=ell^r the modular augmentation
has one full length-(m-1) nilpotent chain per original unresolved
label. The rank of its j-th jet is exactly (m-1-j) times the original
primitive-defect rank. The original N-hole count now admits a new
modular bound test, and the actual prime-power quotient maps become
truncation and multiplication by (t-1)^(m-d), respectively.

Under actual pullback the backwards cardinal addresses stabilize.
Their directed union is a finite-support residual space, with a
surjective but locally nilpotent backwards shift. Any bounded-depth
intertwining receiver kills it; a receiver independently shown to
retain the original residual read would force original completeness.
The actual vertex read does not automatically intertwine. The
prime jet ranks and finite-receiver law are kernel-checked.
A separate modular batch test compiles a single genuine auxiliary
cycle with the specified triangular unit receipts into all original
rational cycles, using a nonzero integer determinant and actual
rational linear combinations. The cycle is not assumed to have an
exact Hodge-wave class. No genuine universal modular batch or faithful
bounded receiver has been obtained in this round. All comparisons
leave the original GSTHypothesis and strict realized-word compiler
unchanged.
