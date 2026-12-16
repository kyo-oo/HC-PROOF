# Owner GST persistent source space and D-fold wave calculus

Base revision: 5ad55e7a1991cf7c456cbdf851652c0ada208fa4.
Owner's new direction, 2026-12-08. This is a separate native research
lane, not a replacement definition of GSTHypothesis. All proofs below
are exact at their stated typed inputs; geometric source coverage is
not a field of the ontology.

## Original owner mathematics combined

- General Space ontology: `GSTGeneralSpace.lean` and
  `GSTGeneralSpaceSchemeDimensionObservation.lean`. The underlying
  carrier has no intrinsic metric or dimension; projective dimension
  is an observation. The present carrier has an infinite realization
  by selecting an infinite source index (not a greatest cardinal).
- Owner `HYPOTHESIS PROOF, PART 1.pdf`, p. 1: actual original-X
  correspondence, native N / Betti T naturality, recursive wave
  superposition Z=Z0+NZ0 and NZ=NZ0+N²Z0, and infinity/curvature control.
- Owner `Cardinal_Worlds_Maths (1).pdf`, chapter 11, self-similar
  constant, rigid paths, contraction and forced exit. Cardinal
  indexing and finite support implement the self-feeding chain;
  a genuine discrete decreasing potential implements forced exit.
- `research/derivations/GST_owner_cardinal_world_Part1_HodgeStar_exact_20261111.tex`
  records the earlier handwritten cardinal manipulation and chart
  sum. No assumption of a largest infinite cardinal is needed.
- `GSTCardinalIndexedNativeHodge.lean`, `GSTCardinalConnectedNavigation.lean`,
  `GSTCardinalGradedIncidenceBirth.lean`: arbitrary cardinal indexing,
  heterogeneous transport, and emergent grade compatibility.
- `waves/GSTNCohomologyV3.lean`: true independent N-hole coordinates.
  Independence of hole addresses is not independence of their landed
  Hodge classes.
- `GSTNativeCurvaturePath.lean`, `GSTNativeWorldtraceSourceReturn.lean`:
  two-slot reversible memory and exact radix return.
- `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean`: actual
  strict realized geometric words, not arbitrary Hodge endomorphisms.

## 1. Permanent Sigma, emergent charts and typed source map

For every arbitrary index I set Sigma(I)=Q^(I), the direct sum of copies
of Q. A state is (sigma,u,v) in Sigma(I) × A × A; A is the actual native
cycle module on one selected target X, B its rational Betti carrier.
There is an injection i -> delta_i into Sigma. Hence choosing infinite
I gives an infinite state carrier; no finite projective dimension is
assigned to General Space itself. The ambient General Space includes
chart observations rather than imposing a metric or an intrinsic
Euclidean structure. No greatest cardinal is asserted.

Let D be an arbitrary index of D-fold charts. Each d has actual native
fold N_d, Betti fold T_d, and a geometric source family z_(d,i) in A.
The birth B_d(sigma)=sum_i sigma_i z_(d,i) uses finite support. There
is no chosen inverse of cycle class and no target alpha in this data.

A source can come from another projective world Y_i via an incidence
Gamma_(d,i) and actual source cycle a_i. Its degree is checked by the
existing law c+q=m+p (m=dim(Y_i), q=codim(a_i), c=codim(Gamma), p=target
codim). Typed connected cardinal routes compose native and Betti maps.
The source address itself stays fixed while its realization changes:
z_(d,i)=route_native(d,i)(a_i). Both endpoints and the cycle naturality
are required; an incidence between bare points alone is not algebraic
transport. A zero source is permitted and must not be counted as a
nonzero cycle.

## 2. Unified recurrence

    D_d(sigma,u,v) = (sigma, v, N_d v + u + B_d sigma)
    D^B_d(sigma,x,y) = (sigma, y, T_d y + x + cl B_d sigma)

With cl N_d = T_d cl, the commuting square is an equality of the
entire state, not only its last coordinate. On every finite path
the first coordinate is fixed. The inverse of the native memory
operation is

    D_d^-1(sigma,U,V) = (sigma, V - N_d U - B_d sigma, U).

Both compositions are identities, including singular N_d. This is
a memory inverse, not an assertion that a geometric correspondence
is an isomorphism of schemes. The permanent source readout is

    B_d sigma = Z_(n+1) - N_d Z_n - Z_(n-1).

Thus destructive interference can hide an individual observation,
but the full wave transcript recovers every actual injected source.
In particular, all zero-wave responses occur iff all scheduled
births of that sigma vanish. The equation is native, so subtraction
and scalar operations are operations of rational cycle modules.

An N-shape s with holes indexed by Fin s.holes enters through

    sigma(c)=sum_j c_j delta_(label(j)),
    B_d sigma(c)=sum_j c_j z_(d,label(j)).

This is a literal bridge from N-cohomology to cardinal packet to
native source, not an identification of holes with target cycles.

## 3. Finite response and exact Worldtrace return

Zero initial memory yields R_(-1)=R_0=0 and

    R_(n+1)=N_(d_n) R_n + R_(n-1) + B_(d_n).

Each R_n is an actual linear native cycle response. The cohomology
response M_n=cl R_n is derived, not chosen. Fix one schedule and
terminal n. Let W be the true rational Hodge fiber. If the response
lands in W and a basis b_j has actual packets s_j with

    M_n s_j = b_j + 3 decode_b(k_j),   k_j in Z^r,

the existing owner Worldtrace unit-return theorem yields ONE finite
packet sigma with M_n sigma=alpha for every alpha in W. This is a
finite source assertion; no limit of Chow cycles is required.
It is sufficient to verify actual Hodge-coordinate responses modulo
3, not exact preimages of the basis.

A second exact synthesis law uses a discrete potential rho with
rho(r)=0 -> r=0. If each nonzero rho(r) admits a genuine D-fold
response that strictly decreases rho after subtraction, induction
gives a finite sum of packets whose response is r. This uses the
owner's forced-exit idea rather than the old proper-sector argument.
A standalone decrease law must be proved from geometry; defining rho
or assigning an abstract correction does not prove existence.

## 4. Unlimited depth and Hilbert realization

The recursion allows every finite depth, arbitrary cardinal chart
and source sets, and compatible finite windows. No actual algebraic
cycle is an untyped infinite Chow sum. For a genuinely unbounded
cardinal universe use a compatible family of carriers, not a set of
all cardinals. Emergent projective codimension remains finite at
each chart and obeys the graded incidence equation.

For a Hilbert observation take the real Hilbert completion
ell^2(I,R) of finitely supported real packets. Rational finite packets
remain the native source domain. Suppose a real-linear bounded
response M extends a rational native response into a finite-dimensional
real Hodge space W_R. The real image of the completed response equals
the real span of the finite native images: finite packets are dense,
continuity gives containment in that span, and the span is a closed
finite-dimensional subspace. Conversely every finite real combination
is the image of a finitely supported real packet. If a rational target
lies in that span, select a finite rational basis of its image and
solve the resulting rational linear equations; thus a rational finite
packet suffices. Completion preserves exact attainable directions; it
does not produce algebraicity from a bare Hilbert-space coordinate.
A Hilbert-scheme parameter space and a Hilbert vector space are distinct
realizations.

## 5. Exact computational discriminator (Wolfram)

Use three rank-one births B_i=e_i e_i^t and the varying integer folds
I, [[1,0,0],[2,1,0],[0,0,1]], [[1,0,0],[0,1,0],[1,3,1]].
The terminal matrix is [[2,0,0],[2,1,0],[7,3,1]].
Det=2, nonzero also mod 3. For alpha=(7,-5,11), one fixed packet is
(7/2,-12,45/2). Native readout yields the final injection (0,0,45/2)
exactly. All three births independently have rank 1. This shows that
D-fold accumulation can attain full response rank without any one
birth filling the entire space. It is a finite algebraic model,
not geometry for arbitrary X. See gst-persistent-d-fold-check.wl.

## 6. Acceptance boundary

The original exact branch goal remains
`GSTHodgeProofSpine.GSTHypothesis data`, the same strict word and
one seed with cyclic orbit at every X,p, with canonical Hodge data.

The new D-fold construction provides an actual bundle of source
transport and extraction laws. Its full source-surjectivity would
supply algebraic source representatives. The existing mathematical
strict converse (universal-strict-converse.md) explains how such
representatives feed the original strict single-fold goal; its
independent geometric and formalization requirements still apply.
Neither varying folds nor a new reservoir definition may be silently
substituted for that original goal.

To universally establish the new source mechanism, construct actual
graded incidence letters on every target X with genuine N-hole
responses satisfying the unit-digit criterion (or establish the
strict decrease law). A universal address is not itself a cycle
realization. Lie in the source space permanently does not mean that
every address yields a nonzero cycle in every emergent chart. In
particular there is no proof of universal GST here merely from
infinity, formal recursion or Hilbert completion.

Lean validation: the core and Graph V2 companion passed
GST Proof Spine run 48076252661 on
3afcb020b534507c98c4af1b8e411dcd19d30505. The workflow audits
the theorem dependencies for sorryAx. The global reserve below
is a subsequent candidate awaiting its own pinned run. No
sorries or new axioms are inserted.

## 7. Graph V2 synchronization and heterogeneous D-fold upgrade

The companion GSTPersistentDFoldGraph.lean uses the original
`GSTGraphV2NonEuclidean.SevenAxes`, `ForwardEdge` and `forwardPath`.
A node is (seven original axes, sigma, u, v), and its event requires
both the actual ForwardEdge and the native D-fold step. The familiar
seven axes remain observations, with the original NULL/ALT-/GST+
sector unchanged. A chart realization sends each vertex to a chosen
geometric fold letter. Along the canonical forward path all steps are
genuine graph events; sigma is fixed and the native-Betti square holds.

The generalized crossing between genuinely different world carriers is

    (sigma; u_a,v_a) -> (sigma; F_ab v_a,
         N_b F_ab v_a + F_ab u_a + B_b sigma).

The two memory waves are transported to the new chart before addition.
The birth is in the new chart's codimension. The same universal source
packet is not retyped or consumed. With the two canonical squares the
entire heterogeneous step commutes with cycle class. This does not
require or assert that a crossing reverses the geometric dimension.

In the owner's `SelfExpandingCosmos` the permanent state on each
world is Sigma × C.State(world). The existing arbitrary-arity
generated-world induction proves availability of the same reserve
through every generated world given internal root and birth
witnesses. Neither a cardinal-arity event nor an internal state
alone represents an algebraic cycle.

### 7a. A genuine permanent nonzero source

A fixed coordinate e_i can represent the hyperplane source h_X^p in
each nonempty projective chart with 0≤p≤dim X. The owner branch's
`all_hyperplane_sources_of_top_intersection` proves that all these
powers are nonzero from the positive top degree, since
h^p=0 => h^dim=0. Thus the common packet is permanently nonzero
in every such chart although its actual cycle realization changes.
The theorem `Anchor.permanent_nonzero_source` detects that packet
by the native wave extraction at every depth even if the total
wave experiences cancellation. This is an actual nonzero anchor,
not a promised arbitrary primitive direction.

### 7b. Finite all-rank pulse synthesis

One address is activated per graph step, with B_d(sigma)=sigma_d z_d
and N_d=id. The recurrence transports its scalar channel by

    (a,b) -> (b, b+a+1_{d=i}).

Every coefficient is nonnegative. Once i fires, its coefficient is
strictly positive at all subsequent terminal depths. Divide the
permanent address coefficient by that exact scalar; the terminal
wave reproduces z_i. Hence every finite combination of independently
available source letters activated by a common schedule is synthesized
by ONE persistent packet at ONE terminal depth. No chosen Hodge lift
is used. This is a general theorem, not restricted to the rank-three
Wolfram example. The existence of the independent geometric letters
for every primitive target remains a distinct geometric question.

The identity action in this pulse mechanism is not merely assumed
geometric: the branch already proves `diagonalGraph_native_eq_id`
in GSTClassicalHodgeActualGeometricIdentityClosure. The associated
actual correspondence is the graph of the identity endomorphism.
The companion adapters identify BOTH native and Betti pulse folds
with this actual diagonal.

For a finite list of n distinct pulse addresses in order, the terminal
coefficient of address i (one-based) is F_(n-i+1), the Fibonacci number,
by the exact two-slot recursion. Hence the full diagonal response
matrix is diag(F_n,...,F_1). At n=64 Wolfram verified full rank and
exact rational target return, with largest coefficient 10610209857723.
Sixteen unnormalized coefficients vanish mod 3; dividing by their
nonzero rational values avoids incorrectly treating these channels
as zero Hodge directions. This is a general algebraic synthesis rule
for any independently available source letters.

## 8. Hilbert dual-control equation

Let F be a finite collection of genuine source addresses and write
M_(n,F) for the rational response matrix in a rational coordinate basis
of the target Hodge fiber. Define the finite wave Gram
G_(n,F)=M_(n,F) M_(n,F)^t in the ordinary rational coordinate pairing.
If G_(n,F) is invertible, the packet

    sigma_alpha = i_F M_(n,F)^t G_(n,F)^(-1) alpha
    Z_alpha     = R_n(sigma_alpha)

is an actual finite rational cycle response with class alpha, because
M M^t G^(-1)=id. This is a finite rational version of the Hilbert
minimum-norm right inverse. The Hilbert norm need not be intrinsic
to General Space. The actual finite packet is explicitly recovered;
an infinite Hilbert-completion vector is not asserted to define a
Chow cycle.

One particularly strong permanent CARRIER is the actual geometric
diagonal Delta_X on the emergent self-product world X×X, which exists
independently of the target alpha and whose Betti correspondence
identity stores all directions simultaneously. Its formal contraction
with a Hodge input alpha returns alpha at the cohomological level.
An algebraic contraction requires a genuine native source insertion
or a separately proved new algebraic contraction operation. Treating
the Hodge input itself as a native cycle would be circular. Thus the
diagonal is a target-independent all-direction information carrier,
whereas h_X^p is an unconditional nonzero native anchor on X itself.
Those are two different properties and neither alone proves every
individual direction has an actual source.

## 9. Construct the actual global permanent source space

The generic programs above take native source letters as typed data.
The new GSTPermanentGeometryReserve.lean eliminates that freedom for
the basic chart-local source family. Set

    K = {(X,p) : X smooth projective over C, p natural},
    I = disjoint union over K of the actual codimension-p points of X,
    Sigma_GST = direct_sum_(I plus idle) Q.

Here a true codimension point is the native generic-point generator
already used in the branch's Mathlib AlgebraicCycle presentation.
The idle address contributes zero. In chart (X,p), an address tagged
by this chart yields the actual unit point cycle, and an address of
another chart gives zero unless an additional genuine crossing is
constructed. This is a concrete fixed global source space built from
all native geometry in the chosen Lean universe, not an axiom that
every desired target Hodge class has a source.

The owner branch's compact-native point-presentation roundtrip
supplies the genuine finite coefficients of any native cycle Z.
The global encoding is explicitly

    encode_(X,p)(Z) = sum_(x in support Z) coeff_Z(x) e_(X,p,x).

Then birth_(X,p)(encode_(X,p)(Z)) = Z exactly. Hence the single
Sigma_GST surjects onto EVERY native algebraic-cycle module at EVERY
projective chart. The finite support can be enumerated in a schedule
of gated rank-one wave pulses, dividing each packet coordinate by its
strictly positive terminal coefficient. This gives a finite D-fold
wave for every native Z without a scheduling assumption.

The exact semantic contract for a rational class alpha is therefore:

    alpha is a terminal D-fold class  <=>  alpha has a native
    codimension-p algebraic cycle representative on its original X.

This builds the permanent source ontology at actual native-cycle
level. It is no longer an arbitrary source-family interface. The
universality is about actual algebraic cycles, not the assertion that
all rational Hodge classes occur in that already-constructed reserve.
The latter is precisely the independent geometric emergence theorem
still needed for the owner's ultimate GST target.

For any additional cardinal J, the expanded reservoir is
Q^(J × (I plus idle)). The map j -> e_(j,idle) is injective,
and embedding a whole packet into one fixed J-coordinate preserves
its actual native evaluation. Thus arbitrary cardinal expansion
does not alter the geometric source law and does not demand a
largest cardinal.

For simultaneous chartwise permanence the proper object is the
product of finite packet observations, not a single finite global
packet attempting to contain infinitely many unrelated tags. The
`PersistentSection` maps each chart to a packet of the same universal
carrier. Every actual native cycle family has the canonical section
k -> encode_k(Z_k), with exact chartwise birth. In particular the
ample anchor scheme gives a simultaneous nonzero section in its
admissible nonempty chart family. No infinite Chow sum is involved.

The actual Graph V2 path can drive any finite pulse schedule: its
x-coordinate at step n is start+n, so choose chart(a)=schedule(a.x-start).
The schedule is literally recovered from the original seven-axis
path. This proves every native cycle has a finite wave on the actual
Graph V2 overlay, not merely in a synthetic recurrence detached from
the owner's original graph.

Finally each finite Sigma packet admits a canonical N-cohomology
realization: enumerate its support by Fin r, use the NShape with
r distinct channels j -> j, and set c_j=sigma(label_j). The
independent N-hole expansion recovers the entire packet exactly,
using distinct labels and finite support. Together these are the
full native pipeline

    independent N-hole vector -> one permanent cardinal packet
    -> original seven-axis graph schedule -> D-fold waves
    -> actual native codimension cycle -> canonical Betti class.

The N-hole realization and full graph-wave coupling are subsequent
extensions of the verified core; their pinned Lean run is checked
separately.

## 10. Actual geometric sanity check: the old integral-cut surface obstruction

On X=P¹×P¹ let h₁,h₂ be the two genuine native ruling divisors.
The primitive target alpha=h₁−h₂ obeys (h₁+h₂)alpha=0, since
h₁²=h₂²=0. The old integral nodal cut approach could not detect it.
Our permanent source has the two actual ruling addresses, and the
two independent N-holes carry coefficients +1 and −1. With the
actual diagonal fold N=id, activate the first ruling, then the
second. From zero memory the exact native waves are

    Z₁=h₁,
    Z₂=Z₁−h₂=h₁−h₂.

Thus class(Z₂)=alpha on the ORIGINAL X, without an integral nodal
cut, without allowing a fake Hodge point as a cycle, and without
changing the meaning of primitive. This is the branch's previous
P¹×P¹ geometry, now driven directly by the new D-fold equation.

More generally, whenever X is a finite product of ordinary
projective spaces, the rational Hodge basis consists of the
hyperplane monomials within each factor's dimension bound.
These are actual algebraic intersections. Enumerate these
independent native monomials with the gated source schedule,
and divide packet coordinates by the nonzero Fibonacci responses.
This constructs the exact target class at arbitrary finite product
dimension and codimension. That family is not the set of all
smooth projective varieties; the example establishes genuine
geometric operation of the new mechanism rather than universal HC.

## 11. Owner Wave-II tower realizes the independent holes exactly

This arithmetic realization uses the existing definition in
waves/GSTNCohomology.lean, not an arbitrary assigned basis. Choose
the r-hole shape with channels p_i=2i, and r tower energies R_j=3^(2j).
The actual Wave-II amplitude is

    A_ij = floor(R_j / 3^(2i)) mod 3
         - floor(R_j / 3^(2i+1)) mod 3.

If i=j, the first digit is 1 and the next is zero. If i<j, both
quotients are positive powers of 3 and both digits vanish. If i>j,
both quotients are zero. Therefore A_ij=delta_ij for EVERY finite r.
Any rational independent N-hole coordinate vector is a finite
rational superposition of these actual tower pulses. The rational
weights belong to the packet, rather than claiming every rational
coordinate is the digit of one integer tower. Wolfram at r=64
returns the exact identity, rank 64, determinant 1. The arbitrary-r
argument is the proof; the computation independently checks it.

The previous GSTAllDimensionProjectivePrimitiveCycles.lean supplies
the exact middle primitive generator on P^m×P^m, at every m:

    Z_m = sum_(j=0)^m (-1)^j H1^(m-j) H2^j.

In the new gated D-fold schedule, inject those m+1 monomials and
choose the packet coefficients sigma_j=(-1)^j/F_(m+1-j).
The terminal wave is exactly Z_m. Multiplication by H1+H2 cancels
adjacent monomials; the native generator is nonzero and spans the
entire middle primitive space by the existing branch's classification.
Wolfram checked the exact 41-pulse instance m=40. This is genuine
all-m source geometry, distinguished from arbitrary X.

## 12. Adversarial self-review

- Zero native packet and empty support: idle permits a total schedule;
  depth zero produces zero. No nonzero claim outside admissible weight.
- Source permanent does not mean every chart evaluates every address
  nontrivially. A simultaneous section handles chartwise sources; the
  finite packet domain handles genuine algebraic evaluation.
- Reversibility applies to a fixed-carrier two-slot step, not to a
  possibly noninjective cross-world transport.
- Every cardinal packet is finite in each native observation.
  A global Hilbert extension need not be bounded; the completion
  argument applies only to bounded responses, or to finite observation
  windows. In fact a bounded linear functional on ell²(I) has at most
  countably many nonzero coordinates, so arbitrary cardinal source
  families must not be assumed bounded globally without a proof.
- Exact source extraction, full transcript observability, pulse
  synthesis, native geometry encoding and the canonical square
  concern actual native inputs and outputs, not merely Hodge symbols.
- The explicit universal target is still the branch's original
  single strict realized word and cyclic seed on every X,p. The
  new carrier and wave laws do not alone prove a target Hodge class
  occurs in the native image; the diagonal stores all directions at
  cohomological tensor level but native contraction needs geometry.
- The 3,64 and 41-pulse checks are exact finite experiments, not
  evidence of unrestricted geometric source existence.

## 13. Strict permanent forcing: one single word is retained

The physical tower theorem now uses actual even channels, with the
finite exact superposition supplied to the permanent source packet.
The arbitrary-r digit identity, the N-hole reconstruction, and the
finite packet encoding have been checked with the pinned Lean kernel
in an isolated replay of the original definitions. The old type
annotation and reducibility issues are fixed.

A new companion law uses the same strict realized correspondence word
C.word at every step, rather than switching gated letters. Set the one
permanent packet to encode(X,p,C.seedCycle). Its native birth is exactly
the seed z at every time. A forced wave is

    w_0 = 0, w_1 = z,
    w_(n+2) = T w_(n+1) + w_n + z.

For any rational linear T, write U=span{T^n z} and
W=span{w_n}. Every w_n is in U by induction and T-invariance.
Conversely W contains z and is T-invariant, since

    T w_(n+1) = w_(n+2) - w_n - z.

Consequently W=U, without a rank restriction, and no change to the
strict GST cyclicity proposition. The stronger finite-prefix identity
follows by triangular elimination: w_(n+1)=T^n z + lower powers.
The leading coefficient is one, so both finite prefix matrices have
the same determinant whenever square. Wolfram at rank 18 confirms
determinant 1 and rank 18 on a genuine abstract companion test.

The original commuting native/Betti square implies that the actual
cycle class of the forced native wave is the forced Hodge wave,
by the recursion. Therefore the earlier GST Worldtrace unit-digit
criterion now applies directly to a permanent-source strict wave:
for each Hodge basis address j it suffices that one such wave equals
b_j plus 3 times an integral basis packet. One fixed word and seed
then give the original GST cyclicity and hence the preexisting
implication. The actual geometric unit-readout theorem for every
original X is not implied by tower independence alone: the digit
readouts of the true Betti waves must be justified by the geometry.

The strict readout can be checked edge by edge, not by providing all
target cycles in advance. Write x ~ y when x-y is 3 times a vector of
integral Hodge-basis coefficients. If the actual T preserves that
lattice, the seed matches v_1 mod 3, v_0=0, and

    T v_(n+1) + v_n + z ~ v_(n+2),

then induction gives w_n ~ v_n at every step. Whenever the intended
physical channels v_n cover the Hodge basis, the existing Worldtrace
unit return makes the same strict word cyclic. This is an exact
native target test; the congruences on original-X Betti data must not
be inferred merely from abstract integer tower signals.

## 14. Literal global Sigma, with local finite observation

For a dimensionless general space with arbitrary chart index K and
chart addresses I(k), the permanent field is

    Sigma_global = {sigma : disjoint_union_k I(k) -> Q |
                    each sigma|I(k) has finite support}
                 = product_k Q^(I(k))_(finite support).

The inverse gluing/observation identities are exact. This is distinct
from one finite packet expected to cover an infinite number of disjoint
chart tags. In the actual geometry reserve take I(k)=Address with the
world chart as the first coordinate. Given ANY family of genuine
native cycles Z(k), the finite Graph V2 schedules already constructed
give local packets. Gluing them gives ONE global Sigma field whose
observation at every chart has a finite terminal D-fold wave exactly
equal to Z(k). The theorem quantifies over all charts at once, with
arbitrary finite depths and ranks rather than a fixed-dimensional
ambient space.

## 15. The full signed rational recursive geometric cardinal wave chain

A stronger original Wave-II law uses one integer tower energy for ALL
holes simultaneously. For any a_i in {0,1,2}, set

    E(a) = sum_i a_i 9^i.

The actual ternary digit d_(2i) of E is a_i and d_(2i+1)=0.
Consequently A(E,2i)=a_i, with no collisions at any finite rank.
The proof uses the recursive identity E(a)=a_0+9 E(tail(a)).
Dividing by 9 removes exactly one pair of channels. This gives the
single-energy full-packet law by induction. Wolfram checked the
128-hole instance exactly (122 decimal digits of energy, zero error).

Now for arbitrary rational packet c choose a common denominator D>0
via the owner's integral-square localization. Write z_i=D c_i.
For each digit depth t form two ternary vectors from the positive
and negative integer parts:

    a^+_(t,i) = digit3(max(z_i,0),t)
    a^-_(t,i) = digit3(max(-z_i,0),t)
    E_t^+ = E(a^+_t), E_t^- = E(a^-_t).

The owner's actual digit3_weighted_prefix_nat reconstructs z_i from
these two finite residue chains once 3^K exceeds the integers. Hence

    c_i = (1/D) sum_(t<K) 3^t [A(E_t^+,2i)-A(E_t^-,2i)].

This is the requested recursive cardinal wave chain: one true tower
energy per digit plane, a common permanent rational packet, and
chronological D-fold response on the genuine seven-axis graph.
All ranks, signs, magnitudes, and finite rational coefficients are
covered. The D-fold birth and response operators are linear, so
this packet yields exactly the same native terminal cycle as its
ordinary finite coefficient presentation. The new Lean theorem
every_native_cycle_is_recursive_tower_graph_wave gives this full
combined pipeline for every actual codimension-p native cycle in
every bundled smooth projective chart.

## 16. Literal linear subspace and seven-axis readout

The global field is not just a coefficient container: the set of all
dependent functions with chartwise finite support is a rational
submodule of the whole dependent function space.
`globalSigmaLinearEquiv` is a linear equivalence from the product of
finitely supported rational packets to that submodule. Its inverse is
the chartwise finite-support reconstruction. No finite global rank is
assumed.

The exact original Graph V2 non-Euclidean z-axis difference obeys

    z(p) - z(p+1) = A(R,p)

in integer arithmetic, for every energy, N, L, and channel p.
`graph_waveII_readout` proves this from the native coordinate law.
`single_tower_graph_reads` shows that the pair of adjacent z-axis
observations at 2i and 2i+1 reads exactly a_i from one energy E(a).
This identifies the rational recursive residue chain with the actual
graph path, rather than a surrogate graph or an assumed readout.

The original universal GST hypothesis has not been replaced by the
new reserve theorem: the reserve encodes actual native cycles, and
the strict D-fold orbit must still produce every Hodge direction.
The forced-wave span is exactly the original single-fold Krylov span.

## 17. Exact finite-dimensional rank test for the original hypothesis

For P_r(f) = span_Q {f(i) | 0 <= i < r}, the strict permanent
recurrence w(0)=0, w(1)=z, w(n+2)=T w(n+1)+w(n)+z satisfies

    P_(r+1)(w) = P_r(o),    o(0)=z, o(n+1)=T o(n),

for every finite r. This is stronger than the infinite-span identity
because it loses no chronological rank at any depth.

If the orbit prefixes stabilize at n and n+1, the common prefix is
T-invariant and contains the seed; hence it contains the whole orbit.
If the orbit is cyclic and the ambient rank is d, every prefix before
d must therefore strictly increase in dimension unless already full.
The rank bound forces P_d(o) to be the whole space. Thus

    span_Q{w(1),...,w(d)} = HodgeFiber
        iff the SAME original realized correspondence is Krylov-cyclic.

The theorem `strictPermanent_finrank_iff` needs only the finite-dimensional
instance on the actual Hodge fiber for this exact depth bound; it does
not assume the original orbit is cyclic. It narrows the universal
geometric existence problem to exactly d actual wave observations,
without permitting extra operators or auxiliary basis sources.
